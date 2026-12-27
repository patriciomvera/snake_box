import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1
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
private def s2749055 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227943) (lf 57349) (lf 57349)) (lf 127005875298439) (lf 128107132035271) (lf 1876069)) (node (node (lf 9731907717) (lf 139647641436176) (lf 9731907717) (lf 9731907717)) (lf 11745419407) (lf 14027448463) (lf 128108541313192)) (node (node (lf 10537312389) (lf 109963377180726) (lf 10537312389) (lf 10537312389)) (lf 105015642742935) (lf 531476438915366934) (lf 2023669)) (node (node (lf 6375858209) (lf 139653278580836) (lf 6375858209) (lf 6375858209)) (lf 1728707) (lf 121510330736797) (lf 16846119099))) (node (node (node (lf 1409359877) (lf 3227975) (lf 1409359877) (lf 1409359877)) (lf 15637749925) (lf 876623) (lf 9003074083391570215076)) (node (node (lf 96216999387271) (lf 139648446742556) (lf 96216999387271) (lf 96216999387271)) (lf 3288702993) (lf 53331750363153) (lf 8389500973)) (node (node (lf 5838659591) (lf 15033172035) (lf 5838659591) (lf 5838659591)) (lf 103916399665309) (lf 8255152219) (lf 2007157)) (node (lf 123705863938193) (lf 125908377215173) (lf 69825498701903) (lf 9445872513900345131196))) (node (node (node (lf 13221666949) (lf 3162467) (lf 13221666949) (lf 13221666949)) (lf 1925307) (lf 6241787981) (lf 9076870068535266394278)) (node (node (lf 7674638256168252833928) (lf 1925283) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 92484965266054652776169490) (lf 6107603027) (lf 8523735087)) (node (node (lf 1220745) (lf 123158724870216) (lf 1220745) (lf 1220745)) (lf 4228309039) (lf 53332555817045) (lf 16443416757)) (node (lf 55528088969221) (lf 47833655336967) (lf 140202699612375) (lf 9445881521099734106302))) (node (node (node (lf 11208351879) (lf 3342715) (lf 11208351879) (lf 11208351879)) (lf 15906218125) (lf 14832738445) (lf 860261)) (node (node (lf 29139004465171) (lf 139649252048936) (lf 29139004465171) (lf 29139004465171)) (lf 12685058213) (lf 522464291522641940) (lf 60480388137008)) (node (node (lf 103914654638235) (lf 125358687682646) (lf 103914654638235) (lf 103914654638235)) (lf 139650796044470) (lf 105180088500219139439820828) (lf 16577781975)) (node (lf 1368103) (lf 127007486173319) (lf 141302345490653) (lf 3326211)))) (node (node (node (node (lf 9518817198302440767492) (lf 3195179) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1384489) (lf 114912455598217) (lf 4280131071041755430980)) (node (node (lf 13490004101) (lf 100066027552796) (lf 13490004101) (lf 13490004101)) (lf 16040452239) (lf 16040845519) (lf 909419)) (node (node (lf 14295408773) (lf 125356540198966) (lf 14295408773) (lf 14295408773)) (lf 1482921) (lf 122609976631495) (lf 2007219)) (node (node (lf 1318945) (lf 139653412798566) (lf 1318945) (lf 1318945)) (lf 55530505183301) (lf 8265136760400524181660) (lf 563017031416119388))) (node (node (node (lf 2483200005) (lf 3244363) (lf 2483200005) (lf 2483200005)) (lf 385069) (lf 1695949) (lf 56631493189671)) (node (node (lf 113261375774854) (lf 12214255651) (lf 113261375774854) (lf 113261375774854)) (lf 401425) (lf 123709085573321) (lf 110016824868412175078228012)) (node (node (lf 14429642899) (lf 15435874371) (lf 14429642899) (lf 14429642899)) (lf 139100905971885) (lf 4501428942933745877018) (lf 958517)) (node (lf 319523) (lf 117111747289221) (lf 6376087639) (lf 9445872510601273245884))) (node (node (node (lf 1543577607) (lf 3244397) (lf 1543577607) (lf 1543577607)) (lf 7315267629) (lf 5167947789) (lf 9076870067985174806694)) (node (node (lf 5570207763) (lf 100066832859176) (lf 5570207763) (lf 5570207763)) (lf 12550856883) (lf 102157552558725185994768402) (lf 140203773452495)) (node (node (lf 102265051635858) (lf 15772221512) (lf 102265051635858) (lf 102265051635858)) (lf 8523341871) (lf 51133398294557) (lf 974951)) (node (lf 88255274378863047984037892) (lf 56630687883271) (lf 1144036915530088654) (lf 9408965512754617893054))) (node (node (node (lf 13356032135) (lf 98965710602256) (lf 13356032135) (lf 13356032135)) (lf 7449485359) (lf 5436465223) (lf 7047258153)) (node (node (lf 46731190509573) (lf 109963242962996) (lf 46731190509573) (lf 46731190509573)) (lf 34638307680279) (lf 117112149942421) (lf 958547)) (node (node (lf 121506572181645) (lf 138552827412566) (lf 121506572181645) (lf 121506572181645)) (lf 4161142816) (lf 139103322218715) (lf 8523849851)) (node (lf 56628540153895) (lf 8486466157489704943750) (lf 123709890896033) (lf 3326217)))) (node (node (node (node (lf 1597573) (lf 3326251) (lf 1597573) (lf 1597573)) (lf 468400752277372964) (lf 8560226109437932765320) (lf 130307766132933)) (node (node (lf 13490266249) (lf 116558702215196) (lf 13490266249) (lf 13490266249)) (lf 3288719401) (lf 1712209) (lf 1958123)) (node (node (lf 117110136348821) (lf 138550679928886) (lf 117110136348821) (lf 117110136348821)) (lf 8254906427) (lf 999917328870719638) (lf 2023603)) (node (node (lf 6509830161) (lf 17047576702) (lf 6509830161) (lf 6509830161)) (lf 55531042086981) (lf 9298167940976408625308) (lf 563017031416119388))) (node (node (node (lf 9463472261) (lf 3178833) (lf 9463472261) (lf 9463472261)) (lf 1433773) (lf 1695939) (lf 4353927054535982366758)) (node (node (lf 44533509398537) (lf 1597603) (lf 44533509398537) (lf 44533509398537)) (lf 97318457376912) (lf 114912724066449) (lf 139104127393965)) (node (node (lf 118209782145171) (lf 1597547) (lf 118209782145171) (lf 118209782145171)) (lf 1135011022429913260) (lf 14832853147) (lf 7852564565)) (node (lf 1368227) (lf 7822338331541218279556) (lf 8523604055) (lf 572024230805094462))) (node (node (node (lf 4764917767) (lf 3211631) (lf 4764917767) (lf 4764917767)) (lf 12685025453) (lf 14027432133) (lf 57731273498697)) (node (node (lf 12013707411) (lf 116559507521576) (lf 12013707411) (lf 12013707411)) (lf 1482805) (lf 14698602707) (lf 1144045712696983758)) (node (node (lf 119859250946194) (lf 123159530176596) (lf 119859250946194) (lf 119859250946194)) (lf 8523341883) (lf 53332555767837) (lf 8523800663)) (node (lf 125905424130181) (lf 118211393167559) (lf 53332689952801) (lf 17249042656))) (node (node (node (lf 40134925950981) (lf 116557896908816) (lf 40134925950981) (lf 40134925950981)) (lf 4228243471) (lf 7449731143) (lf 7047028777)) (node (node (lf 10182981046450943836164) (lf 125356405981236) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 531458844581576726) (lf 1098999269653364884) (lf 974899)) (node (node (lf 8117414157133615939724) (lf 15033262176) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 393248) (lf 139103053766813) (lf 8523833403)) (node (lf 88858040197222780681601030) (lf 44535120453641) (lf 9445746397716005126304) (lf 3326229)))) (node (node (node (node (lf 1335443) (lf 3178821) (lf 1335443) (lf 1335443)) (lf 11879653543) (lf 647245) (lf 9003074085041039229124)) (node (node (lf 112710479126669) (lf 126454307012636) (lf 112710479126669) (lf 112710479126669)) (lf 3288703017) (lf 53331750395977) (lf 8389501029)) (node (node (lf 3691175955) (lf 14227767363) (lf 3691175955) (lf 3691175955)) (lf 12819325083) (lf 9076798001593970114710) (lf 1859795)) (node (lf 6509830173) (lf 97926681115943859833552900) (lf 6510338139) (lf 141304224653533))) (node (node (node (lf 10000375941) (lf 3277149) (lf 10000375941) (lf 10000375941)) (lf 1433763) (lf 1925339) (lf 128108608413863)) (node (node (lf 7674566190327676371080) (lf 15033720928) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3959857203) (lf 941365585509941392) (lf 8523735143)) (node (node (lf 10134659209) (lf 17046683715) (lf 10134659209) (lf 10134659209)) (lf 1564735) (lf 14698569883) (lf 16980549845)) (node (lf 29140078370853) (lf 47834058006599) (lf 140202833862875) (lf 141304358887647))) (node (node (node (lf 10134560903) (lf 3252619) (lf 10134560903) (lf 10134560903)) (lf 11611185293) (lf 14832738501) (lf 7047274537)) (node (node (lf 12013756563) (lf 126455112319016) (lf 12013756563) (lf 12013756563)) (lf 63775231590420) (lf 1744981) (lf 7449976881)) (node (node (lf 51129505521685) (lf 15772319828) (lf 51129505521685) (lf 51129505521685)) (lf 8523341871) (lf 68725718556749) (lf 7986667575)) (node (lf 6641602578041397330052) (lf 118210990497927) (lf 53332622934048) (lf 3227907))) (node (node (node (lf 9740205152082650513412) (lf 126453501706256) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 12819243183) (lf 4058707078566841466894) (lf 128108608430249)) (node (node (lf 14295408787) (lf 138550545711156) (lf 14295408787) (lf 14295408787)) (lf 12282290327) (lf 1761367) (lf 811091)) (node (node (lf 6375612443) (lf 126459138850916) (lf 6375612443) (lf 6375612443)) (lf 680003) (lf 139103322218701) (lf 16980599003)) (node (lf 127005875314855) (lf 468418346611146760) (lf 6913040483) (lf 3309861))))) (node (node (node (node (node (lf 155653) (lf 3309863) (lf 155653) (lf 155653)) (lf 6715398561535624495238) (lf 114912455614601) (lf 59930162520101)) (node (node (lf 92918464454789) (lf 10940022812) (lf 92918464454789) (lf 92918464454789)) (lf 16040452263) (lf 14966972615) (lf 128108407095464)) (node (node (lf 12147990677) (lf 116560447045686) (lf 12147990677) (lf 12147990677)) (lf 9076653868811560468630) (lf 531472590289027094) (lf 2056437)) (node (node (lf 4228079639) (lf 15435915366) (lf 4228079639) (lf 4228079639)) (lf 1859779) (lf 139103053717661) (lf 2072701))) (node (node (node (lf 2483101701) (lf 3342663) (lf 2483101701) (lf 2483101701)) (lf 15637815465) (lf 745539) (lf 9003074085041038983332)) (node (node (lf 113809185431687) (lf 11275624488) (lf 113809185431687) (lf 113809185431687)) (lf 3288670225) (lf 5436416017) (lf 7315497005)) (node (node (lf 5838921751) (lf 15033983072) (lf 5838921751) (lf 5838921751)) (lf 139100906021045) (lf 6241869851) (lf 1024117)) (node (lf 15100813457) (lf 117111478853765) (lf 6510338127) (lf 9445872513900345000124))) (node (node (node (lf 13221798021) (lf 3228003) (lf 13221798021) (lf 13221798021)) (lf 1053944579064430754) (lf 7315529805) (lf 8781695141208057757862)) (node (node (lf 1204243) (lf 16912769148) (lf 1204243) (lf 1204243)) (lf 12282405043) (lf 5704933395) (lf 69826438291535)) (node (node (lf 87970997764232) (lf 125357748158536) (lf 87970997764232) (lf 87970997764232)) (lf 516151) (lf 68725987057755) (lf 1135041811574325428)) (node (lf 55528894341157) (lf 56629748359175) (lf 140202699579599) (lf 9445881521099733975230))) (node (node (node (lf 13355835527) (lf 85771570872336) (lf 13355835527) (lf 13355835527)) (lf 1433647) (lf 15906480269) (lf 7047258185)) (node (node (lf 46731190509587) (lf 100067638165556) (lf 46731190509587) (lf 46731190509587)) (lf 12148056213) (lf 522468140014665748) (lf 60480119504944)) (node (node (lf 86322065875085) (lf 126458199326806) (lf 86322065875085) (lf 86322065875085)) (lf 139650796044462) (lf 105181121531399715726917660) (lf 16577781943)) (node (lf 30239724216359) (lf 127008023044231) (lf 141302345490641) (lf 3350935)))) (node (node (node (node (lf 1106053) (lf 3244331) (lf 1106053) (lf 1106053)) (lf 26940786663461) (lf 128107132035209) (lf 4280131071041755430948)) (node (node (lf 110512261111941) (lf 10469531676) (lf 110512261111941) (lf 110512261111941)) (lf 8781505959783715618958) (lf 14966972559) (lf 876643)) (node (node (lf 14295670933) (lf 126456051843126) (lf 14295670933) (lf 14295670933)) (lf 12215287976) (lf 122609976631447) (lf 2056439)) (node (node (lf 270365) (lf 16912449643) (lf 270365) (lf 270365)) (lf 55531042054213) (lf 9298167940976811344028) (lf 68727664967788))) (node (node (node (lf 4630683653) (lf 3260747) (lf 4630683653) (lf 4630683653)) (lf 483373) (lf 1679555) (lf 4353927054535982596166)) (node (node (lf 1187857) (lf 12215148598) (lf 1187857) (lf 1187857)) (lf 97318524493969) (lf 114912858284177) (lf 139104127590605)) (node (node (lf 12282159239) (lf 15436636262) (lf 12282159239) (lf 12282159239)) (lf 139100905971869) (lf 14967087323) (lf 8389566565)) (node (lf 417827) (lf 125907840311429) (lf 8523604059) (lf 2089087))) (node (node (node (lf 2617319431) (lf 3260781) (lf 2617319431) (lf 2617319431)) (lf 7315234853) (lf 7315628109) (lf 1908841)) (node (node (lf 3422740499) (lf 11274838056) (lf 3422740499) (lf 3422740499)) (lf 12282388627) (lf 14430150867) (lf 140203773452463)) (node (node (lf 119857237680274) (lf 138551887888456) (lf 119857237680274) (lf 119857237680274)) (lf 1040447) (lf 68725718605853) (lf 974935)) (node (lf 88255274414894044026257412) (lf 98530627489893313900199942) (lf 1843297) (lf 141304359002337))) (node (node (node (lf 7305658333200028598407) (lf 100065222246416) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 4228243495) (lf 6376005711) (lf 57731139051561)) (node (node (lf 46732801187861) (lf 116560312827956) (lf 46732801187861) (lf 46732801187861)) (lf 30239992635415) (lf 121510330671253) (lf 958515)) (node (node (lf 6936696433977169445004) (lf 139652339056726) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 507952) (lf 123709890977949) (lf 8389615707)) (node (lf 56627600613383) (lf 1646665) (lf 1153045214564942032) (lf 3178773)))) (node (node (node (node (lf 1204359) (lf 3277107) (lf 1204359) (lf 1204359)) (lf 468396903785332744) (lf 1044945627757707400) (lf 130307766132901)) (node (node (lf 7379454313395251101828) (lf 117658213859356) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 3288719377) (lf 53331750412361) (lf 1925347)) (node (node (lf 117110136283269) (lf 139650191573046) (lf 117110136283269) (lf 117110136283269)) (lf 549473243359494170) (lf 1108007568553951382) (lf 2056419)) (node (node (lf 794657) (lf 139654889193596) (lf 794657) (lf 794657)) (lf 55531042021381) (lf 1826911) (lf 68727262249052))) (node (node (node (lf 10000343173) (lf 3211601) (lf 10000343173) (lf 10000343173)) (lf 1417379) (lf 1794255) (lf 135805726957799)) (node (node (lf 2951695242168969052172) (lf 13423108168) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 97318323159184) (lf 123709085556881) (lf 1067481769849749676)) (node (node (lf 118209782145159) (lf 1925315) (lf 118209782145159) (lf 118209782145159)) (lf 1135011022429913244) (lf 14967070931) (lf 7852564533)) (node (lf 1466531) (lf 8412634141899923931268) (lf 8523604047) (lf 572024230804963390))) (node (node (node (lf 4765048839) (lf 3285391) (lf 4765048839) (lf 4765048839)) (lf 11879686285) (lf 14832771277) (lf 57731273498665)) (node (node (lf 10403111059) (lf 117659019165736) (lf 10403111059) (lf 10403111059)) (lf 29140480991253) (lf 14430134419) (lf 1076488969238724782)) (node (node (lf 1286173) (lf 125358553464916) (lf 1286173) (lf 1286173)) (lf 4228309039) (lf 68725987057741) (lf 8523800631)) (node (lf 125906229502117) (lf 127007486189767) (lf 53332555735073) (lf 3162371))) (node (node (node (lf 40134926016521) (lf 117657408552976) (lf 40134926016521) (lf 40134926016521)) (lf 7449600047) (lf 5302181903) (lf 7047028777)) (node (node (lf 10182981059645553156114) (lf 126455917625396) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 531454995955236886) (lf 1098995421161226388) (lf 1007715)) (node (node (lf 8117414157133615890572) (lf 15772418144) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 1597507) (lf 123709890928845) (lf 8255135803)) (node (lf 88859811084653856798556166) (lf 468418346611163204) (lf 1153045214564843680) (lf 3178789)))) (node (node (node (node (lf 1597587) (lf 3227973) (lf 1597587) (lf 1597587)) (lf 15637749927) (lf 630851) (lf 9003074085041039229092)) (node (node (lf 112710479093893) (lf 10469859356) (lf 112710479093893) (lf 112710479093893)) (lf 3288703017) (lf 5436448841) (lf 7315693645)) (node (node (lf 5838659603) (lf 14228676692) (lf 5838659603) (lf 5838659603)) (lf 12550824091) (lf 1794139) (lf 1859763)) (node (lf 6509830161) (lf 117111747322053) (lf 53332690001999) (lf 141304224653501))) (node (node (node (lf 11074117765) (lf 3342685) (lf 11074117765) (lf 11074117765)) (lf 1532079) (lf 1053962173398220994) (lf 127008828350631)) (node (node (lf 7674638247921714299016) (lf 15302156388) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3557187603) (lf 1008921229322190992) (lf 7449927759)) (node (node (lf 1319063) (lf 17047249022) (lf 1319063) (lf 1319063)) (lf 4228341815) (lf 16846119067) (lf 16980549813)) (node (lf 55528357437477) (lf 56630151028807) (lf 123710025162959) (lf 141304358756543))) (node (node (node (lf 11208302727) (lf 3187075) (lf 11208302727) (lf 11208302727)) (lf 15906218149) (lf 15906480325) (lf 7047274569)) (node (node (lf 14161240211) (lf 11275165736) (lf 14161240211) (lf 14161240211)) (lf 522446697188851732) (lf 51132995510293) (lf 7449747505)) (node (node (lf 51129237020685) (lf 138552693194836) (lf 51129237020685) (lf 51129237020685)) (lf 140200551866551) (lf 51132995575837) (lf 17114783975)) (node (lf 8412490009117514285188) (lf 127007083520135) (lf 436900847076114464) (lf 3252619))) (node (node (node (lf 9731907719) (lf 9664552976) (lf 9731907719) (lf 9731907719)) (lf 11879702671) (lf 14027448519) (lf 128108474212521)) (node (node (lf 99516339626131) (lf 139650057355316) (lf 99516339626131) (lf 99516339626131)) (lf 16577388695) (lf 52232641372183) (lf 811059)) (node (node (lf 4228128791) (lf 15301697636) (lf 4228128791) (lf 4228128791)) (lf 811075) (lf 123709890863261) (lf 16980598971)) (node (lf 127004935774343) (lf 114912455614661) (lf 106993846205060452603936802) (lf 3326245))))) (node (node (node (node (node (lf 155655) (lf 3326247) (lf 155655) (lf 155655)) (lf 8486322024707362447522) (lf 128106595147913) (lf 55531981545509)) (node (node (lf 110510650499205) (lf 92369446043676) (lf 110510650499205) (lf 110510650499205)) (lf 12819226767) (lf 16040714439) (lf 1925227)) (node (node (lf 14295474325) (lf 117659958689846) (lf 14295474325) (lf 14295474325)) (lf 1499317) (lf 531476438915268630) (lf 2007267)) (node (node (lf 6375858199) (lf 15772467302) (lf 6375858199) (lf 6375858199)) (lf 1613893) (lf 139103053652125) (lf 68727732019293))) (node (node (node (lf 4630585349) (lf 3162443) (lf 4630585349) (lf 4630585349)) (lf 15637749897) (lf 876635) (lf 1892455)) (node (node (lf 113811198713999) (lf 12080021539) (lf 113811198713999) (lf 113811198713999)) (lf 401449) (lf 6510223377) (lf 68726792429645)) (node (node (lf 47832446984199) (lf 15301640259) (lf 47832446984199) (lf 47832446984199)) (lf 139100906021021) (lf 6376087635) (lf 958565)) (node (lf 123156108116112) (lf 125907571875973) (lf 8523620447) (lf 9445872513899808129212))) (node (node (node (lf 7231862348606289805445) (lf 3309923) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1417261) (lf 6241755205) (lf 9076843046387410583718)) (node (node (lf 1543675923) (lf 17046986878) (lf 1543675923) (lf 1543675923)) (lf 12550840499) (lf 6107619411) (lf 69826438291503)) (node (node (lf 120407060603027) (lf 126457259802696) (lf 120407060603027) (lf 120407060603027)) (lf 8523341879) (lf 53332555816989) (lf 2023543)) (node (lf 55528894275589) (lf 56630687948871) (lf 1008928926708973774) (lf 9445881521099197104318))) (node (node (node (lf 11208417415) (lf 10939924496) (lf 11208417415) (lf 11208417415)) (lf 3288719399) (lf 8707854109071898083468) (lf 7047258153)) (node (node (lf 46732801122323) (lf 12080144436) (lf 46732801122323) (lf 46732801122323)) (lf 9002857884217955877012) (lf 121510330785989) (lf 59380607877168)) (node (node (lf 103914386186381) (lf 14362173526) (lf 103914386186381) (lf 103914386186381)) (lf 139650796011694) (lf 105181121517887267174711324) (lf 16577650871)) (node (lf 56628003282983) (lf 7896134315035445444742) (lf 141302345490593) (lf 3178761)))) (node (node (node (node (lf 1204357) (lf 3260715) (lf 1204357) (lf 1204357)) (lf 22542605918217) (lf 1044949476249747652) (lf 4280113054993776934948)) (node (node (lf 11342585993) (lf 13087506460) (lf 11342585993) (lf 11342585993)) (lf 1450033) (lf 16040714383) (lf 1007723)) (node (node (lf 99516339626117) (lf 12214689846) (lf 99516339626117) (lf 99516339626117)) (lf 1531963) (lf 122609976533143) (lf 2023651)) (node (node (lf 6509830173) (lf 16913358972) (lf 6509830173) (lf 6509830173)) (lf 46734143692805) (lf 9298167940976811278492) (lf 68727664967772))) (node (node (node (lf 4630814725) (lf 3293515) (lf 4630814725) (lf 4630814725)) (lf 876603) (lf 1794253) (lf 4353927054535982596134)) (node (node (lf 26940249612297) (lf 548899) (lf 26940249612297) (lf 26940249612297)) (lf 97318390276241) (lf 123709085573265) (lf 139104127590573)) (node (node (lf 14429642887) (lf 876611) (lf 14429642887) (lf 14429642887)) (lf 139100905906333) (lf 14832853203) (lf 8389566549)) (node (lf 811043) (lf 125908377182341) (lf 69825364418639) (lf 69826438225983))) (node (node (node (lf 4764803079) (lf 3309933) (lf 4764803079) (lf 4764803079)) (lf 486415151055273996) (lf 6241755149) (lf 7047274597)) (node (node (lf 10134659219) (lf 13087604776) (lf 10134659219) (lf 10134659219)) (lf 12550824083) (lf 14698586323) (lf 131407143362735)) (node (node (lf 119859250954395) (lf 139651399532616) (lf 119859250954395) (lf 119859250954395)) (lf 4228341815) (lf 53332555767885) (lf 974903)) (node (lf 125905692598437) (lf 98531217785703672605851654) (lf 53332690051153) (lf 17249059068))) (node (node (node (lf 1122313) (lf 9664225296) (lf 1122313) (lf 1122313)) (lf 3154436111) (lf 7449747535) (lf 860233)) (node (node (lf 46732801122309) (lf 117659824472116) (lf 46732801122309) (lf 46732801122309)) (lf 279253416822489110) (lf 1098999269653364932) (lf 1007735)) (node (node (lf 8117288054694580748428) (lf 125359358771296) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 507936) (lf 139103053766869) (lf 8389615675)) (node (lf 56628540203047) (lf 44535120453701) (lf 1013431976714698912) (lf 3227925)))) (node (node (node (node (lf 1335431) (lf 3309875) (lf 1335431) (lf 1335431)) (lf 468400752277372936) (lf 1044949476249747592) (lf 128108474179749)) (node (node (lf 86321394720901) (lf 123155772080156) (lf 86321394720901) (lf 86321394720901)) (lf 401455) (lf 5436465225) (lf 2056427)) (node (node (lf 7822230220957683957892) (lf 13422362691) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12819341499) (lf 1108003719927611542) (lf 2056403)) (node (lf 2214830097) (lf 97926090784102505085681668) (lf 53332690034775) (lf 139105067180253))) (node (node (node (lf 11074084997) (lf 3277139) (lf 11074084997) (lf 11074084997)) (lf 1532077) (lf 1925327) (lf 131407277777095)) (node (node (lf 2951695242168969052168) (lf 14228414548) (lf 2951695242168969052168) (lf 2951695242168969052168)) (lf 1466419) (lf 123709085524113) (lf 1135037413930401964)) (node (node (lf 963870385950048390) (lf 16912449603) (lf 963870385950048390) (lf 963870385950048390)) (lf 1135011022429847708) (lf 16846151899) (lf 7852433461)) (node (lf 1859747) (lf 8412670172895966150788) (lf 105785658228184424664186958) (lf 572024230268092478))) (node (node (node (lf 2582715319200744800263) (lf 3309935) (lf 2582715319200744800263) (lf 2582715319200744800263)) (lf 15906250925) (lf 15906513101) (lf 860263)) (node (node (lf 12013723795) (lf 123156577386536) (lf 12013723795) (lf 12013723795)) (lf 29140413874196) (lf 14698569875) (lf 1144045712696787118)) (node (node (lf 51129505521691) (lf 126458065109076) (lf 51129505521691) (lf 51129505521691)) (lf 69823216672815) (lf 53332555702301) (lf 7986798679)) (node (lf 125905692565637) (lf 113812943986823) (lf 53332622934096) (lf 3187075))) (node (node (node (lf 9740061023700435124228) (lf 123154966773776) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 4058562945784431820814) (lf 7449862223) (lf 128108608659657)) (node (node (lf 10537312403) (lf 12080472116) (lf 10537312403) (lf 10537312403)) (lf 531458844581478422) (lf 9003002017000365523092) (lf 1007699)) (node (node (lf 2214813719) (lf 138553498501216) (lf 2214813719) (lf 2214813719)) (lf 565315) (lf 139103322218709) (lf 114248139091603012690067514)) (node (lf 88859811120685952352403462) (lf 468414498119122952) (lf 1153045214430625952) (lf 3195173)))) (node (node (node (node (lf 873787397950718084) (lf 3342661) (lf 873787397950718084) (lf 873787397950718084)) (lf 11879653541) (lf 876621) (lf 8707908163813707907236)) (node (node (lf 918828891648401540) (lf 15771861020) (lf 918828891648401540) (lf 918828891648401540)) (lf 3288702993) (lf 6510223437) (lf 7315693613)) (node (node (lf 47832446984211) (lf 14362001475) (lf 47832446984211) (lf 47832446984211)) (lf 16845856923) (lf 6376104027) (lf 1728691)) (node (lf 10805813393) (lf 125907840344261) (lf 69825498701911) (lf 139104127525053))) (node (node (node (lf 13221601413) (lf 3211615) (lf 13221601413) (lf 13221601413)) (lf 1925295) (lf 1679437) (lf 131407143297191)) (node (node (lf 7674638256168252850316) (lf 15436374118) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3959873587) (lf 1728595) (lf 7449927727)) (node (node (lf 1237129) (lf 116561655005256) (lf 1237129) (lf 1237129)) (lf 516155) (lf 9224371956933029675162) (lf 16443547861)) (node (lf 29139809902597) (lf 43435608825863) (lf 140202833862871) (lf 140203773386943))) (node (node (node (lf 13355786375) (lf 3219847) (lf 13355786375) (lf 13355786375)) (lf 12684992653) (lf 13758931085) (lf 7047274537)) (node (node (lf 7748434236364146507923) (lf 15771959336) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 63775231475732) (lf 522468140014780484) (lf 7315529777)) (node (node (lf 144131132739452940) (lf 139652204838996) (lf 144131132739452940) (lf 144131132739452940)) (lf 140200551833775) (lf 68725718556701) (lf 17114783959)) (node (lf 8412526037914533249156) (lf 127008023109831) (lf 53332622835744) (lf 3260675))) (node (node (node (lf 11342520455) (lf 15771762704) (lf 11342520455) (lf 11342520455)) (lf 16040468655) (lf 14966989007) (lf 128108541542600)) (node (node (lf 117108525670547) (lf 12214362166) (lf 117108525670547) (lf 117108525670547)) (lf 105015642841239) (lf 531476438915366982) (lf 679987)) (node (node (lf 6375612439) (lf 15772450916) (lf 6375612439) (lf 6375612439)) (lf 1614019) (lf 139103322218653) (lf 17114816731)) (node (lf 127005875364007) (lf 128106595147973) (lf 15504023779) (lf 3162407))))) (node (node (node (node (node (lf 548871) (lf 3162411) (lf 548871) (lf 548871)) (lf 8486285992611741450374) (lf 128107132035269) (lf 59930162274341)) (node (node (lf 11342520453) (lf 98966515908636) (lf 11342520453) (lf 11342520453)) (lf 16040583343) (lf 13893165199) (lf 893035)) (node (node (lf 12147925125) (lf 123157516910646) (lf 12147925125) (lf 12147925125)) (lf 1499305) (lf 4353854987594686316566) (lf 2007251)) (node (node (lf 423372451980984334) (lf 138553901154406) (lf 423372451980984334) (lf 423372451980984334)) (lf 46734412161093) (lf 9298167940976811344076) (lf 68727329366109))) (node (node (node (lf 2483134469) (lf 3195211) (lf 2483134469) (lf 2483134469)) (lf 8560081976655523119240) (lf 12175328519692063703106) (lf 61029942616135)) (node (node (lf 113261375783055) (lf 12080930868) (lf 113261375783055) (lf 113261375783055)) (lf 3288670225) (lf 101553310987325458780586000) (lf 68726792429613)) (node (node (lf 12282159251) (lf 15302418532) (lf 12282159251) (lf 12282159251)) (lf 103915996946589) (lf 8255168603) (lf 958549)) (node (lf 303139) (lf 125908377247941) (lf 69825364451415) (lf 9335178535360133824700))) (node (node (node (lf 1105927) (lf 3342691) (lf 1105927) (lf 1105927)) (lf 3288703013) (lf 7315497029) (lf 9076870068535266164902)) (node (node (lf 3422724115) (lf 98967321215016) (lf 3422724115) (lf 3422724115)) (lf 12148170899) (lf 5839151123) (lf 110621361574202983892762670)) (node (node (lf 120409073885339) (lf 13422649416) (lf 120409073885339) (lf 120409073885339)) (lf 516143) (lf 68725718605909) (lf 1040503)) (node (lf 88253503491431971867082756) (lf 56630151012359) (lf 1144037465621479630) (lf 9445881518900173848766))) (node (node (node (lf 13355901063) (lf 92368640737296) (lf 13355901063) (lf 13355901063)) (lf 4228259887) (lf 1695823) (lf 7047258185)) (node (node (lf 29139004465157) (lf 13087703092) (lf 29139004465157) (lf 29139004465157)) (lf 1499191) (lf 121510330785941) (lf 1007733)) (node (node (lf 103914654638229) (lf 15772336214) (lf 103914654638229) (lf 103914654638229)) (lf 4228259873) (lf 123709890978005) (lf 2056315)) (node (lf 30239321546759) (lf 8486430125394151096454) (lf 141302345474257) (lf 3211529)))) (node (node (node (node (lf 1335429) (lf 3309867) (lf 1335429) (lf 1335429)) (lf 26940786647049) (lf 936859236700815496) (lf 4280131071041755185188)) (node (node (lf 13490069641) (lf 109961632350236) (lf 13490069641) (lf 13490069641)) (lf 3288719401) (lf 8781650092566125265038) (lf 1941739)) (node (node (lf 117108525670533) (lf 15772074038) (lf 117108525670533) (lf 117108525670533)) (lf 4228341811) (lf 1108007568553951430) (lf 2023635)) (node (node (lf 270353) (lf 17046683755) (lf 270353) (lf 270353)) (lf 55530236715013) (lf 9298154428528259072156) (lf 68727664902236))) (node (node (node (lf 2508919334607006007301) (lf 3342667) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 10994736881380318609442) (lf 1925325) (lf 4353900032388126785574)) (node (node (lf 44532435656713) (lf 1335363) (lf 44532435656713) (lf 44532435656713)) (lf 97318457409704) (lf 123709085556937) (lf 130307497500845)) (node (node (lf 14429905047) (lf 1925187) (lf 14429905047) (lf 14429905047)) (lf 851282596235411612) (lf 16846135515) (lf 8389566517)) (node (lf 1351843) (lf 8412670172896167502018) (lf 6376054863) (lf 572024230805094494))) (node (node (node (lf 2617434119) (lf 3342701) (lf 2617434119) (lf 2617434119)) (lf 11879686309) (lf 7315496973) (lf 7047274597)) (node (node (lf 10403094675) (lf 109962437656616) (lf 10403094675) (lf 10403094675)) (lf 6863008549520194945170) (lf 14295916691) (lf 140203773255855)) (node (node (lf 981886983818403986) (lf 117661971955796) (lf 981886983818403986) (lf 981886983818403986)) (lf 69823216705591) (lf 68725987057749) (lf 8523800679)) (node (lf 125906229469349) (lf 98531217821735768159698950) (lf 53332690051105) (lf 17249059040))) (node (node (node (lf 40134925950983) (lf 13087408144) (lf 40134925950983) (lf 40134925950983)) (lf 7449468967) (lf 6375989319) (lf 860201)) (node (node (lf 10182836931262867980292) (lf 123157382692916) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 531458844581576742) (lf 990909030104334484) (lf 974931)) (node (node (lf 8117414157133615939732) (lf 126458870415456) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 4161142816) (lf 121510733455517) (lf 8523833435)) (node (lf 56628540137479) (lf 40136939708425) (lf 1153045214564941984) (lf 3293461)))) (node (node (node (node (lf 1597575) (lf 3350935) (lf 1597575) (lf 1597575)) (lf 468400752277356552) (lf 1044949476249731208) (lf 130307497435301)) (node (node (lf 95118293082253) (lf 125354795368476) (lf 95118293082253) (lf 95118293082253)) (lf 3288719377) (lf 6510223439) (lf 1941613)) (node (node (lf 1237015) (lf 13423370312) (lf 1237015) (lf 1237015)) (lf 12685107355) (lf 1108007568553853078) (lf 2056371)) (node (lf 53328528777233) (lf 97926681079912863791333380) (lf 69825498701915) (lf 141304224719037))) (node (node (node (lf 13221568645) (lf 3178845) (lf 13221568645) (lf 13221568645)) (lf 1925293) (lf 1794243) (lf 131407277777063)) (node (node (lf 6493974569610265067656) (lf 14362632278) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3691421747) (lf 1008921229322191048) (lf 1957999)) (node (node (lf 10805764245) (lf 16913031292) (lf 10805764245) (lf 10805764245)) (lf 1135011022027194524) (lf 14967070875) (lf 16980549861)) (node (lf 1351717) (lf 1630279) (lf 123710025195735) (lf 572022031244836926))) (node (node (node (lf 9597689991) (lf 3342703) (lf 9597689991) (lf 9597689991)) (lf 12684992677) (lf 14027432077) (lf 7047274569)) (node (node (lf 14161207443) (lf 125355600674856) (lf 14161207443) (lf 14161207443)) (lf 63775231590436) (lf 8043744303020015894674) (lf 7449976913)) (node (node (lf 51129237069845) (lf 14227955796) (lf 51129237069845) (lf 51129237069845)) (lf 8523341879) (lf 68725987057693) (lf 7986798647)) (node (lf 125906229436549) (lf 127008023060679) (lf 436900847076114464) (lf 3195139))) (node (node (node (lf 9740205138888510980100) (lf 125353990062096) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 11879702695) (lf 7449731087) (lf 128108608659625)) (node (node (lf 12147925139) (lf 15772057652) (lf 12147925139) (lf 12147925139)) (lf 12819292311) (lf 1098999269653250196) (lf 1007667)) (node (node (lf 4228128795) (lf 139653010145376) (lf 4228128795) (lf 4228128795)) (lf 581699) (lf 123709890928797) (lf 17114833147)) (node (lf 127005338443943) (lf 468418346611163144) (lf 1859683) (lf 3227941)))) (node (node (node (node (lf 1089541) (lf 3211591) (lf 1089541) (lf 1089541)) (lf 11342749833) (lf 745551) (lf 9003056068993060733092)) (node (node (lf 918828892453707908) (lf 138548935098396) (lf 918828892453707908) (lf 918828892453707908)) (lf 401453) (lf 6510223433) (lf 8389501005)) (node (node (lf 3691175943) (lf 14362894422) (lf 3691175943) (lf 3691175943)) (lf 9224227824150620029082) (lf 6241869907) (lf 9224480056518695862450)) (node (lf 15100813469) (lf 112713432342661) (lf 6510338135) (lf 9445872513900345131228))) (node (node (node (lf 11074183301) (lf 3318163) (lf 11074183301) (lf 11074183301)) (lf 1532067) (lf 5436448837) (lf 9076870068535266394310)) (node (node (lf 7674638256168252850312) (lf 1335403) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3691405331) (lf 5839167571) (lf 8523735119)) (node (node (lf 1319061) (lf 117661166649416) (lf 1319061) (lf 1319061)) (lf 8523341883) (lf 1810525) (lf 16443547829)) (node (lf 55528894308389) (lf 56630687899719) (lf 140202833862863) (lf 9445881521099734106334))) (node (node (node (lf 10134610055) (lf 3277179) (lf 10134610055) (lf 10134610055)) (lf 15906349229) (lf 15906611405) (lf 57731273269289)) (node (node (lf 1220629) (lf 138549740404776) (lf 1220629) (lf 1220629)) (lf 12685058227) (lf 522468140014780436) (lf 60480388137040)) (node (node (lf 88521223397525) (lf 123159664394326) (lf 88521223397525) (lf 88521223397525)) (lf 105015844192430) (lf 68725718491165) (lf 17114783927)) (node (lf 8412526040113556504708) (lf 118211393151111) (lf 53332488618016) (lf 3293443))) (node (node (node (lf 13490004103) (lf 138548129792016) (lf 13490004103) (lf 13490004103)) (lf 12819226791) (lf 16040730831) (lf 128108541542568)) (node (node (lf 117110136283283) (lf 13087719478) (lf 117110136283283) (lf 117110136283283)) (lf 100617327796375) (lf 423386199232135190) (lf 4501537042519412064306)) (node (node (lf 6375612431) (lf 138553766936676) (lf 6375612431) (lf 6375612431)) (lf 1630403) (lf 139103053717709) (lf 17114816699)) (node (lf 127005338427527) (lf 110514274869385) (lf 8634112179769926238370) (lf 3211559))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xdb23bac68d0ee9 0x265e0c589958686 0x13f24ccc3bf09f9 0x242a4cdc3c50b36) (w 0x142c2e2499d8caa 0x142e38e85330606 0xd5c4cfc7690f65 0x12fc28049a18ea6)) (q (w 0x95c12c816a9347 0x1e2437a84dc934b 0x1bbc37a87b2934f 0x141437784fe9353) (w 0x141622e809c89ff 0x1e963d487030f49 0x1ea63ae85c30a1d 0x26ae31786fb05e5))) (q (q (w 0x26824d6c3bf09fd 0xa0c18149af8b4a 0xcb4121835d0f82 0x188a4d8c7a5064a) (w 0x1ec230ec61d0e0a 0x1c543df46238d72 0x33c0a449b38e1e 0xc5c0a8415f82be)) (q (w 0xbc24dac16d02e6 0x26e63d989b78dee 0x26ee37886fd0a01 0x13be27b870709dd) (w 0x1e7c27bc71509e1 0xadc17849bd8e72 0x1e7a4e0c123137f 0x137a4e1c7390eee)))) (q (q (q (w 0x1d7428949c5897e 0x27263b4878c938f 0x1d644e5c1230a05 0x1c3c28b49cd897e) (w 0x16ec1e885118a22 0x44c1d184f28a2f 0x27462fc862a939f 0x212a4e9c10b09e1)) (q (w 0x1ddc3d1484b90a6 0x275e32a86e293ab 0x18324ecc3d900d5 0x19ec30c49db8df2) (w 0x277e1eb864493bb 0x1eba4f0c3d70a29 0xadc16d49e38ed2 0x13f437a87ae93cb))) (q (q (w 0x138e39384e293cf 0xe6c27649e98aa2 0x27b63b487b093d7 0x14424e9c74113a5) (w 0xd143d949ef87b2 0x27ce2de89ee93e3 0x1ec24eac7cb13a9 0x42c44849f58e8e)) (q (w 0x1ca44f249f7910e 0x27e6011802113cb 0x9b6138826d05dd 0xdba138c39b09dd) (w 0x1bac16a49fb8672 0x42c46342d585ba 0x1ce447542dd91a2 0x27f6085895c8dd7))))) (q (q (q (q (w 0x1cec37549ff91f6 0x28063a387b28dd7 0x20b2501c6b913ad 0x8bc213880f107e) (w 0x11cc23b89e6940b 0x279e1ec801c88ef 0x204611787e31021 0x1382503c4cb09e1)) (q (w 0x1bec3064a09897e 0xcac39d87a29417 0x40c08288ea941b 0x1ce427849f793ee) (w 0xc1c4714a0f8b06 0xc144644a11918e 0x2222508ca110612 0x1052509c885060e))) (q (q (w 0x177250ac41308a2 0xc1c4864a178b26 0x3f42774a1991b6 0x90a50dc39b0b02) (w 0x285c2894a1d86b6 0x279e1bf89e6942f 0x282250fc5f90c19 0x16dc4f74a098e4e)) (q (w 0x288e0cf81429443 0x14f2512c76f0f65 0x1bf42704a278ef2 0x203e407822e9453) (w 0x2752515c57d0be9 0x1eda516c7390aea 0x15f45064a2f8d72 0x28ce384879e9463)))) (q (q (q (w 0x51429e49b19362 0x1ae43154a3589aa 0x140251cc5f9146f 0x49c00e4a3b9352) (w 0x28f649d89130256 0x28fe1ee83d3127d 0xb52520c5570f19 0x1a643c94a43837e)) (q (w 0x291e297871e948b 0x50a524c58104e1 0x6241b84a4b811e 0x293e1d684f2949b) (w 0xbba528c34306d5 0xdc2529c753068a 0xe8430f4a558552 0x29663c0871e94af))) (q (q (w 0x5ba52dc6fd05b1 0x6dc1084a5d82a2 0x29861a5836e94bf 0x1ddc3df4a638326) (w 0x299e42c87d894cb 0x1ad2534c0091016 0x29ae30c861f04b6 0xc8e19183290485)) (q (w 0x109c0048a671051 0x29b61d68a6a94cf 0x20a2537c2b705ad 0x1bcc3054a7190b2) (w 0x1d442ce84fc94e7 0x29de355861894eb 0x1c7a53cc6ab0c35 0xbba53dc2cd0ef6)))))) (q (q (q (q (q (w 0x29fe3a98a7d856e 0x2a06192832d0485 0x18223f0c7e30fc1 0x2a0e26e87e38df2) (w 0x1e04542c2c90e3d 0xe1430c478189a2 0x2a260df8210950f 0x1da43c44a8b8cca)) (q (w 0x29fe1a28a7e951b 0x137a547c7790e3d 0x2a4639a855101d6 0x2422549c75909f9) (w 0x12fc5494a958d32 0x27063ac89c09527 0x90a54bc2a506dd 0x1a843c54a998efe))) (q (q (w 0x2a7636c878a9537 0x137254fc4a50bb9 0x1f640044aa18716 0x1cb43c647d98fb6) (w 0x2a8e2688a588fb7 0x2a96474838b11e1 0x2a9e484838b1201 0x90a554c4470f11)) (q (w 0x29a41174aab83ee 0x2ab625085de94d3 0x1f6c557c6f705b1 0xb3438f47db8e5a) (w 0x2ace24f83f29563 0x1822405c80b045d 0x20a42134ab58de6 0xc9c19082429053)))) (q (q (q (w 0x2ade37a878c8643 0x198c1f94ab989ba 0x1abc30d4abb8716 0x29ee2698a7a957b) (w 0xb3a545c2a51515 0x15444434abf81b2 0x2b0e04a81729583 0x1382562c6ad0c35)) (q (w 0x1bdc3d94ac7870a 0x2b2e2a684dc9593 0x1f4e3ea87d30011 0x17623eac55109bd) (w 0x45c27f4acd8aa2 0x2a6634a8a98959f 0x1372568c4d50e3d 0xd0c17a4ad3870a))) (q (q (w 0x1ddc3e04ad58eb2 0xbd437882ec95af 0xbd62a8888885db 0x2b6606f853f09e1) (w 0x140a56dc3ad0c3d 0x1a643c44add8dfa 0x25c05e4adf8e56 0x2b8e37b878c95c3)) (q (w 0xeb42774ae585b2 0x133c165871e95cf 0x2bae2a8888495d3 0x2bb639a85511389) (w 0x2bb2577c0810171 0x1d4c4f84aed81d6 0x2bc62c184f093e3 0x29f2579c7590a05))))) (q (q (q (q (w 0x6342ec4af58686 0x2be6265851295ef 0xcc257dc09515dd 0xd6c3e44afd862e) (w 0x6c411d877f0406 0x29163958a4495ff 0xcce1998235066d 0xcde30f845b0c35)) (q (w 0x17b2580c38509dd 0x132c2794b0388f6 0x2c1e0c4836c960b 0x2c262d8834b0f65) (w 0xb6c585c6fb0c15 0x2c3e14080a8961b 0x2c4628186f90c55 0x137a589c6b90f5d))) (q (q (w 0x1b2c1214b158aba 0x2c662dd850e962f 0x2c6e26885b70a1d 0x4c458ec4d30a29) (w 0xe143104b1f8eca 0x2c8e39884e09643 0x1e32592c5f90c59 0x1b52593c7690aba)) (q (w 0x9640b94b29890a 0x2cb62fe86409657 0x18aa597c5b11341 0x12bc2fa4b318de6) (w 0x15ac2f74b338af2 0x1a643c54b358b6e 0x1adc1db8648966f 0x2cee29f84ee9673)))) (q (q (q (w 0x1cc59ec4a307f1 0x2d061db8644967f 0x2d0e2fc83bf0c5d 0x27225a2c6b70c55) (w 0x2d2629f8b478e46 0x267a5a5c38508c9 0x2d3e2d88b4d8e8e 0x137a5a8c6b70c7d)) (q (w 0x2d4e2ae84bf0e46 0x2d56339865d1289 0x9fc18080650405 0x2d5e35c89548603) (w 0x140a517c747145d 0x1743224b59877e 0x2d763938b1496b7 0x13ca5afc74b1345))) (q (q (w 0x164c5a64b618216 0x2d9635c89e296c7 0x2d7a5b3c6490d01 0x1c4c3e04b698b62) (w 0x19125b5c75b0c92 0x1d843244b6d8eb6 0x1d042658b6096df 0x2dce22a85f496e3)) (q (w 0x14423f0c7e10011 0x16f42884b758b6e 0x95612a862096ef 0x1b925bcc07307f1) (w 0x1d445844b7b8946 0x28761ae8a1c96fb 0x10525bfc3b709f9 0x16f44e34b8187b6))))))) (q (q (q (q (q (q (w 0x2e1635c86e09707 0xce45c3c6b70f91 0x2e2e2fc862e9713 0x2c263a887691611) (w 0x13c25a1c7551685 0x164c2f74b8d8aea 0x2d461db8b50971f 0x2c5639a80eb1629)) (q (w 0x206a5c8c03709e5 0x29c61cb842714e2 0x1f1a5c9c1231221 0x25fa3e2c7c50e16) (w 0x76a3e3c94b0716 0x14120edc03b04b2 0x1845874505807a 0xc060d8830080c3))) (q (q (w 0x8120edc1af03b5 0x6cc16742058362 0x1b4634886d0859f 0x1b4a1f4c37f07d1) (w 0xdfc1f346d38d22 0x17fe1c185fe87cf 0xeba1f2c37f07c9 0xe0426b43af86fa)) (q (w 0xed61be83b489af 0xeca1d8c37d0761 0x6c410143b386fa 0x81e0d882068407) (w 0x1aca36ac6910da9 0x1a3c35a46b38d1e 0x7660d781d88d6b 0x77a0eec1af03b9)))) (q (q (q (w 0xc6c55f41df835e 0x2afe3488b288637 0x7c2354c6870d51 0x6a40fa41f18352) (w 0x7ce0d481f283eb 0x1322160c1ab0581 0xdd41cc44c986f2 0xe5e1ba83968733)) (q (w 0xf3a1e5c3770795 0xddc1e643cf86ee 0x71e0d381c6879b 0x1b1a1cac3750729) (w 0x1a2c2fd46c78d12 0x7260d381c88bf7 0x28f20e5c1a70395 0x1cdc53c4a3d918a))) (q (q (w 0x295e39e8a5694f3 0x2bea562c7371589 0x1cf456d4afb833a 0x2c3e3a08b6095b7) (w 0x2662594c6511685 0x1d3c3114b438eaa 0x266e3aa899a96c3 0x142a56ac12315a9)) (q (w 0x16b423b450b8e1e 0x29b639e8a6c88ef 0x26c25cac55715ed 0x1d545ac49b18eee) (w 0x1f7e3ef800896b3 0x223ebc7d70011 0x201c11740098fba 0x201e404822e8fbb))))) (q (q (q (q (w 0xb02117c80d045d 0x205416048099026 0x203641284268583 0x109a409c827084d) (w 0x20b421348159056 0x109e4178426904b 0x17ea264c8350991 0x211c2fd48279086)) (q (w 0x20b642285fa9057 0x1dd22fdc8410bf5 0x21843ba482f90be 0x1ff642d87fc8eeb) (w 0x20323eec85b0fb9 0x216c2fd480d90b6 0x1fd642e87f48bf7 0x201a3ebc85d0fad))) (q (q (w 0x2174409480790ba 0x1fb642c87ec9027 0x20023fbc8590fed 0x216440d480190b2) (w 0x208642c88209037 0x22413c859104d 0x214c117400990a6 0x20564298814845f)) (q (w 0x1f7a3f7c83f0fdd 0x20fc41247df907e 0x1fee40b87fa904b 0x1fa2402c8171009) (w 0x205c3f847e9902e 0x205e499801c8fe3 0x72218c4310039 0xdf400e43818702)))) (q (q (q (w 0x20d6498801c86fb 0x721b9c3730039 0xe0c00e437f86fe 0x10ae215801c8707) (w 0x7221bc4370039 0x249c00e483f919a 0x210e48b801c9083 0x72422c91b0039)) (q (w 0x24ec00e4847926e 0x216648f801c90a7 0x7242dc8ff0039 0x248c00e485d9256) (w 0x2186473801c90bf 0x72437c86f0039 0x6c21d401d911a 0x2236458843a8037))) (q (q (w 0x10ea008c0110875 0x23044464017802e 0x205e46088168877 0xc6a2ffc1b50bfd) (w 0x22fc41a431b8366 0xdce4578372906b 0x20aa1c1c1b50705 0x6b4416482b835a)) (q (w 0x17ee0d685fa905b 0x20fa0d6c1ad104d 0x22ec42048279146 0x21064598842907f) (w 0x211a421c8b51089 0x231442948459186 0x214e45b8858908f 0x217242cc8ab10b5)))))) (q (q (q (q (q (w 0x22e442f485b917a 0x217e453886090bb 0x72430c86510dd 0x1d4423b401d9106) (w 0x21963388b3e88ef 0x2c32437c75f1361 0x1a5c310488d837e 0x14fc38c87931163)) (q (w 0x233639e84ef09e6 0xb5a473c3431381 0x245e0df88ff9416 0x13bc26783a30701) (w 0x246e39c857509e2 0x247e33986691285 0x248e15d82b914d1 0x249e16a82d9037a))) (q (q (w 0xdf248bc733122d 0x2cda495c12b024e 0x48c17849318e5e 0x1cac59b49338686) (w 0x7e43b18644926f 0x16e42df80169277 0x2c3612f87a29363 0x116c38a8b378d66)) (q (w 0x1ce427884ef167f 0x27025cbc575137a 0xadc16c4b9986ae 0x2e761a5836c9737) (w 0x209a5cfc0eb09c1 0x23ca5d0c0f90212 0xd7a5d1c8e9077e 0x1ddc53287c3050e)))) (q (q (q (w 0x131c1e087d8974b 0x20925d3c50109fe 0x23ca5d4c5af0b52 0xd0c4894bab8d72) (w 0xaa41b74bad8696 0x24ac1bf8412975f 0x23c25d8c1270256 0x19844c04bb38cc2)) (q (w 0x2ede3308908976b 0x2ee64a686671301 0x2eee330866d1285 0x1e7a5dec66112fd) (w 0x1c944bf4b37966e 0x133c1be4bbf8e46 0x24025e0c4ef13a6 0x1ca44784bc38686))) (q (q (w 0x116c59b4bc58e4a 0x1ce44e1877709da 0x49c4134bc78aea 0x49c42f4bc98256) (w 0x19b45bd4bcb8256 0x218c4cb886a96f7 0x2f3e0fc8640979b 0x2f460df873305ad)) (q (w 0x2f425e9c38509e9 0xbc25eac9310dee 0xa1405b4bd7856a 0x20641ca427984f2) (w 0x182c379878897b3 0x13045334bdb8e56 0x127c1fc4a678986 0x2f7e24e85de97bb))))) (q (q (q (q (w 0xb625f0c25b0d65 0x7ac5344be39452 0x1ddc3e14be583ca 0x2fa62d285d897cf) (w 0x109a5f5c35705e1 0x1b7a5f6c497093a 0x1c5428a4bef8d36 0x2fce0f48b2497e3)) (q (w 0xdc25fac5990bb1 0x1a243704bf7854a 0x21343544bf98d0e 0xafc178484d904a) (w 0x2ff606f84e097f7 0x13725ffc54117e9 0x165c2ec4c018a82 0x30163ae8be69807))) (q (q (w 0x18aa603c45f0d65 0x6dc1724c098e92 0x2f7e2a68bde9817 0xdba601c5451805) (w 0x7a43174c0d8686 0xd5c2d287b6981f 0x304e1ea840e9823 0x14542c981171371)) (q (w 0x1ea260ac7530a1e 0x15fc4f54c1787a2 0x306e37b82ee9833 0x211a60ec1e705e5) (w 0x307e4c88011002e 0x308604a80850181 0x1b7a611c53f09bd 0xd443d94c258d2e)))) (q (q (q (w 0x30a634c8608984f 0xdd41bd8925126a 0x1a343c5898a9857 0x1da449b4c2d8d0e) (w 0x1a642a78bda985f 0x30ce2d185dc9863 0x13c261ac74913a1 0xf41d94c3781be)) (q (w 0x1a343c44c3988ba 0x30f615e86fe9877 0x1e3261fc34706dd 0x1d743e44c418eda) (w 0x273e3a089ce9887 0x311635e81e50c59 0x311e13382690f61 0x31261bc837509b9))) (q (q (w 0x99c1328c1b188d 0x1d841eb850e9837 0xe543f0881c9897 0xdb21cac3750056) (w 0x1a2c3054c4d830a 0x314637d862e989f 0x314e133826505d9 0x2a0a61dc6871875)) (q (w 0x1e2262ac6a50722 0x1a9421f8c57956a 0x316e028862e98b3 0x317613482651649) (w 0x18aa62fc5f90c15 0x318e2378c6188ea 0xbba62dc04f18b5 0x17e43044c658672)))))))) (q (q (q (q (q (q (q (w 0x1114225860e98cf 0xb9438b87a298d3 0x1a3434487ae98d7 0xcfc3b88a0098db) (w 0x31c6225860898df 0x18fa635c73b18d5 0x17e462d4c7387ae 0x132c27a4c758e92)) (q (w 0x2e2e3a48b8a98ef 0x1e7a63cc33906d9 0x11b43d74c7b8d2e 0x313a63ec5a10bba) (w 0x1a9c3c54c4f8d0e 0x320619f836c98ff 0x1e14641c6030dfd 0x2ad655a878a990b))) (q (q (w 0xdb2643c04306f9 0x29cc63f4c89867a 0xa410946a78d4e 0x6c00b883e9917) (w 0x9243c94c8d8022 0x32463e887c2991f 0x2c92649c4cb13c1 0x16945a64c958e92)) (q (w 0xc0c0f08214992f 0x326e10083029933 0x1442643c1af190d 0x1f2264ec3b70b26) (w 0x1a2c3044c9f8ece 0x1dc43d84ca18d0e 0x13cc22c858c9947 0x329e0f08302994b)))) (q (q (q (w 0x269a654c01b06fd 0x1e32655c43f0886 0xa644074cad8ed6 0x1d345f94caf851e) (w 0x4400b885297e7 0x1452658c9670036 0x32ce3b283d90266 0x1ed265ac4c109b9)) (q (w 0x312a3dac7b70dda 0xf5c20a47b78996 0x13cc22c83b29897 0x16944c94cb789e2) (w 0x32ee00b8c869973 0xeca65ec5570bb1 0x13cc22c8cbf8022 0x165c4144cc189e2))) (q (q (w 0x13046004cc38b42 0x264400d8c1e9803 0x33163a987b0983f 0x1f22663c757181d) (w 0x11ec25b4cc9890a 0x33362a789109997 0x1cc42a786991505 0xf441ec8ca8999f)) (q (w 0x26e63a989b89953 0x273a668c0ff06fd 0xe7c20b4cd38996 0xed42094cd58962) (w 0x2a3c21d4cd7942a 0x33661c1837f0366 0x80a4dcc3451371 0x336e322863f0506))))) (q (q (q (q (w 0x105266ac08519a9 0x1a4c2ff4cdd88fa 0x105401b840c8bff 0xed61da840c99bf) (w 0x1b4a670c0ff09e5 0x30145328ce3850e 0x339e02c840e99cb 0x1444674c11705d9)) (q (w 0xe7c258840e99d7 0x4cc288439f810a 0x134c1c04ced87b2 0x33c604c817299df) (w 0x1772679c35f0f91 0x71a67ac3f308de 0x124c67a4cf78ff6 0x30fe1498c3e99eb))) (q (q (w 0x318262ecc5d06dd 0x1a943044c618776 0x24621c4c72b0712 0xd0c1784cf99892) (w 0x33f62498c3299f7 0xf2a631cc630bb9 0x265c44c43cb80a6 0x34064cb889699ff)) (q (w 0xbba681c06d044d 0x34163ab834103da 0x18aa683c1ef05e5 0x318c684c46d08d2) (w 0x342e1db83f298c7 0x245262ec34718b9 0x34361bb837507e6 0x343e1e381ef0c5d)))) (q (q (q (w 0x71a688c5c10a1d 0xd0c1764d138496 0x343e3ab8d0e9a2b 0x18d468bc48507cd) (w 0x120c28683e49a33 0x167c2ec4d1b80ce 0x1644216858a9a3b 0x2fc018809e8b17)) (q (w 0x6645664031817a 0x347e37a8b428b23 0x2d92690c4a90be5 0x8ec1b24b658e9e) (w 0x5a404f436186c2 0x2fc129803908c2 0x1fc41340398172 0xd963af8ad682d3))) (q (q (w 0x13f2691c5931401 0x15d42774d258b26 0x34a634c8ab49a4f 0x1a6455ac72b1569) (w 0xe2c1fa4d2b8716 0x34be02e83e69a5b 0x34c628985150b76 0x2d6a699c6970c39)) (q (w 0x1ccc6944b5b80b6 0x34d637a85009a53 0x235a69bc12f0a25 0x45c2804d398cc2) (w 0x34f624f85dc9a77 0xe0269fc4a50dc9 0x120c1f34d4180fe 0x1aec1dd862a9a87)))))) (q (q (q (q (q (w 0x2ffc3fd8bec9a8b 0x71e1c981c70bbe 0x23626a3c12316bd 0xfca6a4c8cf0cb6) (w 0x20641cb4d4b877e 0x19545c243978fa6 0x353e2d28d3c9a9b 0x177a6a8c59f0ba9)) (q (w 0x4044134aeb95d6 0x167c2ee4d5381ea 0x2a826abc1931aab 0x17f430d4aa18e62) (w 0x356e26585149ab3 0x11e26aec6bf0f5d 0x11de35f83b908ee 0x30a223cc74f1625))) (q (q (w 0xe142764b138e56 0x357e26584ec9853 0x356a6b0c3a109d9 0x1f8c2704d638266) (w 0x359e1c584e29acb 0x35a62fc864d0c15 0x27d2647cc8f06e1 0x6ac17749f58ed2)) (q (w 0x198461541a98352 0x1d341784c2b924a 0x17f438f4d6b856e 0x35be3b486fe9adb) (w 0x35c6276804109e1 0x35ce2a7872d1891 0xdca283c5b10a0d 0x2a743d84d75819e)))) (q (q (q (w 0xde415b86fe953b 0x4246ba4d7786f6 0x2a7e0c88a9e9aeb 0x35e639187831855) (w 0xdd41bb866d07e5 0xe8c2774d7b922a 0x1c042784d7d821e 0x19b45594d7f8a26)) (q (w 0xdb26c0c37506ee 0x36161a18d838326 0xcec123822f105d 0xb5c1b88341068a) (w 0x24b4456819906da 0x1822117c2b70846 0xdec1ba87250cc2 0xde41bb89ca905f))) (q (q (w 0x35ea6c3c74d1397 0x17b46bdc491096a 0x14dc0c4818f10da 0x361449089950a62) (w 0x247408b85129b13 0x362e1a1893305e2 0x20ba6c4cd8911f9 0xd0c6b54d8d8d32)) (q (w 0x24726c8c1171b1f 0x23c43649cb9396 0x1b241e9863e9b27 0x19a43064d958eb6) (w 0x366618488ca9b2f 0x366e1bc837714e9 0x36626cecd8711f9 0x36144904d99854a))))) (q (q (q (q (w 0x16f449c4d9f91fa 0x24d437f8d8b0ed2 0x1c043908739056e 0x35d44e984f111ca) (w 0x1d341bd83790996 0x16f44cf89389aeb 0x196c51b4d8b8b26 0x1d743b089391252)) (q (w 0x24543a6837b06ee 0x2c0e2dd8b029b43 0x446d1c09b1369 0x369649783730296) (w 0x199c38f85fd1249 0x1b43d983f50ece 0x36428981430b26 0x2c0c1f38da501a6))) (q (q (w 0x1d341ba8377182a 0x2c0c6d240d9922a 0x16f45c1850f01a6 0x1cdc33389249b4f) (w 0x362c036893507ea 0x369406985130286 0x24e460a80d91606 0x1d341ba83771b4e)) (q (w 0x3666d08343122a 0x34c5c18b9d1271 0x3640c4819f0296 0x369e0cf814a81b3) (w 0x254436818f175d 0x369c0a58343136a 0x22bc06c84d30702 0x1c9c1ba837917fa)))) (q (q (q (w 0x17b206ccd751232 0x36926bac5bb0952 0x35d41b9814b0202 0x36a63b08c729b4b) (w 0xa8c6d5c18f14c1 0x24404788cb10da 0x34c5c181431272 0x3646d280cf01b6)) (q (w 0x36961a18bae81b3 0x6240d18dad90da 0xddc28340d981b2 0x140a283c12306f2) (w 0x232a6d7c37906ee 0x1b404383f50ce6 0x24726d8c37506ee 0x367c06c8db39b0e))) (q (q (w 0xdca06cc8fd1b12 0xb626c4c01b0022 0x1c9c15b8db581d6 0x36e629f8c489b6f) (w 0xe942074dbb8e4e 0x36fe4cb888a9b7b 0x3646dc89190aee 0x24626dcc8fd1b3e)) (q (w 0x1c8c39389350aea 0x3666cf80d91b72 0x367e0448db11229 0xdd41bb867307e9) (w 0x36e63b085149b63 0xdec1ba81bf1b2d 0x96c0ec4d978e52 0x23361d088cc9b83))))))) (q (q (q (q (q (q (w 0x33e26e1cd811241 0x371e4458dc58aa2 0x27826e4c6c90c91 0xddc60749e18ec2) (w 0x185c27a4c0f86f6 0x37361d084f29b97 0x1e9a6e7c67519b5 0xed26e8c7390b06)) (q (w 0x1ce45c643b599be 0x375636d87b49ba7 0x14526ebc4ad0be5 0x2bca6ecc5130906) (w 0x13ca579c37906ee 0x13c26edc4f108b2 0xf743d44ca5994a 0x377e0c985d89bbb))) (q (q (w 0x24726f0c2a306dd 0x24e26f1c5bd11ce 0x37962c98de31342 0x379e248853f0bd9) (w 0x144a6f4c57309dd 0x1aca6f5c50f00ce 0xddc5594ded88b6 0xf7c2884def86ea)) (q (w 0x4c2be814a9be3 0x37d60c9836e9be7 0x19428a4df78686 0x37ee0cf85ee9bf3) (w 0x37f624885930bd5 0x37fe3df8ce30f85 0x2682700c3a10c31 0x1cbc16c4e038b3a)))) (q (q (q (w 0x37c16c4e05856e 0x373639e8dcc9c0f 0x132c60cc7391831 0x26de3a689b69c13) (w 0x14ee3bd853b029d 0x1dee39c810515e1 0x2ff40a14af18996 0x382e393837506f2)) (q (w 0x35da0a5c5370295 0x361447e4d778e9a 0x383e6c089149c1b 0x274a708c3170291) (w 0x97c0a7832f0a72 0x14ec3d1879f062e 0x104a0a7c7390aea 0x141c49c453b87b6))) (q (q (w 0x53c709c7cb0a0f 0x23f43a680d90026 0x38420a7ce0d1242 0x27542834e118026) (w 0x3ac472873b1c22 0x24644458dbb0e9a 0x53c48c8a091242 0x383447e80d906ea)) (q (w 0xddc5c784fc829f 0x15f4490874d06f2 0x3834490814f033e 0x23f43a68e1311fa) (w 0x2db20a7ce0d1242 0x141e1ed85fd03f6 0x24925b6c7150f45 0x37aa417c6ab105e))))) (q (q (q (q (w 0x20ba6ddc70b0e2a 0x174705482f8d2e 0x1e9c38087070a2a 0xc7448c812d105e) (w 0x5c2be8af1062e 0x16ec0a58da702a2 0x20be009892f0a6e 0x17bc3e58a371271)) (q (w 0xdec1bb8da71be6 0xf8c494865b0026 0x4b428883d9122a 0x38463948b9a9be7) (w 0x37cc29c8da11bd5 0x4b4417851107b2 0x1d3406c814f123a 0x53e706892111fa))) (q (q (w 0x37ac5ba83d91b41 0x63c6d2482f825a 0x14e44178db29b43 0x40c472482f8a6e) (w 0x50c2888de50296 0x1fc009812d07b2 0x42c5cd88e48297 0x52c4e54db39232)) (q (w 0x4c49a8da70e9a 0x3834490814f105e 0x24720a5c8fd01b2 0x2bce08b812d15e6) (w 0x50c70580df1b65 0x36c44654db38e46 0x36cc036807d1bcb 0x4c6d38af395e6)))) (q (q (q (w 0x24d4417814b122a 0x248447e80d9029e 0x12bc2f640d99c1a 0x53e1ce840e8297) (w 0x1ae44fa482f895e 0x24ce3a689329b4f 0x42c6d9c3a109dd 0x303e3a68c0e9be7)) (q (w 0x3dc16384d301b9 0x288400b4e0d8252 0x133c2784a218a2e 0x385604884169c27) (w 0x232a6c4c0171b11 0xdc2607c929181e 0x24bc6c44e17832a 0x38660968df09b13))) (q (q (w 0x20bc5104e1b8b76 0x20be03f812d07b2 0x192c33a867b181d 0x303e13086b49443) (w 0x187a70ec4cf1b99 0x363449a4e1f8bfa 0x38862db8a269b1b 0x232c711c2a514a1)) (q (w 0x3622712c8fd0612 0xddc1fa4e278b7e 0xde45fe4e2986ea 0x2464472872906ea) (w 0x38ae6d0886c97fb 0x38b62db85bb1b11 0x17b42c984fd123a 0xde41bb8e2b1af6)))))) (q (q (q (q (q (w 0xd141b54e2f8e9a 0x378c15489391c63 0x115c04c85ed10da 0x222c0cf816d1c5e) (w 0x33e4270853f01d6 0x1ca406c837506f2 0x38945fe891911ca 0xde45cf4bfd91fa)) (q (w 0x38ba6f1c72906ea 0x414277816d08ba 0x23f45fe857701b2 0x6240d08dac97fb) (w 0x14f25fec8fd17fa 0x1f126d6c5b90efa 0x36fa712c47d08fe 0x35ba5fec8fd17fa))) (q (q (w 0x1e7a6b7c37b06f2 0x114422a84ed0e2a 0x37c5cd4e2f8e72 0x38d6044840e9c67) (w 0x1b8a5f5c2b717d5 0x37aa71bc2a90946 0x3e41b94e3989a2 0x38f615286e29c77)) (q (w 0x38ea71fc4d313c1 0xd5c60a4e3b8212 0x198451c89290ec2 0xf4447e874d06ee) (w 0x360448a8c171272 0x104a60acbfd1242 0x3e4218807f1442 0x24941d08dcd0212)))) (q (q (q (w 0x360448a83d1182a 0x2ff449088fd115e 0x6dc30e4c158996 0x390e0cc83709c83) (w 0x15fc2b68c151b11 0x39161e98414982b 0x2472723c19906d9 0x103a60acc151b3a)) (q (w 0x4b4288807f08fa 0x392e03f84309c93 0x11f4388841501ba 0x39361e885110a2a) (w 0x393e096812906e5 0x145406e83d906e5 0x3632728c0d91c9e 0x4245274d8d982a))) (q (q (w 0x1d742898e4f1ca7 0x164c4e5873d0996 0x35dc3b489390e9a 0x105a6bbc8fd0e46) (w 0x175424884a51b26 0x245451083a11aee 0x24846c689251b02 0x305449a853f17fa)) (q (w 0x2bcc1b94d7791fa 0x23f46e683ad122a 0x36470684cb0216 0x377c4904af396e2) (w 0x1fc1b94d8d97fa 0x395603f81429b27 0x395e72783b306e6 0x232c1a1820d05d9))))) (q (q (q (q (w 0x45c184860d1c52 0xdc48a81430cce 0x2bcc4928e5719a6 0x23f4391837b06ea) (w 0x376c5b880d91c1a 0x395e08587410996 0x36fe47e819d1b7d 0x273c72789ef06e5)) (q (w 0x36fc43684a1122a 0x383472b81890bbe 0x2ff449080d90996 0x1d344e58d8d0b26) (w 0x14fc6bb88e511fa 0x143a4f7cc15126a 0x1c9c26e4c1587ce 0xde429f89ef1232))) (q (q (w 0x37cc48c49ef86ea 0x19a46b98915124a 0x248418488cb0ce6 0x35de49a89ef17fa) (w 0x21b46df8af31395 0x23f43a683f30942 0x37cc48a837706ea 0x272e5fe892113de)) (q (w 0x2482579c54f09b9 0x30aa6c6cbfd1ae6 0x363448c89cb0e46 0x38ca4e5c9351aee) (w 0x23f44e588e50e46 0xe846bc49cb926a 0x24644e589ef09de 0x2ff449089351ae6)))) (q (q (q (w 0x272e5fe89211c1e 0x2652615c11705e5 0x363647e8d778312 0x36340a1811719f5) (w 0x138448a80df0122 0x222c57889191bde 0x1bfc6cb88cb045e 0xdd41bc82b70cc2)) (q (w 0x1d345fe892106f6 0x24744e5878311fa 0xdba117c7251b3a 0x5bc0c483431b32) (w 0x36467dc32b0206 0x8bc47289cb13de 0x13646e24d9991fa 0x281a6dfcbfd1242))) (q (q (w 0x36646e34dc58216 0x239439d8dc51232 0x24844928725045e 0x24744e589ef17fa) (w 0xe846af422f9b3a 0x24646e288e49b33 0x24744f787270e52 0x272c11787371b3a)) (q (w 0x38ac04a8e509b8f 0x5b430f870d0e36 0x36416b8d8d036e 0x378c44582b71442) (w 0x24641ba84e101be 0x23f46c089151b32 0x272c39b8bfd1242 0x27bc6ce891d045e))))))))) (q (q (q (q (q (q (q (q (w 0x222a6c6c3791b8e 0x36344728dbf19f6 0x24546cc891901b2 0x24846e388fd1b02) (w 0x8bc4e5873717fa 0x33ee4f78d9d123a 0x24e46c485c1138d 0x18ac06f86b91c9a)) (q (w 0x2784494865509c2 0x33ec1d2839d1c9e 0xdd41bc88af06ee 0x246451080d906f6) (w 0x1d346c089151b32 0x2ff44908dc711fa 0x247411789cb0e6e 0x144206cc9ef1b3a))) (q (q (w 0x32a46c4807f19ba 0xe941ce8e4f06e6 0x8bc510892f115e 0x248447e8d81122a) (w 0x36426884d317fa 0x364a4f7cd9d123a 0x36241e884130112 0x13444f786190d56)) (q (w 0x288406c871909a6 0x8bc39b8d81122a 0x24844e58d9d123a 0x104a06cc8fd17fa) (w 0x32a46c48b1f1c96 0x8be06c892f115e 0x3e444589e91231 0xb2c06e80df01ea)))) (q (q (q (w 0x14dc71683731242 0x8bc26885131966 0x364097876506ea 0x81c19c8302845f) (w 0x7640cd8231175e 0xdcc1658305060e 0xf5c43689210c3a 0x12c4257845507b2)) (q (w 0x1d9409784170826 0x3262117c22f01b2 0xa8c0cd836f0672 0x2e0c6d5893891fb) (w 0x197415188fd1242 0xb2c26989e11252 0x1fc465886d06e6 0x8bc0368091011e))) (q (q (w 0x8be06c8765025e 0x38b447ec4d10a25 0x3643b284af1b12 0x170435c89389397) (w 0x1d241bb865d0c56 0x66c5d749e986f6 0x13444f4851293df 0xdc24f4c0d90eca)) (q (w 0x21b41528a218336 0x232c4f48d8919aa 0x24841eb8929060e 0x105c209847b1396) (w 0x8bc06c812f0112 0x272e0c985dc845f 0x144c2c98e2d1242 0x364097876509a2))))) (q (q (q (q (w 0x11f428849e98922 0x4bc4f48d8908f6 0x2bec44549e981b2 0x36c40398b9f10da) (w 0x1c9c0eb88cb11ca 0x187c48c837303a2 0x132c26983df090e 0x144c28887070e32)) (q (w 0x1d94097837506f2 0xf7e117891501b2 0x24541ef8e2d1b85 0x67443643df845e) (w 0xfcc56684a11116 0x2ff60c4837506ee 0x382a64cc3071195 0x1cf42764bfd97fa))) (q (q (w 0x24845fe891919ab 0x144c2c98e2d0a56 0x27a41ef8d8909a2 0x4bc11789150cda) (w 0x24d21efc0d90eca 0x15cc2bf8921172a 0x144c276888b0b26 0x132c39e84f3020a)) (q (w 0x27a606c812f0eca 0x284266ec22f1c1d 0x21b44458073173e 0x38a470581a3033e) (w 0xdd41bc8cdd1242 0x27a448c872705ce 0x364097866d07be 0x37921efc22f122a)))) (q (q (q (w 0x33ee06c8cdd860e 0x24541ef806d19b9 0x1862117c0d9045e 0x1c1c38c861f1b82) (w 0x6140be836887bf 0xde41bb850309fa 0x23c43682a30e96 0x232c0368db1122a)) (q (w 0x8bc48e80d9060e 0x36362cf892099bb 0x50c4458d93833e 0x13f406f80eb022e) (w 0xde41bb84e10a06 0x36763a5872906ea 0x15d41058e431241 0x24a449a865d0c5e))) (q (q (w 0x187c34b85fd0f22 0xb5437b81b70c3a 0x1ca41bd837705b2 0x37c445853f0e7a) (w 0x1d2c279810509da 0x33746ce89190e7a 0xc1447283071196 0x1e46117891d01b2)) (q (w 0x1ca42ba87931269 0x13bc27e8d8d0a7e 0xf7c30c81090d2e 0x246439e87910e32) (w 0x23943a58cdd1b3a 0xde41bb8305060e 0x8be117891d01b2 0x36223c8c0f91c39)))))) (q (q (q (q (q (w 0x1454289852b0906 0x1d9426589e909da 0x140a4f4c0d9025e 0x45c097891d0e96) (w 0x36466ec37906ee 0x35cc6c589209b3b 0x19d470789209b17 0x1d2449c89291706)) (q (w 0xd2c49c4dbf8e8e 0x35cc6c589211706 0x144c49a89191b7e 0x1d9438387370e7a) (w 0xa941b54d7381b2 0xdca6dfc3391b17 0x10144178dc1963e 0x1b46cf8cfb122a))) (q (q (w 0x2e7c445819f1c16 0x1ca41ba8379125e 0x370e06c830511ca 0x36c42e6806d17f9) (w 0x136467c89151a1a 0x101403f8dc097fb 0xa945268e0b1b3e 0x192c6e1892117fa)) (q (w 0x239439483071196 0x24625fec0d9060a 0x8bc6b98bfd13d2 0x6244fd87c893d3) (w 0x120c27981430e2a 0x1d7c1b983e90212 0xce41b54bfd81b2 0x1c746b9c3031a1b)))) (q (q (q (w 0x21b26cfc0d90ebe 0x41401c888b1c2e 0x367c27984ed027e 0x10142008bfd00c6) (w 0x18ac35b862f03c2 0xddc325891d0e96 0x24825fec37b1252 0x36241b885670332)) (q (w 0x13b408284531116 0x103c2408d9f09e6 0xc0a240c07f00d6 0x50c38e818913f6) (w 0xdcc044810909e6 0x24e43af8bfd0902 0x18bc31581e10d72 0x19d43c88929054a))) (q (q (w 0x8bc325837b06ee 0x24743a583071196 0x120639e80d913d2 0x35ca5fec1a31b19) (w 0x18bc49487630402 0xb5415a820d041e 0x3e4084837305b2 0x13f45fe814301be)) (q (w 0x36c4036807310da 0xde41bb8481122a 0x232c117864b06f6 0xc144728729060e) (w 0x3644f4891d0e96 0x17b451089208903 0x23c20582a510da 0x50c0368db1122a))))) (q (q (q (q (w 0x14fc06f85931b26 0x222c67c84e109fa 0x1d2c2408919173e 0xde41bb89e9123a) (w 0xc1c465822f06ea 0x36418288e50e52 0x102e3a58dae845f 0xa94240c18b06e1)) (q (w 0x36466e822e93d3 0x24742d884fc845f 0xdec1bb8a3697fb 0x35ce3b2830299f3) (w 0xc1c4728d971195 0x24946c6c0d9060a 0x365c64c422f845e 0x1ce42764c99924a))) (q (q (w 0x1f2c4e14d938aea 0xc144724d978aea 0x36be18a87a49b3f 0x17d26d8c42d0b8d) (w 0xdc443681891af6 0xa9403989210a7e 0x232c67d8d81168e 0x1e0c06c83070f9a)) (q (w 0x8bc1d089150f56 0x13ac4d885ec9b83 0x68c6bd81431c76 0x1b4039892110da) (w 0xc1c4658cfb1b02 0x3644978dc11272 0x8bc1d08915074e 0x1d9457c486d9af2)))) (q (q (q (w 0x35e62c985ec99f7 0x1f0c22d85b91c4d 0x15d43bb87cb1386 0x37060c58b9c9af7) (w 0x37044458af117f9 0x24d43a3837906ee 0x1d7c6bd4bfd90da 0x27544e1825f143a)) (q (w 0x15d45fe89390f96 0x8bc06c892f115e 0x21b643689350e72 0x24745fec74b09f9) (w 0x122422d8d890b82 0x2f9c3e0879f0b26 0x1d7c117837906ee 0x32626bdc77701b2))) (q (q (w 0x3646c089150742 0x367c4368921045e 0x21b606c8cdd01b2 0xdaa64cc5bd0f7d) (w 0x1f7466ec6ff0622 0x7d410881b905a6 0xdec003892d115a 0x138418388cb05ce)) (q (w 0xc14472873506ea 0xde4436891901b2 0x1aa437047fd8ffa 0x33e43fe82290d82) (w 0xa946c6841b0e8e 0x1ff606c83071196 0x27546bd832d1439 0x212c3fe89390f96))))))) (q (q (q (q (q (q (w 0x158c39b88371072 0x106c49788af126a 0x222c26e853f0846 0x249449084e101d6) (w 0xde439a83751b1a 0x246406c830511ca 0x11446c4441b90da 0x2e0c58185ed09a2)) (q (w 0x8be1178b770b7a 0x8bc48e817b0815 0x67c26e853f1272 0xdd427080eb1116) (w 0x246439a8d9d06f2 0x24841b5837110da 0x8be06c830511ca 0x844205c80103e9))) (q (q (w 0x33e41698a9b1016 0x35bc3b48349067e 0xa941b5822f0e8e 0xb9c003892d115a) (w 0xdd427083071196 0xde443689190e6a 0x36418288e50836 0xa940c98370800f)) (q (w 0xc1c4658007045f 0x9640ec400781b2 0x13540a280dc84b3 0x232c33780068837) (w 0x210a003c0d9060e 0x256400b80110036 0x3dc08388428847 0x144c1f18cee8ffb)))) (q (q (q (w 0x29a2425c7610a22 0x3414179833b018a 0x12fc281486d85de 0x22b63ad863e9117) (w 0x2496225851d084d 0x2a12496c7611925 0x10c0ec4a698ec6 0x18bc13781f0950b)) (q (w 0x17f449d4c938c56 0x33e632b8d4499df 0x351607280ed0fc1 0x38826b7c54f1571) (w 0x5a6bdc56909a2 0xd926c0c4a9095e 0x26ec1784365943a 0xc541214d898eb2))) (q (q (w 0x36363d1879f04be 0x3662491c92305b1 0x13446884d998e7a 0x1da45204d118eba) (w 0x12840c885dc9b3b 0x370e09785109b3f 0x33ba6e3c6af0c41 0x15cc4f54cef8cee)) (q (w 0x378e125879293d7 0x3796144848d0da5 0xcc26f1cde305ad 0x140a6f7c2310476) (w 0x382e09282f300a6 0x13fa706c4690799 0x4bc28a4e0f876e 0x38860c5836c9c3b))))) (q (q (q (q (w 0x2f6a713c5bd1b85 0x164c2804e298d32 0x1402715c74b0f92 0x7f45964e2d8b62) (w 0x271639389c4965b 0x3712719c5a515ed 0xbca71dc73b0aea 0x74c5624e438246)) (q (w 0x39362658dcc9c97 0x22a43a683430351 0xaa451041a9860a 0x28862fe8c729153) (w 0x1322639c44707e5 0x19743164e4f902a 0x132c2bb89d29ca3 0x39661f685d49caf))) (q (q (w 0x396e320848507c9 0x115430c4e5d9276 0x39861a587b49cbf 0x398e23182610d65) (w 0x1e8c3d281730e6e 0x2c0606f8b009ccb 0x2e32733c0910285 0x2db639c857516da)) (q (w 0x1bfa5c6c47d0be9 0x1bd453a4e698ede 0x2cb263ecc7d08d2 0xedc2094b2d8ec6) (w 0x39b63a68af49cd7 0x38fa5c5c64f1715 0x1d341794e3f8252 0x39c63a68a7c9cdf)))) (q (q (q (w 0x374a739c0430761 0x1cf461c4e758996 0x30e6278817309de 0x308273bc06d07f1) (w 0xb5a73cc1a1096a 0x22940d58e7b8e52 0x20b20d3c1a70352 0xdec0d641a986f6)) (q (w 0x6b61bd882a8357 0x303a1bdc37b0bf5 0x42c3fe45fb88c6 0x20ae3a08dc48ffb) (w 0x31d2416c64f1929 0x1cf46b048a58c9e 0x31d62298e2e981f 0x249264ac7651ac5))) (q (q (w 0x1d4c60849258d0e 0x19363268a389823 0x367251cc18f187d 0x1f2c5e34c3f8e5e) (w 0x2f8e39a8be2978f 0x2ae25e0c10b1781 0x1a1c4264ab98e5a 0x2a0e3988a82909b)) (q (w 0x306a62ac72d18a9 0x1ba455b4c1b8ea6 0x2ade3ae8ce48dd3 0x2c4a588c7551621) (w 0x1d2c4454b138cc2 0x33963ac8e0a9117 0x3162446c7331119 0x1cb46554c598e56)))))) (q (q (q (q (q (w 0x1a9e12386a69957 0xdc23c3c7871909 0x16b423b4c85853e 0x32463ad8c9088ef) (w 0xaca5cfc727173d 0x191a158c2b10462 0x2fca159c6430e1a 0x1d3c32646438ca6)) (q (w 0x19362208c588c8f 0x1a9a5f9c5591955 0x125423b46a78e56 0x1974334897888ef) (w 0x2c760668b1c98b3 0x32ae2a0854d084d 0x17e40df87330c19 0x31ac38a8dca9ac7))) (q (q (w 0xcac2c187a30f4a 0x6c65d4d9d8222 0x96c6f684f49977 0x283463587a50e2a) (w 0x1ce42c181110656 0x35265aa8d489b8b 0x245a6e5c64f1ac5 0x398c0b94ded8cce)) (q (w 0x1ca416c4e0b8f4a 0x1a2434e880a9c5f 0x71416d4e63834e 0xe5e0d383969cfb) (w 0xbca73fc7cb14c9 0xefc3154e8183d2 0x25bc32188d49d07 0x17e47414e85920e)))) (q (q (q (w 0x32364be8c8c9d0f 0x3a260968129108d 0x452745c66911c1 0x3342746c0130016) (w 0x334627881138226 0x3a3e3ae84d10a31 0x3a4608e82bf05e5 0x2aa62ac8aa909b9)) (q (w 0x3ba749c26f0d8d 0x3a560d387d30fd6 0x177a74bc2470395 0x17ec0224e99832e) (w 0x16942cf896a9d37 0x1d1c3a689129d3b 0x16c41ab8a3a9d3f 0x29cc49b4a3b8246))) (q (q (w 0x6340c8886294e7 0x2c5e3488b169d43 0x17ba751c75b0c92 0x153c2ea4b8d971a) (w 0x3a9e2be87a69d4b 0x3aa6132826f0dc5 0x357637a86ef1ab9 0x3aae25485bf0be1)) (q (w 0x1b7c37182491099 0x19403485109d5b 0x16402e85109d5f 0x111c34e8a049d63) (w 0x3ace0d3860d0c16 0x3ad63b083d71635 0x3ade3b785a70f5d 0xf3275cc9b70f61))))) (q (q (q (q (w 0x16b45024ebb9046 0x4275ec1a70b4e 0x1e7a75fc4b3095a 0x1762760cb370d5a) (w 0x249a761c5dd0882 0x69c5f24927834e 0x1f4e0d387d297cb 0x1f5a004c1a70011)) (q (w 0x69c53347d7834e 0x1f860d387e094cf 0x1f7a3ecc1a70fb1 0x69c40747df834e) (w 0x20460d38810901f 0x1f72405c1a71015 0x69c40347dd834e 0x2e9e0d38ba6900f))) (q (q (w 0x32ba502c1a71409 0x69c1ca4caf834e 0x21b60d3886c872b 0x3512491c1a71245) (w 0x124c50241a7834e 0x2b263788ac89a8b 0x3b163ef880303e5 0x20e2763c3071221)) (q (w 0xd2c6c14ec9902a 0x3b3629585c69d97 0x19d45104ecf8906 0x3b463ef880e9443) (w 0x1902769c3c30c5d 0x3b562fe81f90cee 0x3b5e4b081bf11a5 0x1fe276cc7d30fc9)))) (q (q (q (w 0x3b760e48edb8fbe 0x3b7e405880103e1 0x2172770c49f0dc5 0x25cc00d8011002e) (w 0x3b963f084269dc7 0xdb41b8833b195d 0xbcc37d862c9dcf 0xd5453e4ee983d2)) (q (w 0x4c42894eeb83da 0xb6a776c4d30eca 0x114c20742db837e 0x376c6b880331ddf) (w 0x1c5c5194ef18736 0x1d1c3a489889467 0x98412f81729de7 0x2aae0d88aaa9deb))) (q (q (w 0x3bde0968eb10285 0x4b47578eb113b1 0x33ee0978cfa9d5f 0x158640688370ac1) (w 0x20de42583e70a21 0xb5c16c80291db9 0x1ebc23586de9dbb 0xee427e4ef98d7e)) (q (w 0x3bf63a385ad1df7 0xefc1e081a70359 0x8c411d832e9dff 0x1ca40e182d69e03) (w 0x7ec1f186449e07 0x31474a4f058ec2 0x15740758ae49e0f 0x3c2650e87c895cb)))))))) (q (q (q (q (q (q (q (w 0x3c2e22f84550bd9 0x3b92786c7351b69 0x153c6ef4f0f870e 0xe8c08484ee9e23) (w 0x1864739861a9e27 0x39ce349868f085e 0x3b5278ac1e10c81 0x153c26f4ed58ec6)) (q (w 0x380633a8e009e2f 0x3c66349868f0e7a 0xf9278dc593133d 0x19b44a44f1d80ba) (w 0x2f3e3b18bce9e3f 0x3c8632080690c7d 0x2272791c6930d22 0xf32792cb530206))) (q (q (w 0x3c92793c8291042 0x7a45944f2581be 0x42c79289589e53 0x3cae0f482ee9e4b) (w 0x3caa796c1e90429 0x3cbe3a48f2b856e 0x188a798c1910bbd 0x1cf430c46238ed2)) (q (w 0x3cce349868f0742 0x243a79ac1b71641 0x1d7c2c989671a8e 0x1a543e087c50eba) (w 0x1a845024f378d22 0x3cee1ab82ec9e73 0x28ea799c67b1e65 0x1d6c3e04f3d8e96)))) (q (q (q (w 0x3aee3f08eba9e7f 0x192418183b7159d 0x2a1430c4acf8ec6 0xadc7214a858c36) (w 0x3d0e26386fe9e83 0x80a7a2c5931341 0x62c5304f4780ca 0x3d2e1a5836a9e93)) (q (w 0x33e02080cf06fd 0x50c08080f506fd 0x1ce43cf4f4d833a 0x2f3a7a7c68f0d2a) (w 0xbba5e7c6930d22 0x132c6b84f519592 0x34f27a9c5750e72 0xa341b54f558326))) (q (q (w 0x1d7c1a1890e9eaf 0x3d6e2de87cc9eb3 0x1a4434a85bd0f91 0x109c08d87e09ebb) (w 0x13ee27d82ec9ebf 0x26d27b0c08d10f9 0x3262020c03d0082 0x326634886950eba)) (q (w 0x2f927b1c08f0829 0x186a7b2c2b90576 0xd2c5a64f678e7a 0x294a7b5c5931ed3) (w 0x31463a781e918a2 0x1da6b1c38b1ac5 0x1fdc4054ed99db2 0x1dac2a387889edb))))) (q (q (q (q (w 0xce47ac87c09edf 0x50a7acc6910d2a 0x3d42697c5151a5e 0xd143a78c5109f6) (w 0x63c1b844fb83d2 0x3d7467d835e9ee3 0x1d74120823d0b7a 0x37e60348df89ee7)) (q (w 0xaba42bc81110ad 0x6dc16b4f758412 0x3de635e8a049eef 0xb527bdc7690f15) (w 0x16742ea4f7d836e 0x1a7434d8a049eff 0x3e0e1c28b3a9f03 0x18827c2c06307cd))) (q (q (w 0xfc0ec4f87836e 0x183468986089f13 0x3e2e15c82d69a27 0x1f7a7c6c2bd05dd) (w 0xf245c548a5914a 0x1ce45034f8f83d6 0x3e4619f8ca2940f 0x3e4e2348d5d09f9)) (q (w 0x1a5439d832b1d4d 0x12d42f64f958d1e 0x202c0f387d89f2f 0x3d763ae8f5c9f33) (w 0x1e227cdc1e91309 0x1c7a7cec76b0a3a 0x1e2a7cfc8f70e82 0x1f2c7ac4fa18eda)))) (q (q (q (w 0x3d3e2ba8f4e9f47 0x2c4a64cc7cb1931 0xadc7cf4fa58716 0x2be408b82f1056a) (w 0x1d3434986950996 0x3e962fc8fa49f3f 0x28227d3c29f06d5 0xae41894fa9870a)) (q (w 0x3eb62a685de9f57 0x1f827d7c2951409 0x201c3ff4fb180a6 0x11ac23783f29f67) (w 0x3ece7d981f29f6b 0x3ede1a4833f101d 0x3ee635c8b3116c1 0xa947ddc30911b9))) (q (q (w 0x243c1a2818b06de 0x26347ca889d060a 0x2aa27decb091f2b 0x3d342c74fbf897e) (w 0xf8c25c8f9f0102 0x17cc3b0884b07ae 0x188c3e689850bde 0x10e421a842f1182)) (q (w 0xd143c187470f56 0x259c4d085930a22 0x3e54182890f1f7a 0x1f6454d880a885f) (w 0x1c8c497868503ce 0xbc415f82bd0ed2 0x45c176826f0e8e 0x4a440b801f068a)))))) (q (q (q (q (q (w 0x1ec42178fbb025a 0x1da4182890f068a 0x3ef44b387471f2a 0x163e0c48b9c885f) (w 0xa947a5442f885e 0x205e18388dd0c47 0x68c43e82a914c1 0x1dc45b04f4b8312)) (q (w 0xaa47b081429f2b 0x45c7088e3101be 0xadc3a3834505e2 0xc2c7a5842f11ee) (w 0x25cc2178817121e 0x205e03d8142885f 0x17ba7a5c03709dd 0x43c5734f618f9a))) (q (q (w 0x1b4152821495cf 0x39ca7cfc8dd03c2 0x1a047d2897d0e7e 0x39ce4ac8949130a) (w 0x3cdc7ddc30506bd 0x8f43e58f4f12b2 0x10143204f378482 0xa8c79689851d46)) (q (w 0x1a4411b808f10fa 0x1b434982411182 0x39cc78e8ea2880b 0x10d412088c1046e) (w 0x3e7c26c84f90d26 0xa8c79689849183 0x23c202887d0eb6 0x243c0368f9f1182)))) (q (q (q (w 0x265c44e487d91ba 0x21f40a188c1833e 0x243c79b898d1e4a 0x3cd44be487d860a) (w 0xefc594821307ea 0x3c74324898503d2 0x10d434884051292 0x1b427c86930d1e)) (q (w 0xcd46058212880b 0x13c44c2857703d2 0x101438787110eb6 0x90411b806d1f3e) (w 0x243c79b898d1e4a 0x25643a088dd060a 0x2304792887d0286 0x3cdc4c68305121e))) (q (q (w 0xbb43248f9a880b 0x1a543e483390602 0x45c46e86930d22 0x26140f48d148d1f) (w 0x164c1db868f0eb6 0x10bc4c88b5f1116 0x1e4a347c11711ba 0x25f427786990a7e)) (q (w 0x19c1f28f1907fa 0x10d434886490c82 0x2b5243ec7230d26 0x13e443e898503d2) (w 0x7a457182f290fb 0x1d6c27889850a7e 0x1d047a3887d0e1e 0x101408b868f12b2))))) (q (q (q (q (w 0x1c8c792823d11ba 0x243c3a58f37131a 0x25cc2178991060a 0x5f41b644058612) (w 0x243a43ec1850d1f 0xc1c46e494991ce 0x3e8c739cd8b1817 0xce40bd8e2a9e33)) (q (w 0x1a4434a836b06e2 0x1e4461c4e2b897e 0x2f540a880db12fa 0x22742f0810502de) (w 0x6240c589590f92 0xdc471583391eb2 0x1a4434a82a506d6 0xcc460584390482))) (q (q (w 0x8dc3af8f19131a 0x1b920b7c8f70482 0x92c6f182471bce 0x202c3b68936846f) (w 0x24bc34282371dba 0x13c3ec872905ae 0xdac53e82f104ca 0xb5c01488c1125e)) (q (w 0x8de7088729056e 0x26444b9816f1291 0x5be20288f7085e 0x3d74120823d1f75) (w 0x3d7419c8e72847b 0x384407282368483 0x362c120890f0e9a 0x26342de823d11ee)))) (q (q (q (w 0x25647ae83391932 0x26440b789671ee6 0x19bc0b7c973085e 0x8f632a816e846f) (w 0x25f479989cd12b1 0x10d427c83e50cc2 0x8dc46e8bcf121e 0x1d6c45683b71e46)) (q (w 0x2614349842f1322 0x5bc3258691047a 0x259c6d48f1e846f 0x192c11e8985046e) (w 0x5be349869102de 0x11e411bc6f30c59 0x1c04324423d8d72 0xcc60c98a968483))) (q (q (w 0x3a8a202c1990bbd 0x26ec499442f9c1e 0x10e62cf84358246 0x18b2342c1250fb1) (w 0x5ba348c26b04e6 0xad465346939b06 0x5ba34ac2d70422 0x1a4a0b7cc0b045e)) (q (w 0x5be0b7890f0686 0xdac53e820b05ad 0xd0c7954693856e 0x23061c589da913b) (w 0x2a4246ec19b1bc1 0x1f6247bcf0d0dfa 0x6ec407490f81da 0x11ac371492f904a))))))) (q (q (q (q (q (q (w 0x144783494988ea 0x12fc3a58b5f09fa 0x1f2c5f34959800e 0xb04187836a92cf) (w 0xe4463884dc8583 0x8b440486fe861f 0x20e42b1422d8d1a 0x107c2b14809902a)) (q (w 0x25ce70684fc9073 0x32b24bec68b0459 0x20a24c2c7270a8e 0x3b0c2ec84690a82) (w 0x12fc3a585dd09fa 0x3a443448ee4931b 0x7d2321c1e90c86 0x2646109821704ca))) (q (q (w 0x23524edc0530425 0x1d2c75b4a918b3e 0x85411481f4952f 0x2f3e4c88e970396) (w 0x1f5c3ef87ff0ff2 0x3cb474b82129817 0x1f7c75d87f903d2 0x84c74b82149873)) (q (w 0x17f43ad8dce98e3 0xf242d388d911c2 0x233c1cb8a71008e 0xedc46b88db1196) (w 0xaa43724c9988de 0x32b66578370994f 0xb526d4c4250ac5 0x8045674dcf8386)))) (q (q (q (w 0x1f7c15282c0959f 0xb062fc86ff0196 0x8440fa826b06d5 0x264403b82a31bcf) (w 0x1bfc40287e90c0a 0x3aec1e680cb1046 0x13f402880070582 0x32bc1b542c18e96)) (q (w 0x1bfc17482bd079b 0x4743ef8ebb0bf2 0x13f402880070582 0x1c9c20f85210e96) (w 0xe2c1c98b5f097e 0x11140038f5e8583 0x13841c9805109be 0x2442174c727097e))) (q (q (w 0x11a471e441f860a 0xb04174860588e2 0x2d7c39384df09c2 0xb0625f874b09fa) (w 0x3aea174c07f1089 0x32c004822d0c86 0x1084212868b0dfe 0xe4c1c582c10d1a)) (q (w 0x137c2708445000e 0x1d2c27e80510e4e 0x2f3a116cb5f097e 0x203441487f31002) (w 0x108615282168583 0x1096003811b072d 0xbae37f82eb18e1 0x6b43f98805179d))))) (q (q (q (q (w 0x1114212437b86f6 0x1484160442580a2 0x302c065837b0dfe 0x1fe429082ea8197) (w 0x1f843ef8427035a 0xfbc1df80cb023a 0x1c25f84250772 0x1082065c051088a)) (q (w 0x1c9c0658025005a 0x12fc3a584fd16be 0xe341dc8ee48197 0x137c06584e08583) (w 0x32e11684bf0e4e 0x32c116c2a517f1 0xf140f28a048197 0xdee182891285d7))) (q (q (w 0x1912212c4691aad 0x156c77246438402 0x322a3f4c0e90a92 0xa410b47f98042) (w 0x256415288058042 0x8540598076979f 0xd1c19e81f5195e 0x11cc1dc83c5030e)) (q (w 0x1ffc4be87e908d2 0x1f5c3ef80090fce 0x3a40ac815b02ae 0x3140038727179e) (w 0x12fc3a584fd00a2 0x1a2c37f407796be 0x351c03b40b38d1a 0x11c436f40e98196)))) (q (q (q (w 0x6e416a415788d2 0x61e01682d482b7 0x109a0fac771184d 0x1ed43d984710ede) (w 0x2fe61248216979f 0x1ed43b784711011 0x3bfc7344c279402 0x12fc1c583870582)) (q (w 0xb9c1854c7181ca 0xac1c58c0a9917 0x383636087b49817 0x383e1f783bf1321) (w 0x17726f6c38b1bd9 0x32ac5e7846902f6 0x2f3a715cc6d0a9a 0xdaa734c17b087e))) (q (q (w 0x202c6578e73868e 0x6a429086ff0572 0x1f7c1cb83bf0582 0x12fc0de81bf0fb2) (w 0xb540288445000e 0x137c2708e9782b6 0x12fc3a584fd0e4e 0x8b45af811b16be)) (q (w 0x63c1b44eb78196 0x202c10a83471db2 0x1c3ef87d9195e 0xda419e831286d3) (w 0x1bfc77f81a90c52 0x1f7c25f85210a46 0x6fc076800701ca 0xda20d4c2d30372)))))) (q (q (q (q (q (w 0x36a21b4c00717ca 0x1d7c1814da9883a 0xa6c148880a9e33 0x15642a388288523) (w 0x25042be888e8537 0x32bc12683689e3b 0x93600387df0572 0xda619e83471015)) (q (w 0xfbe1df83ef1815 0xdac220820f07f1 0x6e40d483690ac6 0x1c0d3883b01d6) (w 0x32bc6f341a989b6 0xefc0d482d70572 0x1c0d3883b1b52 0x106441c41a981d6))) (q (q (w 0x85c7b88ed89073 0xda47d54c0b800e 0x148c6058299195e 0x1c3ef87d90a42) (w 0x93612682d68a43 0x14842b1844d0896 0x1c41c8ebb1b52 0x6e41b48d8a889b)) (q (w 0x36a40d4844d0a43 0x1f64075874b0e4e 0x1ffc0d3883b0fbe 0x31402880ed0fae) (w 0x181421341a9800e 0x1e0c4c28559185a 0x1440d387270352 0x1dcc1e641a9800e)))) (q (q (q (w 0x2cc37f82c106d2 0xe1c70781b905a6 0x1f7c3ec84bf1dfe 0xf3607687d70ffe) (w 0x1c06287d90a41 0x111c2248ebb049a 0xf341cb8419083a 0x14400380c501da)) (q (w 0xae46578c0a849b 0x6fc5508c4f05ae 0x12fc0d484dd049a 0x3b43ef874b0e4e) (w 0x6a600380c500a2 0x9360bd81750625 0x1d2c27e81a91d6d 0x13720d4cb5f097e))) (q (q (w 0xda41b6407780ee 0x62c00387d9079b 0x112614c8370883b 0x240c5897d083a) (w 0x144062800712b2 0x12fc3a5872709fa 0xac03b441d96be 0x12fc3938eb7083a)) (q (w 0x11141cb40778352 0x1e4a0d4c4df09c2 0xc4437f441d888e 0x351c03b431185de) (w 0x13f41f68d5680ef 0x8b4655444d897e 0x113426e84e1034e 0x2d7c02880070e4e))))) (q (q (q (q (w 0x12fc3a584fd0772 0x148615d82d8889b 0x1d2c27e87271d2e 0x8b426d8b5f097e) (w 0x1f640c9898c8a47 0x14400380c501da 0x158e25f874b09fa 0xb4c605460596be)) (q (w 0x14439386050166 0x31425f874b09fa 0x113415280ed16be 0x1c9c25f852309c2) (w 0xe5c21f85d48167 0x137c26e80c501da 0x14400387270166 0x2d7c25f874b09fa))) (q (q (w 0x3a4059c077089a 0x63421f85d685a7 0x31400383ef072e 0x3b621f7c0510056) (w 0x10fc61c85d7032e 0x396400383970832 0xac028895907de 0x2d7c06284dd09fa)) (q (w 0x1dc25f874b0e4e 0x2ce16980b30196 0x6fc62786051485 0xb4e059872700ee) (w 0x16444ac40e981d2 0x1c9c07484dd0726 0xb4c06580b300ee 0xf041604077897e)))) (q (q (q (w 0x4840d340b3870e 0xe1c05984270a06 0x16bc2d480e5097e 0x3a63bc8c1e8197) (w 0x484281804d13b5 0xdc40c0836a8583 0xec12c42d3854a 0x1da1f7c62104b3)) (q (w 0x484281407785a6 0x10662be85ee85a7 0x109a226c2bb0fc1 0x32c53845238b5e) (w 0x69c29140cb81da 0x1bc1fa4523800e 0x7a431845d78782 0xb4e1e082d28c0b))) (q (q (w 0x21123b9c00114e2 0x107c47c48398256 0x1fa607187e89077 0x25663ad86cb1cfd) (w 0x7624bec11d17f5 0xa9437249db8d5a 0x30b652f86209817 0x21ba121c16f0485)) (q (w 0x5bc536486f82de 0x2a060b78a8094db 0x29aa190c16f0641 0x5bc50e4a6b82de) (w 0xc8e0b78322943b 0x5a008c16f0021 0x5bc00d401782de 0x26c60b789b08037)))))))))) (q (q (q (q (q (w 0x32fa61cc16f1981 0x5bc6544cbf82de 0x20be0b7882e9953 0xd92660c16f1b19) (w 0x5bc6c0436582de 0x36360b78ebe9b03 0x3c2265dc16f1975 0x5bc5554da982de)) (q (w 0xc4615e831082df 0x30f2555c2690d8d 0x153c4e24c3d8eda 0x383e008885e9bcf) (w 0x203a72cc305120d 0x1fa42704e978682 0x118c77a86b28fd3 0x216275bc1730f4e))) (q (q (w 0x211275fc0110036 0x1cec75b4eff8036 0x307a75bc32b0eee 0x216a784c4af0952) (w 0x3c7e008801b002e 0x140a672c2b719c9 0x33940d34f23824a 0x6c00b8e0e9e4b)) (q (w 0x4400d88269c1f 0x39963bb8e649e57 0x2042792c4bf1e49 0x316c6494f33857a) (w 0x3cd604a80449927 0x244279bc6070391 0x1bdc16b4f478f26 0x3d660cd88809e9f)))) (q (q (q (w 0x265c3f8897d01dd 0x26143a584270686 0x3ec428147f18b5e 0xd0c0918ad512fa) (w 0x25f62d785a9084e 0x1c9c7df86f71265 0x1dc3f88a109ebb 0x137401582d101b2)) (q (w 0x107439389c5097e 0x107639384bf09ba 0x237a70fc6771c3d 0x107603b841d0612) (w 0x3bfe00880171dfd 0x187431586771215 0x32c484846f08ea 0x1bcc16b81b70c0e))) (q (q (w 0x1a5c3c689850dee 0x1dc46488e31e8e 0x13741c284df01b2 0x1c9c25f874b083a) (w 0xb5c3038edc9ebf 0x339415b87931bc6 0x12fc26e84df01ca 0x1dc7af87f10e4e)) (q (w 0x137c26e802b01b2 0x3d1a3f8c727097e 0x13743f884471eba 0xdaa3f8c727097e) (w 0x3d1e16b8edd048e 0x23e2314c62903e5 0x10743f8891111ce 0x1e323f8c305083b))))) (q (q (q (q (w 0x1e4c3038f5d9e9e 0x3d7e3938307118e 0x236433a83f7119d 0x140c315861d0092) (w 0x11bc2358475036e 0x1bdc37980cb05ae 0x111c3c689850a46 0x231c46b87930d2e)) (q (w 0x1fc47af83851892 0x1d2c39384bf09ba 0xc1c03b841d138a 0x3b1c46f40cb883a) (w 0x107417380cb0fe3 0x129c37240cb80ee 0x12fc4be88c8883b 0xc2400380770e96))) (q (q (w 0x12fc26e83910726 0x1dc5084c498e4e 0xe5a7b9c2d11ebf 0x17ca64ccc991e46) (w 0xaa443381a3096a 0x326421f84470dca 0x1f2c0038593119e 0x1b8c14f86a8887f)) (q (w 0x1d6c73f86b70dbe 0xefc3ec88d91092 0x27343c183ed0782 0x10fc1c38077000e) (w 0x1f2c518888501c6 0x12fc47088d50eee 0xac2c980770e96 0x3dcc26f84dd0612)))) (q (q (q (w 0x1c9c25f859f1892 0x25f221fc3050196 0x39ac28148498722 0x67c20c4c49822e) (w 0x3ac3e588890833 0x137c2c988e3120e 0x32c25f8727087e 0x1f2c20c4c998b3e)) (q (w 0x2124478441991aa 0x3643a588e7097e 0x10fc26f84dd0056 0x212664c84bf0e4e) (w 0x6240d18da510d1 0x167c4778c991b4b 0x31247334e6b887e 0x25f2791c0910cf6))) (q (q (w 0x39ac79188e9070e 0x36403b874b118e 0x1374015838501be 0x12fc393843f09be) (w 0x326447388491932 0x25f647388fa9093 0x10fe21f88491226 0x212621f82e71ebd)) (q (w 0x326603b830711a9 0x67c0d18baf10c5 0x10644424e6b8312 0x212407583070833) (w 0x164c03b859f138a 0x65c43f0196 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,67),(4,1805979735667294212),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(24,515044718053547161499015979150),(28,66800826099900788803485832),(32,66498963746517840032841861),(48,13825794191),(59,57180443811881),(89,2150158273491421285300415744196626),(101,631387505110039971238205120597),(103,7342691439533838475398),(108,1491011),(116,9372085538152712339582),(137,7859209291242790887558),(165,8302034753246612496544),(167,8449545647194900054152),(171,59380607868999),(173,29140078370836),(175,102265387180181),(180,7416347802642181816360),(183,1040433780048076967),(195,37936708091909),(211,15089819494550180372486),(212,19275834390316237638592738916032364548),(213,218259904036963),(214,224307217989731),(227,1182076985717114726686936268536857535531229216),(228,10773348923201055662084),(229,10773348927599370608644),(236,810742502202318980),(237,125355601207437),(238,1026919682362613892),(239,1026919682631049348),(248,10846928735012546469894),(249,10847144907794660253702),(250,69826907979835),(257,819750800968704134),(258,1035927981531660455),(259,1035923583082487942),(278,7181500457),(279,794665),(283,4538430527368699109414),(286,4686004476659773456422),(288,9039976579837755703462),(289,102266259734690),(294,549471593487933463),(298,73752924623199418436657316),(300,98967322140813),(310,531454995955310607),(312,990909029768831124),(316,7047444454062500708488),(328,1783483730447704105),(333,119688268305299409180672066),(344,11879645328),(345,1071984270166769830),(352,35667148993257142550298631),(359,837769598330101906),(361,531472590289051655),(362,3557064724),(365,4280099517803394310164),(366,756686656652083240),(372,9298064316948259307644),(373,144296839210555928168030771995941166981159),(374,34088551759894),(378,6715317457704702353462),(384,105014636109975),(391,35062686146509021792321613),(392,35667591764654508688728102),(397,100067639189659),(400,851279847053607069),(401,1139514621721690274),(408,6510067753),(409,138551150149788),(411,9003056068993060806820),(432,17047216310),(434,77380661434355418943291554),(436,217710416355372),(441,80273342496835),(445,139650124464182),(446,887298196832829572),(447,896305396087570564),(448,950348591616016516),(449,124804368744580),(452,4612154448320548937801),(458,25390246441303524251942918),(459,247610980104290664207699984388),(460,11953940565911115702276),(463,923348437818286213),(471,1026937276964864197),(472,954875284611965060),(473,1026932878649892996),(474,70126110207823587592184006),(485,12027664488512367419431),(486,217710416199712),(487,12027736550504854511622),(495,70126147096801536703266948),(498,963883583378350214),(499,1035941177416278150),(500,1035945575865442438),(503,604186074244249544311061151885),(514,53332488618013),(517,14647174191377277050886),(524,77078356052825389616398364),(525,8080475631340185878675),(526,6815157053311060340750722628190224),(527,138550612820022),(528,57177356402696),(529,981901280825409620),(530,53332153065543),(531,15053020595190753755202),(533,923326993851793540),(535,42373828161867756138708394333491093526),(536,932334193106534532),(538,6308945975),(539,986377388634980484),(540,6510272567),(541,119860593524899),(543,450648259374374451102932983893),(548,3020234784),(550,15089733919010300411908),(571,69824827482185),(572,69827176489054),(576,393245),(612,14757800630218742456338),(619,981902380739747986),(625,50583239688212),(631,120960574849172),(635,1130537661654278292),(637,4685941425714160394281),(639,51682885550102),(642,108313439240333),(643,77077581330140232613699719),(645,67708074096648892068585638),(648,122060220711062),(651,1013428127551529110),(656,63775231344659),(657,2150170653798582344836374688079878),(669,8560329692229227577479),(688,2150173130585465956269840052797468),(689,262472608248006018793879035925),(709,1135030266232471708),(711,1319039),(712,53332622876701),(747,3837314620635906121735),(765,16913375373),(767,15436906723),(770,35667370430758767548620841),(782,1062977070777794724),(785,1040425),(788,88859700516782703827542022),(801,74357498236005667501957255),(803,69825901404230),(806,563007134804615245),(834,119989097627488584571437060),(839,6375850007),(840,4353900032388126728239),(841,4353954053040781041705),(842,40877614981342250285970374890638090276),(851,563007134804353069),(852,13429788191944442740780),(857,130307430383788),(858,138554371571884),(867,13503584176538181550126),(872,139654017630414),(873,131407076245678),(874,139654017433774),(884,8389361747),(885,139104663273524),(953,160630891486090920759429394964380205465607),(954,15053110685878018850874),(957,139102516822173),(960,74357940935341591244529847),(963,309520677154868823049275588645),(968,125908377215123),(978,1153060608667254972),(980,1148536116574019782),(986,69826371108926),(987,1040453574143418569),(994,1153061708313116862),(995,9298185943824139460677),(1001,1751936540138848260),(1002,4280081520999218257940),(1003,1769950938648330244),(1004,1787965337157812228),(1005,563000536660877332),(1006,1751958533056086060),(1007,1823994134176776196),(1008,1842008532686258180),(1009,4280131071041755308100),(1012,19275956104581807240535029031027056646),(1014,3252501),(1015,3318037),(1016,138546787041320),(1018,3219749),(1019,3252517),(1020,468396903785209861),(1021,3350821),(1022,99515802632276),(1024,3252519),(1026,468400752277233669),(1027,1769972931565568044),(1028,2515281263158786803703400460992540),(1029,1783483730447679532),(1030,14352044320389790793794),(1031,1819512527466643500),(1032,1842030525603495980),(1033,14499618272979467206722),(1034,14794766178158820032578),(1035,720658413684662407),(1037,3252549),(1040,3252551),(1042,14942340130748496445506),(1043,756685010740740136),(1044,14610298737421724516418),(1045,120960709206197),(1046,60480052568102),(1047,1031448024156020871),(1050,80273342496875),(1051,549710364806472495737670254724),(1052,9297983254904349687932),(1053,138546787041332),(1055,1026900988382969956),(1056,900800198816596040),(1057,954843394345042004),(1058,1134987379439861884),(1059,1143994578694602878),(1061,8523395679379461947524),(1062,307042076661112988414421516332),(1065,963850593599782998),(1067,1652879341253935148),(1068,819735405523927094),(1069,1035908187637710950),(1070,1008886589873487968),(1071,810728206269186100),(1072,657604719426961424),(1074,40136738152465),(1078,160630891546878718775911406301994719166468),(1079,5192928284428129117191315299475606),(1086,778263),(1093,47834460635158),(1094,3984965149811403989012),(1102,531481384569970729),(1106,122407539720160235898421252),(1108,794641),(1110,9408911461862038323398),(1112,9003042556542897651821),(1120,35062686146501874832449572),(1126,69218862391226615509000308),(1134,53330475032593),(1139,5838921781),(1147,53332018634781),(1150,1108007568822427798),(1151,4280113054991763546148),(1159,119989023840511190087385094),(1163,468429891147571241),(1165,76472860084835697019748486),(1167,125357748199465),(1169,2353021977261153855499127815716868),(1170,15053034108739421585474),(1171,2353021977261153855499129225117702),(1173,887309742778802308),(1174,1040449725718405270),(1175,17614319690372888063741565640026431525),(1176,68727664844853),(1177,5838921778),(1179,8389607525),(1181,8560329705973257527465),(1188,57180980633648),(1196,9408979015306290380975),(1203,9408979023552627589310),(1209,6612357715470792687868834457649158),(1214,1144013269855035447),(1218,8389353557),(1222,980480551227332701892322541600),(1224,727940178934492589958258294790),(1226,450592),(1227,450589),(1228,4353895523839958990921),(1229,463924093772251215),(1230,126456051867702),(1231,572025880072405054),(1232,69827377741879),(1233,531476438915391510),(1234,6383316631413488566420),(1235,4612208495363965493316),(1236,69825297276990),(1237,35667149065308140458000406),(1238,463922444504735766),(1239,69827377766455),(1240,1148541615004549255),(1241,1153061708313116883),(1242,66498963579883003948712076),(1243,67624126308374),(1244,69825297047574),(1245,51682885394454),(1246,9445872506202152935572),(1247,531458844581601302),(1248,47832917008437),(1249,9445881522748330311893),(1250,50583374045204),(1251,1148539965200285846),(1252,69827377922140),(1253,6510329936),(1254,47834460635191),(1255,959382182841196677),(1256,4353927054535982620742),(1257,120960574963893),(1258,9408979022453115945148),(1259,60480052396080),(1260,64987179143083960426365063),(1261,76473302878739515617616004),(1262,73753182891143743537709225),(1263,74357498236005668642955430),(1264,1040449725517078678),(1265,572025880072536158),(1266,30240126828564),(1267,7933005284632488460420),(1268,335901),(1269,9003024534998502449353),(1270,572025880072536126),(1271,6510067729),(1272,69827176415287),(1273,9408852905719019782279),(1274,69827377872958),(1275,81919253839900),(1276,30240126607365),(1277,12818186272),(1278,1144013821154672724),(1279,1143996227424780340),(1280,69827176415294),(1281,69825901232176),(1282,262470492037476332793191841836),(1283,1139531666433941652),(1284,47834460618772),(1285,4280113054991763529764),(1286,9445872513898734067869),(1287,1139527817807241364),(1288,3624304680),(1289,85765531172892),(1290,1044947826982305928),(1291,74356870952089780981727264),(1292,7181090856),(1293,959379434061930643),(1294,1148522920622260386),(1295,4280113056093489889316),(1296,9076870067985376272585),(1297,1013396237888684168),(1298,572022030171070526),(1299,9335052421375286984858),(1300,522464290582978580),(1301,9445872500154033242269),(1302,1148557008301629628),(1303,69825901346878),(1304,9445872513899069612189),(1305,1153060608667254963),(1306,9224371956933029240979),(1307,4686004476659773489222),(1308,385041),(1309,69826907922487),(1310,1143997327339405366),(1311,1040445326731427912),(1312,563017031416029213),(1313,55528894308372),(1314,8389435484),(1315,74357940935342691024781490),(1316,959379434061930644),(1317,905311496099233937),(1318,1318960),(1319,9003042549397011464325),(1320,450608),(1321,69822679760934),(1322,262161),(1323,8560320698775009566884),(1324,74357940935341590908985522),(1325,63777244880916),(1326,544759510679549847462585991314),(1327,743151116342337574),(1328,8523218976),(1329,8523620400),(1330,9445881522749001547998),(1331,262468981064678267941168398340),(1332,75566866777478066511241399),(1333,76171329691790631067287748),(1334,76170886956420413016080517),(1335,63775365832740),(1336,2150183033198643116711202311913476),(1337,4612208495364770930724),(1338,572010484829143110),(1339,76473561146694288360972484),(1340,9335097462319832735908),(1341,76473634987712128721838227),(1342,531458844581601318),(1343,69822679785510),(1344,1139514621251829917),(1345,3984965149814021595204),(1346,604186074354943536044875022504),(1347,9003074085041039228997),(1348,3837377660034230853670),(1349,55528894308390),(1350,572025879938302044),(1351,76473634987712128990462130),(1352,1008898681883779112),(1353,423386199433461815),(1354,1026920778988101686),(1355,69826371084375),(1356,1148555905367113890),(1357,68727664967725),(1358,38388007008286937195200561),(1359,6510329873),(1360,454914145604223049),(1361,74357940935341591244529842),(1362,8412616116498780954676),(1363,8412616117598292582454),(1364,4612235521359306440781),(1365,13503584176538181550129),(1366,436899746289025041),(1367,67627750170644),(1368,75566940623001156505264275),(1369,468427692459999300),(1370,563009334029361220),(1371,77380661434351023514378446),(1372,68725651447876),(1373,454910296977907782),(1374,73753035317191154129543332),(1375,139654017376430),(1376,6641530481409864146996),(1377,66497856775238581375606917),(1378,9335097462319832473764),(1379,887272903971323924),(1380,69825297104947),(1381,4280081520999218651204),(1382,436900846605959197),(1383,4827785482278566801817604606115927),(1384,75566940623001157109170323),(1385,887272904441110610),(1386,5838921766),(1387,9445881522749001547966),(1388,1098995421160382485),(1389,8560320698775009263749),(1390,531472589483565078),(1391,68727664844892),(1392,62870636653085369849487502),(1393,68727262117939),(1394,563013730800410653),(1395,1031445275242373253),(1396,75566940623001156706558099),(1397,50780640244861321185919008),(1398,436896998315434013),(1399,7674566190327676371077),(1400,139102651064477),(1401,4612208489316181753924),(1402,64874877460518),(1403,53332622934045),(1404,1108007568553975958),(1405,936835043887792261),(1406,1135011022027194523),(1407,631423777755100320911433457798),(1408,120960573808661),(1409,8302025743298712887456),(1410,1098996520874180756),(1411,1318974),(1412,8523849815),(1413,4280131071041755045924),(1414,77380587633871627382128813),(1415,117112082825397),(1416,4058752127208035762198),(1417,68726255534148),(1418,562996688168853533),(1419,9408915964908889538722),(1420,9076811512392852299974),(1421,1108009218089869510),(1422,1108003719121903763),(1423,118210789040275),(1424,9003074083391569952837),(1425,454910297112084500),(1426,4353927054535982620710),(1427,572025879938113565),(1428,463926292795432998),(1429,66497856833789775383339156),(1430,8781695141208258961583),(1431,69827377684535),(1432,4538430527368699109446),(1433,9445872500153832251552),(1434,9445746396066401747101),(1435,77380587633871626778149068),(1436,9076838540034976899143),(1437,117111142907997),(1438,468414497984487432),(1439,633901773675283912484691009733),(1440,9076843046387410321479),(1441,463922444504809545),(1442,8818075149170713051206),(1443,8523849820),(1444,14832099453),(1445,8707854109071897624645),(1446,69827377741886),(1447,69827377684542),(1448,9076843046387409870919),(1449,562997787881611284),(1450,126457259827241),(1451,1035944471051493460),(1452,463918595878494230),(1453,9076843046387410083975),(1454,562996688168656916),(1455,51682885672982),(1456,69827176489022),(1457,122604070346814),(1458,69827377815646),(1459,609138439011874827515152629926),(1460,69824827531286),(1461,77380661366797577248817318),(1462,9445872500154369015956),(1463,8781690634858913120422),(1464,118211795779765),(1465,9445800442560800989344),(1466,1013430327111630998),(1467,1148541614467629206),(1468,3837283095438514528273),(1469,59378527240209),(1470,8523825239),(1471,896281203341713490),(1472,8560329696077853819015),(1473,1148541614467727510),(1474,572016533284118576),(1475,9408965512753543889007),(1476,9408965512753543241791),(1477,56631627399206),(1478,1153045214430617760),(1479,1153045214430232671),(1480,9002970490149545255045),(1481,1135007169977704471),(1482,68725987065885),(1483,9445872501804441968788),(1484,69824827285557),(1485,63775365832724),(1486,1040416),(1487,382851052867067933),(1488,959359089606967336),(1489,8486403092793753395252),(1490,77380661434359819607163062),(1491,982960057972650308992139182084),(1492,14942340133497879494722),(1493,1035926878865449012),(1494,17047142463),(1495,4161011729),(1496,70125113953013925757911172),(1497,125356406022196),(1498,139653278580841),(1499,125356540239926),(1500,1144039663100477545),(1501,15302459497),(1502,138553766936681),(1503,16913301621),(1504,8117526758669507674244),(1505,109963377180735),(1506,15302295669),(1507,9408979013657022865618),(1508,824251100920053800),(1509,824257697989820468),(1510,100066028290064),(1511,8275537590727082831315641160974398),(1512,55528894382121),(1513,9003002017000365129797),(1514,68726255165481),(1515,806209208646557718),(1516,14315051745353585434628),(1517,4612172464368527310884),(1518,468427692459982856),(1519,53332018831392),(1520,130307430383781),(1521,46733808017428),(1522,2150190453584585897409895756611588),(1523,9445881522749001416894),(1524,69825498677280),(1525,572022027553513494),(1526,15053020599039849799746),(1527,495453140394049613),(1528,1130538760830238870),(1529,68725181653069),(1530,53332488708128),(1531,335904),(1532,4021858607171692167176),(1533,531458844581347347),(1534,51682885648454),(1535,53332421550112),(1536,522470889196527684),(1537,572010485097168925),(1538,9445881522747390746814),(1539,130307430523052),(1540,495453140528414790),(1541,59380607877161),(1542,3691380768),(1543,1031445275242807497),(1544,69826371133495),(1545,7674777890300112208007),(1546,609136020754357694537387278470),(1547,1148536116574019785),(1548,1139527817807634633),(1549,69822679752751),(1550,4353679326865501896711),(1551,1144034165945630846),(1552,62871559003799854209179781),(1553,995359295028215828),(1554,130299510718544),(1555,172884047579944536523232365190066219761692),(1556,1098999269653364805),(1557,680108418610380838),(1558,4949492320208892266954423460503590),(1559,8523849829),(1560,4612154448320481894436),(1561,53331683303456),(1562,495453140528439366),(1563,1098999269653364757),(1564,604183655986723406334272274580),(1565,68727262240860),(1566,37783285817029995511898167),(1567,572025878662783005),(1568,68727262117947),(1569,9408965508355497582782),(1570,4353900032388126597161),(1571,572024230804594735),(1572,574464933982655877881810051154),(1573,8560329699926614810760),(1574,6375604247),(1575,522476387627212836),(1576,4685941425713019543593),(1577,30239858483222),(1578,4612154448320146350157),(1579,37783211994028203464949828),(1580,126459138875433),(1581,4353900032388126400519),(1582,4353900032388327923744),(1583,4280131071041889673252),(1584,35667149065323536305479753),(1585,35667149065323536439697440),(1586,860252403705200678),(1587,4280131071041889673284),(1588,4280113054993441464356),(1589,77380587498732848476881044),(1590,69826908086366),(1591,8523595835),(1592,95043462333967462457727414593742225031099345015054342),(1593,4021858626415561875526),(1594,1153060607123661005),(1595,9003002018100078477460),(1596,1564704),(1597,9445872513900345000045),(1598,38387748641262869798314016),(1599,563017031416061997),(1600,8523309088),(1601,302093037177446991626880040997),(1602,368672),(1603,108312969494662),(1604,483360),(1605,12080971831),(1606,1026940575633997924),(1607,563013731270107168),(1608,77078319285472674971369662),(1609,5963320608758734235036160794886167),(1610,968391031162069127),(1611,69827377766462),(1612,8264965560934735732821),(1613,74357461157846294518218887),(1614,118207567093831),(1615,9408947493956987895931),(1616,522476387627212868),(1617,572022031244574779),(1618,623995532539951397781544075412),(1619,59380607877137),(1620,65894390187793823386845316),(1621,123314344747336099095494722),(1622,1819512527466602528),(1623,1819512527466668073),(1624,981902380337037398),(1625,968389382095954055),(1626,522468140417458244),(1627,73752887671172173986431108),(1628,1144052852139499615),(1629,981897982156251301),(1630,563003286043754525),(1631,8412697195593711812805),(1632,633901773896676362166604251298),(1633,119688342092277903713206338),(1634,572024230267830327),(1635,3837386691973973729321),(1636,77078245480477032680317118),(1637,1008921229187940551),(1638,9297978721614351212598),(1639,4612154448320481894468),(1640,604181237950603219490953248902),(1641,968391031363379333),(1642,1031445275242807492),(1643,70126110207819738898301060),(1644,42041825443638678169279933591151755396),(1645,609136625549358428175966994566),(1646,35667591764654508688687152),(1647,1044949476249747589),(1648,9002970490152766840979),(1649,131407076245695),(1650,391858251249393671),(1651,7674750867053080666247),(1652,83017289097254),(1653,8191322751502737924134),(1654,999917328266616967),(1655,1040457421293019305),(1656,66498484090639526938181777),(1657,631424986976139917556660486318),(1658,3837359659931050475552),(1659,15089670863666976956420),(1660,531481387455864905),(1661,122060220833975),(1662,53331616145440),(1663,126454307012663),(1664,125354795368503),(1665,8560081976655523119113),(1666,56628540227631),(1667,4353895502396998729735),(1668,4353900032388126875727),(1669,896273505820680260),(1670,1564720),(1671,3837386691974577709063),(1672,140202431144134),(1673,5922750837791199965689772211765252),(1674,3691298838),(1675,1076486768202145926),(1676,1076488417469587590),(1677,122608969900183),(1678,53332488675360),(1679,553999385324347465),(1680,9445746397715132653728),(1681,122604070322238),(1682,1004367593928802374),(1683,1139534415078654100),(1684,563007134804508725),(1685,563007134804648009),(1686,3837377677628094857224),(1687,4990042279903893563866238705385620),(1688,609136020865038158979241525385),(1689,1044961020786016365),(1690,554007631661555734),(1691,1108007568553951415),(1692,125355600715816),(1693,680108421227929682),(1694,53332622778400),(1695,486445940870610961),(1696,7785431311700773118084),(1697,1035950523265114246),(1698,17614238560735380151456110419145769004),(1699,51682885673015),(1700,126457260343401),(1701,3837386685927331012676),(1702,69826236964912),(1703,69825498521632),(1704,53332488675408),(1705,756691059061342248),(1706,53332153073696),(1707,6510272592),(1708,9003074085041173471396),(1709,1108003720128938134),(1710,69825297277007),(1711,1098999269787607236),(1712,9003042553245503996105),(1713,31435871794169839217975337),(1714,35062833733974059618172948),(1715,454914145604149268),(1716,522476937315917860),(1717,34088551882774),(1718,75566940623003906559590578),(1719,563013731605979204),(1720,1098999269653364869),(1721,7932955736241568268438),(1722,8302025743298712903840),(1723,1318967),(1724,1013430876397371487),(1725,1139534415481462938),(1726,990909029500035205),(1727,67103500524395383366008980),(1728,1013429776953188487),(1729,794686),(1730,794679),(1731,5839020087),(1732,423386197889835030),(1733,507945),(1734,1013429776952729733),(1735,3691421718),(1736,10133889077),(1737,1139534415078768836),(1738,9408884439714182586569),(1739,1148557009039925461),(1740,1031445275377049801),(1741,69825498636355),(1742,77380587606841781669765277),(1743,53332622778385),(1744,450577),(1745,544759511306622050728527675525),(1746,1013408883009839156),(1747,69827377815614),(1748,631424986976139917556459077794),(1749,8523218961),(1750,9408852908469007302810),(1751,9445872506202152755387),(1752,1144037465621381325),(1753,1031445275242733716),(1754,522464289576337437),(1755,46732935602205),(1756,1040449725517054102),(1757,138003609215111),(1758,8449545644995674964101),(1759,1564713),(1760,1040413),(1761,122060220711095),(1762,9445872501803636400285),(1763,73752924623204367514050724),(1764,77078097838972647616594086),(1765,463926291520200745),(1766,1031441426750709908),(1767,55528894341140),(1768,9335178530960543547549),(1769,1139534415078768788),(1770,572008835158884401),(1771,9445746397715132317841),(1772,1108003719927685270),(1773,1098995421161300116),(1774,1148544913002610895),(1775,6510329948),(1776,34087612186641),(1777,4612208486565254938669),(1778,16040902799),(1779,563003285574426644),(1780,1013427027905642644),(1781,1108007568553951367),(1782,454910296507981865),(1783,138551150149807),(1784,999917328668999815),(1785,1031445275242733749),(1786,6510067760),(1787,6510010416),(1788,1108003719927357575),(1789,1153045214564941981),(1790,1153045214429700177),(1791,77380661420849021262217422),(1792,73753182900152593737752777),(1793,572025878663061559),(1794,68723168157716),(1795,81921401331762),(1796,1139528917520589001),(1797,633901773084911518938060529812),(1798,69825297104943),(1799,981897982156111924),(1800,3691421716),(1801,1098999269652856979),(1802,1044949476249731241),(1803,3221463057),(1804,122060220784775),(1805,123709488226439),(1806,1108003719927611575),(1807,9003051565391419875492),(1808,507933),(1809,450601),(1810,1153061706366836926),(1811,1148541614467629239),(1812,563007134804705316),(1813,67793203943233542471120168365641449495),(1814,572022029701234710),(1815,3557179412),(1816,8523276336),(1817,69825498677277),(1818,936859236700815493),(1819,60480119447569),(1820,1108007568822427783),(1821,1139534415213011125),(1822,60480119504937),(1823,127008023060627),(1824,1062977070777794597),(1825,531472588476923942),(1826,8560329696078257004680),(1827,6510067741),(1828,7933032307332180639879),(1829,9335097462319832539309),(1830,1031442526463664276),(1831,2150158273189152981948456065581074),(1832,4353927053985890770982),(1833,1099004217455689861),(1834,905311496099233927),(1835,1013428127954018461),(1836,123157449801782),(1837,4990047236500344315685013342699654),(1838,40878466961410820634091620507504132230),(1839,73753035317191154398240964),(1840,8523726942),(1841,14610321265866765189166),(1842,633902378470158529938125463700),(1843,905316444572663956),(1844,555361926702991462843680771187019614527511),(1845,123705863159836),(1846,3691421734),(1847,30239925518358),(1848,34088551882790),(1849,393263),(1850,1139534415213011092),(1851,617050328923709508),(1852,8301940153461960220805),(1853,3557179428),(1854,4280099517803394138117),(1855,9408979023553500029150),(1856,4353895502396998885398),(1857,35667370430758769427931209),(1858,69521499588933697965695072),(1859,35667370430758769629257801),(1860,1144032512986611838),(1861,1144006672785416293),(1862,954862087519248519),(1863,9408839397120100843670),(1864,531472588476825619),(1865,13503584176538181550119),(1866,19949194611137382822494212),(1867,14905446627756328017964),(1868,436899746758762513),(1869,76171071275208273185276037),(1870,139652338819167),(1871,17047142519),(1872,85771571437601),(1873,631419243840446821342454792354),(1874,563003286044188752),(1875,76473782561670216627486877),(1876,57179973738535),(1877,77380661308244735383117984),(1878,2515291169097210980392989583048770),(1879,999917328266281095),(1880,122060220211335),(1881,157908632631880289472034510006674132418596),(1882,1040455223679312073),(1883,631425893006340754539971584148),(1884,4686004479955556556822),(1885,252563344724350999821138575364),(1886,2576128491667288936085707345477676),(1887,8043708269823003770934),(1888,77380587633871626241147053),(1889,53332622811168),(1890,252559716987521837668862312452),(1891,138549807513654),(1892,12876304794493026664514),(1893,1040481),(1894,1144037465621504206),(1895,1144037465621504199),(1896,262463237744553761983627837444),(1897,35667149065323534828748807),(1898,1071983720276615337),(1899,8412679160296561352741),(1900,21763099804354644795244548),(1901,1319590975911280644),(1902,2353007121980682448950228877983750),(1903,262460819745340580137078677510),(1904,495453140125556784),(1905,1008926177124515936),(1906,262470492037476332790507159556),(1907,1819512527265275936),(1908,35667370430758766541873174),(1909,4686004476106796081199),(1910,122060220588179),(1911,8154384229017440518280),(1912,73752334255336415106220165),(1913,17047535735),(1914,8744747577974843482260),(1915,999917325514866823),(1916,4686022498755199959119),(1917,4353854987594686390345),(1918,572004986935435337),(1919,1135026966690889852),(1920,103915929854108),(1921,55528894382125),(1922,8560329705974398263431),(1923,19949194611138482535448580),(1924,9371959419221405409406),(1925,1067476821644779680),(1926,46732801359901),(1927,17614096571487847391846150224063021060),(1928,68725987065941),(1929,120960574890117),(1930,9076870068535266394151),(1931,4612208489316181753876),(1932,9408695262138332397718),(1933,1004372544281559102),(1934,9335047906772287815708),(1935,1035947774888738918),(1936,9076870068535266394247),(1938,123615875171906914477318165),(1939,2150187984958800258232302042628102),(1940,3800484190580187258921),(1941,8043708269822064246824),(1942,3837386668332997222408),(1943,463904850171043881),(1944,53332488618001),(1945,15089914064094907187244),(1946,59243416400319521383055493),(1947,88255606532848564664836100),(1948,2535571103424878000936832075251758),(1949,69822679662614),(1950,8523538487),(1951,9445881521099197178046),(1952,531472588476948518),(1953,36876591452319023966339091),(1954,122604070346807),(1955,2353007121981014503857653066907654),(1956,8523218973),(1957,990909025943101573),(1958,60150036978055297937506438),(1959,67627750170660),(1960,4686004471159463534630),(1961,1139534415213011077),(1962,6510329929),(1963,1450046),(1964,1143993478645817377),(1965,1157563657800638679),(1966,563013731270172708),(1967,468422195707035700),(1968,9372081020260507680928),(1969,1044949476249747601),(1970,2150190453584401461496005454520324),(1971,8707908163813708046500),(1972,8523849822),(1973,14966317181),(1974,1319612968828518444),(1975,563013732344225877),(1976,393233),(1978,97318457409577),(1979,90717494353970),(1980,2251609940426824538008949281472556),(1981,69827377922156),(1982,11073396756),(1983,572010485164728400),(1984,269902968825080357342314709038),(1985,117107921231941),(1986,1035941177416278159),(1987,9003074083391570214949),(1988,810742502202318997),(1989,63775634268196),(1990,531458844850053158),(1991,463926292795170823),(1992,69826908110907),(1993,4686004471161141469263),(1994,69825901084731),(1995,8302034753246343725201),(1996,17613609726801645310645872814238875652),(1998,563013732344258651),(2000,68727262249019),(2002,563006585048834121),(2003,507949),(2004,108307734503444),(2006,436895898468458528),(2007,262470492037476332793191866412),(2009,262474118076930293647676858374),(2010,468426593351049284),(2011,1819524075560099884),(2012,4686004476659773259838)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10fc065830711c1 0x314c1b540cb80ee 0xc2446a443f940a 0x10fa424c59f00ee) (w 0xd0c49982bd1f4e 0x48c2ac85af0a3a 0x1cfc0e78e1e887f 0x32c21f8f5e98a7)) (q (w 0x265c442443f81b2 0x1ddc3e58a0d1e47 0x32c29f807711be 0x212421f8f5f0612) (w 0x3aa4799443f860a 0x2b5449984271f4e 0x17b424885af0686 0x15644778887033e))) (q (q (w 0x14fc2c9854f0aba 0x10fc47280cb0a3a 0x10fc2cf88ee9093 0x1f2c5408e64941b) (w 0x1f2c6d285ee9ccb 0x164c42488f9141a 0x212621f80cb0a7e 0x238c03b8307118d)) (q (w 0x281221fc43f1092 0xa4c14e8849867a 0x3842506c37106da 0x2172799c4271e4a) (w 0x1dca7b9c0f50202 0x326448347738c0e 0x28127cdc59f1933 0xdb415c8247068e)))) (q (q (q (w 0x3ac78682d506e2 0x239c7cd4f9f8316 0x1fcc0e44f9b887e 0x28362ac8a0c9f47) (w 0x1f2c5f38339175d 0x16bc3af8a0d113e 0x67c0d1888910c6 0x1c28e85930312)) (q (w 0x35c6d6801a9f57 0x4d450a84a901a6 0x2447338679082a 0xf041e489011216) (w 0x11c0908503076e 0x12fc27c80df0a46 0x1dcc3f043c98e96 0x1bdc15d802d0f16))) (q (q (w 0xf2427082d905aa 0x12fc2ac85af084e 0x147429f874b0e4e 0x10fc7cd8fab000e) (w 0xf2603b88c90196 0x24443b9c7cb0bdd 0x3eac29f85930792 0x28321e4c0cb1f36)) (q (w 0xe342264a0d831e 0xb4c29184e105b2 0x109c3a58727097e 0x233a169c0070b5e) (w 0xc1c226c8671f2e 0x16bc506855905a6 0x164c29f851d000e 0x10fc7cd8fab00ee))))) (q (q (q (q (w 0x3992169c3c90196 0x237c3e58be706ba 0x37c183875f1146 0x16bc404844509c2) (w 0x1c9c25f83c905a6 0x147429f859300ee 0x3e6c7d580070b96 0xb4e03b8a130196)) (q (w 0x156c00385af1f3d 0x10fc065851d05a6 0x14742d78f3285a7 0x32c2ac82e701b2) (w 0x1bfa1e4c43f05a6 0x1f5c3ba87ff0c52 0x138407680e51e4a 0x140c1a9834d088a))) (q (q (w 0x48c4e0880905e6 0x1dc3a583c90b5e 0x3e6c2e580cb0a3a 0x36415b84bf19ca) (w 0x10fc39382d305ce 0x10fc16982b71b6a 0xc1c48940cb8e4e 0x32c03b88e105a7)) (q (w 0x1dc18488e0869b 0x32c1a6897d0196 0xd3624287be8197 0xd4e4648305118d) (w 0x4400d80170039 0x10fe0918a108793 0x148e0658b5f00ee 0x1f640d3818709c1)))) (q (q (q (w 0x355c08d898d17da 0x13f402880070326 0x2d7c25f874b0e4e 0x32c2918ddf0a82) (w 0x18a60468142830f 0x2d7a3bac3071201 0x24424bec1230196 0x2cc3f448399072)) (q (w 0x152439384bf0772 0x1e2c30381a88fd3 0x1bdc15d802d0166 0x12fc16c82d509c2) (w 0x241a4c6c9850e4e 0x36d646a8a0d860e 0x38da64cc1871931 0x48c64c4f258d6e))) (q (q (w 0x261a64cc0cb16be 0x39923e3c7c719de 0xa6c26e495992b2 0x1c9c25f83b90166) (w 0xdb414e836899df 0x292a14ec18f06e2 0x22144678867033e 0x67c0d188629ccb)) (q (w 0x3ccc73387749e67 0x37c08b829d1cca 0x3b43ec8cef0246 0x2c544c2898d01ca) (w 0x1440038077097e 0xc3458b88d8931b 0xa7c732880f077e 0x1adc37082a9052a)))))) (q (q (q (q (q (w 0x21bc34b8ef506ca 0x22143e5857d033e 0x2c5e45188c911be 0x2a02677c19f1425) (w 0x17f44ea864503ee 0x1d6c2be87370cee 0x2dac14280be9f37 0xcb40b786cb0556)) (q (w 0x124470583251502 0x1d4435808d07f2 0x3e6c553829d1156 0x1f2c2be83bf1216) (w 0x22ac48888891202 0x3ac06f83b700ee 0x3b43eb87e70fb2 0x399c18380e5000e))) (q (q (w 0x45c03b8b1719de 0x1f7c07580df131a 0x1c072805101da 0x25662be8958962f) (w 0x1d2c27e8123162d 0x32640658b5f097e 0xa4c05a4b178a46 0x1e42348473101e)) (q (w 0x6a43f388291b9e 0xb43eb87df0fb2 0x15243f482b905aa 0x2214433811b1e1a) (w 0x137c2228051000e 0x1e639384bf09c2 0x2d60cf80771425 0x1f640d48dcf0799)))) (q (q (q (w 0xaec16a80b3005a 0x62405a8f0d0a92 0x138426f8051000e 0x3caa05ac727097e) (w 0x16fc59981a9802e 0xa4e3e58419119e 0x1b7c37288511555 0xefc1c683ed0fae)) (q (w 0x55c404851b0526 0x1c442886f0d2e 0x111429f8051022e 0x1c9c58b84e109be) (w 0x1dc46f87cb1146 0x12fc3a584fd131a 0x61c29180cb16be 0x12d420741879932))) (q (q (w 0x1fa403c88cf011e 0x46c0c381530316 0xedc00380771192 0x13841c284df00a2) (w 0x13f458b80b50e4e 0x32c5af84bf0e96 0x3afa03cc5231932 0x16e41838187802e)) (q (w 0x1f2c75585ef1666 0x14fc149cec70eea 0x24421e6c4bf09be 0x3e6c48544198f8e) (w 0xc1c44488ab154e 0xf341f583bf0832 0xf3625f84e1076e 0x152415d80b30525))))) (q (q (q (q (w 0x2d403c83cd1e1a 0x1d2c27e898d000e 0x14fc64c80cb16be 0x12fc58b84e109be) (w 0x2c5c5cd87270a46 0x228203cc7270a46 0xa541b740b58aa2 0x25f416940cb8682)) (q (w 0x1e603c807711c2 0x19e449d42938b62 0x48c5b443cd90b6 0x11ce1c68f0e8833) (w 0xf361c183cd1081 0xb92291c24706e1 0x1b043d847c78642 0x214600080ee8fd3))) (q (q (w 0xf04281804907e9 0x21be3798b608783 0x202249dc44107f1 0x25f61e284790ede) (w 0x1e43a58a3b1ebd 0x2aae12582d69477 0x3cda58bcfb713e9 0x1e2c16a824b005a)) (q (w 0x2dae36086e096d3 0x39407687d90535 0x2da264cc4e109ba 0x1da426d829b0fee) (w 0x1444f184711932 0x1c9c3a5800709fa 0x1dc5af8b47097e 0x2da61498a3b00f2)))) (q (q (q (w 0x24ee5e780751275 0x399c480834b053a 0x1f643f0819f0fce 0x3b402888890fae) (w 0x13f406f80e501d6 0x12fc5af811709c2 0x1e403b874b0e4e 0xc1c00382931476)) (q (w 0x2d7c2b184e09933 0x12fc1838c99120e 0x158e1498a3b0e4e 0x3b402887e11c55) (w 0x2d7c27084fd01ca 0x1d2c39384bf000e 0x32661498a3b00f2 0x309e6e0834b184d))) (q (q (w 0x13f403c844506ea 0x355c14984bf0e96 0x12fc3a584fd07da 0x3b2c40443ed8526) (w 0x33be1e2844506ea 0x33be67784251e4d 0x38ae5b483ed0ac5 0x1a440f888011051)) (q (w 0x28bc11e85f90a92 0x242c48483c512fa 0x14420986790cf6 0x172c5af84fd076e) (w 0x1e403b874b097e 0xdd41c28b690526 0x24040488563088a 0x33ba11ec3071c56))))))) (q (q (q (q (q (q (w 0x15442a0844506ea 0x2d7c27e897d80a2 0x12fc715823d120e 0x2da414980790e96) (w 0x14a211ec3070ac6 0x11cc5e786f70306 0x13741c38efd18e2 0x13f402881a701ca)) (q (w 0x12fc39384df0e96 0x158e3ec829c8a53 0x241a5b4c19f1ccd 0x14a44808b691bbe) (w 0x45c06f80eb1112 0xa4c03c8b5f138a 0x28ec11e8307000e 0xa743f3893a847b))) (q (q (w 0x69c3ec87d70696 0xfb427080e501da 0x28ec03c8727131a 0x1d2c27e80511196) (w 0x1dc11e8b5f097e 0x158c73243ed8526 0x2e7c06f80e501da 0x45c465872709c2)) (q (w 0x158c2228c268ac7 0x232c51d8079131a 0x12fc3a584fd00a2 0xfb42e5829316be) (w 0x39921f6c23d00ee 0x3b43ec8529053a 0x137c06f80e501d6 0x28ec03c872707da)))) (q (q (q (w 0x13f402881171196 0x8f45af84bf0e96 0x2ca14ec29300ee 0x136c2a087270a42) (w 0x1e42a78c9912fa 0x2d7c3a584fd1196 0x12fc14e88d50526 0x2ce03b823d1476)) (q (w 0x17642ea81a71cd1 0x235405984dd09be 0x28ec03c8727053a 0x1d2c27e80511196) (w 0x1dc11e8b5f097e 0x11041f940b38526 0x28ec5cc8078847b 0xc2447a40798166))) (q (q (w 0x2ce03c807711b6 0x12fc37f82b71431 0x1a2c346874b0e4e 0x1de059807700f2) (w 0x190203cce5b0c89 0xd7466040b3957e 0xa7674d861c8527 0x2b121f6c4451011)) (q (w 0x66c5564441839a 0x14a62cf8dde8a43 0x2cc22b1c3851571 0x17242f5493b8d72) (w 0x1e7c214842d08aa 0x14c75d497d966e 0x1af40f6862c931b 0x28ee34f8f38938b))))) (q (q (q (q (w 0x6a556c1a310d1 0x13725cfc56b0af6 0x1bcc7594bcf8e5a 0x31c61548868984f) (w 0x3266372846d0dc1 0x2a02677c3b114d5 0x1d6c73f4e2b850e 0xf5400b4e5b8d92)) (q (w 0x15a42bc8e0e9ccb 0x3aae1a487e89cd3 0xfa25b5c29516d5 0x3aee209841708f6) (w 0x191a75fc6b70565 0xe146994efd877e 0x7441d2861c9a67 0x7441d28e9b0cf6))) (q (q (w 0x3c3e0168be29d37 0x268c179846f1319 0x103a4c6c4bf0a06 0x151c5024f2b890e) (w 0x25cc2ea4f378ab2 0x3ce60e18a0492e7 0x3afa7afc1ef1da1 0x19ec2834ebf876e)) (q (w 0xab415582428a0f 0x3db67b681c88557 0xfb627083ed09bd 0x34fa7cdc49107e5) (w 0xcec74b4d3f8552 0x15f454089d49d2f 0x3eae1a58a2e9f3f 0x20227d8c07507f1)))) (q (q (q (w 0x1d444cc4fbb8936 0x3ef636b89d09333 0x2f9a7dfc6fb0c55 0x3f063bb87c10912) (w 0x264410b88010521 0x11ce1ba84728523 0x3a0a7e1c15b124d 0x95c0ec4e838eaa)) (q (w 0x1b0435f8c269f8b 0x309e0fa87b50f66 0x1cdc30c89db0c3d 0x3f1e032864493b7) (w 0x137c4b981a71045 0x25ce393874b097e 0x3f2646a866912d9 0x233a69cc66f1a71))) (q (q (w 0x19bc4424fcb8cde 0xe147be861e9f9b 0x23627e8ca091f9f 0x3a2c4c04fd38cde) (w 0x3f5633788e09d17 0x25b27ebc66f1145 0x1b2c3204fd98cc2 0x3f7633788c69fb7)) (q (w 0x3f7e1d281d11c3d 0x351e27c8e9d1a8d 0x191274ec66f11b5 0x1bcc23c40b38166) (w 0x4400b88409fc3 0x19544bc4fe38036 0x90c0b78fda9fcb 0xe7453b4fdb8eb6)))))) (q (q (q (q (q (w 0x194e3298c5e94ef 0x317e54282570c35 0x3f9e3bc85710f4d 0x5aa7f4c1e11d7d) (w 0x1b2c5404feb84c2 0x2b5a7f6c32d06ca 0x2dcc59b4fef8da6 0x9ec1574b738f3e)) (q (w 0x1e7a157c0c10172 0x2a127f8c6ab0b0a 0x249a7f9c79f0e26 0x110c4264ff58692) (w 0x3fe622a8b369fef 0x3fba7fdc1a1017d 0xc541974fc19f82 0x1ddc4ea8ec11fdf))) (q (q (w 0x3fe67fc879e9ffb 0x1f7a7ffc6971815 0x3fdc71e5001871a 0x40161f88e3ca007) (w 0xda2803c6cb1659 0x102e1a183470816 0x11927bcc6bb1ef1 0xe742c284b10132)) (q (w 0x6e416b50098d56 0x2b0e0808ac2a017 0xc7c06d853909ad 0x85206dc2c914d2) (w 0x67c4ac44d780de 0x3a3e2e08e8e92b3 0x3672510c7611441 0x1d647484d9d8e7e)))) (q (q (q (w 0x2a363918a8c9d23 0x3e5a116c66f0459 0x1d4c5f5500d8346 0x3fc639b8ff097d7) (w 0x3a52533c37914cd 0x1ccc73e4e95800e 0x3a1e3aa8e869cfb 0x3cb21cbc375072d)) (q (w 0x1d7c6d44f2d8cba 0x358e3358d629b53 0x3c1a76cc0071db1 0x1d5c3024f07800e) (w 0x403e397878a8c0b 0x2712808c72f0f25 0x22c74d49c58eae 0x35be3968d6e8117))) (q (q (w 0x33426f1c72f1bc5 0x1cb45544cd18e82 0x2b963978ae49553 0x3baa1bac37514e1) (w 0x1d4c7a84a718ea6 0x3bae1bb8f269d37 0x3e0251dc6871475 0x1a247bc4f278d0e)) (q (w 0x3e06391878c9ef3 0xc3a809c7310c19 0x1d1c75c430f8e62 0xbae1bb82eaa02b) (w 0x31227c9c46b1f25 0x313c7594c49827a 0x21b63ab886c9d67 0x37124c6cd871319))))) (q (q (q (q (w 0x19447434d879b3a 0x1d463a88f929b3b 0x2c8a4c6c7591319 0x11ec31f4b238716) (w 0x3a1e0388ee49b8b 0x16c47d54f938936 0x1de42b4897ca02f 0x406622c879e92fb)) (q (w 0x1c5e38587170605 0x4280dc07f0829 0xfd280ec4af0952 0x3e4e33883f31f26) (w 0x1b1a80fc6590421 0x2d443da46c790ae 0x192468d8da890af 0x7f436586750606))) (q (q (w 0x17f406d8243200e 0x50a06dca1d0ebe 0x3ac4444b518102 0x408e0758898a043) (w 0x409614f82951021 0x233a813c2c901b5 0x193c46c5029923e 0x36a62ccc5911ae)) (q (w 0x1ddc7eb90070646 0x392c161873b1faa 0x34e432a8fd30bfa 0x19bc46a40db8c96) (w 0x40a433388d68587 0x19b47e54e4b923e 0x12fc2128a749f97 0x15342a08eea884b)))) (q (q (q (w 0x12fc280805112e6 0x167453a84250e96 0x3fa43da4425897e 0x167453a89739d36) (w 0xfec22883b094eb 0x409e81382429fd3 0x2b1430c8fe71975 0x1cdc54090270d5a)) (q (w 0x2b1680387770bfa 0x16e42b48ffd17cd 0xb0c3e5866f0352 0x36545628fcd15da) (w 0x29dc7eb84d909f2 0x1cdc3258fcb0bfa 0x19547e987631a72 0x1092562c0771fba))) (q (q (w 0x10963a5859d18da 0x1dc32580eb1fa1 0x3f4633788c895db 0xedc32281e115a9) (w 0x48c03b864b1116 0x3f547fec75b1fcf 0x34e432a8fd30bfa 0xd1453a50279fa2)) (q (w 0x2b144738fd094eb 0x1092562c0771fba 0x215c27e4425800e 0x1d8c42bc34b0b62) (w 0x1d2c3259029897e 0x3f4c2fe8ac51faa 0x40ae03b8d390caa 0x40ac816c4191fa1)))))))) (q (q (q (q (q (q (q (w 0x2b1603b8ac51faa 0x409a7eac3db06fd 0x13e426c8ac501b6 0x17f481440db80ee) (w 0x192c69c86551fa6 0x40b43a580db00ee 0x262206dc07701b6 0x23ca562c9810c9e)) (q (w 0x23ba813c8f10c9e 0x14a253ac8e314ea 0x189c27e50298a7e 0x22ec32788bc8c4f) (w 0x3f963308fe4a057 0x2eca816c30701b5 0x40b4817cbb711ce 0x198444b503180ee))) (q (q (w 0x36c1849030a067 0x40d632a88f2a063 0x61c42c84d51561 0x1d6c6ca8fdb0a0e) (w 0x3f7c53b89130eee 0x22ac3368901084a 0x17f422086250e6e 0x1dc325903101b6)) (q (w 0x10961158edc830f 0x61e8168439030d 0x217c1668ad10035 0x3f7c53b8d950a0e) (w 0x23a43bb875b1fb6 0x229c53a866d11f6 0x11048168737097e 0x192c81880db0bfa)))) (q (q (q (w 0x239c48342cd80ee 0x61e81682cd030e 0xb3681a88e71339 0x61e03b902d030e) (w 0x28241c28f7d1c3d 0x29d6818873701b6 0x244c5b481171c59 0x12fc47388891202)) (q (w 0x2bb406d874b030e 0x40c42fe8737205a 0x1dc3368a7501be 0x3f6c11d8f9e94eb) (w 0x1d6c7f388ab1112 0x61c39b8aed14ea 0x36c2fe8441205a 0x61e03b864b2062))) (q (q (w 0x238c20c8ffd11f5 0x40b481885fd030e 0x106608b8bea830f 0x40b403b81870599) (w 0x61c18480da830f 0x61e32a894481b7 0x373c16a81c51245 0xfc6934a758e66)) (q (w 0x19d41d08a5713b6 0xb041484ab18bfa 0x2b4601f84ee8523 0xb52576c3ad15b6) (w 0x2c344e1420f841e 0x2232586c7390eee 0x6f44c8488d8cd2 0x25408781729323))))) (q (q (q (q (w 0x15a42bc842296d3 0x17f433a8a569b9f 0x1aac1d386209c3f 0x16c469a4fdb8e72) (w 0x1d8c72e4d3596fa 0xa7c7db4e5d83f2 0x17f40e88ada9fcf 0x15d42be88909ffb)) (q (w 0xdb47f38370a05b 0x39f41c78a0a9fcf 0xb241814a0b838a 0x127c6ab5031943a) (w 0x148e29182d4a06f 0xfd216dc73305b5 0x36341d95039876e 0x40ee228847b0972))) (q (q (w 0x26f281ec66d0dbd 0x1ce450784ef167e 0xa8c10b49bd8b06 0x5c00d837c941f) (w 0x2cfe1d683a70876 0x32fc00d838109e9 0x32fe21d80170022 0x6a5a0cb410a05)) (q (w 0x15fc707503f946a 0xc5c19750418ada 0xf401b80b8a087 0x3b12823c3b3208b) (w 0x4941529049852a 0x412e5f58e3114fe 0x1c3e987eb01e1 0x1f640908ba6a09b)))) (q (q (q (w 0x27ee0c489faa09f 0x17d434b84911815 0x3fd41b550518f3e 0x22147fac2a502b6) (w 0x226c0238729060e 0x414e00388a1003a 0xce44138bc91935 0x62c1b8836d054a)) (q (w 0x1d8c39482d9056a 0xc1c08480f901be 0x42407c80df20a6 0x2ac441f4c9b820a) (w 0x414e4138841037e 0x80418183391c41 0x2bbc24585eca0ab 0xf41d68d8d197e))) (q (q (w 0x13c426684ef0752 0x74495881695df 0x21944318f3315de 0xfac4418307110a) (w 0x13bc1c284f1099e 0x211c7fa8826a0af 0x17b241ac4cf106a 0x19242488b3f0912)) (q (w 0x2d6c02e83f90d06 0x4ac100814300da 0x13bc1c283eb0ec6 0x416601e89b49feb) (w 0x201482680c51a69 0x20d44238827054a 0x1ca47e583c11fea 0xfac3a5800701b6)))))) (q (q (q (q (q (w 0xc1c1c28719097a 0x133482b819f20b2 0x13bc39c84f1099e 0x370442343c18aea) (w 0x45c17c8b40906b 0x219a17cc7630286 0xdc45a0c2a50552 0xbe282bc1890346)) (q (w 0x20d41d680370d06 0x1d2c7e590571fea 0xc1c26684bd09de 0xf041f58719099e) (w 0xbe639c857509e2 0x25dc183862311a9 0xf2217ccc9b05f2 0x804324806b091a))) (q (q (w 0x7403f83db0736 0x209a1e0c763111e 0x2a02210d0530842 0x3a9c10086490d9a) (w 0x1743418611167e 0x1ce400a8e5516b6 0x1082829c19f0ec6 0x1b4829837d1fae)) (q (w 0x349c1e0819f0286 0x133426787190e2a 0x288c44743c19ba6 0x15d41e08f13006e) (w 0x34d442343c19a4e 0x3c4c69a894c8843 0x108608b812b0842 0x15d43a583070782)))) (q (q (q (w 0x326c17c8dd3099e 0x1d8c82a88348783 0x50a41ac4cf0e3a 0xc1c41a803720ae) (w 0x349c2ba874b0842 0x1aa210cdd3099e 0x10841e04835891a 0x26f21e0c2f91936)) (q (w 0x2252210c5831b66 0x250421089bd9b82 0xbe41e089770f9e 0x20d432442f99936) (w 0x42442e43c187c2 0xa947a4442181f2 0x31c66388f48906b 0x27dc1838835118d))) (q (q (w 0x215a41ac8fb01b6 0x246c1d683070d06 0x12f4453876310be 0x349c6e984cf0e32) (w 0x39547fa88e89937 0x19bc152836f0312 0xc0c50883070672 0x1c642668c9b0402)) (q (w 0x1d2c41a8dd30e3a 0x15d447d876305ce 0x38b241ac2f911de 0x45c5e58d71097a) (w 0x23ec4778575106a 0xbe63a5873905f2 0x222241ace1110b1 0x34d679e8c9b9b82))))) (q (q (q (q (w 0x41469a8e111225 0x2e644234e2d81be 0x2ebc5e64e5590b2 0x6240d1819f175a) (w 0xdb25e6c0870286 0x1f40a18189175a 0x374c2678bcd1caa 0x2f3617c830b1c5a)) (q (w 0x2eb469a89c11225 0x3cf44714d35833e 0xbe45e68e5591f6 0x133c27c8134979b) (w 0x5a09ace2d1ba6 0x17b27fac45108fe 0x3fd428085931a6a 0x4d403380650c92))) (q (q (w 0x1c3c25e8719099a 0x1d2c7168dd31a4e 0x2f3408b857505f2 0x412a09ac2f91caa) (w 0x1ca470882d70052 0x2f365f5811d056e 0x241a092c1251839 0x4d447789771732)) (q (w 0x2c2c5e8413585f2 0x37c5e942f9837e 0x2c2e39c8a43122e 0x6fc48b8b0105a9) (w 0x23544b68fc91603 0x30761d98d9297a7 0x2574183862311a1 0x240a69ac0db026a)))) (q (q (q (w 0x4d44ae8d351e7a 0x1a5c5904d3581b6 0xb5415d83949643 0x15b426684ec872b) (w 0xadc7404e2d8e72 0xb6425e8c369cab 0x1c7a740c9bb0a02 0x6cc0da843b099a)) (q (w 0x8c411a835e9f93 0x2cdc22d84eea097 0x414e3bb87391386 0x13d282ac71509d9) (w 0x232282cc6211f12 0xe3c306505b91ce 0x15fc77141c18382 0x35c460e460d8ada))) (q (q (w 0x414a60ec5750e72 0x364a82ec5750216 0x1dec821505f8702 0x27542668dad13a6) (w 0x3fba821c7390aea 0x11fc71289b313a6 0x16fc5c685eb033e 0x41861f086489c4b)) (q (w 0x2c420ffc6cd03fe 0x19b40c346cd8d6e 0x418e09f85f4830f 0x3072832c47f0c7d) (w 0x2ec4334c1d8e2a 0x3fe463a8c1ca0cf 0xe0260ec5750e72 0x3c047e050698876))))))) (q (q (q (q (q (q (w 0x275458681671fde 0x396a835c5750e72 0x1bf45ac4e5b8b7e 0x108a836c1231266) (w 0x177a837c79f0d56 0x41c624c85558aaa 0x3502839c8251dcd 0x3c4c2788143099e)) (q (w 0x194c105882ca0eb 0x1d2c63e482d8e4a 0x160c0c5889498fb 0x2bde29f8af6a0ef) (w 0x20b283cc18d110d 0x26ea416cd4d0d72 0x2dfc207507b82f6 0x2dfe60c808f097a))) (q (q (w 0x270c4678b3708b6 0x238469e8b410eee 0x12441b8874b0e72 0x3a5c464507d8bba) (w 0x1f0c21e875f104a 0x164c2cd8595166e 0x238483e829f0eee 0x1ce415288cb11b6)) (q (w 0x41f61b6833906e2 0x41fe24b85451091 0x40a6814819320f9 0x3f9c36d8a971049) (w 0x17747618c7d06e2 0x16743a58c6d1b36 0x13f2636d0290326 0x41321bbc37706f2)))) (q (q (q (w 0xadc09281e91d22 0x7a470887f90e96 0x1fe682a87a2824b 0x31ea63ec04b1db1) (w 0x12f469d4d9b8ece 0x11e437a89989a77 0x3f9e15386e49333 0x5a3fcc7390ff1)) (q (w 0xf540d4502983fe 0x2dfc7168827081e 0xe843c88f13011e 0x1774467853f0922) (w 0x167c3a58d3d0bb2 0x2fdc63683711682 0x27a446a4b7f8326 0x241a82acb7f18db))) (q (q (w 0x3cfc1b2896f024a 0xdac37083390d6e 0x415444a8d8711de 0x36c4e18b0d0d2e) (w 0xa943bb82c31172 0x41dc5bf88d512ee 0x2dfc46a82a506e2 0x11e46cd8d4c824b)) (q (w 0x1a041d090589387 0x1e7c7f987130e2a 0x1ce43128d4d0d2e 0x39c0f587e09b37) (w 0x6e40ad821101c2 0x1b8c2218427109a 0x3fce35c8d4d152e 0x41de3c189c30b5a))))) (q (q (q (q (w 0x2c2c17c871518f5 0x366c4b74b0b8e72 0x1ca4585896d026a 0x22546c3832d11de) (w 0x4943d582c320aa 0xb0e5bf88d5054a 0x25ba585cc6d1129 0x160c5854c7b826a)) (q (w 0x72a161cb7f0586 0x202c10887f70046 0x2c2e35e81e91e5a 0x3aca83ec997120d) (w 0x1ae42fc81e5152e 0x3ba635c8ee883cb 0x1eac34b8d4d18f5 0x49646a82a5024a))) (q (q (w 0x1e9263dc3451b15 0x22542c18d87024a 0x4961618b7f20aa 0x3b0c2ec907f0bb9) (w 0x167c0cc88db1196 0xdc41b68295053e 0xa7c74b42c38332 0x15525bfc37106da)) (q (w 0x45c7404555893a 0x1d2c69e88cf20ea 0x64c392859f1146 0x4140ce8eb7118e) (w 0x219c16188850b06 0x172c09287cf1152 0x413a161c73911ae 0x159208dcba70236)))) (q (q (q (w 0x34ec83a45659d92 0xe5448b4ba789e2 0x2f721cac1bf17a2 0x274248bc071071e) (w 0x2e9a1e2c6bb078a 0x174c5fb4ba7833a 0xb0e1618d570a52 0xe846f98f1313b5)) (q (w 0x276e732840e8ba7 0x1a0269dc10509dd 0x6dc310861d0bfa 0x1b9410b83850d2e) (w 0xfac153807316f2 0x12f461483f496f3 0x6a2614cb43077e 0x34f26c3c4b10956))) (q (q (w 0x324c27f4e658b3e 0x3a065a183bf0df2 0x15162ca85450bb1 0x16567328bf7119d) (w 0x23c03f84a510c1 0x12f427e83b7081e 0x14fc2488f131ac2 0xe843a585d90bba)) (q (w 0xa3c4934ec98f22 0x3b22291c3710a46 0xb0c39c85950b3e 0x39c50542c38326) (w 0x282e35c8a968b2b 0x2dfa764c0f9108d 0x2864502504f904a 0x99c19e8497053e)))))) (q (q (q (q (q (w 0x1c104837106da 0x41fe1048a10a0ab 0x10e4761854520a9 0x21ea2a2c2c30bba) (w 0x22fc44d8947174e 0x284c0ce886a90f7 0x1dd40488143060e 0x15942628501022e)) (q (w 0x14fc003820910f6 0x15940828a128acb 0x8243a58497094a 0x15142ec8ec30bba) (w 0x36c3c184391a7a 0xb0e0c982c30e72 0xe84048867b082d 0x47608e86848a8b))) (q (q (w 0x3eca2b2c04b0fb1 0x35ac17983410676 0x1a1c34486de8d0b 0xfcc01283988eeb) (w 0x167c161487b87ee 0x226e2558e448587 0x413a5d3c71914ed 0x309430c45558aaa)) (q (w 0x391633d8a56984b 0x1e441d08fd50825 0x25327eacffd0122 0x19b448050558cda) (w 0x11542288618a103 0x387c0d78fd4a107 0x5c5d38c189fab 0x38b4209847b07d2)))) (q (q (q (w 0xe8439c80910a8a 0x421632a8898974f 0x421e7f28ba7030d 0x421a844c66d111d) (w 0x441c050878c96 0x262432d894ca117 0x2df42d88d1ea11b 0x5ec0c089ac96fb)) (q (w 0xa9468fc37106d6 0x23544a082c312de 0xd9482d508f8586 0x367447086b7161a) (w 0x233c46388d71dfa 0xd9684785751146 0x30742fa818917ed 0xd9684783650aea))) (q (q (w 0xd9460ec10b172d 0x410c0d44365a11e 0x275458686ab1c4a 0x2c362ba87391b2e) (w 0x23844cc858f171d 0x41422c7c575161a 0x2c361528777149a 0x17d48288c7501d1)) (q (w 0x3a62ba8739171a 0x9147fb4b8fa0ae 0x353471e8a9718eb 0x2e3c35c84771b36) (w 0x1ce43c182a5161a 0x1c2c786010aea 0x2a5c2d68c74971f 0x270c6cd8d4d1c7a))))) (q (q (q (q (w 0xa94586894d0d72 0x1e0c0038b8f119e 0x18042ba8fcb0e72 0x3a25c7c365211e) (w 0x15d439c8b0d149a 0x29342f840e9854a 0x266471e85930922 0x163c15280e90d72)) (q (w 0x624530458f8aea 0x2cfc7128b8d129a 0x2db469384cd0652 0xa942ba810b13a6) (w 0xd945c7858f119e 0x2382194d08f1f96 0xb6a1b2c8d70c8e 0x1a746938f6501be))) (q (q (w 0x372c0e08653070a 0x23ec54585f9037e 0x8b45be80071302 0x1f2c1df8365178a) (w 0x7068478fcb0652 0xf140f286b91f21 0x25341528a89037e 0x233c48a88e91286)) (q (w 0x3f2c3a58bc50382 0x70684783290f96 0x7044c08f2906f5 0xca43e583bf06ca) (w 0xc1448441e5a11e 0xd940f284fb1dfa 0xca43e58fcb077e 0xbaa0e0c1c1211e)))) (q (q (q (w 0x18b454b81e59f22 0x20b434e869b0c8e 0x250c4a685f90d72 0x1d2c0e088cf128e) (w 0x423c19487cb1f96 0x1b8c22188128383 0x7c414f87ff1a9a 0xcfc1a483451dbe)) (q (w 0x2a5c379804f16c2 0x1ae47418b110c62 0x232c46d88e108ee 0x2d0a175c3bf0e96) (w 0x1be424881a31af2 0x38dc7418e3d1102 0x186438c8d9286cb 0x302c1f98697070a))) (q (q (w 0x316c743437b8e72 0x30a437c84c5098e 0x17b42c98b43135a 0x126c25188810346) (w 0xd9435d837b0922 0xefc2ba874b0e72 0xdee0d185ec86cb 0xd96003822d06c9)) (q (w 0xd921e2c10907bd 0x1f2c7e582eb16fa 0xdc4057821685d7 0x2134419824b094e) (w 0x38f422187511026 0x1ae41528a971a9a 0x233c48a8947129a 0x1f2c0e0860105d6))))))))) (q (q (q (q (q (q (q (q (w 0x3f2c16187830652 0x3a2057d08f0d02 0x236431189890f96 0x2be7e5908f015e) (w 0x3fe4387906b0be9 0x1f2c5e3905320ba 0x3a62ba87390eee 0x2354074901711c1)) (q (w 0xce451741c18586 0x164c3e5830311c2 0x17d403380691192 0x415c2078e110bda) (w 0xe0406f8d8100fe 0x38b4463870f0e3a 0x37cc6078db30f22 0x228c78981c10742))) (q (q (w 0x2bc16188d50aea 0x8c3ec8e628383 0xe14748821118ce 0x7a479689c50622) (w 0x241c74284ef097a 0x23bc182810b13a6 0x3e3c2fc892117a6 0xa943a586550e4a)) (q (w 0xbae161896d0382 0x372c32984470729 0x6547734311837e 0x8440118ed90fbe) (w 0x241c0f48f2d1d22 0x225418888ef060a 0x3e3c15282eb0b06 0xfac06d896d0e4a)))) (q (q (q (w 0x7044b889210caa 0x34220cac2c3015e 0x3fcc37185ad1fc2 0x1a42175c6b90e96) (w 0xdac7e183118df6 0x1ca4194c2a505b2 0x23bc06f804706cb 0x3c4c6f98db310ba)) (q (w 0xb0c4b889210e96 0x27a444a43958f22 0x6541ca85830b1f 0xb0c0e08655015e) (w 0xe566c0901a832b 0x25f4323885f076e 0x3c4c60e89ff01f2 0x15d439c80db09f2))) (q (q (w 0x1ce45218b0d172e 0x17c62ba8b9701be 0x23c44c09077112d 0x25ec60e80e9020a) (w 0x1ce45cb82a50be2 0x1c33f85750caa 0x17c605781c1032a 0x104c2548d8107d1)) (q (w 0xe140368e2d082e 0x194e0df8dcb042e 0x2a5c34e869b03c9 0x2eac6a68647164a) (w 0x8b4152874b11f6 0xc145d6836a83cb 0x194c0f282a50f96 0x1f2c32a80af09f2))))) (q (q (q (q (w 0x7960e082a5032a 0x34ec484892b20e9 0x225c27d8105033e 0x25ec45d82a505d6) (w 0xf5464642eb9e26 0x13346c0839b2036 0x42c4e98bc11a4e 0x260478982eb11e2)) (q (w 0x17c43e581e51176 0x195439c8783000e 0x2bc0ca85750382 0x37f437141e58cfe) (w 0x1032175c6b91386 0x414227dc41700ba 0x15d439c82d120d6 0x37cc7128e0e8be3))) (q (q (w 0x1c3c7168db30be2 0x1aac1d087f904be 0x303c38a87390f3e 0x415c2fa45f18aea) (w 0xa9417585f11e12 0x7041d08e2d0caa 0x6542ba80af0e72 0xc4449342eb83ca)) (q (w 0x211c023836b05b2 0xc460ad80071e26 0x18843d382571f11 0x8b41888d4d0d2e) (w 0x195439c82d10e52 0xc4615280df0742 0x1aac7ed8fc50f4d 0x360420783d5002e)))) (q (q (q (w 0x3c4c6f9885f00fe 0x1c541d08e2d0e72 0x15d460784cf0e32 0x36cc3a583110be3) (w 0x303c26787190e2a 0x79417587cb0aea 0x65605781c1032a 0x360480d83d51e3d)) (q (w 0x349c48d84cd0736 0x23ca0e0c8bd1ba6 0x70406f8a430216 0x79602d83028383) (w 0x2bc33f81c112f1 0xb0c0ca896f11b2 0x34ec24088988383 0x70415285750742))) (q (q (w 0x2bc0ca896f11b2 0xc2447740af8586 0xb0c05788e7032b 0x7041618a0c8383) (w 0xc2447d41c1815e 0x3a44738f3d05d7 0xb4a188c1c1015e 0xc440e080af01d2)) (q (w 0x70614f8d4c81d3 0x3e5a188d01701d1 0x19ec5d346538342 0x61436687c88d23) (w 0xda44008e810b26 0xefc3a58d1f053e 0xd0c483875f0672 0x1ddc16189710412)))))) (q (q (q (q (q (w 0x6144e08a0c830b 0x13e44bb86911282 0x61605783110586 0x38948218b3f1a4d) (w 0x15d439c89d50f96 0x417a366cd970d5a 0x42400b8b3f0876 0x1b34712904301f2)) (q (w 0x15d439c89d50f96 0x1b366cb86ad0d56 0x2bc188834305a6 0x27041694751830a) (w 0xc440c287510d9a 0x2bc27c9087015e 0x1a8c6a64185a02e 0x3b7c3ff829f1026))) (q (q (w 0x2c44318804f03e2 0x2a5c3a583bf08ee 0x7c61a4833f0d72 0x65219fc86f1d05) (w 0x65616180af030a 0xd1419fc6b9067d 0x1d4618488e88d47 0x1ae4741868b03e1)) (q (w 0xbac3a886a3067e 0x1c10486910d9a 0x65427c9087030a 0x10920c2c0af0622) (w 0x2aac6a641958572 0xc1c48541f1853e 0x3a40578f3d05d7 0xc2447940e9830a)))) (q (q (q (w 0x24a45e682ea8623 0xb0c4b786cd1312 0xc440c280af01d2 0x242a057c185015e) (w 0x1c6c66d40e9932e 0x388c46a41858e22 0x1a7420542eb8586 0x12c4b882f906d6)) (q (w 0x2a2c15281bf042e 0xc1447742f992da 0x1894175890705f2 0x2354057896d0e4a) (w 0x239c47742eb8586 0xb0c1758a0d0586 0xbe418482ea85f3 0x2e5a175c2c31fb2))) (q (q (w 0x1ddc3e58ff920c6 0x15d41618739026a 0xdaa17cc2eb015e 0x388c47043118692) (w 0xbac17c8c1d0f96 0x120c58385ec867f 0xea466d8cbf2076 0x1c64387810b0016)) (q (w 0xd1434189d3099a 0x164c4b984fc8817 0x1d2c1b681890bda 0x102c1d98451068a) (w 0xc140578739067e 0x274c25e810b1a4e 0x1a0c17582f90aea 0xcfc42b8912867f))))) (q (q (q (q (w 0x1d2c60e86830f96 0x12f43878305015e 0xbe42ba89d30e32 0xf6c1ca433f85d6) (w 0x336c1e98fc8872b 0x1c5438783951782 0x3c4c4e984cd0e32 0x1e9c5f082e4872b)) (q (w 0x246c81483228817 0xdc40c485ec884b 0x3f2432482a50912 0x102c21281b11146) (w 0xe6c1ca83fd080e 0x1c7438c84cd067e 0xc14693870f0e2a 0x2bc39c810b13a6))) (q (q (w 0xbae17582f90aea 0xbae175830905f1 0x31b217cc79b18bd 0x8041bf433f8586) (w 0x190431f819d1586 0x1b845bd86b710ea 0x17f417c87a70d2e 0xe5646a86731172)) (q (w 0x7f40c0817b085d 0x2a04192837106d6 0x3148264325865a 0x164c567885c880f) (w 0x1c743e4819d1586 0x287427a86b710ea 0x1ab430886e116f6 0xb0c45c87a70d2e)))) (q (q (q (w 0x1d6c17585fd15d2 0xc943bb8739015e 0x22e419f8895072a 0xa94473890715d2) (w 0x235433988ef024a 0x1ce43ad82eb0bfa 0x2bc16181350eee 0x160c2408894864b)) (q (w 0x41419f8894872b 0x23541528395064a 0x185c17243258586 0x30321cac7a7067f) (w 0x2354152840b8316 0x2ea442a44258586 0xd0c56a8d891d26 0x1b8424d84950246))) (q (q (w 0x1ddc6e886970dca 0xcac3e782a50f56 0x24843128425112a 0x396446a867312e2) (w 0x2bc0928941064a 0x239c50643258586 0xc9418482c311de 0x10961d68620864b)) (q (w 0x2bc16186cd0269 0x7fc191413585d6 0x38c445542c386fa 0x228c46282a5060a) (w 0xeb459f83950586 0x1c5438e84cf099a 0x274c3668d270e1e 0x15d42fe87390216))))))) (q (q (q (q (q (q (w 0xe560eb84248587 0xbac05782c30269 0x4d419242c3864a 0x49209ac2c30612) (w 0x2ac4092c5d30f32 0x17f439c83a10c32 0xbac05786751faa 0x17c409242c3826a)) (q (w 0x17f439c83a10c32 0xbac05786751faa 0x2be16182d1026a 0x2f746058607042d) (w 0x309a092c49f054a 0xd144644135944a 0x71416b42c391c2 0x1b4a175c7331d8a))) (q (q (w 0x1464141863d090a 0x1f0c3e287150e2e 0xe2c66743258ebe 0x4bc4f044258cc6) (w 0x174e2de850e885f 0x17c61eb86790c89 0x404a30bc49f0ee9 0x6fc33586918716)) (q (w 0x1b3632e8c088d47 0x143a3a8c54f1f01 0x8b450c47998996 0x20b680788f48ff3) (w 0x1a2e34586891ca1 0x2156392838b1941 0x137a42bc7070a1d 0x78c7cc486f94b6)))) (q (q (q (w 0x245634b900e9157 0x20a414d854b2099 0x13b248dc0070fb2 0x3b821e2c4ef078a) (w 0x4bc18149738ce2 0x11ac37c84fc92fb 0x199437049999a12 0x1da480749c18d32)) (q (w 0x18fc03482029387 0x1c3453549c58c82 0x1f2c55b4a0d8e02 0xc5c0b081489433) (w 0x57c022416181a6 0xdfc11a826104b6 0x37ac35983fb0806 0x1e9438087370a1e))) (q (q (w 0x57e06981610f46 0x58621684330971 0x1de40b08c0f1ff1 0x100e39c84cd0ad2) (w 0x34c0af823f0291 0x187c170832e82bf 0x1e8c7fc8ec1062e 0x1c0438683fb0802)) (q (w 0x35ec0af85130a22 0x17ac3bc842d09a2 0x57e2b485ef033e 0x17bc18bc18914a9) (w 0x1c04289432f8ad2 0xcbc0af88728803 0x36c2b485eb096a 0xcbe6f583e682bf))))) (q (q (q (q (w 0x12e2359c0eb17c5 0x17ac21684330346 0x57c386c5690bde 0x17bc18b887082bf) (w 0x1c340af84b50806 0x33020afc5690bd6 0x359447843178e0e 0x6d438f4403954a)) (q (w 0x2654489470d8366 0x28960348302932b 0x23b2526c38b10c9 0x210a52dc8eb01b6) (w 0x143a544c0af01b6 0xe2c6334a9787a2 0x2ac63a3896a9557 0x2d9a54bc5bb152d))) (q (q (w 0x348255bc3b70d6e 0x1d9470e4acf8b76 0x32c406d8422960f 0x2c9638c8648961b) (w 0x143a5b6c7610a1e 0x1d7473f4b7d8e32 0x11ec00b83e6971f 0x2f4e15b8e6e979b)) (q (w 0x375a5f0c35714f9 0x16dc0af4c098b76 0x215e3808856983b 0x23aa2e9c75d0ba5) (w 0x2fc2613c7270e52 0x1b9c3c94bf18e16 0x14cc2e346e78f1e 0x352a299c5110a2a)))) (q (q (q (w 0xf74456478f8cae 0x3afc27e4c298d92 0x122c0534c5f93c6 0x1d742de8966814f) (w 0x1e9c3bb87ce92cf 0x23c4744c6d8f4a 0x15cc2764c7590d2 0x144a65fcb3f1943)) (q (w 0x1c2c38a87671a46 0x1c2438e8dda8e17 0x348e34b86e69a43 0x134c165813101b9) (w 0x1c4438e850e9a97 0xdfc1c0850e8e23 0xc4c0aa85609acb 0x3af470185a70b5a))) (q (q (w 0x21620aac077169a 0x361442c4d79932e 0x3f2c1ce8d389b37 0x241406d89029baf) (w 0x2de62518b789bfb 0x1aa6408884f0d51 0x28ea427c49d17dd 0x28125f7c76d0ed6)) (q (w 0x245430e4e038712 0xb5416c81b70dee 0x36c0578950922b 0x394639182d69c4b) (w 0x37c38c8f8705a9 0x14fc34b8db31ac2 0xe8439e878d0f16 0x6c40da86449ac3)))))) (q (q (q (q (q (w 0x396645b876107ae 0x398e2e185c11c1d 0x296e47680af14b5 0x2dba737c56b0875) (w 0x1c325b7c1b50362 0x2afa740c4cb0e72 0x1d8432086450472 0x3c4618a8910a6)) (q (w 0x6c40da80150032 0x220c3e58a2a9d0b 0x3c340c484911172 0xdbc3718ee1056e) (w 0x89c184828d10be 0x6bc183808d10b2 0x19b471b88610362 0x28ae00a800f0032))) (q (q (w 0x22e42de87cb0be5 0xdbc4b984910312 0x28ac41382a51c7a 0x640078a8910a6) (w 0x1aa2515c66d002a 0xfcc55d829f070e 0xcec24f8ee10dbe 0x259c42c88b90682)) (q (w 0x22d4515833912fa 0x3a143bb8e810cda 0x191432083b70d6e 0x230c54488530ec2) (w 0x22fc0da81b10366 0x6400a800f1082 0x3a161a188589457 0x64743c33912fa)))) (q (q (q (w 0x1d8400a800f0366 0x15ec7374e918362 0x228c62988ba9cdf 0x229c1528aa1070a) (w 0x2b941b586e91572 0x6429f8e6f003a 0x22ea749c015001e 0x3fa455d86b50c3a)) (q (w 0x3a4c2f684910966 0x6bc11985bd0346 0x3a441ee83b70f06 0x21843228239157e) (w 0x190435b88b51c6e 0x640d881b50ec2 0x22ea55fc015001e 0x109436f83f31a66))) (q (q (w 0x2afc45c81af093e 0x1adc45a8645076e 0x6c40da87610c82 0x19b44204abf8cda) (w 0x34ce00c8015001e 0x376c2b38b3f0765 0x1ff44e98b0f0e82 0x216417882b7114e)) (q (w 0x16f457c8cfb022e 0x136400a800f0032 0x340c4514ebd8996 0x3b8471e83f7051a) (w 0x340e0d881af093e 0x3af467d874d10b1 0x210468188b90b7a 0x211c00c8015001e))))) (q (q (q (q (w 0x3a4455f8d3313ea 0x19041db83dd0d6e 0x6d40d887610c8a 0x6400a800f1082) (w 0x1e2515c8bd1456 0x1e60da81b1002a 0x1d8c4628f3d10b1 0x28ac45b80790eb6)) (q (w 0x6400a800f117a 0x1f2419c868e80f3 0x3e045fe85030ece 0x2a24461874b0dd2) (w 0x211c3ad8649076e 0x22f400780150032 0x2ff2347c1b1036a 0x8f2515c4c50a3a))) (q (q (w 0x1a9c7d7423d888a 0x32bc4518677107e 0x192c00a800f0032 0x2afe45f88af104a) (w 0x3e8434c86dd10f5 0x206c03b836b157e 0x28ac457823d1052 0x211c3ad8649076e)) (q (w 0x1c8c0d881b5117a 0x5454488c30c96 0x340e45f800f0032 0xdc40c0817b09fd) (w 0x8f4681833d157e 0xedc241868f1456 0x6c4423875b0c92 0x2a2446188bd036a)))) (q (q (q (w 0x192c0078019002a 0x1e44208b0908ce 0x3c00c8a891186 0xaf40aa44ff802a) (w 0x306c124844b157e 0x1e2c2d685a706da 0x2d1c4f883451c62 0x1d8c46288590ed2)) (q (w 0x13fc1f286490eb6 0x22dc54488c30e46 0x22fc45781b50362 0x6400a800f117a) (w 0x15820aac0790c96 0x265c4d785ab0896 0x33ec42c89c90f16 0x27d45a6859308ea))) (q (q (w 0x22fc45787230ed2 0x5400c800f1086 0x2164097870a89ff 0x20ac06f885f1c22) (w 0x3a0466c857f1bb6 0x132c27f88c30e72 0x5400c800f1086 0x169e3bb8e8089ff)) (q (w 0x22e42d6c5bd19f5 0x747088a4110b2 0x37c085810510be 0x1d9c3be843b1bb6) (w 0x5400780190e06 0x33ca347c7230996 0x360c45c85bd19f6 0x211c2d388c30d1e)))))))) (q (q (q (q (q (q (w 0x210c11f823909fe 0x3a1c00a8019001e 0x3c00c81b10366 0x6cc74344ff802a) (w 0x22f43b0868f8362 0x6400a800f02aa 0x18847ff88268e17 0x28ae45d86770e6e)) (q (w 0x127c3728b2107e5 0x19dc39b8827054a 0x6bc00a800f0032 0x2aca520c64b036a) (w 0x64520883f0716 0x230c3258015001e 0x67c7378f609643 0x265c2c988b91106))) (q (q (w 0x1eac3c18b4d135e 0x3fa455d8a2a99e7 0x67c2be85ed0922 0x6bc00a800f0032) (w 0x13641db864b036a 0x340e4cb801c9457 0x3c00c85931456 0x1a8c1754d33802a)) (q (w 0x1cec39b885f107e 0x220c51585090e1a 0x9bc02781191b82 0x3a6c4dc87670de6) (w 0x34cc50087b51592 0x33cc4618b211172 0x1eac1b1897d10b2 0x8fc11c81b10366)))) (q (q (q (w 0xf7427f83b7115e 0x55445e876116de 0x54007884100f2 0x2e3a175c70b0032) (w 0x3d5445c46a38b7a 0x209a564c6a31457 0x2aec45d86771b16 0x67c73785ed0922)) (q (w 0x230c78888b90b7a 0x5400780191592 0x2b265b783dd076e 0x645648e210039) (w 0x1a0a564c015001e 0x22e41af83071482 0x8e43bb86a30f92 0x1d845b783b7047e))) (q (q (w 0x6400a800f1082 0x177c5f98abe9483 0x16642d18c4106de 0xd7a590c54f0326) (w 0x1df447e87c9025e 0x39bc2f684b30876 0x62c0c7888310c2 0x2c8445c836d0312)) (q (w 0x2b242c98a411186 0x1c9c38582eb108e 0x1d845b783dd09fe 0x22f411f823902aa) (w 0x6400a800f1082 0x12cc2f6415580f2 0x21847998e9305d7 0x38dc1a18997116a))))) (q (q (q (q (w 0x16f421d88590f32 0x643648d111c4e 0x13fe35b8015001e 0xce41a2897d10b1) (w 0x6cc00c89f50e17 0x220e0d88015001e 0x228c34c86771175 0x127c520ce3d0dbe)) (q (w 0x220c42384ff1172 0x192c00a800f0032 0x398227fc6330d6e 0xd1480a48838b26) (w 0x144442c81171593 0x3c00c88831b86 0x1e468c88c5002a 0x220e00a81550d6e))) (q (q (w 0x3c0d980190e15 0x28aa385c1b1002a 0x10ea515c5930b7a 0x30742f985ef08a6) (w 0x413a590c7cb0346 0x3d547da8d6b02fa 0xc1c42c88bf115e 0x22f433b883f0d36)) (q (w 0x228c184885f0dbe 0x54325849f1c7a 0x413a679c019001e 0x3004679836719ea) (w 0x216441f838b0d36 0x1b7c45183070cee 0x22e424f8ee11c7a 0x38dc4308a2b1642)))) (q (q (q (w 0x1b242d388b50e4e 0x22bc27f88c31106 0x640078841117e 0x5468c86b70c96) (w 0x22f403c81550c66 0x13fe3258a4086cf 0x2cfc1d3877d1f91 0xa9437086970c42)) (q (w 0x6433b873d104e 0x6d40d78015001e 0x1dac55f48838c96 0x1a6449b86e11f42) (w 0x126c24a8883107e 0x3c00c86c909fe 0x18cc35b864b002a 0x13fc58488c489ff))) (q (q (w 0x1dc46188430e46 0x5541b388b71512 0x6442080790c96 0x1e645e8015001e) (w 0x20fc41382a51381 0x3c00c86750cf2 0x38544514155802a 0x1b7c1c282a50922)) (q (w 0x20fc34c8ab50dc2 0x396403b88431c3e 0x54007801902aa 0x3d5c1134155835e) (w 0x6c40d78fd70122 0xd9e45e81550c96 0xd9c7eb83071d09 0x54007801902aa)))))) (q (q (q (q (q (w 0x214a0aac079117a 0x5400c800f0d1e 0xd7c4b388b886cf 0x8e4173836f0326) (w 0x3c5448853047e 0x144227fc0150032 0x21644be812f0f7a 0x214c0d881b309fe)) (q (w 0x3c00c8a8906ce 0x3ae442c44ff802a 0x12242888117025e 0x13fc46286d50e8e) (w 0x17c441382a506ce 0x2a24429876107ae 0x6c435b81551186 0x3c00c8239036a))) (q (q (w 0x55603c88bd002a 0x20fa11cc3d716dd 0x210c70f84ff926e 0x1da445e81af00ee) (w 0x6400a8a891186 0x2cbc4614633801e 0x5411c88b71512 0x1a3e45e800f0032)) (q (w 0x2162319c64b0c65 0x18cc32087630d1e 0x6c400a800f0032 0x22f411c88b7036a) (w 0x13bc29f86e68c67 0x1a6445387fd0d1f 0x20fc413884317aa 0x19d433c83fd00ee)))) (q (q (q (w 0x1d6c32086490c96 0x2a244618633108e 0x1e40aa8239116e 0x640da81b1117a) (w 0x13fa03cc015001e 0x217c16c86f71ac2 0x3c00c80df0216 0x36cc27f4155802a)) (q (w 0x3c00c878d0a7e 0x24cc42c4239802a 0x3c00c8015060a 0x34a47c186e687fb) (w 0x217c466883f0d32 0x55411c86f707fa 0x6bc32580771086 0x6454488c30e46))) (q (q (w 0x217a0aac015001e 0x1e3437b83fd17a2 0x13bc048853f104e 0x295c41f84f91d76) (w 0x1e431281b5035e 0x5454488c30e46 0x216211cc00f0032 0x6fc15b88a3060e)) (q (w 0xff600a800f0032 0x8e41c2869918cd 0x6bc52b883f2056 0x1c8c03c8625036a) (w 0x3c00c8a891186 0x1da11cc155002a 0x8e445a86338caa 0x24475d423980f2))))) (q (q (q (w 0x282432e83851146 0x13e4312801500ee 0xff416a488381be 0x295c42f883f05b2) (w 0x37c44188430ffa 0x6d40d781550472 0x2a24461872300f2 0x55600a800f0032)) (q (w 0x8e60da81af1ecd 0x5454486991185 0x324a1fec00f0032 0x20a440181bb023a) (w 0x2ff423a8825140a 0xe3c37a876b16b2 0x319c3c58fa10c16 0x2ca41c4826f07fa))) (w 0x22fc45785f91b3a 0x1d2432d8723077e 0x6400a8a891186 0x11d801e))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,67),(4,1805979735667294212),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(24,515044718053547161499015979150),(28,66800826099900788803485832),(32,66498963746517840032841861),(48,13825794191),(59,6980034645),(60,1335398),(69,9298190447976543060101),(83,122607224619151),(87,16980287575),(89,76775866388575340004229286),(90,9371648620262064889941),(101,3691372576),(103,7342691439533838475398),(108,1491011),(109,16979255381),(116,126456051843101),(137,7859209291242790887558),(141,119990241451739539671891972),(142,734143370888929353),(146,3837377684225164386312),(154,21103888044652899865263656882756108324),(165,8302034753246612496544),(167,8449545647194900054152),(170,13490217047),(171,59380607868999),(173,29140078370836),(175,1153060607929073883),(176,120410550632592),(180,7416347802642181816360),(183,1040433780048076967),(194,70126220825223339737153670),(195,15436677225),(202,287232314694934548753382785030),(211,15089819494550180372486),(212,981897982156013608),(213,218259904036963),(214,224307217989731),(224,69826236964909),(227,1182076985717114726686936268536857535531229216),(228,10773348923201055662084),(229,10773348927599370608644),(236,810742502202318980),(237,125355601207437),(238,1026919682362613892),(239,1026919682631049348),(242,74355948493304302285168775),(248,4685995468907407097901),(249,10847144907794660253702),(250,69826907979835),(255,9076838540037728886919),(257,819750800968704134),(258,1035927981531660455),(259,1035923583082487942),(263,238717721037144073),(278,876585),(279,794665),(283,4538430527368699109414),(284,1062977070777933987),(286,468425493705203782),(288,9039976579837755703462),(289,102266259734690),(294,549471593487933463),(298,73752924623199418436657316),(300,98967322140813),(310,531454995955310607),(312,990909029768831124),(316,7047444454062500708488),(328,160630891567250269734978835702677734981640),(329,5192928284428645734132113135296674),(333,119688268305299409180672066),(334,623991905946860888497117528197),(341,837766848812695697),(343,62870489056614781230874760),(344,11879645328),(345,1071984270166769830),(352,35667148993257142550298631),(353,1144014372185038888),(358,1035927981933797463),(359,837769598330101906),(361,139649319157814),(362,3557064724),(365,454892702778335252),(366,756686656652083240),(372,9298064316948259307644),(373,8302034753246612160657),(374,34088551759894),(378,6715317457704702353462),(380,5213205739551393018564695593222312),(384,105014636109975),(391,3837377684775725842509),(392,8523218991),(395,633901773896568270827745034402),(397,100067639189659),(400,851279847053607069),(401,1139514621721690274),(402,77380661294731186580938902),(404,19608465959816256919237476556824805382),(407,609136020754357694537387278535),(408,6510067753),(409,138551150149788),(411,9003056068993060806820),(415,604186376475573839181181763732),(422,77380661420849020725223623),(425,92362601037864),(432,17047216310),(434,2393586807955097247170312192294918),(435,135250869665855),(436,217710416355372),(441,80273342496835),(442,262473514794756239832910438404),(443,64877494984771),(445,1013431976714698897),(446,887298196832829572),(447,896305396087570564),(448,950348591616016516),(449,124804368744580),(452,4612154448320548937801),(458,73753182891143744342892677),(459,30225949719762040749342724),(460,11953940565911115702276),(463,923348437818286213),(471,1026937276964864197),(472,954875284611965060),(473,1026932878649892996),(474,70126110207823587592184006),(480,609136323133350497794323972231),(482,604184865318402917431044898984),(484,981897982155915292),(485,12027664488512367419431),(486,490279570148915054280358805576),(487,12027736550504854511622),(495,70126147096801536703266948),(498,963883583378350214),(499,1035941177416278150),(500,1035945575865442438),(502,168799329948897488836578025599462247989268),(503,604186074244249544311061151885),(512,1103503968926580886),(513,4624884620054237022499286485991444),(514,53332488618013),(515,3099179117818564100100),(517,3691380765),(524,83021651173429),(525,8080475631340185878675),(526,6815157053311060340750722628190224),(527,138550612820022),(528,1008923424519667808),(529,981901280825409620),(530,563005485268770889),(531,15053020595190753755202),(533,923326993851793540),(535,1040449725517078711),(536,932334193106534532),(538,6308945975),(539,986377388634980484),(540,6510272567),(541,119860593524899),(543,47832245796887),(544,9335097462319832473769),(548,3020234784),(550,557140121178733820759165435920),(569,262470492295739760873408970758),(571,69824827482185),(572,69827176489054),(576,393245),(612,14757800630218742456338),(619,3837251556495415623687),(625,50583239688212),(631,120960574849172),(635,1130537661654278292),(637,1044949476249731207),(639,8412372896833290084474),(642,108313439240333),(643,9408879935013365555335),(645,67708074096648892068585638),(648,122060220711062),(651,1013428127551529110),(656,53332488560657),(657,287234128083636942501774000134),(660,6510313559),(665,76775866352537745550262422),(669,8560329692229227577479),(674,1031441426616492201),(682,262472608100391523362330116125),(688,2150173130585465956269840052797468),(689,108310284697685),(690,14647012053542475210756),(709,1135030266232471708),(711,123155772080169),(712,53332622876701),(714,35062686146495275749056517),(723,9408979023551956426915),(726,1148541614467752119),(745,1148541614467727558),(747,3837314620635906121735),(760,74357461319993474833260710),(765,16913375373),(767,15436906723),(770,4058752127206894788649),(774,9335061429123894853728),(779,58830852202569),(782,1062977070777794724),(785,1040425),(787,35667407328750516205969490),(788,761196308023378065),(793,6912925781),(801,74357498236005667501957255),(803,69825901404230),(806,563007134804615245),(809,8302034753246343700625),(834,19608263125801888902213445764866293766),(837,531483586814353446),(839,959374482702573676),(840,3837377684775725768740),(841,4353954053040781041705),(842,40877614981342250285970374890638090276),(849,1148557009174143191),(851,563007134804353069),(852,307042076882518952194490089516),(857,46733808017437),(858,138554371571884),(867,311994441502579288907440308268),(870,495452590436827177),(872,139654017630414),(873,131407076245678),(874,139654017433774),(883,8389492828),(884,8389361747),(885,139104663273524),(901,1108003716772913215),(902,1126035163149123747),(904,122060220711091),(907,1130507972356915350),(936,68727664812117),(953,9408979012007554154656),(954,7181500496),(957,139102516822173),(960,74357940935341591244529847),(963,309520677154868823049275588645),(967,463918595744276548),(968,125908377215123),(972,1108007568553976006),(978,1153060608667254972),(980,1148536116574019782),(986,69826371108926),(987,1040453574143418569),(994,1153061708313116862),(995,604169449632427742867517317268),(1001,1751936540138848260),(1002,4280081520999218257940),(1003,1769950938648330244),(1004,1787965337157812228),(1005,563000536660877332),(1006,1751958533056086060),(1007,1823994134176776196),(1008,1842008532686258180),(1009,4280131071041755308100),(1012,572024230804701231),(1014,3252501),(1015,3318037),(1016,138546787041320),(1018,3219749),(1019,3252517),(1020,876598),(1021,3350821),(1022,99515802632276),(1024,3252519),(1026,468400752277233669),(1027,1769972931565568044),(1028,2515281263158786803703400460992540),(1029,1783483730447679532),(1030,14352044320389790793794),(1031,1819512527466643500),(1032,1842030525603495980),(1033,14499618272979467206722),(1034,14794766178158820032578),(1035,720658413684662407),(1037,3252549),(1040,3252551),(1042,14942340130748496445506),(1043,756685010740740136),(1044,14610298737421724516418),(1045,120960709206197),(1046,810716660591591531),(1047,1031448024156020871),(1050,6715272442052010745876),(1051,549710364806472495737670254724),(1052,9297839136966555172918),(1053,138546787041332),(1055,1026900988382969956),(1056,900800198816596040),(1057,954843394345042004),(1058,1134987379439861884),(1059,1143994578694602878),(1060,262470492037476332793527386156),(1061,8523395679379461947524),(1062,307042076661112988414421516332),(1063,495453140394188877),(1064,10182836931262867980295),(1065,963850593599782998),(1066,481942341511979081),(1067,134705074331846),(1068,819735405523927094),(1069,1035908187637710950),(1070,1008886589873487968),(1071,810728206269186100),(1072,657604719426961424),(1074,40136738152465),(1078,17614360195764021198591594200123359236),(1079,522468140014542868),(1085,802216581217963559589350285382),(1086,778263),(1093,47834460635158),(1094,486444288650321940),(1101,8560329695528098078856),(1102,531481384569970729),(1106,122407539720160235898421252),(1108,794641),(1109,2150098843603716459575852614696964),(1110,9408911461862038323398),(1112,9003042556542897651821),(1120,35062686146501874832449572),(1134,53330475032593),(1139,5838921781),(1147,53332018634781),(1150,1108007568822427798),(1151,4280113054991763546148),(1159,119989023840511190087385094),(1162,70126147029208505334013972),(1163,3837377684225164386309),(1165,2535563671855190644012429787316228),(1167,125357748199465),(1169,2353021977261153855499127815716868),(1170,15053034108739421585474),(1171,2353021977261153855499129225117702),(1173,887309742778802308),(1174,1040449725718405270),(1175,17614319690372888063741565640026431525),(1176,68727664844853),(1177,5838921778),(1179,8389607525),(1181,4686027002354558885958),(1188,57180980633648),(1196,631425893117043759520488333460),(1203,1148557008301646014),(1209,495449290224042025),(1214,9076766462650871070886),(1218,8389353557),(1222,2069021206831636285093404989341700),(1224,5963285945831363350983996258435077),(1226,139650191573024),(1227,450589),(1228,35667149065317488052002886),(1229,463924093772251215),(1230,126456051867702),(1231,572025880072405054),(1232,69827377741879),(1233,531476438915391510),(1234,6383316631413488566420),(1235,4612208495363965493316),(1236,69825297276990),(1237,35667149065308140458000406),(1238,463922444504735766),(1239,69827377766455),(1240,1148541615004549255),(1241,1153061708313116883),(1242,66498963579883003948712076),(1243,67624126308374),(1244,69825297047574),(1245,51682885394454),(1246,123155772334176),(1247,531458844581601302),(1248,563010433339228201),(1249,69827377856565),(1250,609138438975003871658447847592),(1251,1148539965200285846),(1252,69827377922140),(1253,6510329936),(1254,47834460635191),(1255,959382182841196677),(1256,4353927054535982620742),(1257,120960574963893),(1258,9408979022453115945148),(1259,60480052396080),(1260,64987179143083960426365063),(1261,65894131933376791251583111),(1262,73753182891143743537709225),(1263,74357498236005668642955430),(1264,1040449725517078678),(1265,572025880072536158),(1266,30240126828564),(1267,7933005284632488460420),(1268,335901),(1269,9003024534998502449353),(1270,572025880072536126),(1271,6510067729),(1272,69827176415287),(1273,9408852905719019782279),(1274,69827377872958),(1275,81919253839900),(1276,30240126607365),(1277,12819111984),(1278,1144013821154672724),(1279,1143996227424780340),(1280,69827176415294),(1281,69825901232176),(1282,262470492037476332793191841836),(1283,1139531666433941652),(1284,47834460618772),(1285,69825901322327),(1286,9298271529816292950212),(1287,468396903650959368),(1288,3624304680),(1289,85765531172892),(1290,1044947826982305928),(1291,74356870952089780981727264),(1292,77078356088885531173904590),(1293,959379434061930643),(1294,1148522920622260386),(1295,4280113056093489889316),(1296,1071983720276877513),(1297,1013396237888684168),(1298,74356280566225577106915463),(1299,9335052421375286984858),(1300,522464290582978580),(1302,1148557008301629628),(1303,69825901346878),(1304,9445872513899069612189),(1305,1153060608667254963),(1306,9224371956933029240979),(1307,4686004476659773489222),(1308,385041),(1309,37782953658532082238308398),(1310,1143997327339405366),(1311,1040445326731427912),(1313,55528894308372),(1314,8389435484),(1315,74357940935342691024781490),(1316,959379434061930644),(1317,905311496099233937),(1318,454910296507883537),(1319,9003042549397011464325),(1320,450608),(1321,69822679760934),(1322,262161),(1324,74357940935341590908985522),(1325,139102583685172),(1326,544759510679549847462585991314),(1327,743151116342337574),(1328,8523218976),(1329,8523620400),(1330,9445881522749001547998),(1331,32039670540121858879045636),(1332,75566866777478066511241399),(1333,76171329691790631067287748),(1334,76170886956420413016080517),(1335,63775365832740),(1336,572013781216305199),(1337,4612208495364770930724),(1338,32040260759357278010900486),(1339,76473561146694288360972489),(1340,9335097462319832735908),(1341,76473634987712128721838227),(1342,531458844581601318),(1343,69822679785510),(1344,1139514621251829917),(1345,3984965149814021595204),(1346,604186074354943536044875022504),(1347,9003074085041039228997),(1348,1139490979067232343),(1349,55528894308390),(1350,69827377856604),(1351,76473634987712128990462130),(1352,1008898681883779112),(1353,423386199433461815),(1354,1026920778988101686),(1355,9076811512392852299977),(1356,1148555905367113890),(1357,68727664967725),(1358,38388007008286937195200561),(1359,6510329873),(1360,454914145604223049),(1361,74357940935341591244529842),(1362,8412616116498780954676),(1363,8412616117598292582454),(1364,563017029335531597),(1365,35062833733975160203681865),(1366,1013408883009814544),(1367,67627750170644),(1368,139652338999382),(1369,468427692459999300),(1370,563009334029361220),(1371,609136927596228781012104896583),(1372,68725651447876),(1373,454910296977907782),(1374,73753035317191154129543332),(1376,6641530481409864146996),(1377,8117414157133615865989),(1378,1144040764491153513),(1379,887272903971323924),(1380,69826370789398),(1381,4280081520999218651204),(1382,436900846605959197),(1383,9445746393866841956512),(1384,990909029164556421),(1385,887272904441110610),(1386,5838921766),(1387,9445881522749001547966),(1388,1098995421160382485),(1389,8560320698775009263749),(1390,531472589483565078),(1391,68727664844892),(1392,62870636653085369849487502),(1393,68727262117939),(1394,68725181423645),(1395,1031445275242373253),(1396,75566940623001156706558099),(1397,50780640244861321185919008),(1398,8560320698775479427205),(1399,4949465082807465297154735135137925),(1400,139102651064477),(1401,4612208489316181753924),(1402,64874877460518),(1403,121502545199133),(1404,1108007568553975958),(1405,936835043887792261),(1406,1135011022027194523),(1407,631423777755100320911433457798),(1408,8117526716334215700521),(1409,8302025743298712887456),(1410,1098996520874180756),(1411,118211594469559),(1412,8523849815),(1413,151102985293466472566206373975246858715177),(1414,9335034403677772824780),(1415,117112082825397),(1416,4058752127208035762198),(1417,68726255534148),(1418,562996688168853533),(1419,14905541237436853338156),(1420,9076811512392852299974),(1421,1108009218089869510),(1422,1108003719121903763),(1423,118210789040275),(1425,454910297112125460),(1426,9076870067984168173734),(1427,572025879938113565),(1429,66497856833789775383339156),(1430,8781695141208258961583),(1431,69827377684535),(1432,4538430527368699109446),(1433,9445872500153832251552),(1434,9445746396066401747101),(1435,77380587633871626778149068),(1436,9076838540034976899143),(1437,117111142907997),(1438,468414497984487432),(1439,1031444175731146949),(1440,11275468849),(1441,463922444504809545),(1442,8818075149170713051206),(1443,8523849820),(1444,14832099453),(1445,8707854109071897624645),(1446,69827377741886),(1447,69827377684542),(1448,720658413684662405),(1449,562997787881611284),(1450,126457259827241),(1451,1035944471051493460),(1452,463918595878494230),(1453,9076843046387410083975),(1454,562996688168656916),(1455,51682885672982),(1456,69827176489022),(1457,122604070346814),(1458,69827377815646),(1459,609138439011874827515152629926),(1460,66498779238544706290983045),(1461,69826236973103),(1462,8781690632659889864870),(1464,118211795779765),(1465,633901773896676366566932840608),(1466,1013430327111630998),(1467,1148541614467629206),(1468,73752924361940055533887505),(1469,59378527240209),(1470,1108010317802823878),(1471,222108462800928),(1472,8560329696077853819015),(1473,1148541614467727510),(1474,572016533284118576),(1475,9408965512753543889007),(1476,9408965512753543241791),(1477,56631627399206),(1478,1153045214430617760),(1479,9408979019154581078231),(1480,9002970490149545255045),(1481,1135007169977704471),(1482,68725987065885),(1483,9445872501804441968788),(1484,69824827285557),(1485,63775365832724),(1486,1040416),(1487,1013431426018943123),(1488,959359089606967336),(1489,8486403092793753395252),(1490,77380661434359819607163062),(1491,626467786062473783474191409321),(1492,14942340133497879494722),(1493,1035926878865449012),(1494,17047142463),(1495,4161011729),(1496,70125113953013925757911172),(1497,125356406022196),(1498,139653278580841),(1499,125356540239926),(1500,1144039663100477545),(1501,15302459497),(1502,138553766936681),(1503,16913301621),(1504,8117526758669507674244),(1505,109963377180735),(1506,15302295669),(1507,9408979013657022865618),(1508,824251100920053800),(1509,824257697989820468),(1510,8486484173537817460935),(1511,563000536661114948),(1512,55528894382121),(1513,30240126844950),(1514,68726255165481),(1515,806209208646557718),(1516,14315051745353585434628),(1517,4612172464368527310884),(1518,468427692459982856),(1519,53332018831392),(1520,572022027553513510),(1521,46733808017428),(1522,2150190453584585897409895756611588),(1523,9445881522749001416894),(1524,69825498677280),(1525,69822679785494),(1526,15053020599039849799746),(1527,4612240021110173220910),(1528,138003139313814),(1529,68725181653069),(1530,53332488708128),(1531,335904),(1532,4021858607171692167176),(1533,531458844581347347),(1534,51682885648454),(1535,53332421550112),(1536,522470889196527684),(1537,572010485097168925),(1538,9445881522747390746814),(1539,130307430523052),(1540,9445746393866841620625),(1541,59380607877161),(1542,3691380768),(1543,1031445275242807497),(1544,69826371133495),(1545,7674777890300112208007),(1546,609136020754357694537387278470),(1547,1148536116574019785),(1548,1139527817807634633),(1549,69822679752751),(1550,1153060607929049303),(1551,1144034165945630846),(1552,62871559003799854209179781),(1553,995359295028215828),(1554,604184865318429929677188300880),(1555,14228553845),(1556,9408884439714182652111),(1557,680108418610380838),(1558,4949492320208892266954423460503590),(1559,8523849829),(1560,4612154448320481894436),(1561,53331683303456),(1562,495453140528439366),(1563,1098999269653364757),(1564,604183655986723406334272274580),(1565,68727262240860),(1566,37783285817029995511898167),(1567,572025878662783005),(1568,68727262117947),(1569,9408965508355497582782),(1570,4353900032388126597161),(1571,572024230804594735),(1572,70125114011554671384780882),(1573,8560329699926614810760),(1574,6375604247),(1575,522476387627212836),(1576,4685941425713019543593),(1577,1040457421158785193),(1578,4612154448320146350157),(1579,37783211994028203464949828),(1580,126459139391593),(1581,4353900032388126400519),(1582,4353900032388327923744),(1583,4706091006520444934059429586460754),(1584,35667149065323536305479753),(1585,35667149065323536439697440),(1586,860252403705200678),(1587,4280131071041889673284),(1588,4280113054993441464356),(1589,77380587498732848476881044),(1590,9335151509363517784252),(1591,8523595835),(1592,810727106287140893),(1593,4021858626415561875526),(1594,810723254305456144),(1595,9003002018100078477460),(1596,1564704),(1597,8523276329),(1598,2656506796896321347588),(1599,563017031416061997),(1600,8523309088),(1601,302093037177446991626880040997),(1602,368672),(1603,108312969494662),(1604,483360),(1605,12080971831),(1606,1026940575633997924),(1607,563013731270107168),(1608,77078319285472674971369662),(1610,968391031162069127),(1611,69827377766462),(1612,59380607868976),(1613,100066028150838),(1614,118207567093831),(1615,9408947493956987895931),(1616,9003024534998502449348),(1617,572022031244574779),(1618,623995532539951397781544075412),(1619,59380607877137),(1620,65894390187793823386845316),(1621,123314344747336099095494722),(1622,1819512527466602528),(1623,1819512527466668073),(1624,981902380337037398),(1625,968389382095954055),(1626,522468140417458244),(1627,73752887671172173986431108),(1628,1144052852139499615),(1629,981897982156251301),(1630,563003286043754525),(1631,604183958476455246671172452557),(1632,633901773896676362166604251298),(1633,119688342092277903713206338),(1634,572024230267830327),(1635,3837386691973973729321),(1636,77078245480477032680317118),(1637,1008921229187940551),(1638,9297978721614351212598),(1639,4612154448320481894468),(1640,66498779337645340180627590),(1641,968391031363379333),(1642,1031445275242807492),(1643,70126110207819738898301060),(1644,42041825443638678169279933591151755396),(1645,609136625549358428175966994566),(1646,35667591764654508688687152),(1647,1044949476249747589),(1648,9002970490152766840979),(1649,131407076245695),(1650,391858251249393671),(1651,7674750867053080666247),(1652,83017289097254),(1653,8191322751502737924134),(1654,999917328266616967),(1655,5111771404985539376773186914418820),(1656,66498484090639526938181777),(1659,15089670863666976956420),(1660,531481387455864905),(1661,122060220833975),(1662,53331616145440),(1663,126454307012663),(1664,125354795368503),(1665,702641815212294199),(1666,56628540227631),(1667,4353895502396998729735),(1668,4353900032388126875727),(1669,896273505820680260),(1670,1564720),(1671,3837386691974577709063),(1672,140202431144134),(1673,5922750837791199965689772211765252),(1674,3691298838),(1675,1076486768202145926),(1677,122608969900183),(1678,53332488675360),(1679,56630687899696),(1680,117111747141780),(1681,15905824860),(1682,1004367593928802374),(1683,1139534415078654100),(1684,563007134804508725),(1685,563007134804648009),(1686,3837377677628094857224),(1687,4990042279903893563866238705385620),(1688,609136020865038158979241525385),(1690,9372085527155850346583),(1691,1108007568553951415),(1692,15302197353),(1693,120960574849181),(1694,53332622778400),(1695,59380608016401),(1696,7785431311700773118084),(1697,1035950523265114246),(1698,17614238560735380151456110419145769004),(1699,1143967637505220663),(1700,126457260343401),(1701,968374535534575763),(1702,69826236964912),(1703,69825498521632),(1704,53332488675408),(1705,756691059061342248),(1706,53332153073696),(1707,6510272592),(1708,9003074085041173471396),(1709,1108003720128938134),(1710,69825297277007),(1711,1098999269787607236),(1712,69218862391205173287354421),(1713,3800484189480675614761),(1714,74357129229031411410845828),(1715,454914145604149268),(1716,522476937315917860),(1717,34088551882774),(1718,75566940623003906559590578),(1719,68725986992196),(1720,1098999269653364869),(1721,7932955736241568268438),(1722,8302025743298712903840),(1723,1318967),(1724,819735405523927069),(1725,1139534415481462938),(1726,990909029500035205),(1727,67103500524395383366008980),(1728,1013429776953188487),(1729,794686),(1730,794679),(1731,8043721778971679006760),(1732,423386197889835030),(1733,507945),(1734,1013429776952729733),(1735,3691421718),(1736,10133889077),(1737,1139534415078768836),(1738,9408884439714182586569),(1739,1148557009039925461),(1740,1031445275377049801),(1741,819735405523927137),(1742,495452590638293065),(1743,53332622778385),(1744,450577),(1745,544759511306622050728527675525),(1746,1013408883009839156),(1747,69827377815614),(1748,77078245444448234050519202),(1749,8523218961),(1750,9408852908469007302810),(1751,9445872506202152755387),(1752,1144037465621381325),(1753,1031445275242733716),(1754,123151745204264),(1755,46732935602205),(1756,1040449725517054102),(1757,138003609215111),(1758,8449545644995674964101),(1759,1564713),(1760,1040413),(1761,122060220711095),(1762,74357719601440902302277839),(1763,73752924623204367514050724),(1764,77078097838972647616594086),(1765,463926291520200745),(1766,1031441426750709908),(1767,9335065932723455115348),(1768,9335178530960543547549),(1769,1139534415078768788),(1770,572008835158884401),(1771,112713163669609),(1772,1108003719927685270),(1773,1098995421161300116),(1774,1148544913002610895),(1775,6510329948),(1776,34087612186641),(1777,563000534513369133),(1778,16040902799),(1779,563003285574426644),(1780,1013427027905642644),(1781,1108007568553951367),(1782,454910296507981865),(1783,138551150149807),(1784,999917328668999815),(1785,1031445275242733749),(1786,6510067760),(1787,6510010416),(1788,1108003719927357575),(1789,1153045214564941981),(1790,1139528367697477686),(1791,77380661420849021262217422),(1792,73753182900152593737752777),(1793,1393940871913751135491817438233121715793543212),(1794,68723168157716),(1795,81921401331762),(1796,1139528917520589001),(1797,633901773084911518938060529812),(1798,69825297104943),(1799,981897982156111924),(1800,3691421716),(1801,1098999269652856979),(1803,3221463057),(1804,122060220784775),(1805,123709488226439),(1806,1108003719927611575),(1807,1040457422299799716),(1808,507933),(1809,450601),(1810,139103254085719),(1811,1148541614467629239),(1812,563007134804705316),(1813,9335128966624020021405),(1814,139102919499972),(1815,3557179412),(1816,8523276336),(1817,69825498677277),(1818,936859236700815493),(1819,60480119447569),(1820,1108007568822427783),(1821,1139534415213011125),(1822,60480119504937),(1823,127008023060627),(1824,1062977070777794597),(1825,531472588476923942),(1826,8449626716386238996644),(1827,6510067741),(1828,7933032307332180639879),(1829,125357748715625),(1830,1031442526463664276),(1831,2150158273189152981948456065581074),(1832,68723033915428),(1833,1099004217455689861),(1834,4353895502397200211990),(1835,1013428127954018461),(1837,1148557008704381135),(1838,574474002033391393988452622470),(1839,73753035317191154398240964),(1840,8523726942),(1841,9408843898519966613556),(1842,53332153016352),(1843,905316444572663956),(1844,9335065932723052249140),(1845,123705863159836),(1846,3691421734),(1848,34088551882790),(1849,393263),(1850,1139534415213011092),(1851,617050328923709508),(1852,8301940153461960220805),(1853,3557179428),(1854,454892702778163205),(1855,9408979023553500029150),(1856,9335178536458236108963),(1857,4058752127208774099017),(1858,819735405523927103),(1860,1144032512986611838),(1861,1144039660952993897),(1862,954862087519248519),(1863,1148538315932745878),(1866,1918587496001439842308),(1867,1819512527802261548),(1868,436899746758762513),(1869,572008833883758630),(1870,11275165801),(1871,17047142519),(1872,85771571437601),(1873,631419243840446821342454792354),(1874,563003286044188752),(1875,76473782561670216627486877),(1876,57179973738535),(1877,69827176611887),(1878,2515291169097210980392989583048770),(1879,999917328266281095),(1880,122060220211335),(1881,19275915559573569869821917159032733732),(1882,1040455223679312073),(1883,631425893006340754539971584148),(1884,4686004479955556556822),(1889,53332622811168),(1890,252559716987521837668862312452),(1891,138549807513654),(1892,9371905338087692075134),(1893,1040481),(1894,1144037465621504206),(1895,1144037465621504199),(1896,262463237744553761983627837444),(1897,35667149065323534828748807),(1898,1071983720276615337),(1899,8412679160296561352741),(1900,2656412220204165152772),(1901,1319590975911280644),(1902,2353007121980682448950228877983750),(1903,262460819745340580137078677510),(1904,495453140125556784),(1905,1008926177124515936),(1906,262470492037476332790507159556),(1907,1819512527265275936),(1908,38387748672796861537787926),(1909,262474119257666047147497807878),(1910,122060220588179),(1911,8154384229017440518280),(1912,73752334255336415106220165),(1913,17047535735),(1914,8744747577974843482260),(1915,999917325514866823),(1916,4686022498755199959119),(1917,4353854987594686390345),(1919,1135026966690889852),(1920,103915929854108),(1921,55528894382125),(1922,8560329705974398263431),(1923,1918587497101152796676),(1925,1067476821644779680),(1926,46732801359901),(1927,382835107867820037),(1928,68725987065941),(1929,120960574890117),(1930,9076870068535266394151),(1931,4612208489316181753876),(1932,9408695262138332397718),(1933,1004372544281559102),(1934,9335047906772287815708),(1935,1035947774888738918),(1936,9076870068535266394247),(1937,92369446166568),(1938,131398619439121),(1939,32946955232168386186657838),(1941,7674777890300112265352),(1942,463901001410486280),(1943,463904850171043881),(1944,53332488618001),(1945,123705862881296),(1946,59243416400319521383055493),(1947,2535563671855448907461402672087084),(1948,17614319690372888063741565640496234533),(1949,69822679662614),(1950,8523538487),(1951,9445881521099197178046),(1952,531472588476948518),(1953,36876591452319023966339091),(1954,122604070346807),(1955,2353007121981014503857653066907654),(1956,8523218973),(1957,990909025943101573),(1958,60150036978055297937506438),(1959,67627750170660),(1960,4686004471159463534630),(1961,1139534415213011077),(1962,6510329929),(1964,1143993478645817377),(1965,1157563657800638679),(1966,563013731270172708),(1967,17614360195764928077432756408097587204),(1969,1044949476249747601),(1970,2150190453584401461496005454520324),(1972,8523849822),(1973,14966317181),(1974,262473513614020486333089488900),(1975,563013732344225877),(1976,393233),(1977,1008892638194090080),(1978,97318457409577),(1979,90717494353970),(1980,33551491928950896100589612),(1981,69827377922156),(1982,11073396756),(1983,572010485164728400),(1984,8389607516),(1985,117107921231941),(1986,1035941177416278159),(1989,63775634268196),(1990,531458844850053158),(1992,69826908110907),(1993,17614096554155175573891340048665821190),(1994,69825901084731),(1997,941309501624598596),(1998,563013732344258651),(1999,77078356151935922735431837),(2000,68727262249019),(2001,14315123785353289572356),(2002,563006585048834121),(2003,507949),(2004,108307734503444),(2005,8523669598),(2006,436895898468458528),(2007,262470492037476332793191866412),(2008,5354813651073422274213364413546500),(2009,262474118076930293647676858374),(2010,468426593351049284),(2011,1819524075560099884),(2012,4686004476659773259838),(2013,20605184107796781495951768475314700316),(2014,35667333537270622210105414),(2015,4353927054535982366771),(2016,77380661434359820144066734),(2018,851279296895164548),(2019,74357498236005667501695111),(2021,13423149161),(2022,92369446576156),(2023,73753035317191145001754644),(2024,100066833276982),(2025,126455112343654),(2026,8560329707623531749545),(2028,125359358812256),(2030,98967321649204),(2031,9003051565391755419781),(2033,981897982156275784),(2034,15436906601),(2035,486445939729702929),(2036,954878033323925636),(2037,71635791567149200395419796),(2038,633902378470208070085325897885),(2039,860291444757594268),(2040,9445872513899338244253),(2042,1076480171736342663),(2043,307042076661112990063823175724),(2044,77380587633871626778149073),(2045,68009751991577410062631048),(2046,8560329707623531487365),(2048,122406875511274444941312006),(2049,20605265269624962039032705512294940713),(2050,4058752110714287366153),(2051,9408884439714383716527),(2052,9335083938325132976273),(2053,522446697188925481),(2054,1013431976714641553),(2055,68727664902197),(2056,68726725247029),(2059,8523669591),(2060,77380587633871627314897093),(2061,1044949476249747591),(2062,1013429776953188485),(2063,463897152650002468),(2064,6715317451105015078933),(2065,8486204891529061244949),(2066,224857241894961),(2067,1035953270701236276),(2070,1139534415614607388),(2071,1026920782679056471),(2072,631423775873356776761120276630),(2073,125354795409436),(2074,126455917649972),(2075,6510272585),(2076,896273505350877192),(2078,60480387940425),(2079,75566055071188231870718099),(2080,9335047913926496256052),(2082,7674732831760427630725),(2083,564563529583925776382690467982),(2084,252559717098202302111119622148),(2085,12819284141),(2087,32039854985043497655394336),(2090,139651399532649),(2092,332154806985943009991273135773549839351976),(2096,74357719596934552620417159),(2098,74357498236005668240351430),(2099,515036255277526834930159779856),(2100,65894242622850078675615876),(2102,56630687899703),(2103,42540427933790804372825411950757920852),(2104,436891499951816733),(2105,262470492037476332792990474272),(2108,810733701343641633),(2109,423386197956911137),(2110,123157516910621),(2111,11341840436),(2112,109963377451062),(2113,9003056068993060839629),(2114,126454307037212),(2116,109961632620572),(2117,65894242622850079749456006),(2118,1144040762612105321)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8e430f83a70d69 0x8cc08e88bb0e7a 0x1dc42181b5035e 0x6400a8a890cb6) (w 0x1b6c68f411d801e 0x11d4406881910f6 0x1dac11e8e8317fa 0x1e2c37386f30dea)) (q (w 0x1dc1df88bf115e 0x2a24461865b0e46 0x6ee0078019002a 0x22e42f681891899) (w 0x2ff429f85cd0b26 0x2c4437986f91f02 0xe141f984910c56 0x6bc0dd86970c42))) (q (q (w 0x210c45d873d036a 0x2a24461865b00ee 0x1d240078019002a 0xe141f986d7077e) (w 0x1cf40dd86970c42 0xefc0da81af1176 0x210432d80771086 0x3c00c807902aa)) (q (w 0x180433e41bb802a 0x554420811d0376 0x189400a800f0032 0x350c28a411d80f2) (w 0x132c3b2812f19f6 0xe14303868e82ab 0x2468788148377 0x1e1c28f80c90992)))) (q (q (q (w 0x262fc88bf115e 0x281468483bb07e5 0x24620878d0ed6 0x37c0dd81c518ce) (w 0xe245378e110386 0x34142fc88bf115e 0xadc32787490e52 0x210c1f5815510b2)) (q (w 0x54007862510a6 0x37c65b40098032 0x244618739106a 0xfac0aa86010996) (w 0x6400788531086 0x2603c80150c4a 0x210c53781bb1a51 0x6400787290c9e))) (q (q (w 0xac7b24239802a 0x372c5e886a71716 0x1454413836b076e 0x25f409783070672) (w 0x6cc11c88590eca 0x132c45f88af0362 0x3c429864f1086 0x228a11cc0150032)) (q (w 0xb5442c81bf060e 0x5400780191c22 0xe3c06f8238871f 0x305c76588c48473) (w 0x374c2b688b90876 0x214c70484cb140e 0xe3e0078019002a 0x3c00c87651069))))) (q (q (q (q (w 0xf4466c43fd802a 0x132600a800f0032 0x16ec1b681931171 0x1324287843b0e16) (w 0x3a042d38779118a 0x1ce41c780df07fa 0x22cc11c88c31c12 0x210c26580790012)) (q (w 0x5400c800f10a6 0x1e5461b88348013 0x643b3900f1186 0x1a5c2658015001e) (w 0x20d40708f468473 0xadc39488af003a 0x6400a800f10b2 0x2bc44e188c281c3))) (q (q (w 0xd1402781e901c2 0x1d744628beb14a6 0x132c34b82390e1a 0x216415b88bb0e7a) (w 0x38600c8015001e 0x211c3b3875d0e19 0x13c429f89c90f1a 0x210c2658e1101be)) (q (w 0x1ca400a8019001e 0x230c5788d028473 0x210c0aa88590472 0x55600a8019001e) (w 0xa943b28d0d12f9 0x209c31080e10473 0x1cf40aa8e450742 0x6bc0d980091176)))) (q (q (q (w 0x1e431281b50362 0x3c00c88531086 0x15dc19a4009802a 0xc146cd88b90aea) (w 0x1ff43a0882b05ca 0x8cc4218009114e 0x214c11f81af0366 0x2600a800f0032)) (q (w 0x72070c65d18a1 0x3c00c80151af2 0xbcc62d8f0682ab 0x137c37b86f30056) (w 0x153c3748f811ade 0xdaa119c7270e92 0xa9471e8b0b0676 0x17b424886991536))) (q (q (w 0x22fc3c5878d0a7e 0xd9c177423f8cba 0x1d742de823f0dee 0x3c429874903d2) (w 0x281211fc0150032 0x15641478299057a 0x294c4fa84750a3a 0xd144d089c91c62)) (q (w 0x22e40cf823f118a 0x54c19588c30466 0x209c32e81e902aa 0x6bc0d982e50612) (w 0x1c9c03c88bf115e 0x2164453811d0012 0x2600c8015001e 0xd140708c9d1d35)))))) (q (q (q (q (q (w 0x40c0aa40e183d2 0x1c9c3ea4155914e 0x14541b38ce88467 0x209c0f48b8b076e) (w 0x1c1c39f883f0612 0x21640aa80090e02 0x54007801910a6 0xc1403c88a7023a)) (q (w 0x6c411c4009914e 0x3c18388270366 0x18820aac019002a 0x16f450c41b18d56) (w 0x3c0aa88528367 0x52a0aac0150032 0x399c185414b8af6 0x228c08b86288473))) (q (q (w 0x384406f8f2f05e2 0xdb40c4818f10c2 0xadc03c87490686 0x3c08e815510b2) (w 0x260048019002a 0x1f62007c0e5121d 0x6042ef40158786 0x11ec1f340198baa)) (q (w 0x6d40d7833680f3 0x5563b2897c823b 0x269a0d7c34f1945 0x18aa0dac3870d3e) (w 0x1e2211fc62d0796 0x15dc27743359162 0xd9e2de8af8866f 0xec422e84510181)))) (q (q (q (w 0xf2e24a8a66871f 0x1da41a28a9d1c61 0xc2441343fd8e46 0x216c4df885f1dd2) (w 0x1d8408b88410cda 0x144480688591d3e 0x241bf8dc31aca 0x216221dc57d0f56)) (q (w 0x164c08b812f1372 0x1d847d5885a8993 0x10ec2c984c90a2a 0x62c0c783c910c2) (w 0x10ac218837f086e 0x35921e4c0090702 0x211c3ae843b8b7a 0x211a1e4c0090792))) (q (q (w 0x1d843ae885b1b4e 0x241c0837f0a1e 0x267a264c3c9108a 0x268442c451f8e8a) (w 0x211c28f8515025e 0x211426485930b7a 0x241c0837f0792 0xf240c98ee28793)) (q (w 0x242158431086e 0x21641a288468793 0x211a264c7650eba 0x3b8a28fc3c90696) (w 0x132428f81930876 0x10ac21884370792 0x38721e4c36d0012 0x10ee004838106fe))))) (q (q (q (q (w 0x216a264c69f0f11 0xe0c32586550c8a 0x3a1228fc00906fe 0x10ee1e4875d0876) (w 0xf220dac5590369 0xf2621d88470696 0x1b5221dc73d09e5 0x169e322863f0506)) (q (w 0x8fa314c76915bd 0x13b2316c8291042 0x29ac646468f8e82 0x3232385c64b0cc2) (w 0x1c36330870b0e7e 0x373406f8aaf1ac1 0x2cea3a2c8430e5e 0x6fc4468bdb01be))) (q (q (w 0x210c3a2883f0d32 0xe041be866f00ee 0x10ac21883c91962 0x2a244228009086e) (w 0x10ac21883c91962 0x10dc7f18009086e 0x1d16004842b0862 0x1cf433d8a8914d5)) (q (w 0x157c7bc47878706 0x1b9c36f81c30ed6 0x1ccc6b48fa1126e 0x19e442d87958d32) (w 0x103c209801d0922 0x211433080911a76 0x1e1c41f84ed0e72 0xe041bf837d06e6)))) (q (q (q (w 0x10dc7f183c91962 0x209c004842b0862 0x1a6480847878e8a 0x1cf439c883f108a) (w 0x16323eac7870a7e 0xf246588a89020a 0x242158431086e 0x1e5441f47fd8f0e)) (q (w 0x104c248864b0cf6 0x211400e8091081e 0x13cc3fe8d930aee 0xe041bf837d06e6) (w 0x1e1c3a288271fc6 0x10dc21584310faa 0x24420943738012 0xdf41b9885b0cf2))) (q (q (w 0x10c421b8fe306fe 0x1d1441380090856 0x7847a0885886e7 0x1d2c32a851f079a) (w 0xdf46468a0d00ee 0x210c3a2882706fe 0xf241b98b0d1962 0x24218842b086e)) (q (w 0x1dc3a1870a879b 0x210c658837d0706 0x10ac21b83c9161a 0xf3430080090862) (w 0x1da1e6c37305a2 0xf2465883cd0c96 0x242158431086e 0x210a1b9c3731086))))))) (q (q (q (q (q (q (w 0x2a243868077161e 0x32c41c0837d0706 0x10ac21884370792 0xdce1b9885f0012) (w 0x2caa1e6c6b50c41 0x147e77a862104ae 0x3e02127c24f04a9 0x3a0a12ace2f0dee)) (q (w 0x1cf427f470b8d72 0xe04544884509da 0xdcc33680771086 0x10ac21883c91962) (w 0x13fe004837d086e 0x1c8c27f853f0f19 0xf246588a89108a 0x2421b842b0862))) (q (q (w 0x1cf47bb862089ff 0x1b9c34b8699191a 0x210c391837d0706 0x2a24422866d00ee) (w 0x10ac21883c91962 0x1bdc1b98009086e 0x2c3c42f438389fe 0x210c1c0837d0706)) (q (w 0x32c41b9866d00ee 0x10dc21584310792 0x210c59d83838012 0x32c41b9866d00ee) (w 0x10dc21584310792 0x217c703800906fa 0x1bdc1c1853f0d1e 0x1dc391884309fe)))) (q (q (q (w 0xdcc544866d108a 0x10ac1c083c91962 0x2421b837d0862 0xe0e2dd8dea86e7) (w 0x140a27fc5b71bd5 0x57a386c6ed0dea 0x397c53547438f96 0xd42084745881a)) (q (w 0x186412d845503b2 0x424279425b94d6 0xb6407681c88823 0x214a3c3c2b905ae) (w 0x214a3cac1270256 0x28a23eac07d010e 0x2f423fecf0d01d6 0xa8c7b8480395c6))) (q (q (w 0x12b42598c1e902b 0x36c2a789929033 0x1cc446084dc906b 0x12642a985de907f) (w 0x21060218ad08aa7 0x24da42dc2a5203d 0xadc72848618dee 0x307a446c9131107)) (q (w 0x16ec2db8b3f1942 0x244a457c73d0996 0x1e444f288471966 0x37c26581b713fe) (w 0x22c64ae8e4d007e 0x22ce06f82d513fd 0x265c45048b5836e 0x13c467d89130aee))))) (q (q (q (q (w 0x132c39e88b5115e 0x33ec4ca48af92ba 0x50c0c485d90b26 0x10c74484f10a7e) (w 0x22d439e84cb09e6 0x22de457897712ba 0x132c279838517b9 0x22c445a894d0e7a)) (q (w 0x1b4457897712ba 0x120c59f48af916e 0x22de42585150a56 0x3a24457908d0ec2) (w 0x231427984f10086 0x22c44ae873d0996 0x132c45b48af916a 0x122428848b18ec2))) (q (q (w 0x3f1c66d4489890a 0x16042b78010916b 0x1ce47ae8992916f 0x14fc5b884f311f6) (w 0x3a244208043007e 0x260439284cb036e 0x1d841ee8b189177 0x15cc2b38010917f)) (q (w 0x287c4c448c19082 0x32dc1c289e1119b 0xb443a089ff16e2 0x1c9426581b703ba) (w 0x22bc45d8e8b1302 0x3b3c289490f92ba 0x210427987010a2a 0x243c01f80430996)))) (q (q (q (w 0x257445788bb0b96 0x13cc2dd8400921f 0x1006265803f1182 0x307c42385bb1be1) (w 0x13cc2b9856701fe 0x10040ee87410d1e 0x27f40ee44018996 0x243c4bb84010086)) (q (w 0x25f64ae88af1176 0x159c4d3c5171975 0x25f42788ddb196e 0x100402181dd0e82) (w 0x132c45d890f12ee 0x35fa200c8af12ba 0x22ee26585b70ace 0xd8c44681f91ae5))) (q (q (w 0xf8c46641f987ce 0x32ec1cd8bb903f2 0x77c2418231046a 0x1d0428a851311f6) (w 0x1c940db87010e12 0x264c02183851302 0x77e45d84cb1ba6 0x77c6ed89a7196d)) (q (w 0x77e02184cb1176 0x27844c48ac5143d 0x260439284cb036e 0x171c28941f9870a) (w 0xecc3808429085a 0x132c0ef81f9196e 0x77e0218e890086 0x23320fcc2890da9)))))) (q (q (q (q (q (w 0xf8c76443638e4a 0x10c26587610a2a 0x2b141b141df83be 0xe144c081b703be) (w 0x3a244ae88af0802 0x1d0467041df8086 0x1ce4714899286c7 0x22cc27784f30a7e)) (q (w 0x2ed44c084cb036e 0x77e4ae88af03be 0x5aa200c24906e1 0x542457c0cd01a6) (w 0x22ee0b988b38a62 0x26521b1c4cf06c5 0x2382169c2d305ce 0x1fc42348cd97ee))) (q (q (w 0xb4e16988cc921f 0x2f04278873d03b9 0x25343c8890e83bb 0xa8c10b86731d16) (w 0x23ea466c06d11c2 0x6dc1838309111a 0x22d2446c0af1326 0x7a40ed89890c2a)) (q (w 0x19c387871902e6 0x2f044e982e115aa 0x13bc51e892b0616 0x41446285770286) (w 0x205444041db91c2 0x18560c9897685c3 0x1852420c8410aee 0x25ac420818903b6)))) (q (q (q (w 0x111c227802e83b7 0x1fbc41287df01e6 0x32bc3b582c108ce 0x1b9c7c086e9183e) (w 0x16042b78c411eba 0x54c49c898f0a7e 0x1d2c4c98723042e 0x25740ef896b015e)) (q (w 0x30c26781dd036e 0x1ec4a688470ce6 0x1b44668881011e 0x2314082884103b6) (w 0xb4c4ae81df036e 0x62c450402f91c2 0x5ca017c2d3005e 0xba079c16d15fa))) (q (q (w 0x77c4b5895d111a 0x8346158142805f 0x12547dd416d80da 0x7762db88fc83b7) (w 0x13c20efc3a30821 0x41419b420d8ade 0x133c07f84f08583 0x63c6f040ff8e82)) (q (w 0x153c5f985de85a7 0x10460948514866f 0x113e21484330b19 0x185665483d10021) (w 0x17c442f8a7b02dd 0x3f7c78287610882 0x3f7481a87370bfa 0x383a0b7c64b1766))))) (q (q (q (q (w 0x1106295847d08a6 0x37a22f8c9f709e1 0x12b470747ef874e 0x15ec6d148418966) (w 0x4040a14847885a 0xa2614480a8911b 0x2316096812910bd 0x2242558f2b15f5)) (q (w 0x243e2bf84ec919b 0x204c661876f08f1 0x18b249cc81f1042 0x21a2316cbdf18c6) (w 0xd14517497d873e 0x2f7403783ce932b 0x269e24f86711576 0x4ce099813110bd))) (q (q (w 0x17bc2fa85b71081 0x30242bd8e0e9387 0x270e0d089c30ad6 0x3cda4fec3b713a1) (w 0xf8c64a49ff86a2 0x28ae7588380940f 0xedc1eb864711e5 0x290615e88aa947b)) (q (w 0x221a49cc939047d 0x32fc7074a579c2e 0x14d438f4a7b8e7a 0x33606680d10a26) (w 0x14bc45880d50e3d 0x132c06684f109e6 0x3362fe87610e7a 0x1032068c66d11d1)))) (q (q (q (w 0x40d43db83d70882 0x192c06883a11b32 0x2a2678988c49163 0x332458c8b11765) (w 0x8ec16740cd801a 0x192464a871f0daa 0x37ac1f185351cc6 0x10b43b084cb1bf2)) (q (w 0xb3c729885e859f 0x1cf426588a7019a 0x231428a42cf8bfa 0x14d63b0885f07c6) (w 0x117c310803f01f2 0x383c59f8ddb09da 0x17f439e84cb059e 0x376472988c4807f))) (q (q (w 0x1d8439e84cb007e 0xb3e73189c6807f 0x2a766888e3907cd 0x342144c48d0511) (w 0x1dc4754abf896a 0x1cf41d94ac591da 0x13bc27884510812 0x23ec638888695a3)) (q (w 0x11045c7857d095a 0x177a571c47f14b6 0x2c2e2488afd8326 0x2b8c588c8ef0a7e) (w 0x14fc248840495c7 0x114c7078571110e 0x2b8e5718e6911de 0x3f7258cc7651a6d)))))))) (q (q (q (q (q (q (q (w 0x1447834b21860e 0x14627e89a30056 0x238c47789af11f1 0x40d24d1cae31642) (w 0x10cc25b8d1107ae 0x23ec57184530b0e 0x14a447649a39346 0x268e29f88ef1346)) (q (w 0x15ac590c2a914ad 0x21a422984a91c1e 0x268e06889a3157e 0x2afe2548eb51c1d) (w 0xe8439e85fd14d5 0x2b8c229864b1766 0x268e81a89a301a2 0x12a4594cd5111dd))) (q (q (w 0x114c29f84911c1e 0x2cae22087b711da 0x23b459585671651 0x110429f84910f6e) (w 0x161c296850e9653 0x23b43b08abf07ae 0x110459488eb00ee 0x2ca64d18ae308a6)) (q (w 0x23b458c899711c5 0x14b4475888700ee 0x110470785670ad6 0x2de2595c9a308a6) (w 0x181c47885fd0482 0x85c59e86e503c2 0x231c1538073042a 0xa5c1508e028483)))) (q (q (q (w 0x1b94379876b0eda 0x23b214bc69915be 0x22b43b088fb165e 0x3b5433b88e30c7e) (w 0x239414b88f10bfa 0x11fc233849111ea 0x904256886908f6 0x11fc23d84ad10d2)) (q (w 0x268c29f84911656 0x2ca44748ae311f2 0xa5e2488d508483 0xa8612088ef0a7e) (w 0xa8447687610f31 0x12dc66584330b0e 0x2b8c22984410482 0x2eac4fa42419652))) (q (q (w 0x181e47d82a186ae 0x181a56fc35713e9 0x181e58c88e31a22 0x23c2594c997110d) (w 0x15ac5944b2b8d32 0x14b458c88e31622 0x114c22088a70c2a 0x383c29686069623)) (q (w 0x110458884530952 0x14b657188f90482 0x21a468884ab1c1d 0x177c4d7819111f6) (w 0x4bc471852d11de 0x14fc2488b110a22 0x2b8c47c84530882 0x1e47468ef68a5b))))) (q (q (q (q (w 0x34445a388fa8c0f 0x14fc2b3856b0c0e 0x23e4120852d0882 0x1ea22f4c5e915c6) (w 0x2eac71b46079366 0x11fc434860711f6 0x17a47078841179a 0x268c22984410bce)) (q (w 0x17a6120852d11d2 0x1d946d3834511c5 0x132c3d4850f11f6 0x12dc66584330b0e) (w 0x14b422984410bd2 0x2b8c47c824111e6 0x90414b88ec8483 0x2c8443444418a7e))) (q (q (w 0x23bc2bb85671082 0x23b403b88eb0882 0x181a120c9a30482 0x3312220c47f08f6) (w 0x1a64605452d868a 0x202c40d887a8b0f 0x31047bc89d7052a 0x124447a88e50e46)) (q (w 0x195c34f86a10a36 0x1a644788c0f11d2 0x17a647584cd0482 0x344447d86b9162d) (w 0x2e8c1dd88ed104a 0x303c47485e9076e 0x1a8434c869f11e2 0x146c12088f511ca)))) (q (q (q (w 0xeee31288eb099a 0xedc5d18d1111d9 0xeee1dd86e68bd3 0x21a2303cd3b110d) (w 0x3de240dc4b5194e 0x1a64653487b9f42 0x303c25a88f110d2 0x268e32a82410922)) (q (w 0xb4213829f19ed 0xe2467c85870dca 0x17e434c8d6918ce 0x23d447288f10713) (w 0x1d2432a851b0922 0x13344d188e90e46 0x26ce4f48a108b0f 0x17a41f94ae385ce))) (q (q (w 0x2b8c47183fd11f6 0x90424884f113ee 0xe1439e88e9099a 0x13344d1858711d6) (w 0x23ac31286550e92 0x9042c3873d09da 0x2c4a2c3c8eb099a 0xe8447885e98bf2)) (q (w 0x155c4438d3b070a 0xeec2c388ef096e 0x10b421988eb0482 0x161e1548daa8777) (w 0x238c1db83451f71 0x23ec4628b190a22 0x133421985b71432 0x296c3a486550c4a)))))) (q (q (q (q (q (w 0x1f3c6cc8ff895c7 0x1de42168433096e 0x2c447a98ae29623 0x3442571ca5b0482) (w 0x286425b8e2d07f6 0x1bac52d8ae31cc6 0x23ac31283bb11f2 0x12da1ddc42d0866)) (q (w 0x398c59b87b70f96 0x9043758a5b007e 0x1df4216843311d6 0x2a404080b6807f) (w 0x43c0798def04a2 0x2866005809516d2 0xb041d9873d0be1 0x9040a981a11432))) (q (q (w 0x10cc25c84b7099a 0xeec479803f085a 0x265c4d9403f91d6 0xfc1ddc8870767) (w 0x101624f8404807f 0x1d34479842f11c5 0x28bc47945f18e92 0x316c68349b386ae)) (q (w 0x2b8e46289e09433 0xdd20b7c16f14b5 0x28845d543758056 0x38cc47d4b118d6e) (w 0x13741ba84de962f 0x18b475686f90b9a 0x3f7c1b9437597be 0x19406a82ff030a)))) (q (q (q (w 0x383c2688e8f0e3e 0x19d432286c914ee 0x1cdc1eb8a210bfa 0x3563bb8a5b0eba) (w 0x164c0c2cc790f91 0x18b63bb85dd0b9b 0x1d7431686db06e1 0x2c4447d86a311de)) (q (w 0x23bc0c98a5b0d6e 0x1adc58888fb0d46 0x305c820462d94b6 0x2c8652d84cb1b32) (w 0x2b342ef849706e9 0x146c2b888870332 0x296c27c88f511ca 0x23ac316860107d6))) (q (q (w 0x23cc3a48b21184e 0x14fc0b7878301aa 0x125c5ff8374966f 0x221c0cc8acd0bbe) (w 0x14fc59b8e0f2012 0xfac27c88f511ca 0x21a4475862d0c02 0x1d245908c271152)) (q (w 0x305c0b780d511e6 0x1f221bac78314b6 0x2b3412e85931fde 0x1e9c44384650332) (w 0x1aac1ce90090962 0x1ddc52d875d0e6e 0x238a59dcb2111d6 0x17dc178871f05fa))))) (q (q (q (q (w 0xce41db862b0df6 0xb3c3e4850f022e 0x18b41ba8b3b1cc6 0x22a44348a5b0eba) (w 0x23cc3a487770e6e 0x231a17ec16f01aa 0x3d8c19c867b0662 0x383c30a87c90956)) (q (w 0x21a43ae88a71cc6 0xbf426887771152 0x38c63e433194b6 0xa9410b82110056) (w 0x231c0db823309ba 0x277431088870a7e 0x1aac1ce90091676 0xbf425e87190662))) (q (q (w 0x22a443488eb07d6 0x5bc5908c270e6e 0x9f463a80ba81c7 0xfac21484610da6) (w 0x90406a8de510d2 0x103c0428a2a8467 0xe141198e630c2a 0xdd425e84d309ba)) (q (w 0x229c29f8241166e 0x22a443488eb14b6 0x2160718b21184e 0x8ce45483eb18e9) (w 0x125c0c484011099 0x38f405f86e1093a 0x146c463827d054a 0xf4430a867b0da6)))) (q (q (q (w 0x229c472840f082e 0x22a4434862d0c02 0x3540718de502de 0x8ce3c18a5b0466) (w 0x23ac26e83851616 0x18aa17ecb21184e 0x12f437c850f076e 0x1c7c58c831a8663)) (q (w 0x18ac268853d0bee 0x1cdc45383b70c2a 0x1d2473180850eee 0x18b43ae80d511e6) (w 0x31b21baca5b02de 0x8cc7b18a810c22 0x344470784ab0d9e 0xbf42a8888706ea))) (q (q (w 0x18b44538e630662 0x172c4758a5b0eba 0x2c8439b88a910d2 0x5bc06a88f30e92) (w 0x1e9a119c08501c6 0x1aac80486d31e02 0x38c04282330852 0x1ddc39b88a910d2)) (q (w 0x2ebc556408581aa 0x338c56780e38312 0x1a8c4b387cb0672 0x35452d808511de) (w 0x19d41418644810b 0x1b543b083d70bfa 0xd2c7dc40d58da2 0x8ce1db83d711e6))))))) (q (q (q (q (q (q (w 0x45c5648dc311c5 0x39842c982330a22 0x18b404288fb0e8e 0x296a042c16f14b6) (w 0xd1475c42339b86 0x45c3a3823311c6 0x28f42c98a5b0a22 0x398404288f114b6)) (q (w 0x231c1c8892e8467 0x3c9c33c88eb0c12 0x1dbc159892d1d66 0x27c40f081170de6) (w 0x239474d89b918de 0x1b0435b88f111ea 0x8cc5d583d70d7e 0x5bc471834514b6))) (q (q (w 0x144217ec085178a 0x296c1198bab07ae 0x2db21bac2fd0b26 0x45c1c8c2ed03c2) (w 0xd1417e859306ea 0x2eac1eb86b711c6 0x25f217eca5b0466 0x296c28b8e0f1b56)) (q (w 0xdd453188ee86eb 0x1924152820106e6 0xc1c38c84d1118e 0x1d8435b8e3f085e) (w 0x8cc5d583d705fa 0x296c17e812f14b6 0x21a43e589c28467 0x62c0c788ef110e)))) (q (q (q (w 0x104a17eca5b0326 0x231c33c8227190e 0xbf41b7828d054a 0x2241a182ed03c2) (w 0x38fc462812d11c6 0x23ec52d83d7025e 0x3b421bac1170466 0xbc40f782bd057e)) (q (w 0xdbc14f829505da 0x238c00f834305fa 0x23d4472812f118a 0x45c11988fb14b6) (w 0xdd61ba88f30e92 0x296c2658e09059d 0x125c2a08848893b 0x23942c985dd0bb2))) (q (q (w 0x23ca308cbdf11ea 0x116c80c462d986a 0x14263838509081e 0x17c428a89fd11e5) (w 0x214478816f13c2 0x23ec1ba8a5b0eba 0x9047fc45f18466 0x1b460448d408d9f)) (q (w 0x296c3dc86cf0a11 0x14263838777010a 0x14441db83d70c59 0x134470786d10a12) (w 0x1adc24485f109a6 0x214478816f114e 0x8cc47d837514b6 0x177c36d836e8913))))) (q (q (q (q (w 0x21a47a688870aa2 0x23cc3a489d1175e 0xedc1eb83d90da2 0x1f2428884d30672) (w 0x23c40b788a70a26 0x296c3bb875d010a 0x23ec1ba849d11d6 0x1842042c4890466)) (q (w 0xdb41b88347053e 0x23ec1ba849d11d6 0xc5a042c0850466 0x145c5c18e69050e) (w 0x23bc35189670f96 0x1ddc52d88a7010a 0xbf41ba823311f6 0xc4a042c23311f6))) (q (q (w 0x41e42ec416f857a 0xbf62148db08467 0xf3a18bc3871595 0xdd61f983f9009a) (w 0x17ba244cb2f11c5 0x393a24ec5f30482 0x36e2064c5250192 0x14dc30a450987c6)) (q (w 0x2a242088af901ba 0x1c04277839b114e 0x149626584f10e12 0x1d742c989b311f5) (w 0x2b8c09685150a22 0x2c65983d911c6 0x2ca22f8c8e90996 0x3e427886118aee)))) (q (q (q (w 0x4245c8462d90be 0x144c380862d0d9f 0x18b667d88e30996 0x23e421d8c2f11e1) (w 0x231409c8f53006e 0x3d2a316c4cb0c5a 0x3d2a09cc8c50272 0x3da447c46db8212)) (q (w 0x1b6c42f80f91ba6 0x16ec2db8e0f0ae6 0x18b6265862d0b26 0x325447980e111c5) (w 0x1f402e8509118e 0x386265862d025a 0x4bc09c861111c5 0x132c07088fb1706))) (q (q (w 0x21a429088e881c3 0x4e404080890a7e 0x16041194139918a 0x23ec4e382cf0b26) (w 0x8ce29f84cb135e 0x15fc44382cf162d 0x132c11988f915e2 0x8ce47181390a7e)) (q (w 0x1604151c2a314ad 0x33ec58f852b0c2a 0x231c07c85250466 0x31d4048808910be) (w 0x148645388e90be2 0x33ec292c5931bbd 0x1452119c53f0466 0x13bc38083852072)))))) (q (q (q (q (q (w 0x217c07c823309e2 0x1484458806d0996 0x21a42c98d9e8467 0x1846290807b1d62) (w 0x1c042508191142d 0x8cc04086cf10d2 0x8ce26585210c22 0x8cc070c0e111dd)) (q (w 0x8cc09c80e08467 0x2b9c595878a81c3 0xd0c6c188ef0aee 0x1bdc4718b290e46) (w 0x238c3a6834305e2 0x8ce2cc8a048273 0x45c462812f0271 0x23bc29f84048273))) (q (q (w 0x1ce47a988871ae2 0x132c09c88f915e2 0x29144784139918a 0x2a2472688f90a7e) (w 0x42409c88e9010a 0x34f42f84139918a 0x27dc07c83c9031a 0x2e0c47784d90212)) (q (w 0x4e426589c70b26 0x319c0dd8d688943 0x376c39c88f90d32 0x132c16788b10942) (w 0x63469e44a18272 0x367c4348f4d110e 0x23cc1eb83e311d2 0x145407088a70942)))) (q (q (q (w 0x164c5c188ef0eba 0x128609c84cb138e 0x13cc2768af713ed 0x1284478873d167e) (w 0x23bc3ae8dd909b2 0x271c2e085931706 0x243a250c1390996 0x1c8c5e288f9167e)) (q (w 0x37642e084a10e42 0x132c3ae89c7059e 0x41451142cf8272 0x238c78d8cfa8943) (w 0x4e407084a11652 0xb3c47d834b0e8e 0x38464b88ee81c3 0x38616788fb0696))) (q (q (w 0xb3c47d81991a9d 0x2bc4443808511d2 0x3eaa290c0e111f2 0x23cc1a58fb9193a) (w 0x3d4c6e980f90a6a 0x38447c852111de 0x132c16788fb0e8e 0x383a070c8b10272)) (q (w 0x33c29e41398ae6 0x16ec70740cf89da 0x1c8c7bd42cf8b6e 0x14d63be8dfe8a43) (w 0x319c62e84011409 0xa1c53245f18e92 0x18463bb87c31982 0x2a2316c1a10bd9))))) (q (q (q (q (w 0x159c09c46cf850a 0x1ae411b8cc48273 0x211a36dc757068a 0x1c860cf800d0202) (w 0xec601e845d0761 0xe2c34c87e31645 0x11a623489988f73 0x1f8e09581271085)) (q (w 0x210e26284c71f25 0x1cbc54d86f72015 0xfbe1f784649093 0x20ea458c74b1561) (w 0xa941b782d10686 0x2316057883b91be 0x243e1f284831991 0x24b61a3833d0fb9))) (q (q (w 0x190e3b183db0c85 0x29624bec4d5148d 0x134454744d589aa 0x441d581b09333) (w 0x3fea0d8c73f03ae 0x43402249af8966 0x75c1d586209367 0x1dfc75149c38e7e)) (q (w 0x285e2bf87a693fb 0x288e39f81d31b8d 0x3ee07d810d06e5 0x43646880db11a5) (w 0x1ef632487bd0605 0x28ae73d8bf7118d 0x234a51ec18f10e9 0x2cfc30c4a479b16)))) (q (q (q (w 0x298e818824294b3 0x291a544cd8b11a1 0x3f2c523ca8900ee 0x28ae0c48a2a9513) (w 0x28ac0a181710229 0xad4384861908b2 0x1d8c54483390606 0x1741f182010bfa)) (q (w 0x6dc1b983db00ce 0x28ae18282591f8a 0x28aa52cc73d14b1 0x291a515c30702a2) (w 0x28aa547c3030672 0x8d435785fd14b2 0x2a3a515c373002e 0x2964515861b0e12))) (q (q (w 0x3f2c1f180170d5e 0x80403383db060e 0x298c3b185fd06e6 0x8040048763200e) (w 0x452515c37300ce 0x264231845d20b2 0x178c2f081430172 0xa2c15885c50bca)) (q (w 0x1c2438e82c90486 0x1c5c18187c90f82 0xc142fe8763143a 0x18c02e83e3002e) (w 0x8040338009060e 0x456515863506e6 0x1f241f187cb0b89 0x19c10087170f82))))))))) (q (q (q (q (q (q (q (q (w 0x28ac31a876306e6 0x2b1461382d88517 0x50c06f83ef074e 0x1f442f285e30bc2) (w 0x1f0415a87090516 0x1d8c38b83030f92 0x1741f183050bfa 0x19c1ed83071f96)) (q (w 0x1abc51586350402 0xa2e1b98017022a 0x3f2c1f183a7148d 0xce41b983db060e) (w 0x114c09f84ee8563 0xdaa164c0bb016e 0x93c12c82c91682 0x17f4544873d0c42))) (q (q (w 0x18c02e83e3060a 0x1abc1b983db060e 0x45414583390562 0xfba08ac373002e) (w 0x1184231845d08ae 0x1d8c1f08dc8849f 0x3e74502428b8402 0x2a0a158c9a116d6)) (q (w 0x1b643d842c98716 0x1da4807874706d6 0x3e4084843087c3 0x159c2b981a888bb) (w 0x219c5a08e1688c7 0x99c2218a048b8b 0x31041b8836d0f26 0x1bdc52945e1991e)))) (q (q (q (w 0x1e4e39e8d6c8bc7 0x35121b3c75d06cd 0x3b0c2ec85dd0a86 0x28ae3e586108f83) (w 0x1f22523c57d0e6e 0x298e3b386f3168a 0x20469884d310bd 0x1d94097814300f6)) (q (w 0x16ac8274a898346 0x13740c589b9070e 0x144425e88e3022e 0x119c1ee88bf1b86) (w 0x14fc2be8e69110e 0x309c47288f50bda 0x2812547c0e111d6 0x1b0435f876f1f4e))) (q (q (w 0x10f41a587b51402 0x164c1678ab198de 0x3632167c8e511ea 0x212c5478acb83ba) (w 0x21447488a7059e 0x23e458488ec951f 0x9243c54acf94b6 0x110c6394ae386d6)) (q (w 0x29a11ec23d151a 0x19547e94285850a 0x2c2e2ba8dce95ef 0x3ff2306c5750c19) (w 0x4bc3ca4b178cee 0x1d0e2dc87428f2b 0x29da561c19d1585 0x19ec7ea4a778e6e))))) (q (q (q (q (w 0xe5639f83949643 0x104227fc4d109fd 0x132c21d441189a6 0x6be3a981ae8877) (w 0x285a220c5c30881 0x1cb47b74a178e72 0x2cde3338d2c9657 0x1aa2555c7311555)) (q (w 0x3442346a98d0e 0x1c2e32b870a908f 0x27f255fc4af157d 0x2c845d347138e26) (w 0x245e335891693fb 0x1a2a17cc79705f1 0x1984695468b8e92 0x11a63aa84688f2f))) (q (q (w 0x20fa3aac72f1eb9 0x1d3c7dc483f8716 0x2bbe7898aee9643 0x165208dc3770235) (w 0x1cf41e243778e66 0x16563958802878b 0xcc2399c7571431 0x376469743318dde)) (q (w 0x1e1e39a87868ddf 0x4921fec74707f9 0x313c09a41258cd6 0x15560cc8554826b) (w 0x2de22f0cc3b0bc1 0x9ec054466b8412 0x241213dc0c10172 0x1052401c96b1c62)))) (q (q (q (w 0x19bc46f4a198122 0x2d1632a89869677 0x214248acfa91229 0xa6c77587ed000a) (w 0x13742ac855d0a8e 0xedc2378745070a 0x12fc06d888b16be 0x1c9c1f580770c96)) (q (w 0x111c1cb429b800e 0x3a74091829a872f 0x1cfc06d8b3b0caa 0x3f741828fd10bfa) (w 0xa6e03b8af71a72 0x52c1db85931525 0x3f345358745033e 0xa6c5048b5d070a))) (q (q (w 0x3f7439f83051fa2 0x36c59d864b097e 0x1dc69c8af70bfa 0x1dc32589148537) (w 0x1a5c72044478e4e 0xe1426d90110eaa 0x3cc12b81728a8f 0x3bd4079425784b2)) (q (w 0x141407942598bf6 0x50c5d888b48bf7 0xdca1fdc40907f6 0x36544d885b90036) (w 0xfec2fa85ed0f9a 0x186c6eb83a50e02 0x14fc12b82590c3a 0x111c06f854709ba)))))) (q (q (q (q (q (w 0xb4458a8fcd033e 0x2bdc59d85fd0536 0x1dc32584bf1a72 0xa6e39380db0012) (w 0x141c82586d30f91 0x1c04381903f06e6 0xb3403b43fb8462 0x7341fd8d58859b)) (q (w 0x1f34166902f0116 0x12d412c85ef0bf6 0x286450a853f0952 0xe141db859309ba) (w 0x45c624888b16be 0x192c25f8e67060e 0x1d2c39380db00ee 0x22e14d83090122))) (q (q (w 0x40d47f284471689 0xdcc1c2841307b6 0x37c07a81011412 0x1dc32583090116) (w 0x22e14d809101b6 0x2d1458a83092069 0x36c25f8077210a 0x3122166c08b0536)) (q (w 0x37c26e8e67070a 0x192c25f8b530aba 0xa6c3a5872700ee 0x1026184888687f7) (w 0xfec283c30911f1 0x22c14d80db0812 0x3ac7088ec68813 0xadc4c646d3913e)))) (q (q (q (w 0x3b47338a13022e 0x2b9422380df01ca 0x36c1f584090da6 0x1894045829b0412) (w 0xfec81942cd859a 0x1dc04582cd177a 0x10fc281408b81b6 0x13741c28413076e)) (q (w 0x192c25f8ae50aba 0x8243a5872700ee 0x3cca166c29b0122 0x141a1fdc18914aa) (w 0x67c1fd82cd0da6 0x22e14d80db0116 0x106a14dc6871059 0x189c4f142cd8596))) (q (q (w 0x1026336894a87f7 0x2b940688ad318a5 0x15740c38bbb1f96 0x42041db89cc8837) (w 0x1dc0458fcb060e 0x111e0088372887f 0x1cfc0e780fb0f8d 0x3f2c15a82b701a2)) (q (w 0x7ec0fb8e431776 0x420421f864503c2 0x102420d9089060e 0x2eec0c385fd0eb6) (w 0x36c3a580091f96 0x1dc32584bf0e4e 0x2cbc84041cf8116 0x192c7e584f91cba))))) (q (q (q (q (w 0x10240c38bbb0bfa 0x317a0fbc07701b6 0x41540fb81fb0b62 0x1d2c7e581870812) (w 0x1dc32584bf01b6 0x23a2045c08b039e 0xd4a0e7c901060a 0x29ba0e7c1cf0ce6)) (q (w 0x7de39185210496 0xdfc1c08b0710b1 0x1dac28e878c86a7 0x1f2c42b86108813) (w 0x36c4a9441b8b7a 0x141e24c8fac887f 0x1d842fe867513bd 0x1a1e2de87728c4f))) (q (q (w 0x1b4e3ae85bd1bd5 0x3c7a3b9c0fd1c25 0x2bc4aa47c78966 0x2bc44aa482d81b6) (w 0xc2a428c82d12c6 0x58c08180b70556 0x1e402e80631dee 0xcac561405d8a22)) (q (w 0x4b46b5843711e6 0x2c64485805d022e 0x17b40a384b50696 0x16dc6bd8539028a) (w 0x15f43438989117a 0x1760d080db12c6 0x11920a2c4ad0f8d 0x13744bc83850d56)))) (q (q (q (w 0x1dbc35f88091542 0x24a450087b51352 0x1c9c21e87831306 0x10720a3c9450696) (w 0x28147938833053e 0x1dbc36086bf1026 0x24a46378a010f6a 0xd2c05585cb1306)) (q (w 0x25e47f283eb1312 0x10f404c81472012 0x17b42c985bb1e3e 0x1a1c4c4805d028a) (w 0x6842be81530b96 0x17b202ec0db12c6 0x2142055c4ad0b76 0x20b44b1405d80ba))) (q (q (w 0x16f42c38988828b 0x37ec0a2805d10f2 0x161c43c41478afa 0x51c3e5898900ba) (w 0x51e22284c880bb 0x58e25281911aa9 0x107646f80af11a1 0x10de13582730c61)) (q (w 0x17ca264c4410be5 0x215a29cc5ef08a6 0x7a436d432f865e 0x22444645878cb2) (w 0x103422c83b48c63 0x1b6e32c8b848d0f 0x10ea3e3c5771af9 0x7a44d5443b875a))))))) (q (q (q (q (q (q (w 0x1852416c7490cba 0x159c60748338296 0x1ca45374851899a 0x41c07b884490b3) (w 0x22c21c89749117 0x223603b8b3b1d8e 0x252a174c08905d1 0x1ec42248bd9a7a)) (q (w 0xe8412d49158102 0x96e39e85fd1c3e 0x211609681291089 0x22344ad818b1189) (w 0x2196432894a9253 0x1f3241dc3091075 0x17b42fa8bc11362 0x21fc44f857715de))) (q (q (w 0x10a441d818f0316 0x20ee3a0810b1186 0x25a42c98b931b11 0xc142b9882b0bda) (w 0x274a4c6c41f0686 0x23124d8c4cd0ace 0x1144184898d0312 0x20ac4b4810b09de)) (q (w 0x24a44b4498d8ae6 0x20ea494c3091056 0x67c169887f095a 0x263477f8929113e) (w 0xd0c18488df1362 0x2312494c975083e 0x15dc44f818b0612 0x33aa462c9751252)))) (q (q (q (w 0x264c494cc51076e 0x1e441d49cd83d2 0x305c1b387a90276 0x16ec70c8987139a) (w 0x23144b484cb117e 0xc2446f8b3b0686 0x26c44c68eff083e 0x361420f483b92ea)) (q (w 0x2db241dc83b118b 0x261c2dd83d10512 0x7840f4827b15f6 0x21fc17684b5012a) (w 0xc240cf88df05a6 0x4b408b8d8512ea 0x25a41a188450112 0x263641d895b111a))) (q (q (w 0x26344e6c997113d 0x2c644cb8910931b 0xd2c25e89a90b26 0x1304261847293bf) (w 0x261a4f1c4e309be 0x4648004a0998a2 0x62c4dc84e11dce 0x40c44f85b313be)) (q (w 0x24d44c5814301be 0x21fc48a812d008e 0x237c393834505a6 0x256c44689690612) (w 0x277e4a580131076 0x156c2a4818b20e5 0x37c08189e3113e 0x21fc48a89df0286))))) (q (q (q (q (w 0x24d44c5894b05a6 0x4b4023801311be 0x107c1a2888d12d2 0x256c39389930612) (w 0x1d84592455b9076 0x7a435b898713c2 0x164c74d87b503c2 0xd142ad83d90a22)) (q (w 0x22344b4812d083e 0xc2441d895b11be 0xf5c592455b9326 0x1adc4c389e10ec2) (w 0x3a6c3da81e103d2 0xedc1eb8a0893bf 0x26344ef85930a22 0x237c59d888d12d2))) (q (q (w 0xd1441d895b0612 0x278e251887e93bf 0x50c036808107ee 0x31444c3884b020e) (w 0x25a44618511076e 0xc2459d88df111a 0x278a461c83b12b6 0x11b423980c3122a)) (q (w 0x262c03683f707ea 0x192438c851488e7 0x1d840a18473076e 0x7840f486b7130e) (w 0x3a6c3da876f009e 0x230c2c98a011372 0x156c445888d12d2 0x256c18488df1676)))) (q (q (q (w 0x277c4a583451076 0x3a541f644739326 0xafc0f385ab132e 0x7c23a8cb90dfa) (w 0x2b244dc82f105da 0xd142398117108a 0x25a416889351316 0x237c4c98747111a)) (q (w 0x20ec4ad87270612 0x23144ba4473883e 0x4a42698b828ab7 0x27cc44581429187) (w 0x11cc2ad88c305d2 0x20ec4ad888d12d2 0x4bc4c6891085d3 0x256c446896905d2))) (q (q (w 0x32bc52842e99076 0x79c15f82bd0fbe 0x262c1a182ed05e2 0x1d3400f88df126a) (w 0x45c09788451222 0x256c44689690612 0xa9479641e79076 0x261c0a1806d083e)) (q (w 0x237c70c83dd1116 0x79c5bb85bd0612 0x22344b484730ab6 0x25fa422c83b12b6) (w 0x24540498b371386 0xc240a18ef700da 0x1c64174894b1186 0x3c2c5bb83b71706)))))) (q (q (q (q (q (w 0x79c0ee88451dfe 0x25a423985bd0eba 0x156c41d895b111a 0xe1417186208127) (w 0x37c59184e112fe 0xba44a587270126 0x2e0c38c84bd0e0e 0x7744228eff1e16)) (q (w 0x11cc2de875d03ce 0x20ec4ad888d12d2 0xd0c16940938ab6 0x68c5d7887e83cf) (w 0x25d41a180930312 0x319a049c41f118a 0x299a171c7250c9e 0xe2c2718b230896))) (q (q (w 0x107e21c8a1085d3 0x383a239c4a51e61 0x2c6a2adc4ff1c32 0xdaa422ce0f07ce) (w 0x295c25386e304e6 0x2fbc40682951062 0x1e34373876b0d3e 0x129e39188e511ea)) (q (w 0x21a2418c2a91c2d 0x3de2445c831201a 0x269c3a485f919ba 0x299c3f08821018e) (w 0x11c417484271052 0x23ac1c58abb1802 0x1bc34d869d01c2 0x49448b8c0b1c7a)))) (q (q (q (w 0x199447288f5093e 0x13e4392808511d2 0x31e15288f914b6 0x1bc0a180df05d1) (w 0x23ea092c06d00e2 0x296c6e18e27059e 0x37c201482191f2 0x125403681250286)) (q (w 0x20841db83f3166e 0x23d41c5812f0346 0x21447486650c02 0x23bc47c8a5b0e4a) (w 0x38447540c7818e 0x23e452d80c7024b 0x23e40708a5a818f 0x100c52688ea8807))) (q (q (w 0x21447480c710d2 0x388c47140c791f2 0x20345ec40c7818e 0x9cc497860a8807) (w 0x24dc1b586f30ed6 0x2704236872b1f42 0x1a64605864d054a 0x31c47288f50cca)) (q (w 0x11b629f8a8c818f 0x19363ac8add05e1 0x29721d4c3a909dd 0x26d42fd823504ba) (w 0x1c1c197425d89de 0x12b427f8844865f 0x1872332c8410966 0x64c5f4475988aa))))) (q (q (q (q (w 0xf640478f4c908b 0x370a48ac511118b 0x23c248bc3dd0b76 0x68c547492f818e) (w 0x23a4339866b10d2 0x24bc39b8a5b010a 0x23ec3b18a5b025e 0x221c0cf849c925f)) (q (w 0x23ec1d98f6b0f9a 0x24be477892f11f2 0xa8a49ac20110bd 0x20401b88690582) (w 0x211201bc1090286 0x23ec47582a38a9e 0x1eb41b74845925e 0xa9424f8e3d1a7a))) (q (q (w 0x73c0c9808511d2 0x23ec10482e7010a 0x211447c492f925e 0x3845674845925e) (w 0x284447d8845125f 0xb9c508484585ce 0x269e38b87c8931b 0x1f224e0c2e720fd)) (q (w 0x277e38a84bd1a4a 0x278e4e080c7118d 0x1cf459f8dc71c1d 0xc3425e82909413) (w 0x7843898ea314d2 0xb9c0db81d50426 0x29a2148c5fd0c4a 0x29aa389c2431532)))) (q (q (q (w 0xe841e2861908be 0x296c7ee8ac50e7a 0x23c42fe89c10cea 0x16a427e4a1993c6) (w 0x30c2eb88431f26 0x29b4535885f070a 0x8041f2842908ce 0x23d44568641076e)) (q (w 0x231c422876311ca 0x73c562873d0bfa 0x1d2c52d89c105ce 0x2f2a421c8ed11d2) (w 0x11744878717149e 0x210c31c85fd0516 0x2b1439e83b713be 0x23c44e082e7039e))) (q (q (w 0x1d2c50c88a713c6 0x22b63b1884511da 0x1f2479f85b90fa1 0x2c09581150e2e) (w 0x18e445683e50026 0x21144218a5b0ec6 0x4564f188f11432 0x1df450482a514bd)) (q (w 0x217c2678ae90e26 0x73c562873d118e 0x229c42289c105ce 0x8040fe81e11432) (w 0x17f43b181150c92 0x2822421c9e311e2 0x229c3be8a9903aa 0x383c3f787d0915b)))))))) (q (q (q (q (q (w 0x22b479f810914b6 0x45432481fd1086 0x28640e78ac50ec6 0x23c42fe89c105ce) (w 0x13d2487c84513c6 0x1f2448784cd0a56 0x210c08483ad115a 0x73c562873d108a)) (q (w 0x7f44e082e71432 0x17f43b181150c92 0x221a421c9e311e2 0x34f4434818d15f6) (w 0x122c2df88ef1b3e 0xcd20c6c59308fa 0x2a6427a81d50a7e 0x6343e487150ece))) (q (q (w 0x1cf439188a7075a 0x1bc76d81ca831b 0xa94108821500e2 0x30c2678713048a) (w 0x210c22e818d10be 0x19240f081fd0402 0x1d8c47288a7022a 0x296c47c88c7108a)) (q (w 0x2b1439e88e90bfa 0x27041738a19039e 0x296208ac9e311e2 0x2ba43be8e0f0d5e) (w 0x1d8c100863710be 0x2114364873d0bfa 0x29ec0a48dac831b 0x1ec47781390942)))) (q (q (q (w 0x38dc42f897310d2 0x63438b8ae9054a 0x1d8c4538713046a 0x2b1439e85fd118e) (w 0x23c44e082e7039e 0x1b2436586b713c6 0x28644748845022a 0x24d4181418d9796)) (q (w 0x2f2c0c6871d099e 0x28640e78ac50ec6 0x2bb20c6c9c105ce 0xeb439e861908be) (w 0x11480282908397 0x3c6408b813d0a06 0x383c12781cb0c6e 0x229c38e84bd099a))) (q (q (w 0x1cf42fe88c711ea 0x23b4474874b0d6e 0x73c56283ad0212 0x270417389e311e2) (w 0x1b240c6800b07ca 0x13cc50c8845022a 0x1cf40c68109075a 0x23c450c81cf158a)) (q (w 0x4564e082e713c6 0x4bc4f087070e89 0xe9433a85fd07ae 0x23a404280c711e2) (w 0x1f220c6c9c1118e 0x272a0e5c5190c7a 0x1ddc3e841cf8b26 0x73c19287c90423))))) (q (q (q (q (w 0x172c24f8e3d0d6e 0x21140c686730ec6 0x27044638115025e 0x1f2431e8154831b) (w 0x389c5c187150e3a 0x4bc0c688ef0b7a 0x63608a88450ec6 0x164c2de8f1111dd)) (q (w 0x4cc453884a8523 0x23e2099c115031a 0x34f447480850522 0x164c2de88ef0326) (w 0x49408a88450266 0x362c4634115822a 0x4564e081150672 0x23a4092c12f1229))) (q (q (w 0x11cc2ef8869093e 0x2b1445381930a9e 0x40d41d9888709b2 0x67c3184133822a) (w 0x3bb4676885f025e 0x4cc47783b3110e 0x45481a8ac50522 0x19ac434418d89b2)) (q (w 0xb9c0808a891422 0xcd64748115206a 0x19ac2f6884110d1 0x217c2ad8a110af6) (w 0x2c640ee8707066a 0xb9c09788c3033e 0x23a43b28115206a 0x6344748fa511e2)))) (q (q (q (w 0x23cc148813311de 0xecc44384d9158a 0x6ca099c115206a 0x4543518821090a) (w 0x1ab4636418d91f2 0x1cdc35b8da9065a 0xfcc55d8aa51d5a 0x73c3bb88e5114e)) (q (w 0x45481a88ef093e 0xa4647c808511d2 0x21a4130819d02e1 0xcb45d7815118da) (w 0x1f246d4833906b6 0x177c29f8777114e 0x23bc04288e9093e 0x1adc71e8a1082e3))) (q (q (w 0x146438384d302e2 0xb9c14883b71d1e 0x141c5ff812f0eca 0x177c29f81cf19fa) (w 0x6344778193093e 0x136408a9035158a 0x4cc47c808511d2 0x64c24f85df1582)) (w 0x40d4562818d11de 0x214474811509b2 0x99c13311f2 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,67),(4,163),(7,14647097636781151133702),(8,119860593524869),(10,119989687954832939647385604),(11,119860593524871),(12,53332488618047),(13,119860593524883),(14,702641815212294172),(23,139649050722388),(24,515044718053547161499015979150),(27,557137399619864127656274853929),(28,66800826099900788803485832),(31,77077101615699180034621492),(32,66498963746517840032841861),(40,2393557092255555653961277946167317),(46,1139537164662710374),(48,13825794191),(59,6980034645),(60,1035942826683719814),(66,139101711269940),(69,15100207189),(73,16912916604),(83,122607224619151),(85,8302025743298712567953),(87,16980287575),(89,76775866388575340004229286),(90,9371648620262064889941),(99,98962824921129),(100,2150170652589545835751205056823317),(101,3691372576),(102,69823915677937124003561619),(103,340322912878049595222002457726033773895814),(104,109963243233332),(106,9372022475663905243337),(108,1491011),(109,16979255381),(112,118211795648564),(113,1013408883009896500),(116,126456051843101),(121,623988277361513036796581281932),(125,99516339626118),(127,120960574726291),(134,1139528367697362984),(137,7859209291242790887558),(138,127005875404852),(141,14647246270964299276292),(142,1099005867796832419),(146,67103315993887755591721105),(153,1148518522373709876),(154,2576158208575719640092998600474660),(156,8302030245798761365556),(162,139103657705574),(163,563017031415865413),(165,8302034745000006516893),(167,8449545647194900054152),(170,968378385771675814),(171,59380607868999),(173,29140078370836),(175,1153060607929073883),(176,120410550632592),(177,6510272529),(180,7416347802642181816360),(182,396185547180326756112685899785),(183,549473243359535130),(194,9408965512754617892896),(195,15436677225),(202,287232314694934548753382785030),(211,15089819494550180372486),(212,981897982156013608),(213,218259904036963),(214,224307217989731),(215,69826370822199),(216,76473007717344430653874309),(217,9408979014756534509774),(218,563013730800607305),(221,7858979576871375118373),(224,69826236964909),(227,1182076985717114726686936268536857535531229216),(228,10773348923201055662084),(229,42374213577181429352227435052864430230),(236,810742502202318980),(237,2515281263158786803705049527107612),(238,1108009218089869462),(239,1098995421161267333),(242,74355948493304302285168775),(243,3691323409),(248,4685995468907407097901),(249,10847144907794660253702),(250,69826907979835),(251,572025875844210733),(252,139654017433743),(255,9076838540037728886919),(257,819750800968704134),(258,1035927981531660455),(259,1035923583082487942),(262,9002997513400737833108),(263,238717721037144073),(264,141304358985952),(278,876585),(279,794665),(281,2150175607069564678944540112306220),(283,4538430527368699109414),(284,7416410871730206326932),(286,4686036001855420047430),(287,6612357717889013334045957464637512),(288,121510062096436),(289,102266259734690),(294,549471593487933463),(295,73752924623204366440267917),(298,68725651185684),(299,623988277361495025147052269716),(300,76171071383303461140668564),(301,5111741694122365014190089169174696),(302,41875144537143892433831998451098992784),(310,531454995955310607),(312,990909029768831124),(316,7047444454062500708488),(317,62871743399174749788635270),(322,122608365469839),(324,16040190086),(325,9408879933364500881543),(329,5192928284428645734132113135296674),(331,114905475416151),(333,98964436107371),(334,623991905946860888497117528197),(336,8486312991666697855028),(337,69827377766485),(341,837766848812695697),(343,62870489056614781230874760),(344,1416267480566151740312447612972859512242757676),(345,1071984270166769830),(352,123709353918621),(353,1144014372185038888),(356,3984965149814021595209),(358,8080498149338322731155),(359,8302039254095782469684),(361,4161085457),(362,3557064724),(365,454892702778335252),(366,756686656652083240),(368,139647641436201),(369,59380540940356),(372,2211045120614873819911350741155844),(373,8302034753246612160657),(374,34088551759894),(378,6715317457704702353462),(380,636377653311096785366848798888),(382,139653010940109),(384,105014636109975),(391,3837377684775725842509),(392,8523218991),(395,4280081520999218651209),(397,100067639189659),(400,851279847053607069),(401,1139514621721690274),(402,77380661294731186580938902),(404,19608465959816256919237476556824805382),(407,74357977846845786440712392),(408,74357129229002821289697363),(409,138551150149788),(411,563003285440143392),(415,604186376475573839181181763732),(422,77380661420849020725223623),(425,7932829615108083712054),(432,17047216310),(433,117111143178387),(434,2393586807955097247170312192294918),(435,1148541614467752086),(436,217710416355372),(441,9798992004),(442,807168341448901064183173947460),(443,3837377671029682577413),(445,1013431976714698897),(446,887298196832829572),(447,896305396087570564),(448,950348591616016516),(449,9076811512392852299911),(452,1393957207461306761122666076887215892844789812),(455,524947030216791854562606645380),(456,589329282357246507189560336406),(458,8707894651364685815941),(459,32946918257610494450909188),(460,11953940565911115702276),(463,923348437818286213),(468,990909029768396933),(471,1026937276964864197),(472,116561655931021),(474,70126110207823587592184006),(477,12080873524),(480,609136323133350497794323972231),(482,70126147137343280272277672),(484,118207298977924),(485,262468981064691778740520271876),(486,623995532724454862366916837540),(487,12027736550504854511622),(495,70126147096801536703266948),(496,69827377479733),(499,1035941177416278150),(500,1035945575865442438),(502,168799329948897488836578025599462247989268),(503,40546241087151246336802813209816236200),(509,314474553264254082973572980818),(510,8523849783),(512,7315234848),(513,2150158272584468679683760567369732),(514,53332488560669),(515,3099179117818564100100),(516,68727262142555),(517,3691380765),(520,135254360244371),(524,83021651173429),(525,631425893670446080635820359842),(526,756672912958324776),(527,53332152844328),(528,1008923424519667808),(529,981901280825409620),(530,563005485268770889),(531,15053020595190753755202),(533,923326993851793540),(535,1040449725517078711),(536,932334193106534532),(538,6308945975),(539,4353900032386247680047),(540,6510272567),(541,1031442526463230085),(543,1139536064278200407),(544,1153061706769506511),(547,981897982155833478),(548,3020234784),(550,557140121178733820759165435920),(551,1135030266232430748),(558,959380530956247174),(561,8302030245798761267240),(564,468430991934496847),(566,121504558719084),(569,6510313489),(571,69824827482185),(572,69827176489054),(576,393245),(580,6715425560590581162036),(590,9445746397713320378420),(592,1013427024684040328),(595,3651220003732326933076914052071476),(612,77380661308245835431665824),(618,74357940935341589365407891),(619,3837251556495415623687),(625,50583239688212),(631,120960574849172),(635,1130537661654278292),(637,1044949476249731207),(639,1108009218089869447),(642,108313439240333),(643,436895898267099168),(644,1040449725516660871),(645,67708074096648892068585638),(648,122060220711062),(651,1013428127551529110),(655,4949474988141426546028659145416852),(656,8523849836),(657,287234128083636942501774000134),(658,14966071388),(660,6510313559),(662,69827176546359),(665,76775866352537745550262422),(666,77380661402825826122817742),(668,1153045214564819104),(669,8560329692229227577479),(674,1031441426616492201),(675,70126146709430938404036629),(681,563003284903239712),(682,32040113293504824629190685),(685,609134509597083172950638649396),(688,2150173130585465956269840052797468),(689,108310284697685),(690,14647012053542475210756),(707,69825901027369),(709,1135030266232471708),(711,123155772080169),(712,53332622876701),(714,563005484932964393),(723,76775866388575340004491462),(726,1148541614467752119),(738,92368640737309),(742,9408965512754616852512),(745,1148541614467727558),(747,3837314620635906121735),(752,309520072064720171035324334112),(753,69827243204646),(756,68726389776452),(760,1293587518520403903601754245072845531844657184),(765,5111711973283744732749792606847120),(767,15436906723),(770,4058752127206894788649),(771,8117526766917052170268),(774,1139532216055480416),(776,633902378470275654318923940002),(778,8043748802220925706402),(779,58830852202569),(782,1062977070777794724),(785,1040425),(787,1040457422434017446),(788,69827377799260),(790,8302034753246813462673),(792,905311496569012357),(793,6912925781),(801,8560329705973458854023),(803,69825901404230),(806,391851654649405462),(809,8302034753246343700625),(818,4990042282926392593854348961914932),(821,9003042489464432959505),(834,19608263125801888902213445764866293766),(835,70126110248358183530209478),(837,58830784634918),(839,990909030104334517),(840,3837377684775725768740),(841,4353954053040781041705),(842,40877614981342250285970374890638090276),(849,1148557009174143191),(851,563007134804353069),(852,37480722248663321169739820),(857,46733808017437),(858,138554371571884),(867,311994441502579288907440308268),(870,495452590436827177),(871,113262516625542),(872,950370033166598281),(873,1148541614467727495),(874,139654017433774),(877,572016533216559145),(883,8389492828),(884,8389361747),(885,139104663273524),(887,609136020496080754006671147156),(901,572013784102264905),(902,67625804152854),(904,122060220711091),(912,123708816728197),(921,3837386691972967055367),(929,140204712927451),(936,68727664812117),(938,68725651185700),(940,8560320689428623818916),(953,1098999269652930707),(954,7181500496),(957,139102516822173),(960,74357940935341591244529847),(963,88255274563521079140515880),(967,463918595744276548),(968,125908377215123),(969,75566940564456010818404530),(970,100615448461398),(971,68726255427657),(972,1108007568553976006),(978,1153060608667254972),(980,1148536116574019782),(986,69826371108926),(987,1040453574143418569),(988,37783211976012154614128660),(990,42374132410403302446526724839958691990),(992,20771337609746077662833545067477958688),(994,1153061708313116862),(995,1013427027636887685),(1001,1751936540138848260),(1002,963863238788849750),(1003,1769950938648330244),(1004,1787965337157812228),(1005,563000536660877332),(1006,1751958533056086060),(1007,1823994134176776196),(1008,1842008532686258180),(1009,954863736451006548),(1012,572024230804701231),(1014,3252501),(1015,1031448024021835924),(1016,138546787041320),(1018,3219749),(1019,3252517),(1020,876598),(1021,3350821),(1022,522464290582994973),(1024,3252519),(1025,1144031965310795824),(1026,468400752277233669),(1027,1769972931565568044),(1028,2515281263158786803703400460992540),(1029,1783483730447679532),(1030,14352044320389790793794),(1031,1819512527466643500),(1032,1842030525603495980),(1033,14499618272979467206722),(1034,335889),(1035,720658413684662407),(1036,9371959419221404950654),(1037,557136191468897813023758614580),(1042,14942340130748496445506),(1043,756685010740740136),(1044,14610298737421724516418),(1045,120960709206197),(1046,463909248217456662),(1047,1031448024156020871),(1048,237585),(1049,4564091872093458728512109260570781),(1050,9371513496330056687701),(1051,549710364806472495737670254724),(1052,9297839136966555172918),(1053,138552760770684),(1055,3837377681477190885412),(1056,8302016732799110881332),(1059,8301958159064376705157),(1060,68723033874473),(1061,8523395679379461947524),(1062,307042076661112988414421516332),(1063,495453140394188877),(1064,1031448024424554697),(1065,963850593599782998),(1066,481942341511979081),(1067,134705074331846),(1068,3691421732),(1069,56627600605220),(1070,1008886589873487968),(1071,810728206269186100),(1072,8389435443),(1074,9298059801249372774417),(1078,17614360195764021198591594200123359236),(1079,522468140014542868),(1085,2535588436097249466163308612042796),(1086,778263),(1089,68723168157732),(1093,68010268698594049138262045),(1094,138546787311701),(1101,8560329695528098078856),(1102,531481384569970729),(1106,122407539720160235898421252),(1108,794641),(1109,2150098843603716459575852614696964),(1111,6936696433976968110220),(1112,17047404663),(1113,121508518387858),(1114,609136625549358428175966994583),(1115,995412629462950021),(1117,465521675725580317569332691084),(1118,9298059801251319365664),(1119,1040455223410835663),(1120,1013427027972497541),(1121,140202833797267),(1122,64987179291709346206105745),(1126,7637857377803532640389),(1134,53330475032593),(1139,5838921781),(1147,53332018634781),(1150,1108007568822427798),(1151,4280113054991763546148),(1162,67103315993876210384027793),(1163,1040455223410811063),(1165,2535563671855190644012429787316228),(1167,125357748199465),(1169,2353021977261153855499127815716868),(1170,15053034108739421585474),(1171,2353021977261153855499129225117702),(1172,4503227284614795707071154463514662),(1173,887309742778802308),(1174,213862125658156),(1175,117110068994100),(1176,68727664844853),(1177,5838921778),(1179,8389607525),(1180,11601985140022611045789817076392534123686339870786),(1181,4686027002354558885958),(1188,57180980633648),(1196,631425893117043759520488333460),(1203,1148557008301646014),(1214,74357940935342691024519315),(1218,8389353557),(1222,12281348136),(1224,5963285945831363350983996258435077),(1226,69825901346871),(1227,450589),(1228,76473634987712128990503090),(1229,463924093772251215),(1230,126456051867702),(1231,572025880072405054),(1232,69827377741879),(1233,4564069586754678591498570368344116),(1234,6383316631413488566420),(1235,631423777755100322561707524246),(1236,69825297276990),(1237,35667149065308140458000406),(1238,463922444504735766),(1239,68009641311112967805321352),(1240,123709756711093),(1241,59244043621148172366184581),(1242,66498963579883003948712076),(1243,67624126308374),(1244,69825297047574),(1245,51682885394454),(1246,123155772334176),(1247,531458844581601302),(1248,12282306612),(1249,8707894651364148945029),(1250,609138438975003871658447847592),(1251,1148539965200285846),(1252,69827377922140),(1253,6510329936),(1254,138548935098423),(1255,959382182841196677),(1256,4353927054535982620742),(1257,120960574963893),(1258,9408979022453115945148),(1259,60480052396080),(1260,64987179143083960426365063),(1261,65894131933376791251583111),(1262,73753182891143743537709225),(1266,30240126828564),(1267,7933005284632488460420),(1268,335901),(1269,9003024534998502449353),(1270,572025880072536126),(1271,6510067729),(1272,69827176415287),(1273,9408852905719019782279),(1274,69827377872958),(1275,81919253839900),(1276,30240126607365),(1277,12819111984),(1278,76473118411317473239965865),(1279,21104029996757394931255398484958101548),(1280,69827176415294),(1281,69825901232176),(1282,262470492037476332793191841836),(1283,1040449725718257799),(1285,69825901322327),(1286,9298271529816292950212),(1287,468396903650959368),(1288,3624304680),(1289,85765531172892),(1290,1044947826982305928),(1291,9335178530960543686844),(1293,959379434061930643),(1294,1148522920622260386),(1295,4280113056093489889316),(1296,1071983720276877513),(1297,8449626711987857039533),(1298,74356280566225577106915463),(1299,9335052421375286984858),(1300,522464290582978580),(1301,631425893670531651777989410978),(1302,1148557008301629628),(1303,69825901346878),(1304,9445872513899069612189),(1305,1153060608667254963),(1306,9224371956933029240979),(1307,4686004476659773489222),(1308,385041),(1309,37782953658532082238308398),(1310,123154966773793),(1311,1040445326731427912),(1312,2150098842696874520912291057254404),(1313,55528894308372),(1314,8389435484),(1315,631425893670464097783578378397),(1316,959379434061930644),(1317,905311496099233937),(1321,69822679760934),(1322,262161),(1324,71335183677961896652873934),(1325,139102583685172),(1328,8523218976),(1329,5172623582532897670569360605634630),(1330,9445881522749001547998),(1331,32039670540121858879045636),(1333,76171329691790631067287748),(1335,63775365832740),(1336,572013781216305199),(1337,4612208495364770930724),(1338,32040260759357278010900486),(1339,9335097462319832735945),(1340,9335097462319832735908),(1341,567044548113797287115417354292),(1342,531458844581601318),(1343,69822679785510),(1344,1139514621251829917),(1345,3984965149814021595204),(1346,604186074354943536044875022504),(1347,9003074085041039228997),(1349,55528894308390),(1350,69827377856604),(1352,1008898681883779112),(1354,1026920778988101686),(1355,9076811512392852299977),(1357,68727664967725),(1358,631423777459952433327421112520),(1359,6510329873),(1360,454914145604223049),(1361,74357940935341591244529842),(1362,8412616116498780954676),(1363,8412616117598292582454),(1364,563017029335531597),(1365,3984965150914137202761),(1366,1013408883009814544),(1367,67627750170644),(1368,923307749713625154),(1369,468427692459999300),(1370,563009334029361220),(1371,609136927596228781012104896583),(1372,68725651447876),(1373,454910296977907782),(1374,73753035317191154129543332),(1375,69823768085966836477624372),(1377,990895282651799685),(1378,963886880570277940),(1379,887272903971323924),(1380,69826370789398),(1381,74357239909521692459933829),(1382,436900846605959197),(1384,66498779337650835523969156),(1386,5838921766),(1387,9445881522749001547966),(1388,1098995421160382485),(1389,8560320698775009263749),(1391,69827377872951),(1392,62870636653085369849487502),(1393,563017031415742509),(1394,68725181423645),(1395,1031445275242373253),(1397,50780640244861321185919008),(1398,8560320698775479427205),(1400,139102651064477),(1401,4612208489316181753924),(1402,64874877460518),(1403,15436415081),(1404,1108007568553975958),(1405,936835043887792261),(1406,6510313552),(1407,631423777755100320911433457798),(1408,8117526716334215700521),(1409,8302025743298712887456),(1410,1098996520874180756),(1412,8523849815),(1413,1139534415615606868),(1414,9335034403677772824780),(1415,117112082825397),(1416,69218936178211705030828084),(1417,68726255534148),(1419,1040457422299537541),(1420,122060220809399),(1421,1108009218089869510),(1422,1108003719121903763),(1423,118210789040275),(1424,572014334193483838),(1425,454910297112125460),(1427,572025879938113565),(1428,98966515933236),(1429,68726725238869),(1430,8781695141208258961583),(1431,69827377684535),(1432,4538430527368699109446),(1433,9445872500153832251552),(1434,9445746396066401747101),(1435,454910296508121096),(1436,9076838540034976899143),(1438,468414497984487432),(1439,1031444175731146949),(1440,11275468849),(1441,463922444504809545),(1442,138553901154409),(1443,8523849820),(1444,14832099453),(1445,8707854109071897624645),(1446,69827377741886),(1447,69827377684542),(1448,720658413684662405),(1450,126457259827241),(1451,1035944471051493460),(1452,463918595878494230),(1453,9076843046387410083975),(1456,69827176489022),(1457,122604070346814),(1458,69827377815646),(1459,609138439011874827515152629926),(1461,69826236973103),(1462,8781690632659889864870),(1464,118211795779765),(1465,633901773896676366566932840608),(1466,1013430327111630998),(1467,1148541614467629206),(1469,59378527240209),(1470,1108010317802823878),(1471,222108462800928),(1472,8560329696077853819015),(1473,1148541614467727510),(1475,9408965512753543889007),(1476,9408965512753543241791),(1477,56631627399206),(1478,1153045214430617760),(1482,68725987065885),(1483,9445872501804441968788),(1484,69824827285557),(1485,63775365832724),(1486,1040416),(1487,1013431426018943123),(1488,959359089606967336),(1489,8486403092793753395252),(1490,77380661434359819607163062),(1492,14942340133497879494722),(1493,1035926878865449012),(1494,17047142463),(1497,125356406022196),(1499,125356540239926),(1501,15302459497),(1503,16913301621),(1504,8117526758669507674244),(1505,109963377180735),(1507,9408979013657022865618),(1508,824251100920053800),(1510,8486484173537817460935),(1511,563000536661114948),(1512,55528894382121),(1513,30240126844950),(1514,68726255165481),(1515,806209208646557718),(1518,468427692459982856),(1519,53332018831392),(1520,572022027553513510),(1521,46733808017428),(1522,2150190453584585897409895756611588),(1523,9445881522749001416894),(1525,69822679785494),(1526,15053020599039849799746),(1527,4612240021110173220910),(1528,138003139313814),(1529,68725181653069),(1530,53332488708128),(1531,335904),(1532,4021858607171692167176),(1533,531458844581347347),(1535,53332421550112),(1536,522470889196527684),(1537,572010485097168925),(1538,9445881522747390746814),(1539,130307430523052),(1540,9445746393866841620625),(1541,59380607877161),(1542,3691380768),(1543,1031445275242807497),(1544,69826371133495),(1545,7674777890300112208007),(1546,609136020754357694537387278470),(1547,1148536116574019785),(1548,1139527817807634633),(1549,69822679752751),(1550,1153060607929049303),(1552,62871559003799854209179781),(1553,995359295028215828),(1554,604184865318429929677188300880),(1555,14228553845),(1556,9408884439714182652111),(1558,4949492320208892266954423460503590),(1559,8523849829),(1560,4612154448320481894436),(1561,53331683303456),(1564,604183655986723406334272274580),(1565,68727262240860),(1566,37783285817029995511898167),(1567,572025878662783005),(1568,68727262117947),(1569,9408965508355497582782),(1570,4353900032388126597161),(1571,572024230804594735),(1573,8560329699926614810760),(1574,6375604247),(1578,4612154448320146350157),(1579,37783211994028203464949828),(1580,126459139391593),(1581,4353900032388126400519),(1584,35667149065323536305479753),(1586,860252403705200678),(1588,4280113054993441464356),(1589,77380587498732848476881044),(1590,9335151509363517784252),(1591,8523595835),(1595,9003002018100078477460),(1596,1564704),(1597,8523276329),(1599,563017031416061997),(1600,8523309088),(1601,302093037177446991626880040997),(1602,368672),(1603,108312969494662),(1604,483360),(1605,12080971831),(1607,563013731270107168),(1608,77078319285472674971369662),(1612,59380607868976),(1613,100066028150838),(1614,118207567093831),(1615,9408947493956987895931),(1617,572022031244574779),(1618,623995532539951397781544075412),(1619,59380607877137),(1621,123314344747336099095494722),(1622,1819512527466602528),(1623,1819512527466668073),(1624,981902380337037398),(1626,522468140417458244),(1630,563003286043754525),(1634,572024230267830327),(1635,3837386691973973729321),(1638,9297978721614351212598),(1639,4612154448320481894468),(1640,66498779337645340180627590),(1641,968391031363379333),(1642,1031445275242807492),(1643,70126110207819738898301060),(1645,609136625549358428175966994566),(1647,1044949476249747589),(1650,391858251249393671),(1651,7674750867053080666247),(1652,83017289097254),(1654,999917328266616967),(1655,5111771404985539376773186914418820),(1656,66498484090639526938181777),(1660,531481387455864905),(1661,122060220833975),(1662,53331616145440),(1663,126454307012663),(1664,125354795368503),(1666,56628540227631),(1669,896273505820680260),(1672,140202431144134),(1673,5922750837791199965689772211765252),(1674,3691298838),(1675,1076486768202145926),(1677,122608969900183),(1678,53332488675360),(1680,117111747141780),(1681,15905824860),(1683,1139534415078654100),(1684,563007134804508725),(1688,609136020865038158979241525385),(1690,9372085527155850346583),(1692,15302197353),(1693,120960574849181),(1694,53332622778400),(1695,59380608016401),(1699,1143967637505220663),(1700,126457260343401),(1701,968374535534575763),(1702,69826236964912),(1704,53332488675408),(1705,756691059061342248),(1707,6510272592),(1709,1108003720128938134),(1710,69825297277007),(1711,1098999269787607236),(1713,3800484189480675614761),(1715,454914145604149268),(1716,522476937315917860),(1717,34088551882774),(1719,68725986992196),(1720,1098999269653364869),(1722,8302025743298712903840),(1723,1318967),(1725,1139534415481462938),(1726,990909029500035205),(1728,1013429776953188487),(1729,794686),(1730,794679),(1731,8043721778971679006760),(1732,423386197889835030),(1733,507945),(1734,1013429776952729733),(1735,3691421718),(1736,10133889077),(1738,9408884439714182586569),(1739,1148557009039925461),(1742,495452590638293065),(1743,53332622778385),(1744,450577),(1746,1013408883009839156),(1747,69827377815614),(1748,77078245444448234050519202),(1749,8523218961),(1750,9408852908469007302810),(1751,9445872506202152755387),(1753,1031445275242733716),(1754,123151745204264),(1755,46732935602205),(1757,138003609215111),(1758,8449545644995674964101),(1759,1564713),(1760,1040413),(1761,122060220711095),(1762,74357719601440902302277839),(1765,463926291520200745),(1766,1031441426750709908),(1768,9335178530960543547549),(1769,1139534415078768788),(1770,572008835158884401),(1772,1108003719927685270),(1773,1098995421161300116),(1774,1148544913002610895),(1775,6510329948),(1777,563000534513369133),(1778,16040902799),(1779,563003285574426644),(1781,1108007568553951367),(1782,454910296507981865),(1783,138551150149807),(1785,1031445275242733749),(1786,6510067760),(1787,6510010416),(1790,1139528367697477686),(1791,77380661420849021262217422),(1792,73753182900152593737752777),(1794,68723168157716),(1795,81921401331762),(1796,1139528917520589001),(1797,633901773084911518938060529812),(1798,69825297104943),(1799,981897982156111924),(1800,3691421716),(1804,122060220784775),(1805,123709488226439),(1807,1040457422299799716),(1808,507933),(1809,450601),(1810,139103254085719),(1811,1148541614467629239),(1813,9335128966624020021405),(1815,3557179412),(1816,8523276336),(1818,936859236700815493),(1819,60480119447569),(1820,1108007568822427783),(1821,1139534415213011125),(1822,60480119504937),(1823,127008023060627),(1827,6510067741),(1828,7933032307332180639879),(1829,125357748715625),(1830,1031442526463664276),(1832,68723033915428),(1834,4353895502397200211990),(1835,1013428127954018461),(1837,1148557008704381135),(1840,8523726942),(1842,53332153016352),(1844,9335065932723052249140),(1845,123705863159836),(1846,3691421734),(1848,34088551882790),(1849,393263),(1850,1139534415213011092),(1851,617050328923709508),(1852,8301940153461960220805),(1854,454892702778163205),(1855,9408979023553500029150),(1857,4058752127208774099017),(1863,1148538315932745878),(1866,1918587496001439842308),(1867,1819512527802261548),(1868,436899746758762513),(1869,572008833883758630),(1871,17047142519),(1872,85771571437601),(1874,563003286044188752),(1875,76473782561670216627486877),(1876,57179973738535),(1877,69827176611887),(1878,2515291169097210980392989583048770),(1879,999917328266281095),(1880,122060220211335),(1882,1040455223679312073),(1883,631425893006340754539971584148),(1889,53332622811168),(1890,252559716987521837668862312452),(1893,1040481),(1894,1144037465621504206),(1897,35667149065323534828748807),(1899,8412679160296561352741),(1900,2656412220204165152772),(1902,2353007121980682448950228877983750),(1903,262460819745340580137078677510),(1904,495453140125556784),(1905,1008926177124515936),(1906,262470492037476332790507159556),(1910,122060220588179),(1911,8154384229017440518280),(1912,73752334255336415106220165),(1913,17047535735),(1915,999917325514866823),(1916,4686022498755199959119),(1917,4353854987594686390345),(1920,103915929854108),(1921,55528894382125),(1925,1067476821644779680),(1926,46732801359901),(1927,382835107867820037),(1929,120960574890117),(1930,9076870068535266394151),(1931,4612208489316181753876),(1932,9408695262138332397718),(1934,9335047906772287815708),(1936,9076870068535266394247),(1937,92369446166568),(1938,131398619439121),(1939,32946955232168386186657838),(1942,463901001410486280),(1945,123705862881296),(1946,59243416400319521383055493),(1947,2535563671855448907461402672087084),(1948,17614319690372888063741565640496234533),(1949,69822679662614),(1950,8523538487),(1953,36876591452319023966339091),(1954,122604070346807),(1955,2353007121981014503857653066907654),(1956,8523218973),(1959,67627750170660),(1960,4686004471159463534630),(1961,1139534415213011077),(1962,6510329929),(1964,1143993478645817377),(1965,1157563657800638679),(1967,17614360195764928077432756408097587204),(1969,1044949476249747601),(1970,2150190453584401461496005454520324),(1974,262473513614020486333089488900),(1976,393233),(1977,1008892638194090080),(1978,97318457409577),(1980,33551491928950896100589612),(1982,11073396756),(1983,572010485164728400),(1984,8389607516),(1985,117107921231941),(1986,1035941177416278159),(1989,63775634268196),(1990,531458844850053158),(1992,69826908110907),(1994,69825901084731),(1997,941309501624598596),(1998,563013732344258651),(1999,77078356151935922735431837),(2000,68727262249019),(2001,14315123785353289572356),(2002,563006585048834121),(2003,507949),(2005,8523669598),(2007,262470492037476332793191866412),(2008,5354813651073422274213364413546500),(2009,262474118076930293647676858374),(2010,468426593351049284),(2011,1819524075560099884),(2014,35667333537270622210105414),(2015,4353927054535982366771),(2016,77380661434359820144066734),(2018,851279296895164548),(2021,13423149161),(2023,73753035317191145001754644),(2028,125359358812256),(2030,98967321649204),(2034,15436906601),(2035,486445939729702929),(2036,954878033323925636),(2037,71635791567149200395419796),(2038,633902378470208070085325897885),(2039,860291444757594268),(2040,9445872513899338244253),(2042,1076480171736342663),(2043,307042076661112990063823175724),(2049,20605265269624962039032705512294940713),(2052,9335083938325132976273),(2054,1013431976714641553),(2055,68727664902197),(2056,68726725247029),(2059,8523669591),(2061,1044949476249747591),(2062,1013429776953188485),(2064,6715317451105015078933),(2065,8486204891529061244949),(2066,224857241894961),(2067,1035953270701236276),(2070,1139534415614607388),(2074,126455917649972),(2075,6510272585),(2078,60480387940425),(2082,7674732831760427630725),(2083,564563529583925776382690467982),(2084,252559717098202302111119622148),(2085,12819284141),(2087,32039854985043497655394336),(2090,139651399532649),(2096,74357719596934552620417159),(2098,74357498236005668240351430),(2099,515036255277526834930159779856),(2100,65894242622850078675615876),(2102,56630687899703),(2103,42540427933790804372825411950757920852),(2104,436891499951816733),(2109,423386197956911137),(2110,123157516910621),(2112,109963377451062),(2113,9003056068993060839629),(2114,126454307037212),(2116,109961632620572),(2117,65894242622850079749456006)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749055 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28bc1db85931b85 0xd2c08a88f31642 0x40d4562813311f6 0x2d42099c4d9022a) (w 0x24bc47541718202 0x3994476418d8266 0x73e0c988eb01c2 0x23c41c28c890be1)) (q (w 0x11a44fb8c0f09de 0x2e54761853f0a86 0x239447a85291aae 0x167c52d88f90e46) (w 0x64c47580e111da 0xa4432e841e8523 0x38447681cf11d2 0x4cc475811511e6))) (q (q (w 0x155c2f085de839f 0x73e0e788ee8523 0x23c419c8b871b39 0x13b4381873d06da) (w 0xcb607088ed0a7e 0x68c1b880b110d1 0xfcc1fa84910bda 0x23ec3af832d070a)) (q (w 0x14fc2c981cf031a 0x23ac07088ed077e 0x454479865b0266 0x23c41c28cd48163) (w 0x17b4248838907e6 0x196c3a488e511ea 0x2c40c4832d8e46 0x23b452d83bf11f2)))) (q (q (q (w 0x23ac29f80e10a3a 0x23cc2c981cf0266 0x102419640b1822a 0x23ac07088ed077e) (w 0x23cc2c981cf0266 0xcb63918189022a 0x23ac19685770775 0x28aa196c1cf0266)) (q (w 0x2fba19ac6eb0aea 0x1b9c14a86f319f2 0x1d2447283710f1a 0xcd447c832d0e46) (w 0x164c05888f3114e 0x63447d875f039e 0x2c608a813311d6 0x1e34386818b1899))) (q (q (w 0x15dc54b888711da 0x2c4474853f0272 0x164c19a88f90e46 0x63447d875f039e) (w 0xcb6453813311d6 0x91438681211dbd 0x100c6d488ed028e 0x13b4016870301c2)) (q (w 0xe147d08f9d1ad2 0x1a6435b826f0d76 0x2e2c4e880c71626 0x303c47890270bf2) (w 0xb9c47288f5065a 0x23e439180b111d2 0x1d7c0e78593066a 0x4cc475818d11f6))))) (q (q (q (q (w 0x4544798749114e 0xe14048840e8243 0x31c58989a3118e 0x51e60788f10bf2) (w 0xdc41b6826717dd 0x1e34373818b11ca 0x51c29f8577110e 0x23a409083b708de)) (q (w 0x1c8c08a88f30162 0x73c2c9833511f2 0x23ac0c688fb0ebe 0x129a058c8a70266) (w 0x14fc09c857708ce 0x284209cc5cb0243 0xb9c60788f1018e 0x484474813311d6))) (q (q (w 0x73c2e58115206a 0x23ac0708a5b11f2 0x7844d341218266 0x1d7c315862f0d6e) (w 0x23cc1df8120828f 0x23ac07088ed022a 0x1a6443d432d8266 0x274437a84c518fe)) (q (w 0x23c4813832d09fa 0x16fc7078a7b087a 0x23cc3a488e50b72 0x2c40c688fb022a) (w 0x23e439188ed039e 0x4cc47580e114b6 0x3b7c1268c88839f 0x51c35e83391b16)))) (q (q (q (w 0x316c54d8e830c5e 0x1bf437a86f9022e 0x4841df8b43135a 0x23ec17388f5206a) (w 0x73c47680b1031a 0x1c8c08a88f30e92 0x23ac0708a5b11f2 0x13941ef40b18266)) (q (w 0x68c42085ed006e 0xfac340866b10d2 0x82481a84cd0e0e 0x222a01bc0c711e2) (w 0x1b4425088870272 0x45c4c6803711d2 0x229c27e85030b26 0x133c25e88f30e92))) (q (q (w 0x132c52d88f911da 0x40d409988eb0162 0x9042074037822a 0x19fa063cf130746) (w 0x406c104840f0742 0x31c42f898d1b02 0xdc1db8ba30da2 0x13342678115114e)) (q (w 0x23ac05884cb11da 0x167c5a140378266 0x23b425e811511e6 0x4cc47580b10996) (w 0x181a063c03711de 0x167c2948b950a7e 0x17c4478412191d6 0x3b0c2a183850742)))))) (q (q (q (q (q (w 0x167c64485290242 0x231c32e899b0326 0x23bc06388e91382 0x296c47c8723006e) (w 0x2c425e84cb11da 0x239447a813311d6 0x1a0201bc11511e6 0x2c630c862103a2)) (q (w 0x2bf2063c3410fb9 0xd3c0b74115893e 0x19d412d41218ee2 0x4e60cc82908267) (w 0x23bc01b8d8511c5 0x7a432e8928828f 0x15745a3416f868a 0x1a6440d803e831b))) (q (q (w 0x13c439e88f11766 0x124452d88f9099a 0x23b404588eb0482 0x67c12e403f828e) (w 0x20c439e88870ee6 0xaa45bd869911e2 0x2104254886911d2 0x13bc228803f1c1e)) (q (w 0x51c476808b11d6 0xfe1208a5b11f2 0x23ac01f81050775 0xfe0a388ed0116) (w 0x2ca40e7c5770c59 0x22c475803711c6 0xfe01f814711da 0x238c01f85930869)))) (q (q (q (w 0x238a01fc8ed006e 0x90643480371b42 0x1a7c3c5403f807e 0xfe01f88fa84b7) (w 0xdc4718da50939 0x23ec01f825d8b7a 0x15941fb432d828e 0x2c6c42f83b7003e)) (q (w 0xaf4420880b1c72 0x3e9c4348ea9057e 0xd0c6d082ed05e2 0x2afc47480d11186) (w 0x238c3a688e511ea 0x1d740a385bd006e 0xcd624888fb007e 0x1d740a384b50cc9))) (q (q (w 0x21a21a7c8fb007e 0x238c19a834f1b42 0x10cc29a4335806e 0x1c6430d83ae869f) (w 0x215c66f86b5008a 0xab410e82230f52 0x2bec06084870616 0x217c0408101012a)) (q (w 0x15ec2b5855b1c1e 0x230c0d185ed0776 0x51c2de803701c2 0x1e0c47d803f0eba) (w 0x972120c241066a 0xfc12088f90f96 0x1a02120c8fb028e 0xf745358143044a))))) (q (q (q (q (w 0x383c1c28aa501be 0x14fc2bd8bcf09be 0x23e41b38c2711d6 0x16f447e8b77033e) (w 0x1c6425e87070eba 0xfc12081171706 0x231a112c14711f6 0x1cc30c86210442)) (q (w 0x21a4785845111e2 0x21047078abb07ee 0x8942f68b030922 0x23f43838719076e) (w 0x1f2c0cf8b8316ee 0xfac3ae85bd065a 0x90408b836711d6 0x8860a388fb007e))) (q (q (w 0x882112c19f028d 0x2dda110c8e901a2 0x89411088fd1066 0x1d740a385bd114e) (w 0x90408b88fb007e 0xe445d5403f8776 0x2b2416783450d6e 0x238c01f8a5b028e)) (q (w 0x1442110c8f9006e 0xfc52d8147059e 0x886110811711f2 0x89636b84db1519) (w 0x14440f081171e75 0xfc01b88e316da 0x2c445d942418d6e 0x90212ec03f01a2)))) (q (q (q (w 0xfc01b88e31e8a 0xdc24442418442 0x904476803f0442 0x88456f803e8483) (w 0xa8401b88e30482 0xfc110803711c6 0xfc5a788ec8443 0x3bc08b8bfa8483)) (q (w 0x1d3403680210286 0x221c0cf803711c6 0xfd2077c0df028e 0xedc07783f7044a) (w 0x17b2077c03f0442 0x89624886d708da 0x30f4178804914cd 0xe342908a3b057a))) (q (q (w 0x6ac11283f707e6 0x51c0cf80ef0f72 0xdc471874d0d82 0x221c5a685930e46) (w 0x23d435f88290fda 0xedc01f823d11ca 0x23a40c685ab0442 0x90407083d711d6)) (q (w 0xfc3128221169a 0xfc01b88e306ae 0x29ec267885e81df 0x22c4758b1710a2) (w 0x6361e983db11da 0x3f740688bb304ba 0x3be110814701de 0x3445d983d70319))))))) (q (q (q (q (q (q (w 0x34611081471fba 0xdc47180ef15bd 0x2ab42f640ef807e 0xf7473484910946) (w 0x23a401f82cf0442 0x3bc47c8a5b010a 0xd14071418d828e 0xfc01b88e3028e)) (q (w 0x231c33b861881c7 0x21a425c866b08aa 0x2a942fe8737070a 0x17b41db818d07e6) (w 0x38447582cf01c6 0x34404288e9007e 0x88452d83dd1cd2 0x6ae0a380ef11f2))) (q (q (w 0x21046bd831b1331 0x17f407185ed0356 0x6341f98aa50e6e 0xf744758e69059e) (w 0x296c47480e10ec2 0x34407788f9010a 0xedc01f8147006e 0xd5c3d840858442)) (q (w 0x238c3a6862b0de6 0x23cc11083b7006e 0x21481a803f1756 0xfe2438f84806f) (w 0x298462381b51409 0x1c8c571817d1902 0x267c2d585b30ed2 0x2aa450240858696)))) (q (q (q (w 0xbb437e82bd04de 0x2b8c4fa808505e2 0x16ac2d987690e46 0x18aa042c34b133e) (w 0x16e40af40d188de 0x16e42df8cb081c3 0x7a42f18cc481c7 0xe0c00b40ef868a)) (q (w 0x1df43e1414789fe 0x234185415f8eb6 0x2bc21f418d8286 0x88624f8ea48357) (w 0x1b8a112c20316cd 0x11e211ec3f31672 0x3e41b942419276 0x132c6e98f5304bb))) (q (q (w 0xab62b983a88543 0x2902167c12d0a11 0x22344ad432d857e 0x17041a7433592d2) (w 0x43c07e837286b7 0x7b460d827481fb 0x43e1aa826d0d8a 0x1df42e08a3513cd)) (q (w 0x9b629f859483db 0x26fc179826b1ebd 0xdca13ac2b70e9a 0xbce318814300fe) (w 0xe0e3ae85c111f9 0x42c138c57304e1 0xe4657b80768713 0x103a1d4c2bb1e85))))) (q (q (q (q (w 0x9ea1d9c06900b6 0x16ec24743bb812a 0x1d244b143d387a2 0x22c4ae43e58e96) (w 0x22c448440392d6 0x22c211443f9126 0x77430a44239962 0x4c63b28131163e)) (q (w 0x11a64b1808b12a9 0x31da236c8bb02d5 0xcc21844798e7a 0x1226712895e8067) (w 0x3faa0d5c1ab12c1 0x12764d2861b04be 0x12da253c4d50035 0xeac00844d588fe))) (q (q (w 0x137e37b900e8757 0x17d222bc45709a9 0x137c16c44d58966 0x13d656585ec89cb) (w 0x6a227ecbd5112d 0x9b458044ff8966 0x140e5ea896884db 0x146634c872b14e5)) (q (w 0x14d62bd856b0021 0x28122adc32102e5 0x379c446456597e6 0x1024148459581b6) (w 0x5c403d83808523 0x22fc61c44098286 0x1cac62b45e18ace 0x3fd420a45e38d32)))) (q (q (q (w 0x144a2f8c4130566 0x4b41b946078252 0xbc419682ec8c5f 0x2c32196c2e701b2) (w 0x4400b801b0792 0x212a1e4c5790aea 0x16e427f462f8c5e 0x68c2f785f5171a)) (q (w 0x18bc094884a89ff 0x836266820c8c5f 0x1a6455a81bb0a31 0x14665ad8b808377) (w 0xdaa31bc1051109 0x16144da466584ca 0x233c1c588d08dd7 0x1c3680e8cde8dfb))) (q (q (w 0x12bc2548d812115 0xf6c5ad84128e27 0x1cae00890688e2f 0x17c602c80650be1) (w 0xcfe38e84e9067d 0x2fc05c8253013d 0x111e00b844684a7 0x13a62bd8b9f0ad6)) (q (w 0x1352223c01b088d 0x302422344d58342 0x1d160d084d5166a 0x1442316c4b30c59) (w 0x29923dccb7d116a 0x1caa3f6c6c90b86 0x129e253872b802e 0x206e2b88585088d)))))) (q (q (q (q (q (w 0x20862b6857f088d 0x7847d982630165 0x12bc22340b38c4a 0x2e342dc844684c7) (w 0xcba2f7c4d50bde 0xd363818857069a 0x136c37348338b7a 0x21063978ab505b2)) (q (w 0x21023b9c5770ee5 0xfea420c69910c2 0x12fc57943fb8e9e 0x21160f4885a9087) (w 0x1712063c33b018d 0x15ec26a45c5896a 0x1ce406784f090b7 0x13b2067c7790ada))) (q (q (w 0x1214532456d967e 0x1de63ae85c30f52 0x26fa42fc1051491 0x662ef801902fa) (w 0x6a2430c289016d 0x1c5427948698b86 0x21440d4487b8e06 0x3f2c69c84af0952)) (q (w 0x222e04588d0910f 0x762453c43d0351 0x1abc2b9882701fe 0x105c30c8a6b006a) (w 0x1cf41d08e1f0bfa 0x192c69c8af7110e 0x22b61e88e4881ff 0x22ee468807711a5)))) (q (q (q (w 0x3f2a463c0770839 0xe841e240ff81fe 0x50c5e4830a878b 0x1cf42fe8e0091c7) (w 0x239634b869911ae 0x376c7788b1d104d 0x16477748e98996 0x356c1cd88e909da)) (q (w 0x132c60b875d0352 0x2c9c44248e99a22 0x2c0c0cf8f2291d7 0x16ec26584f110ae) (w 0x23b42bb8f2291db 0x16f44d088e091db 0x118c27888570b26 0x374c46f88ed07ce))) (q (q (w 0xcba477c4cb1742 0x13c41ab870116c6 0x23b4369846311c2 0xb72197c4cb11de) (w 0xcbc476c0df1c0a 0x1cb4475432f89b2 0x23be72b803691d7 0x23b447581031915)) (q (w 0x40c5cd803691d7 0x1cb479188ed81be 0x234c096836691e3 0x238416e8ba111ce) (w 0xb7647888d111d6 0x2352475c111006d 0xb761a182dd1b06 0xda478c08b11a5))))) (q (q (q (q (w 0x170454e41038206 0xb1c01b48f38866 0x23d62a185d8858f 0xab2088c1110ab5) (w 0x381c69042ad8212 0x311c371455b856a 0x91c7a748f98d82 0x1ca42008371201e)) (q (w 0xc9e19380368803 0xda085c10b006d 0x3dc01b42e585ca 0x41e083803681ef) (w 0xda39dc73b006d 0x1cfc01b47418e82 0xc2618480368e7f 0xda182c305006d))) (q (q (w 0xb1401b42df85be 0x74e0e98036858b 0xc2a0ebc1d7006d 0xb440ec430b85a2) (w 0xcce168833283b3 0xda195c32b006d 0xc8401b48fb93a6 0xc6e168831a8643)) (q (w 0xda487cb0f006d 0xc8c01b492996e2 0x24be5e080368647 0xda49ac9cf006d) (w 0x28c401b493b98d6 0x266e6f9803692e7 0x37ba4cfce3b006d 0xb441ef49a385a2)))) (q (q (q (w 0x2696669803687bf 0xda415c82b006d 0x44c01b49a799a2 0x26b61688f008227) (w 0x2a124e0ceb7006d 0xb447f749cf85a2 0x277e1688d3493a7 0xda17cc2d105f1)) (q (w 0xb4411c4395872a 0x3ce16880f28473 0x3f12347c68f006d 0xd8c01b49e185a2) (w 0x95e168825686c7 0xda14dc2d10535 0x270c01b49b39366 0x93e168824e9387))) (q (q (w 0xda4f1ca23006d 0xb442fd41b18362 0xfbe16883ee8bf7 0x96207dc0fb006d) (w 0x26c401b425985a2 0x24e04980369363 0x4ca41dc83b006d 0xb440c6413385a2)) (q (w 0xe261c48036831b 0xf1219fc33f006d 0xb4447143c585a2 0xde088803685a3) (w 0x4461c98a291cf9 0x3ce21c9c66f141d 0x1c9c3308135061e 0x1afc3d986f31352)))))))) (q (q (q (q (q (q (q (w 0xb52187c7b50d82 0x1872360c0ed1e1e 0xfdc38281e1156e 0xe140db86970dc6) (w 0x2dec251866b042a 0xa9c0398b3d0726 0x1c16104866d07d6 0x111a3d9c1011e69)) (q (w 0x253a471c56f0b02 0x37c08282d90e6a 0x1f2410887c49353 0xb1438f42118eb6) (w 0x12a41314a098efe 0x3cdc62a8a0484c7 0x15b2507c6991656 0x8da2b6c4cb0e7a))) (q (q (w 0xc043e442378dda 0x3654364867916da 0x143c38c87150a22 0x1f7a50cc3d70ec2) (w 0x22d2455c8ab09ae 0x305a45ac5fd0eb6 0x27843104a238996 0x13b427787190212)) (q (w 0x391c2248fb693c3 0x1392515c199104a 0x241a944e58e5e 0xf64096851086a7) (w 0xf646738d5a9463 0x3e4004842a946b 0x27ac3808a351e26 0x132c257839b04e2)))) (q (q (q (w 0x28d62f48992895f 0xf6428b8b75002d 0x132c0a383729483 0x293607c8f13095e) (w 0x13b41be812d1481 0x3e40048a4d0e02 0x290625784cb1e26 0x13bc1d1800906f9)) (q (w 0x29042788701028e 0x14f20a3c4af0996 0x6c2db88fd01a6 0x1c043818a97028e) (w 0x132c2578a4109e2 0x26243148978828f 0x28d44c0437d930e 0x24242f48910895f))) (q (q (w 0x6c094851691fb 0x6e0a385730ace 0xce2078eb10065 0x28d626583a11b9a) (w 0x12ba019c4eb0065 0x28d451188fd1592 0x215c27983850012 0xf4c35b837d0996)) (q (w 0x13cc1d1837300be 0x215c3b28a350066 0x16ec45f8a97022e 0x98c30a8a230a2e) (w 0x14fc2658009088e 0x51c2b985670aea 0x15e430a401b8036 0x36c44640338ad2))))) (q (q (q (q (w 0xdf606a8a20828f 0x1fa21e9c5bd0991 0x20f42da44af8e8e 0x1d1c75544c99026) (w 0x42c40b892e89d7 0x16d639a886e89e7 0x5d60ba817705e1 0x50a0bbc1b917f1)) (q (w 0x10aa3f4c07f025a 0x3e8a215c10101ea 0x360c53780c7818e 0x32247bc481781da) (w 0x1f6c2a38d6e907b 0x9cc53e45478a9e 0x3db2137c74d04de 0x378c373876d0d32))) (q (q (w 0x1e7435a42739f02 0x21be0828dcc8f3b 0x75431082610089 0x9866d4830a83ab) (w 0x234c4708b47118d 0x261c37d8a36911b 0x18840db875505ae 0x1ca439e80af0d6a)) (q (w 0x110c0f886a8918f 0x3e4437d8d4d0692 0xa946c58b471c7a 0x231c4b186b90c56) (w 0x14fc1f287290c02 0xbc05783cc83e3 0x136444681f112d6 0xedc325853f0e7a)))) (q (q (q (w 0x7541308db30852 0x11741bf873d0e32 0x19d424283d50906 0x15141d0840f082e) (w 0x1c5426587910da2 0x1e7417241f18012 0x7540f881d7072a 0xf5422e837f1b66)) (q (w 0x1c6438e873d0852 0x1e4400486d1081e 0x166c14841d58742 0x234c46a88850bb2) (w 0x6245fb81f18e46 0x16042bf81431076 0x266c08583890a7e 0x13343958545000e))) (q (q (w 0x132c0ea83e900ce 0xe8420784170cea 0x9863c880090da2 0x6241858c790605) (w 0x1c7438784e70286 0x132c1f480670766 0xe8420784170cea 0x75413080090da2)) (q (w 0x25d2148c5450f22 0x14e41b68ea109ca 0x287415785c90f9a 0x19c181813f0672) (w 0x1aac18580df07d2 0xfbc69d86970d5e 0x98412782911b66 0x75439583e90766)))))) (q (q (q (q (q (w 0x151420b840f0cea 0x1c7438783a10e7a 0x1b4426584cd0e32 0x16320eac7910012) (w 0x11ec008424f88a6 0x21fc0b1897484c3 0x6dc7c5429192d2 0x1af42cc8621140a)) (q (w 0x176c34b86a10d3e 0xa9c0c886e50dc6 0x1c0b188d312c6 0x21ca0b1c7291876) (w 0x1efa0b1c1631aa2 0x1ae4310802f0fa2 0xa9c37286e30d2e 0x58c46a896f10ea))) (q (q (w 0x29ac099864b0522 0x11fc255847b08fa 0x14fc229872b08ce 0x1c3c1d0873d09b2) (w 0x124426587190e2a 0x133400481d50e26 0x25c4194402f8f22 0x4ce39488d512de)) (q (w 0x22120b1c55704a9 0x1dd40b1889906ca 0x6461f284910266 0x262c46f8329130d) (w 0x19d402383e50322 0x34ec1c080df0c96 0xbc7898db3078a 0x1c4c26580070742)))) (q (q (q (w 0x1e44266800903aa 0x11ec395402f8e52 0x19ec4ee841308aa 0x133438c83a10e7a) (w 0x7543c880090da2 0xf7c53b82608323 0x285a130c7190826 0x1cac410845513c2)) (q (w 0xabe26687150e7a 0xd9639e89e10f4d 0x65c153c2a706e1 0x1224469889310e6) (w 0xd942c184cb015e 0x3f9c43941978e2a 0x65c34b80af11a6 0x98432582af0956))) (q (q (w 0x1b4426583a1005e 0x240ea87130922 0xbe0c88791099a 0x25bc4bb82a51405) (w 0x3dfc7ac419791aa 0x14fc24881970bbe 0x1ae40778904832f 0x234c4b1896b060a)) (q (w 0x237443940ef832e 0x1f44057848911a6 0x3bc3df87c90672 0x11ec23e84130cea) (w 0x114c395847f0956 0x1c4c0c8802f1336 0x133426586d103aa 0xe84004870f0e2a))))) (q (q (q (q (w 0xca4469402f8f22 0x12ec22780af028a 0xf9424884530eea 0x58c4b440ef8e52) (w 0x3a620c8c95f1126 0x95443f889f094a 0x103c1ea88210266 0xf94023853f01de)) (q (w 0x15cc6c089da81df 0x1fc60783a110a2 0xbc0ef879106e6 0x12ac60941978e7a) (w 0x9860c48d1c83ab 0xa5c20780630071 0x20840c8813304c2 0x1c1f280ef03aa))) (q (q (w 0x1fc023853f01be 0x3be33a853a8073 0x103c410852b049d 0x4b41ec88ad0a22) (w 0x2bdc01c413380fe 0x73404f40398266 0xc7c1558227016e 0xccc1a7813f06c2)) (q (w 0x14c4297871b0fa2 0x12ec5068a6b0a56 0x114c127806900c6 0x27f42a28413089e) (w 0x2401c867b060e 0x1fc0778dcd121e 0x1e441b981970266 0x21bc607873d03be)))) (q (q (q (w 0x1222017c3a1005e 0x133439540398aea 0x19c5124069899e 0x27e691861c80cf) (w 0x2cc2077c6751169 0x4ce373878d0dae 0x9e0ae802705a9 0x4fe3bb87bb0525)) (q (w 0x66446581f111bd 0x237c2ab88d5110a 0x10720aec5cb02a6 0x3c8c4644191828e) (w 0x237c185899e832f 0x756173801b065e 0x22fc231830b1055 0x75617384cb03aa))) (q (q (w 0x1f342318ad10be9 0x281c5d082a10286 0x1d1c156824111b2 0x356c4708447076e) (w 0x164c2de85bb0b6e 0x232467d8765025e 0x23820eac4cb03aa 0x36847a488c90b5a)) (q (w 0x68c44288670552 0x6c7e581d5033e 0x1ec051825283ab 0x11740d181050212) (w 0x77e25684291146 0x2fc14684811109 0x65a0f8c1a3095a 0x8d401841979792))))))) (q (q (q (q (q (q (w 0x3741b8814d051a 0x3c8c46482cb0316 0x65c44284330852 0x1ec0408431099e) (w 0x77c25688a303e2 0xc746d440318346 0x3740a6888d046a 0x10c40cb84cf0596)) (q (w 0x3c8c46484331146 0x223464f878c83e3 0x2040a182fb05ee 0x14fc79188c903e2) (w 0x122c24680a30bda 0x234c0c887230062 0x68c0ef84ad03aa 0x16fc58488e08063))) (q (q (w 0x234c0c88031039e 0x2212018c4ad03aa 0xc40efc8671062 0x8f4032892e83e3) (w 0x17f425082d10eb6 0x235c03688d915ce 0x233c34c8b3d0f1e 0x17b424882630dca)) (q (w 0x414160819f070a 0x2c2447085bf1682 0xc443381f10aee 0x75446981911146) (w 0xe8427d40318866 0x3fc7e58d39110e 0x192c0ea88d3015e 0x2d02018c03100cb)))) (q (q (q (w 0x118c2f2837109fe 0x77a07fc1890062 0x1d020efc19f201a 0xe1446b84f11a52) (w 0x9c42778db300d2 0x3fc0ef41f188c6 0x3c6207fc03108c6 0x42c0cb83b30ab6)) (q (w 0x23241608f131742 0x16e422382dd0736 0x3fc2fa85ed0f76 0x19439181f108c6) (w 0x75446981910062 0x164c5b288d881ff 0x1f3429085eb11ca 0x118c05780ff11c2))) (q (q (w 0x75446981910062 0x3fc2e2863681ff 0x644032803103e2 0x3b9207fc1d511a6) (w 0xfcc1fc83b90046 0x1cf403484ed070a 0xaec43388d70966 0x20c42af854b0d32)) (q (w 0x95427282d505b2 0x2e840858885008e 0x232c46d80df020a 0x235a0efc49108c6) (w 0x26c42788d290e7a 0xe14228844700d2 0xc423181df09de 0x233c0c8872300ca))))) (q (q (q (q (w 0x77e0ea88d301fe 0x16e459f81bb11ad 0x67c2fa85ed0f9a 0x118c05781050582) (w 0x234c0c880650062 0x26ea0f8c1df03aa 0x39c0138edd0306 0x46c001800106ee)) (q (w 0x13cc133829f1016 0x65c644836d06e2 0x16e422382ad0316 0x17d42f687cd0b26) (w 0x232c45188db0346 0x3fc467803108c6 0x20c443380af03be 0x1c8c03281f1110a))) (q (q (w 0x75446981910e96 0x9e0e982e48007 0xc6001841f11a9 0x322413384971409) (w 0xdc41b68ec311ea 0x167c0c98d570802 0x23540c888cb11b6 0x722018c0310006)) (q (w 0x391c1b487f70d32 0x39c00188d511b6 0x155c0b187551bc6 0x1e3437b800311aa) (w 0xc46a85572022 0x1a9c3e040658e46 0x1cf446788d71c96 0x17040d48ddb1492)))) (q (q (q (w 0x232458c85930b86 0xdc41b682670686 0x236c08281931912 0x132c00188d51196) (w 0x194442803111a6 0x30bc46b406591c2 0x132c29f84f10e7a 0x19461f8885020a)) (q (w 0xc4469800311aa 0x1943b487230f1a 0xc6c288d480cb 0x19603283051192) (w 0x177c09c846b1729 0x3fe2ab878d0ed6 0x237c0188af111a5 0x3b2c46a413980ca))) (q (q (w 0x23220c1c00302c7 0x164c2cc904f19f6 0x236c8388d3d0b46 0x233c01888d31196) (w 0x221400188d50332 0x170406740038272 0x228c47483d90c2a 0x19446f8c190e72)) (q (w 0xc446984cb0006 0xc0c188e08007 0xc613185ea8007 0xa7c16b824b0dc1) (w 0x4e60298ede80cb 0x228c48a838310d1 0x4bc5bf88c88307 0x209443390090306)))))) (q (q (q (q (q (w 0x150424b84a511be 0x17642ee88cf0a9e 0x236c0c98d3d17be 0x164444288e11196) (w 0x18941c888d31f56 0x18420c1c00311a2 0x1cdc3e5875d0b7a 0x64600188a3021a)) (q (w 0x68c47980ab0351 0x65e2de875d201a 0x20c443381a305d6 0x143a0eac5bd110a) (w 0x420c38c86d300f2 0x67c0a585ed0d02 0x3e0203cc5bd0eba 0x52e5028f370ed6))) (q (q (w 0x60c46a807903a9 0x1e63128fab11c2 0x98c28d818f1079 0xf405841df9196) (w 0x354c4138719136a 0x12e45e68e190f52 0x1a8434f81df11e6 0x12444eb86e50d2e)) (q (w 0x65c2f688671682 0x75403c88c3033e 0x64446f862515ee 0x3eac47085bd0eba) (w 0x232201ec18311aa 0x1c1c2de8b191b42 0x2214316819680f3 0x1cfc03c886715ca)))) (q (q (q (w 0xc46885bd007a 0x23540c888df0c4a 0x23c47d588e10306 0xc468818311aa) (w 0x1e61a48e0c807b 0x3cd2058c3391ad5 0x3c8c47689bf03ae 0x45c1f983850686)) (q (w 0x36346888383076e 0x16f431785ed0102 0x228c3a689a111c2 0x68c7e588bb0e4e) (w 0xf446c822111aa 0x60e00188d1119e 0x6a426a8f5b0c59 0x4bc57281dd110a))) (q (q (w 0x1d8400188d1060a 0x65e0d180ab0f06 0x238424885bd0bd9 0x65c46489a10306) (w 0x233c11088d50346 0x23647e588bb11a2 0x3dc20c1c003007a 0x60e0c188671682)) (q (w 0x233a0efc24714dd 0x229c40941f19eaa 0x77432487ff07ba 0x1adc35f81e103e6) (w 0x3a6c08b804f0ede 0x26e403c89f10f6a 0x23540c888e10586 0x232c46d82e703e2))))) (q (q (q (q (w 0x3f2c45d87610bfa 0x237c01e88d90006 0x2ac40d441f18306 0x64448b88e103ba) (w 0x237c3b088cb11b6 0x7c4464812f0306 0xf446c8fcb1176 0x3d5446a41838006)) (q (w 0x3c5a0c1c8cf0306 0x5742a3884300a2 0x12fc045874b11aa 0x1c9c469810d028e) (w 0x4c2028c00311a2 0x10344138cdb073a 0x3ad4131870d0a32 0x1d8433a85fd1146))) (q (q (w 0x2c7c66d413187ae 0x12ea009c7610026 0x361c23f80350eb2 0xd61d28cdf0826) (w 0x209c38b8ff50a31 0x19d42fe8013006a 0x4c41eb8a210ec2 0x60c33a80510027)) (q (w 0x324201ac03d11b2 0xbfc180871f0e6e 0x17043be8e8f01de 0xd42688ecb11c2) (w 0x189c1eb813111aa 0x60c33a80510ec2 0xd601e88d90bfa 0x1d842c984d10a1d)))) (q (q (q (w 0x4e01a801307ae 0x1b7c34b8a871add 0x151c39f8fcb093e 0x234446f88cf0bfa) (w 0xc1201ec6b70006 0xc46888df0a8e 0x1e2464f88e080a3 0xc4688727151a)) (q (w 0xe147e58ab281df 0x1cfc07786970c32 0x1444e2827f0a8e 0xf431f8641076e) (w 0x1d842fe80350b26 0x237c2a78013119e 0x40f201ec00311a2 0x169401a4051893e))) (q (q (w 0x31b417c832281df 0x3f2c24f86df0d2e 0x3bc47086cb0c22 0xd42c988a30d6e) (w 0x4c46787610bfa 0x3be01e87370b96 0xc1435682f918d9 0x84413f89c50486)) (q (w 0x228c470861115fe 0x3c8439b80350b26 0x3bc2d285fd0c82 0x1d8401a85cb007a) (w 0x266415a8a52807b 0x1d842fe86ab0352 0x1ad4390862e81df 0x228c47081911e46))))))))) (q (q (q (q (q (q (q (q (w 0x237a098c0350b26 0x8c409880ef010a 0x236c46482030e9a 0x233c0f088d51196) (w 0x3be00188d10026 0x1aac12187810351 0x1d842fe88a30d5a 0x11d424a86de8263)) (q (w 0x2cac0da85210992 0x3bc596813111be 0xd446588db1f96 0x4c467872709f2) (w 0x3c8401e800311a2 0x17f431f83dd0c82 0x419a077c6970ec2 0xfcc1fa84a300da))) (q (q (w 0x80c13b82811f96 0xedc3208f21119e 0x321c7f48eed0c7e 0x186c1c283b10086) (w 0xd42c980ef0c32 0x3c8431f80030026 0x2c62021c7610bfa 0x10c38380350b26)) (q (w 0x1f245f088e081df 0x2324101874d04fe 0x10c381873f01de 0x164c790864103c2) (w 0x10e3b085fd006a 0x1c1c39f8b190615 0x186a077c0350b26 0x18bc080825904ae)))) (q (q (q (w 0xd42c988a3033e 0x3bc01e88d50bfa 0x234457288850f06 0x1a5c4e741318006) (w 0x1b5424882310dbe 0x219c0d180ab0bda 0x237c0c88fcb1c6e 0x17f401a85930262)) (q (w 0xf446a8013119e 0x4c607780430d6e 0x187c2f683851f35 0x219c1db81d70346) (w 0x3f2c71b87b90c5e 0x1adc0778131060a 0x228c01e88d50086 0x1d842fe80350b26))) (q (q (w 0x17b201ec013119e 0x68c3178b1b1b1a 0x1d8401a85931146 0x3be2a78afc8087) (w 0x278c121830d0d52 0x228c25b843d08a2 0x127c00188d10c02 0x3c8a098c8cf11aa)) (q (w 0x2a8c25384650132 0x74c12182c51412 0xa5409886970c42 0x127c36f8ee1053e) (w 0x38dc433804311aa 0x1b2c36488cf0d6e 0x4c325863511c2 0xf445185fd0ec2))))) (q (q (q (q (w 0xe1473b838e82bb 0x3b84146849f02ba 0x38dc433804311aa 0x233c01e864b0c6a) (w 0x57635b80030026 0x20431083b10181 0x1a5c146815d03ae 0x3b8414f82950262)) (q (w 0x10c46a849f0dbe 0x233c35b8e3710ce 0x238436586c90006 0x4c01e864b0c6a) (w 0x67457541318bfa 0x235424f81310312 0x18d471b88670086 0x233c01e864b0d6e))) (q (q (w 0x232400188d10026 0x2ffc2d185548087 0x68c0ce88d5110a 0x234446588db0312) (w 0x64c63c41318006 0x23842c985cb0422 0xb7c561415d806a 0x14f438f8a090292)) (q (w 0x17b46c684d10efa 0x57446a88c30c5e 0xd42c988a30262 0x4c647087610bfa) (w 0x172c4f783390421 0x4c46d088668293 0x10e18588c90086 0x10e021830b0e7d)))) (q (q (q (w 0x23dc46f819111a9 0x4c600188d115ca 0x23840c8819711bd 0x1adc108415d8086) (w 0x360c28383391d5a 0x232c2cc85a30326 0x234401a85930c02 0x3bc46a849f0006)) (q (w 0x23840ae88d5093e 0x4c467803d0c96 0x1caa077c00311a2 0x245c31783830e42) (w 0x52446a88c31632 0x219c71b86b7025e 0xc14098888501de 0x164c45188e10086))) (q (q (w 0x233c01e864b006a 0x1eb41b540438026 0x3be4338b411c6e 0x4bc0d184f50c5d) (w 0x164c45180ef0ec2 0x192c00988cf006a 0x2352077c043007a 0x10c01a80ef0b4a)) (q (w 0x12c36b83f681df 0x6d454d8fb30562 0x26640d8862e8263 0xedc1ee813111be) (w 0xad415e81e10c92 0x12bc35b84750e7e 0x2fac4db82f105da 0x236c08b82c31592)))))) (q (q (q (q (q (w 0xd42c988cb1146 0x1c9c3b085fd0c4a 0x4c467803d0c96 0x1d1c3d5800311a2) (w 0x4c607788c90086 0xf8c1ee81b1106d 0xad40f089990c92 0x2fac17882ed0d6e)) (q (w 0xd42c988a31592 0x1d1c00987610bfa 0x3bc16181311192 0x52639b80430f56) (w 0x40c3d286131275 0x16842aa88850656 0x236c46a87cf0b2e 0x5763d580351196))) (q (q (w 0x212c0ee83dd0361 0x164c451815d0a22 0xf43b085fd006a 0x4c407788c90086) (w 0x4c63008f46807b 0x13c09880c505b1 0x52401e8a7f056e 0x234439388cb11be)) (q (w 0x3bc16188c90006 0x236c04280430f56 0x234400988cf1196 0x232402187470006) (w 0xf0c03a401381de 0x2f741f98021015a 0xe1c28387e709c6 0x92475688070a9a)))) (q (q (q (w 0x16840288ee11476 0x232c46d849f0b2e 0x1ae432b800311a2 0xdec433403d91b2) (w 0x9244eb84910946 0x130c00a40438d72 0x13741fc83f30042 0x24941c3849b09c6)) (q (w 0x10c40588110d52 0x164c46588db1476 0xc46887270cae 0x126c0e08a04802b) (w 0x232c46d80150dbe 0x16ac46a86b90cae 0x23643008035007a 0x5601a85b30026))) (q (q (w 0x861a88f9511b1 0x1d3c47c8ea9046d 0x21345b5403d8d72 0x195c465849b13ea) (w 0x16ac11488d90d72 0x8400a83590b66 0xf430080350026 0x236432b8021002a)) (q (w 0x3ac2da40158026 0x10e2d980348043 0x1a8402184eb13fd 0x232c46d85211b4e) (w 0x4c46c800311a2 0x16cc21340438ed2 0x1c9c4e440518b56 0x10e021800311a2))))) (q (q (q (q (w 0x201c379881f047d 0x2163a78ca30f62 0x21401e8ff716d5 0x16cc35c834b1f4e) (w 0x232c46d80430b56 0x236427c80350c02 0x2bda00ac0150026 0xdba00ac0150026)) (q (w 0x23540cd89d71712 0x361c13188671682 0xfbc0d840438922 0x1c840ea40ad8d56) (w 0x18546ff80ad0fa2 0x10c1d2871907a2 0x1c5426887071146 0x236400a88e10eba))) (q (q (w 0x38d401a85930026 0xd42c983a50086 0x134438a88e10eba 0x10e00988d9002a) (w 0x134c0218a310701 0x10e01a85931146 0x14f40b28bd705c9 0x26cc04d81a90efa)) (q (w 0xd42c9873f03ae 0x305c08089bf074a 0x4a44138089022e 0x271c00988d90e92) (w 0x23241a1875d1bd6 0x238401a85931632 0x221204dc043002a 0x23241a1809b1c42)))) (q (q (q (w 0xd42c980431632 0x237c2a781148087 0xc4688043119e 0x10c08a88ce8137) (w 0x3ab435b8184815b 0x2b42a085cf0a9a 0x1e0c3bb8d49093e 0x164c30088cb0136)) (q (w 0x23843ae8013006a 0x234402188cf002a 0x26e01a85a30006 0x23540c88f8111bd) (w 0x2b600a88e10136 0x17dc23586811849 0x11bc23a87490c56 0x196c01a8fb5070a))) (q (q (w 0x10c467801311b2 0x3bc16c873e81df 0x1bec37980ad09b6 0x1d2432d862b1f6a) (w 0x10c467801311b2 0x23540c888df0e5a 0x234400a88e10136 0xd423784750006)) (q (w 0x147429380ac8027 0x1cb400981b50992 0x26c46a819111be 0x544708043119e) (w 0x234446588db09f2 0x2a42009c0350006 0x4c46980350116 0x2322009c00311a2))))))) (q (q (q (q (q (q (w 0x22145728305132e 0xf4a00ac00311a2 0xd619c836d0312 0x234c021c9670f96) (w 0x26e00188d10116 0x26c056cdc111c1 0x4c2bc85690352 0x26e442801511be)) (q (w 0x15f446f8b490025 0x222a077c09b0026 0x1a840a541158006 0x2d0471b8b7b0d7a) (w 0x310446588db10ce 0x1cb40da80130a7e 0xb92098c00311a2 0x1c44190814983ae))) (q (q (w 0xfc052830b10ae 0x4c40b88afb025e 0x15f446f88a311b2 0x230c4138d5308ce) (w 0x3f2c2f385bb1c32 0x15ec2b581a907a6 0x3bc470819f0026 0x233c04d811511a6)) (q (w 0x894140848e807f 0x30a436489170c92 0x179c01f85fd07ba 0x3864470875d07a6) (w 0x45446985bb01de 0x15ec2b581a9033e 0x26fa01fc0130136 0x205a027ca7d009e)))) (q (q (q (w 0x1f6c39682b71bc6 0x175414a89488137 0x1fcc3ee880d0926 0x1d5418b864b0392) (w 0x1bd43b5876d0a8e 0x3b439686010ea2 0x1bdc6f140ef8fb6 0x2bf2077c75101de)) (q (w 0x235424f80130a7e 0x232201fc8cf007e 0x300c46588db0aaa 0xc4688acd0b42) (w 0x3ac7be41318332 0x117c22c89c30c42 0x3bb438c8589104e 0x4bc58c838319da))) (q (q (w 0x434442803f11a2 0xc009858b0e6e 0x3b2c4708acd0b26 0x66400185cb11a2) (w 0x16642aa415d910a 0x177c0ae846b1192 0x236c4428199159a 0x2344009853f1196)) (q (w 0x524413415d8006 0x6a420887111c32 0x1614195875d0c2a 0xc451810d0ae2) (w 0x40c39f803f0026 0x16647d78df6821b 0xcdc64787271882 0x11ac2e8810d11be))))) (q (q (q (q (w 0x14fc46588db0b26 0x57476588e10026 0x377c00188d10e4e 0x2bf446480130a7e) (w 0x151a086c0130a7e 0x234c45d81470c96 0x526086800311a2 0xe0c28885850c29)) (q (w 0x236c04d8d9111be 0x4c29f86011146 0x57476588e1007e 0x43400188d11192) (w 0x14fc6ef85930292 0x14fc292409b8026 0x494433410d8026 0x177c04d88a3094a))) (q (q (w 0xfc0c980130a7e 0x234a04dc15d021a 0x4c29f809b0a52 0x26c08a88d48137) (w 0x15ec2b581a8821b 0x45604d88d50026 0x38d200ac01511bd 0x145c0948827074a)) (q (w 0xcc0d481258952 0x4c45185790ad2 0x234c04d88d5105e 0x52600a803f021a) (w 0x15ac08a86150249 0x234c41781490af6 0xfc04d88d5021a 0x178a009c8a30026)))) (q (q (q (w 0x209c044840f070a 0x386434381290c96 0x185425485170b76 0x15ec2b588df0352) (w 0xc451853f0afa 0x113201fc01311ae 0x211c0d485b71b42 0x4a409788271192)) (q (w 0x67c01f8d7507d6 0xedc323403f9aa6 0x26e46c801311ae 0x2c7c2c989951191) (w 0x2364470809b0a22 0x18c44138e3f1186 0x29d201fc19f007e 0x40c470859300f2))) (q (q (w 0x1fa44f9851101be 0xfc02383d9025a 0x235c46588db033e 0x26e0b1803f8026) (w 0x30c46429011038d 0x64c34c854f199e 0x28641cf81a8821b 0x11cc2c988670c5e)) (q (w 0xf5c68888a30bb2 0x2704097830a822b 0x3c62092c1010c62 0x1c74185813f0402) (w 0x1fa428481030e0e 0x494413862f025a 0x26c470810d11be 0x232c45188db1a72)))))) (q (q (q (q (q (w 0xfc46a801311ae 0x26e71f800311a2 0x213c49c85a11f55 0x13e446588db0d72) (w 0x1d2446b85f907d6 0x4c04d8c5911b2 0x335a0a4c03f11aa 0x4c001841102d2)) (q (w 0x274436b89ca82bb 0x237c092815d076e 0x23643a488d70d32 0x1d7401f88d518b2) (w 0x4c33f814911c2 0x354c16841638136 0x23c20987b307b2 0x34fc1c281b710ce))) (q (q (w 0x235c39882e31ad2 0x234401f88d50026 0x134c30341658006 0x4940ae83d9104e) (w 0x1a640b188df0b26 0x316446c88d702ca 0x19fc0a488e10eba 0x237a092c09b0026)) (q (w 0x49408189c1021a 0x316446b88cb11b6 0xfc46a80130136 0x524470800311a2) (w 0xcf42d18f268137 0x27bc51c8a9f1a7e 0x34e425285df0a82 0x234400988d71196)))) (q (q (q (w 0x6240ce88670006 0x26e01f88d50136 0x19fc40d83d10d0d 0x1244086811511be) (w 0x3b2c69c88e10bbe 0x234446588db0326 0x235400988d70006 0xfe04d853f007e)) (q (w 0xc50c867f0769 0x26e1e884290026 0x14fc2be862911bd 0x34e2086c01311ae) (w 0x3be450741258026 0x1da454d8fa116d6 0x76a0a4c7310d32 0xb24372815d893e))) (q (q (w 0x58e331869d053e 0x202c591800f0609 0x1e46ae82c3009a 0x3e443da83f907e6) (w 0x1bf435f84951f6a 0x233c33187470f56 0xc468801311ae 0x1eba0b2c8db1196)) (q (w 0x3c9c3b78cb50a3a 0x3e4436f86e3052a 0x3943f041698e62 0x182401182e91a26) (w 0x18fc3fa85f70d22 0xdd43b0881f1046 0x5a435b86b911b2 0xfe41f9804d076e))))) (q (q (q (q (w 0x234439888cb11b6 0x235c33184f90006 0x1dbc50041698026 0x31bc03c8a050696) (w 0x219c086837b0b26 0x127c24d84a311aa 0x236c0b281690922 0xc34186fd1196)) (q (w 0x4c46b803f119e 0x27c450840798e8e 0x183c3b7851d0386 0x1e434e81630592) (w 0x1cc446588db0292 0xc46886fd02a6 0x235c01f88cf0cc6 0x3a5203cc7470026))) (q (q (w 0xfcc02680290986 0x2f746b38aa1107e 0x1e9c46a853f093e 0x2344195873b1d4e) (w 0x198c00186fd02a6 0x43600988d7119e 0x1f9c7da8d9f00e9 0x39400787d71052)) (q (w 0x1cc46008be30293 0x1e920b1c69b0cc6 0x1f2c35189671c56 0x1340b141658afa) (w 0x58e331849f07e6 0x58c088c0ed0221 0x4340b288d517ba 0x1a5c34c88df0eee)))) (q (q (q (w 0x1cc446588a311b6 0x198c00188d10dfa 0x4c46b803f119e 0x522086c07911c2) (w 0x2f742a683f3009a 0x25620a4c49f1802 0x237c0a488d50b7a 0x232c45188db0f2e)) (q (w 0x2364164807911c2 0x2c8c01480df1556 0x43430786090df2 0xc46886fd0e62) (w 0x235c01f88cf0cc6 0x342c3dc41498026 0x67c2f683050922 0x23843ae86830b7a))) (q (q (w 0x14fc55588d900f2 0x234437e810d0592 0xfc46786630006 0x5960a4801311ae) (w 0x237c433819d1381 0x59446a84251a7e 0x14fc59180df0292 0x43430482c90df2)) (q (w 0x2344398807911c2 0x233c33180030dfa 0xfe00988d7007e 0x22ea03cc3cf166d) (w 0xc009803f1a72 0x13e409288ba807f 0x3ef4541410d8006 0x105c7b18385076e)))))))) (q (q (q (q (q (w 0x234446c867f0e92 0x124400988d70006 0x4c20a4c08f024a 0x45428888e1025e) (w 0x16442c9814907ae 0x127c25288cf10ce 0x23442a881990bbe 0x234c01f88850006)) (q (w 0x37044424115821a 0x291446f4131807e 0x26a0a4c01311ae 0x26e08688d308fe) (w 0x26c13183c90bd5 0x52435187cb0e86 0x235409888e10b7a 0x26e08688d3022a))) (q (q (w 0x16f43e587430061 0x157446f80ad0063 0xc468809b0a7e 0x434469803f110a) (w 0x5204dc11511aa 0x10c1e44015807e 0x16f43e587430c22 0x5439d88a30eba)) (q (w 0x26c37e87310ffa 0x4c46b803f110a 0x45446a800311a2 0x2842021c10d11a6) (w 0xb2437a86d70a5a 0x219c1bd853f09ba 0x16ec0b484910946 0x1cc43fe868308ce)))) (q (q (q (w 0x26c46781250dfa 0x4c46b803f110a 0x45446a800311a2 0x23843a3810d11a6) (w 0x15a41e440ad8086 0x38dc35f81688263 0x1bf408688d30946 0x233c009868311ae)) (q (w 0x1d1c09280030136 0x39820a4c04311c2 0xfcc0b484711f6a 0x1bf4341810d11a6) (w 0x235c04d88cf024a 0x23843a380030026 0x37547a440038086 0x12441bd85930696))) (q (q (w 0x4c40a488670006 0x5402188e1015a 0xfc442811511aa 0x4e33984d68007) (w 0x566bd831b1331 0xfe4a3885512f5 0x111a021c47f1b89 0x22ac407409b8d56)) (q (w 0x2572056c2e701b2 0x37c717410d9e7a 0xe141c5894f1a4e 0x1f5433e8226822b) (w 0x374c40184cf051a 0x1b747d841259b2e 0x1f9c1b6836b031e 0x39440587d70676))))) (q (q (w 0x784092894f001e 0x71471780df10da 0xb8c50f8697036e 0x17e46828733022a) (w 0xfac17380d90c4a 0xadc3948f030412 0x25940d586670612 0x12c0298b36822b)) (w 0x3b141a0866480a7 0x39b417380d900a6 0x496394811101ca 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,1376296),(3,67),(4,163),(7,14647097636781151133702),(8,119860593524869),(9,328789163828887559),(10,5132058769976014962597928430387253),(11,119860593524871),(12,35666890774874407811080245),(13,123709488275657),(14,702641815212294172),(16,50583239565341),(19,73752924452052736723288116),(23,15369674953),(24,9408979012007419896009),(25,76472860120872193237770402),(26,9445881507353758130367),(27,544757999005658408721193205812),(28,1139532216122646624),(30,572014334193565743),(31,1026930673384751189),(32,66498963746517840032841861),(33,9076843046387410673871),(39,531458844581601287),(40,15053115179580162408514),(41,454910296507867143),(46,1139537164662710374),(48,13825794191),(50,4280140078237788553261),(51,9076694405056833142919),(52,117112150016204),(59,6980034645),(60,6612318101087008943881802223779846),(66,172881721430971722680908198335741566500908),(69,15100207189),(73,16912449588),(77,1139541013222342862),(79,8560320682279046193244),(83,122607224619151),(85,8302025743298712567953),(86,144297005019182631150448742424893144055812),(87,16980287575),(88,105007051874326),(89,345767763258634889695437556463690940997638),(90,9371648620262064889941),(99,262473513798528459466831339524),(100,2150170652589545835751205056823317),(101,3691372576),(102,69823915677937124003561619),(103,626464763342024317485643481222),(104,35667370430758769427996751),(106,9372022475663905243337),(108,1491011),(109,16979255381),(112,1153061709319774427),(113,9408852910117939150934),(116,126456051843101),(119,38051686943016281494884499210524598312),(121,623988277066311086771828523061),(123,10000425012),(125,86321663098932),(126,117108525670534),(127,4612208489314906275869),(129,10537312308),(131,10000310324),(133,14295408692),(134,1144030859423809591),(135,4686004476106796056623),(136,522473087816867845),(137,7859209280796557885492),(138,5132014198391760071615414987726903),(141,14647246270964299276292),(142,1099005867796832419),(144,69822948237338),(146,252570296527438131009631354901),(152,139103322218702),(153,309520677413136756378320904262),(154,2576158208575719640092998600474660),(156,262464748901864310168371920935),(159,631425893596650097140116676770),(162,139103657705574),(163,8322211925),(165,2535563669437339004807913134211116),(167,8449545647194900054152),(170,968378385771675814),(171,59380607868999),(173,29140078370836),(174,307041169708493862059672879132),(175,9445881510652762874046),(176,120410550632592),(177,1215534909826964490110194307911648246149226500),(182,396185547180326756112685899785),(183,8191322712472826601513),(184,720662262109577349),(186,531454995955195931),(187,4021858611570007154696),(195,15436677225),(198,6715335501243961450549),(202,287232314694934548753382785030),(211,15089819494550180372486),(213,139103523487844),(214,224307217989731),(215,69826370822199),(217,9408979014756534509774),(218,563013730800607305),(221,959348092879831141),(228,10773348923201055662084),(229,42374213577181429352227435052864430230),(231,8302034749398522765457),(236,774711505958502453),(238,1108009218089869462),(239,522447796901912621),(242,74355948493304302285168775),(243,3691323409),(246,5172559208745083154613084496306308),(250,69826907979835),(251,572025875844210733),(252,139654017433743),(255,9076838540037728886919),(258,1035927981531660455),(259,1035923583082487942),(262,1098998719897116820),(263,238717721037144073),(264,9408911461311812714686),(278,876585),(279,794665),(281,2150175607069564678944540112306220),(283,554003234286264358),(284,7416410860734418944053),(289,102266259734690),(294,549471593487933463),(295,9298167940976811319452),(300,76171071383292465822990389),(301,68727664967757),(302,117107988676740),(305,123709689569481),(310,7858875982535073374249),(311,61026586763311),(312,1013427027905683604),(313,2535563671552036734825242076422148),(314,17614360195764928077464281604348329988),(316,7047444454062500708488),(317,62871743399174749788635270),(322,122608365469839),(324,16040190086),(325,9408879933364500881543),(328,1135030265762152572),(333,68727664894005),(334,623991905946860888497117528197),(336,1139534415213011078),(337,69827377766485),(339,2751725585),(342,123709353992325),(345,1071984270166769830),(352,123709353918621),(355,12013690932),(356,3984965149814021595209),(358,8080498149338322731155),(359,127008023134343),(361,4161085457),(362,3557064724),(365,454892702778335252),(368,139647641436201),(377,7416311779893349351570),(378,6715317457704702353462),(382,139653010940109),(386,1499188),(388,1384500),(389,12215189557),(391,172883050658960077236609901202725342232629),(392,8523218991),(397,100067571884085),(400,851275997957562420),(402,77380661294731186580938902),(403,103915459944500),(404,19608465959816256919237476556824805382),(405,139100905775156),(406,292185888093213519860820262916),(408,74357129229002821289697363),(410,138552828133500),(415,604186376475645909420677234740),(422,633902378212016725990781411528),(425,968354193227153462),(429,9445881518899636953303),(433,117111142899764),(435,1148541614467752086),(436,217710416355372),(441,9798992004),(442,807168341448901064183173947460),(446,9371986446866886279369),(448,950348591616016516),(449,140202431144086),(457,22542404427784),(458,8707894651364685422644),(459,32946918257610494450909188),(460,11953940565911115702276),(468,36876591452319023966363667),(469,1031444175261311109),(471,1026937276964864197),(472,116561655931021),(477,515045321926093596212807647365),(480,609136323133350497794323972231),(485,262468981064691778740520271876),(489,9445881507353758130336),(496,69827377479733),(498,15436791927),(499,1035941177416278150),(502,168799329948897488836578025599462247989268),(509,38388006931717495716503634),(510,8523849783),(512,68723033874464),(513,1144038014773264510),(514,53332488560669),(515,3099179117818564100100),(516,522459663977790119690865098897),(517,3691380765),(520,135254360244371),(524,83021651173429),(525,631425893670446080635820359842),(528,1008923424519667808),(529,8302016735550037934284),(530,563005485268770889),(531,15053020595190753755202),(533,923326994590113926),(535,1040449725517078711),(538,6308945975),(539,4353900032386247680047),(540,6510272567),(541,1031442526463230085),(543,1013427578130890780),(544,1153061706769506511),(547,14631420108),(548,3020234784),(555,1076483470271250573),(558,959380530956247174),(564,1035951623716372582),(566,56826376431345253139759244),(571,69824827482185),(572,8449599695888791928980),(576,393245),(580,139103255052384),(590,4949482416688577880360226479358100),(592,1013427024684040328),(623,68726724927539),(625,50583239688212),(626,68726724927508),(628,123709890871453),(631,120960574849172),(635,1130537661654278292),(637,1044949476249731207),(638,8412417927876459175964),(641,9298122839000980299817),(642,108313439240333),(645,67708074096648892068585638),(648,122060220711062),(652,74357498236005668173193351),(655,4949474988141426546028659145416852),(656,8523849836),(657,287234128083636942501774000134),(660,6510313559),(662,69827176546359),(665,76775866352537745550262422),(666,1013431426018943109),(675,8560320643241886785589),(681,563003284903239712),(688,2150173130585465956269840052797468),(689,108310284697685),(690,20771337592412197324946041076980236332),(694,8449599697538193727694),(707,69825901027369),(711,123155772080169),(714,53332153114644),(723,76775866388575340004491462),(730,50583239565332),(742,9408965512754616852512),(745,1148541614467727558),(747,3837314620635906121735),(752,40546139672627045805350047010264776852),(756,68726389776452),(759,77380661308244732228640913),(760,70126220915305778919956615),(765,5111711973283449530799767854121013),(767,15436906723),(770,4058752127206894788649),(774,1139532216055480416),(776,633902378470275654318923940002),(778,8043748802220925706402),(779,58830852202569),(782,1062977070777794724),(785,1040425),(787,1040457422434017446),(790,8302034753246612136081),(791,1040453574143000708),(792,905311496569012357),(793,6912925781),(801,8560329705973458854023),(806,391851654649405462),(809,8302034753246343700625),(821,9003042489464432959505),(834,19608263125801888902213445764866293766),(837,58830784634918),(839,990909030104334388),(841,4353954053040781041705),(842,40877614981342250285970374890638090276),(849,1148557009174143191),(852,37480722248663321169739820),(857,46733808017437),(858,138554371571884),(864,5704687621),(867,311994441502579288907440308268),(870,495452590436827177),(871,113262516625542),(872,950370033166598281),(873,1148541614467727495),(877,572016533216559145),(883,8389492828),(884,8389361747),(885,626463553899457148871869874316),(887,609136020496080754006671147156),(898,1108011407313805329),(901,572013784102264905),(902,8560302679977648242821),(912,123708816728197),(925,16980549684),(927,16443547700),(928,16443416628),(929,140204712927451),(930,9445746396616157536401),(953,1099002018432000147),(956,9445881522746920943823),(957,139102516822173),(963,88255274563521079140515880),(969,75566940564456010818404530),(970,100615448461398),(972,1108007568553976006),(978,1153060608667254972),(980,1148536116574019782),(985,7231862353554427674757),(986,69826371108926),(987,1040453574143418569),(990,42374132410403302446526724839958691990),(992,20771337609746077662833545067477958688),(994,1153061708313116862),(995,1013427027636887685),(1001,1751936540138848260),(1004,1787965337157812228),(1007,1823994134176776196),(1008,1842008532686258180),(1009,954863736451006548),(1012,968384431541878919),(1014,77380661434359820211380431),(1015,1031448024021835924),(1016,138546787041320),(1019,3252517),(1020,876598),(1021,3350821),(1024,3252519),(1025,1144031965310795824),(1026,468400752277233669),(1028,2515281263158786803703400460992540),(1029,1783483730447679532),(1031,1819512527466643500),(1032,1842030525603495980),(1034,335889),(1036,9371959419221404950654),(1037,139103053660317),(1040,139103053717710),(1042,14942340130748496445506),(1045,120960709206068),(1046,463909248217456662),(1047,1031448024156020871),(1048,237585),(1049,633902378212016725990982738120),(1050,9371513496330056687701),(1052,9297839136966555172918),(1055,3837377681477190885412),(1056,563007134804647989),(1057,4612208489316315996228),(1058,56628540153892),(1060,68723033874473),(1061,8523395679379461947524),(1065,963850593599782998),(1067,134705074331846),(1068,3691421732),(1069,1153045213423575185),(1070,1008886589873487968),(1071,117111747322013),(1072,72239811696543703319511174),(1074,9298059801249372774417),(1078,17614360195764021198591594200123359236),(1085,138003005079700),(1086,778263),(1089,68723168157732),(1101,8560329695528098078856),(1102,531481384569970729),(1106,122407539720160235898421252),(1108,794641),(1110,968387732828618887),(1111,6936696433976968110220),(1112,17047404663),(1113,121508518387858),(1115,995412629462950021),(1118,9298059801251319365664),(1119,1040455223410835663),(1120,1013427027972497541),(1121,140202833797267),(1122,64987179291709346206105745),(1126,7637857377803532640389),(1137,121510330744989),(1139,5838921781),(1141,117108525670452),(1143,1013428127953821748),(1145,9408947489558740263112),(1147,53332018634781),(1149,120960574963764),(1151,4280113054991763546148),(1163,1040455223410811063),(1165,2535563671855190644012429787316228),(1167,125357748199465),(1169,2353021977261153855499127815716868),(1171,2353021977261153855499129225117702),(1172,118211795779636),(1173,887309742778802308),(1174,213862125658156),(1175,8117526748222268145716),(1176,68727664844853),(1177,5838921778),(1178,959382182840803380),(1179,8389607525),(1188,57180980633648),(1203,1148557008301646014),(1209,9445872513899069415476),(1214,74357940935342691024519315),(1218,8389353557),(1222,12281348136),(1224,5963285945831363350983996258435077),(1227,450589),(1230,126456051867702),(1231,1139534415213010996),(1233,138551150108725),(1234,968391031362986036),(1235,66498779337645338905329716),(1236,7895913610608573325362),(1237,35667149065308140458000406),(1238,103915594154037),(1239,68009641311112967805321352),(1240,123709756710964),(1242,66498963579883003948712076),(1243,67624126308374),(1245,51682885394454),(1246,123155772334176),(1251,1148539965200285846),(1254,138548935098423),(1257,860291444220592181),(1258,9408979022453115945148),(1259,60480052396080),(1260,64987179143083960426365063),(1263,9372085527150213128245),(1266,30240126828564),(1267,7933005284632488460420),(1268,335901),(1269,9003024534998502449353),(1270,572025880072536126),(1274,69827377872958),(1275,81919253839900),(1276,30240126607365),(1277,12819111984),(1280,69827176415294),(1282,262470492037476332793191841836),(1285,69825901322327),(1289,85765531172892),(1290,1044947826982305928),(1292,9408879931166014693577),(1293,959379434061930643),(1296,1071983720276877513),(1297,1148536116775346377),(1299,9335052421375286984858),(1300,522464290582978580),(1301,2576128492271862535370161539850269),(1302,1148557008301629628),(1303,69825901346878),(1305,1153060608667254963),(1308,385041),(1309,37782953658532082238308398),(1310,123154966773793),(1311,1040445326731427912),(1313,55528894308372),(1315,631425893670464097783578378397),(1316,959379434061930644),(1317,905311496099233937),(1321,69822679760934),(1322,262161),(1324,71335183677961896652873934),(1329,5172623582532897670569360605634630),(1333,76171329691790631067287748),(1335,63775365832740),(1336,572013781216305199),(1338,32040260759357278010900486),(1339,9335097462319832735945),(1340,9335097462319832735908),(1343,69822679785510),(1344,1139514621251829917),(1349,55528894308390),(1354,1026920778988101686),(1355,9076811512392852299977),(1357,68727664967725),(1359,6510329873),(1363,8412616117598292582454),(1365,3984965150914137202761),(1367,67627750170644),(1369,468427692459999300),(1370,563009334029361220),(1372,68725651447876),(1373,454910296977907782),(1374,73753035317191154129543332),(1377,990895282651799685),(1379,887272903971323924),(1386,5838921766),(1387,9445881522749001547966),(1388,1098995421160382485),(1389,8560320698775009263749),(1392,62870636653085369849487502),(1393,563017031415742509),(1394,68725181423645),(1398,8560320698775479427205),(1400,139102651064477),(1402,64874877460518),(1404,1108007568553975958),(1405,936835043887792261),(1408,8117526716334215700521),(1410,1098996520874180756),(1412,8523849815),(1413,1139534415615606868),(1420,122060220809399),(1423,118210789040275),(1424,572014334193483838),(1425,454910297112125460),(1429,68726725238869),(1431,69827377684535),(1433,9445872500153832251552),(1435,454910296508121096),(1438,468414497984487432),(1439,1031444175731146949),(1441,463922444504809545),(1442,138553901154409),(1443,8523849820),(1444,14832099453),(1445,8707854109071897624645),(1446,69827377741886),(1450,126457259827241),(1451,1035944471051493460),(1452,463918595878494230),(1456,69827176489022),(1461,69826236973103),(1465,633901773896676366566932840608),(1467,1148541614467629206),(1473,1148541614467727510),(1478,1153045214430617760),(1483,9445872501804441968788),(1484,69824827285557),(1486,1040416),(1487,1013431426018943123),(1490,77380661434359819607163062),(1492,14942340133497879494722),(1494,17047142463),(1499,125356540239926),(1501,15302459497),(1503,16913301621),(1505,109963377180735),(1507,9408979013657022865618),(1512,55528894382121),(1513,30240126844950),(1514,68726255165481),(1518,468427692459982856),(1519,53332018831392),(1522,2150190453584585897409895756611588),(1523,9445881522749001416894),(1525,69822679785494),(1526,15053020599039849799746),(1527,4612240021110173220910),(1528,138003139313814),(1530,53332488708128),(1531,335904),(1535,53332421550112),(1537,572010485097168925),(1538,9445881522747390746814),(1539,130307430523052),(1540,9445746393866841620625),(1541,59380607877161),(1542,3691380768),(1544,69826371133495),(1546,609136020754357694537387278470),(1550,1153060607929049303),(1552,62871559003799854209179781),(1553,995359295028215828),(1556,9408884439714182652111),(1558,4949492320208892266954423460503590),(1561,53331683303456),(1564,604183655986723406334272274580),(1569,9408965508355497582782),(1570,4353900032388126597161),(1573,8560329699926614810760),(1584,35667149065323536305479753),(1586,860252403705200678),(1588,4280113054993441464356),(1590,9335151509363517784252),(1596,1564704),(1597,8523276329),(1601,302093037177446991626880040997),(1604,483360),(1608,77078319285472674971369662),(1612,59380607868976),(1613,100066028150838),(1614,118207567093831),(1618,623995532539951397781544075412),(1619,59380607877137),(1621,123314344747336099095494722),(1622,1819512527466602528),(1623,1819512527466668073),(1624,981902380337037398),(1630,563003286043754525),(1635,3837386691973973729321),(1638,9297978721614351212598),(1647,1044949476249747589),(1650,391858251249393671),(1652,83017289097254),(1655,5111771404985539376773186914418820),(1656,66498484090639526938181777),(1660,531481387455864905),(1661,122060220833975),(1662,53331616145440),(1663,126454307012663),(1664,125354795368503),(1666,56628540227631),(1672,140202431144134),(1674,3691298838),(1675,1076486768202145926),(1677,122608969900183),(1680,117111747141780),(1683,1139534415078654100),(1688,609136020865038158979241525385),(1694,53332622778400),(1699,1143967637505220663),(1701,968374535534575763),(1707,6510272592),(1709,1108003720128938134),(1711,1098999269787607236),(1713,3800484189480675614761),(1717,34088551882774),(1720,1098999269653364869),(1723,1318967),(1726,990909029500035205),(1729,794686),(1730,794679),(1732,423386197889835030),(1733,507945),(1735,3691421718),(1736,10133889077),(1738,9408884439714182586569),(1739,1148557009039925461),(1744,450577),(1749,8523218961),(1750,9408852908469007302810),(1751,9445872506202152755387),(1754,123151745204264),(1755,46732935602205),(1757,138003609215111),(1758,8449545644995674964101),(1759,1564713),(1760,1040413),(1761,122060220711095),(1765,463926291520200745),(1768,9335178530960543547549),(1769,1139534415078768788),(1772,1108003719927685270),(1773,1098995421161300116),(1774,1148544913002610895),(1778,16040902799),(1781,1108007568553951367),(1782,454910296507981865),(1786,6510067760),(1787,6510010416),(1790,1139528367697477686),(1791,77380661420849021262217422),(1794,68723168157716),(1796,1139528917520589001),(1797,633901773084911518938060529812),(1800,3691421716),(1804,122060220784775),(1805,123709488226439),(1808,507933),(1809,450601),(1811,1148541614467629239),(1815,3557179412),(1816,8523276336),(1819,60480119447569),(1822,60480119504937),(1823,127008023060627),(1830,1031442526463664276),(1832,68723033915428),(1834,4353895502397200211990),(1837,1148557008704381135),(1845,123705863159836),(1848,34088551882790),(1849,393263),(1850,1139534415213011092),(1852,8301940153461960220805),(1855,9408979023553500029150),(1857,4058752127208774099017),(1867,1819512527802261548),(1869,572008833883758630),(1871,17047142519),(1875,76473782561670216627486877),(1876,57179973738535),(1877,69827176611887),(1879,999917328266281095),(1882,1040455223679312073),(1890,252559716987521837668862312452),(1893,1040481),(1894,1144037465621504206),(1897,35667149065323534828748807),(1899,8412679160296561352741),(1900,2656412220204165152772),(1902,2353007121980682448950228877983750),(1905,1008926177124515936),(1910,122060220588179),(1913,17047535735),(1915,999917325514866823),(1917,4353854987594686390345),(1921,55528894382125),(1926,46732801359901),(1929,120960574890117),(1930,9076870068535266394151),(1932,9408695262138332397718),(1934,9335047906772287815708),(1938,131398619439121),(1942,463901001410486280),(1945,123705862881296),(1946,59243416400319521383055493),(1950,8523538487),(1955,2353007121981014503857653066907654),(1956,8523218973),(1960,4686004471159463534630),(1962,6510329929),(1970,2150190453584401461496005454520324),(1976,393233),(1977,1008892638194090080),(1978,97318457409577),(1980,33551491928950896100589612),(1984,8389607516),(1985,117107921231941),(1989,63775634268196),(1990,531458844850053158),(1992,69826908110907),(1999,77078356151935922735431837),(2002,563006585048834121),(2003,507949),(2005,8523669598),(2009,262474118076930293647676858374),(2015,4353927054535982366771),(2016,77380661434359820144066734),(2023,73753035317191145001754644),(2028,125359358812256),(2034,15436906601),(2038,633902378470208070085325897885),(2040,9445872513899338244253),(2049,20605265269624962039032705512294940713),(2054,1013431976714641553),(2055,68727664902197),(2056,68726725247029),(2059,8523669591),(2064,6715317451105015078933),(2065,8486204891529061244949),(2066,224857241894961),(2070,1139534415614607388),(2075,6510272585),(2082,7674732831760427630725),(2083,564563529583925776382690467982),(2084,252559717098202302111119622148),(2085,12819284141),(2090,139651399532649),(2096,74357719596934552620417159),(2098,74357498236005668240351430),(2102,56630687899703),(2103,42540427933790804372825411950757920852),(2109,423386197956911137),(2110,123157516910621),(2112,109963377451062),(2113,9003056068993060839629),(2114,126454307037212),(2116,109961632620572)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2749055 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dc4132804f1f65 0x1bfc4b58803068a 0xb9c34b86031b2e 0x2594394874d056e) (w 0x5960278ec48293 0x365c4b5834516d6 0x5a63a682e701b2 0x200c1a2826502c9)) (q (w 0x116c6588e5b12d6 0x1d3417380d902d2 0x3143424165828a 0x163a682b7000a) (w 0x52400281c502c9 0x12f42668af514de 0x4944a78d271ba6 0x2594781820901be))) (q (q (w 0xadc33387290e9a 0xc2415b872905b2 0xadc49981150356 0x388c00140c58612) (w 0x62460640c5818a 0x4964ef8308822b 0x41ba0a4d06d0289 0x1ddc0708e5b1616)) (q (w 0x36c057810d0e6e 0xadc3948f4681c3 0x492086c2e701b2 0x5242e580e10f96) (w 0x3860628e230006 0x1ddc7e089ad0f45 0x1e8460387a2824b 0x1ae411b8b608293)))) (q (q (q (w 0x5a656c878c82cb 0x7241e38fbf05ad 0x60e3fb80ed001e 0x6163e08cfd0465) (w 0x6f41948be51da5 0x1bc437d82b90576 0x64632f82d905aa 0xf820cbc6511555)) (q (w 0x3334481419b868a 0x6c617a89028353 0x7064ae80db12d5 0x2414481908100ed) (w 0x240c04589048387 0xf5c2e941c7920e 0x21c406d88728393 0x7562518ca683a7))) (q (q (w 0x75e3bb87cb0f3d 0x3b5a0edc3051209 0x258439288ff060e 0x116c22a840e83e3) (w 0x80e38c83c083e7 0x51a110cd170f91 0x2cbc0e342259086 0x8ce33780768453)) (q (w 0x1ba45f785af0a01 0x8de391878d0dce 0x381203ec07d0005 0x24020b4c72f02d2) (w 0xdca11ec909005e 0x10d44af423f9c7e 0x91e50a8ee28483 0x132c70480cf0c29))))) (q (q (q (q (w 0xa420340cf87b2 0x1d346b5804f0493 0x24fc31989448497 0x25c457846c84a7) (w 0x1f8a12ac235064e 0x4ac00e892b0582 0x3ec0b9401d824e 0x95e0c98a3c81f7)) (q (w 0x986439808b10e1 0x9963ca808b0039 0x9de44980af087d 0x9fe48280af1bf9) (w 0xa062e085c3088d 0x1fec0d38a750f0d 0x1340ab8cab140a 0x15042a68bdd07e6))) (q (q (w 0x1b9414f86df04d2 0x10b43754157893e 0x17e02f86ce84d3 0xa6a071c5bd01c5) (w 0x6740b842938d1a 0xa5e3ae835a82e3 0x1fb214dc72f1f15 0x1d74479429f8eb6)) (q (w 0xabe2bd862c8557 0x1eca158c5c31431 0x196462242bb8102 0xb16004862e8587) (w 0xcfa168c6890d8d 0x1d3402742dd8e82 0xb2633382c8809f 0x32216fc75d0835)))) (q (q (q (w 0x1d5c4d540c986f2 0x44639a811085c7 0xd320d0c1a10bdd 0x1d7441942e58e02) (w 0x36006804085d3 0x1e1a020c72d0369 0x1bb453141b58456 0x72e3ad81ca8457)) (q (w 0x1022175c7691d55 0x1d5c08742ed833a 0xbd600d85e0821f 0xa17bc6770005) (w 0x19e400142f98cf6 0x88e111800285f7 0xa10cc2190005 0x244001408d811a))) (q (q (w 0x21e04380028123 0xa041c0830005 0x86c00142ff860e 0x7ee0fd80028437) (w 0xa0e6c1cd0005 0x87400141d183a2 0x87e10f8002843b 0xa180c3090005)) (q (w 0x8241024003844e 0x81e1048206840b 0x1a020ecc20903b1 0x82433f42278412) (w 0x826104830a860f 0x104a184c54317e9 0x137c728430b8122 0xc5e39e8620861b)))))) (q (q (q (q (q (w 0x1d8c3e4863d1b85 0xc7e2a79010863b 0xc8e0e883a50539 0xca61a2875305e1) (w 0xe0427d866d127d 0x1c642678aed2106 0x1cf408e83a709da 0xe9c39e8d5f0c96)) (q (w 0x2ea4407411d8ae6 0x30402b80bc865f 0x2f603684a080af 0x46c00080711321) (w 0x2bc49e40019002 0x8ee11d80a880e3 0x17b2199c34b07c1 0x337c1b94337a0ca))) (q (q (w 0x17f406a847f0a32 0xf5c3b08a210cea 0xcfe6888ee281ab 0xd364d2836310b9) (w 0x3b8a1a7c8b71af9 0x1d044758a49041a 0x34442b781ec86b3 0x9b20f6ca23069e)) (q (w 0x292c12b435b8cd2 0x14421b0c12f0312 0xf5c38e87190f7a 0xd8e097875d085e) (w 0xd861b08bf705fd 0x91a1b2cd910471 0x25bc1eb82b11a22 0x192c33786550122)))) (q (q (q (w 0x8c40ec8620848f 0x8161838205073a 0x19d416dc2db12d9 0x81617382b7040a) (w 0xc1c152839d1859 0x86c10289070402 0x1c64383824703c2 0x28540f9875d0a2a)) (q (w 0xe0c28885c3002e 0x8161ec807f025a 0xa1418384b1029d 0x28542e1850b06c6) (w 0x76411880a6829f 0xe7420786210962 0x241c15b82db03e6 0x145438c8707029e))) (q (q (w 0x14442e180170eba 0x1fc4ec83d90706 0x7a4171407f825a 0x25bc4168906814f) (w 0xedc1eb8117025e 0x241a0a7cd110706 0x2c641db8117014e 0x3b8c2e187a91bb2)) (q (w 0x2544265896f0556 0x2504336895f0eba 0x7ce1ad896c814f 0x86e2c083a709dd) (w 0x13c412c87190c35 0xe0c097907c8463 0xa162658ddd1dc6 0x132c652814f0555))))) (q (q (q (q (w 0xa946068906829f 0x53c30685c319f6 0x20ac6ed818b050a 0x1d0408588950996) (w 0x1bec6328c42829f 0x1d5c3028cc70d6e 0x2abc085428583d2 0xb6e0dd893701be)) (q (w 0xace1ed81fb0565 0xc1e70880df0375 0xbdc2fe81d115b5 0x1a3c127840e86c7) (w 0x34447718e090736 0x25f21bbca230996 0xb1c65283d70bfe 0x279c089802f0c1a))) (q (q (w 0x24d41bb83d9134e 0x132c3ae88b90e82 0xffc19f43779446 0x356a19fca230736) (w 0xcfc1a683d900b2 0x2c8202cc75d06ee 0x24a219fca2f193a 0x164c74d434d875a)) (q (w 0x14ca0b7c1e902de 0x1d8416783e30406 0xdde14a8e728407 0xae016802b13c9) (w 0x25444a0802f03e5 0x2d6443e8b42805b 0x32bc74b8f8c83e7 0x7cc0d642998532)))) (q (q (q (w 0x175c3ef84c70752 0x2044407881d0732 0xddc39189711242 0x1d2c119802d1092) (w 0x25d43c2869f0cde 0xcf40d6c4f90912 0x15821bcc1bd1b16 0x326424d876b02b2)) (q (w 0xde4605878b09ca 0xa9439189711242 0x2fdc119802d0cde 0x56627c848912ea) (w 0x3e045f789491df5 0xde63a586e92022 0xa6c16a88050359 0xb41bc8159061a))) (q (q (w 0x248415282330cde 0x13e4244897506ee 0xdc4197907a805b 0x1a7c14d8e5106d6) (w 0x36d20acc30d0d42 0xc04016c02d11ce 0x203c12d8824835b 0x26dc4a485a9057a)) (q (w 0x90449981231f4e 0x1c8c4b889210686 0x25d433782a506ee 0x241c0d684f90912) (w 0x2542016c02d060a 0xb4330807705b6 0x13e424489750e46 0xd2436289ec805b))))))) (q (q (q (q (q (q (w 0x412c18a8148835b 0x36f41b9414986be 0x9062698eaf0da2 0x445d284551b5d) (w 0xb1458c8c1d0bd6 0x4c4308870712ce 0x16f4004875d053e 0x2c04188608023)) (q (w 0x389c12081488107 0x1de422082870eee 0x215c3518131091a 0x2401880330b7a) (w 0x1b4c60a403192ce 0x2af2019c75d0b7a 0x111c3658243039a 0x57c3e287030efe))) (q (q (w 0x5262fe80090f86 0xa3405f8457016d 0x73635b8de513ae 0x9060c985cd1a79) (w 0x22a4435808d039a 0x1d744838901093e 0x22220e6c7d10eee 0x241c48081b1080a)) (q (w 0x1f404383728363 0x21ac792824080fb 0x242c0e681b1033a 0x1ddc0c389071202) (w 0x6c617f875d0fa2 0x6c40e6c2ff04fd 0x31e460241b18fa2 0x24040c98d3d0b26)))) (q (q (q (w 0x7346da82ff0362 0x109407789088363 0x240448189110352 0x1fe40d8800705fe) (w 0x60c37d82d881df 0x3de4502880b19f2 0x3be0778db48307 0xc020d8c02d12bd)) (q (w 0x1dc48240ef81de 0x409421341cd9206 0x90e6c280ee8483 0xfe200cc74d0031) (w 0x138401184c102ba 0x3b401589e509c6 0x57639482e701b2 0x65c1c586dd07f1))) (q (q (w 0x202c03a81b506d6 0x1f4c3ec87e50fe6 0x7bc6b58fa70232 0x1d3457a83431b42) (w 0x57468282e701b2 0x3b720cbc2b71e1a 0x3e9c42081b58232 0xd0c0cb81ef1ad6)) (q (w 0x25444b7894115ea 0x3643a6824312e2 0x61c15b872905ce 0x143a077c30101de) (w 0x1f1438a8dbb1a2e 0x262a121c75d0f86 0x642ea425b8526 0x31c45282748033))))) (q (q (q (q (w 0x10041b6833b1d2e 0x7bc08642759106 0x4363a48af50686 0x1f2c0d9803512cd) (w 0x3fc407140358fe2 0xa6e3bb87cb148e 0x152467c82410901 0x16d437d82b9088a)) (q (w 0x1d240758f0d0d66 0x6ac1c581f081d7 0x1d7c075843f0536 0x1fe401a81c7066a) (w 0x22c0c380090b96 0x39aa0d5c00701de 0x6cc4b383d30672 0x262c0cb41f18f96))) (q (q (w 0x7c66db818703e2 0x6ac0f88965032d 0x65e077808b030e 0x11a48118e110069) (w 0x3bc0cb898700ba 0xa546448182832f 0x1c39383710802 0x61c0208749130a)) (q (w 0x7442b182ba8083 0x386405583730a7e 0x60e0cf82af088e 0xbfc020818f10d5) (w 0x230c15585bd0306 0x210448440418c02 0xbfc4858041031f 0x1060c38ae51426)))) (q (q (q (w 0x6240d5cd910285 0x39406f800704ea 0x368443c41f19c0a 0x226442089790306) (w 0xaac03e804103e2 0x1b0457285bd1186 0x3940864041830e 0xbfc0e68e050307)) (q (w 0xa4c02084691082 0x1060cb80ef030e 0x7bc233891b04e5 0x2f4c6b5844704d6) (w 0x50c1b981170e42 0x384406f80e51dee 0xadc03e86c110b2 0x1f2c2be81a0832f))) (q (q (w 0xb7c6db8f1c8343 0x121400485cb006a 0x24fc4a581b30d46 0x156413940358116) (w 0xadc44181971a0a 0xaac0cf82ff1202 0x24fc2de89471186 0x1b04572888f0116)) (q (w 0x3bc0208035128a 0x28c22340358602 0x10602b80bf0132 0x28e25984ad088d) (w 0x35dc0a140bf8082 0x240c70880df1b22 0x65e461807d05fe 0x7c607780350602)))))) (q (q (q (q (q (w 0x253c07082ff1205 0x403c67c8a3a81c3 0xcf437a86f9098a 0x1d241df843703e6) (w 0x403c36c8e8284d7 0x9ac37a86f906d6 0x3844ad81f383e6 0x61c4aa894f1232)) (q (w 0x41b449e40e1927a 0x3844aa898d1206 0xd40f8894f01de 0x3860988610806b) (w 0xf0c08f81ef05c5 0xac4fc8bdc81df 0x7be52a886a8057 0x1020f8c189033a))) (q (q (w 0x2a7c2ee886b0922 0xdcc4f385110b26 0x8e41c1863101ea 0x310a020c1930012) (w 0x20c2ee805f0b26 0x25424884ab016e 0x4b409483731842 0x1060c980910082)) (q (w 0x21ac020828d06e1 0x23dc44481931152 0xbe42a340418eee 0x6a44889011152a) (w 0x23dc44481f10082 0x10617f8035120e 0x384202fc41106e5 0xb9c1b2408381be)))) (q (q (q (w 0x10401a80831aee 0x6a624b8c328083 0xdb419e824106e1 0x2ffc0038bdf0352) (w 0xc63e580308353 0xd4c0f8c1010645 0x22240c7882f05f2 0x1fc457282ff0122)) (q (w 0xd92120c8c30062 0xc4173889f033e 0x9d40c4836484d7 0xdca139c2e7000e) (w 0x25e43f482f90646 0x9cc8118841033e 0x37c07280ed04d6 0x244018825b1c22))) (q (q (w 0x9061208db71186 0x2b941b981f12109 0xc47f28b45105e 0x90432588c30122) (w 0x8e2020c0350082 0x364470880df1aee 0xd601a82ff1206 0x64c0d440418082)) (q (w 0x257c120c96503e3 0x261a139c07704d7 0x19544b781450a8e 0x104139864b1fca) (w 0x7340c18e1084e7 0x684130418385fe 0x7346db8da1087e 0x60c420833505fe))))) (q (q (q (q (w 0x9cc234865508d2 0xd618080350082 0x2cac64c85650dc9 0x60e3bb89728083) (w 0x27a0d0c6550289 0xdca04fcab9070a 0x26740e642738252 0x25bc319895e84eb)) (q (w 0x1d243a6890a852b 0x58c0ab82c8853f 0x1d424a807882af 0x3b1441187e51d52) (w 0x35ac08c87e10fa6 0x2bd41a18da100a6 0x14e4b681110e9a 0x127c1c5815707f1))) (q (q (w 0x7c4483402b8056 0xf8c1444075921a 0x18603086410c8a 0x7c203ccd8500e9) (w 0x13c0da4157928e 0xadc1a18fa71ad6 0x19b402987270c02 0x189403a80791282)) (q (w 0x14e27c80d9006a 0x1e62a381470481 0x58e029803505ee 0x1dc49f802b12c1) (w 0x3640b18bbb007e 0xbfc02981b10386 0xfe3fc81f08057 0x187a029c0770481)))) (q (q (q (w 0x2e0c1c187070756 0x1a5c822861c82c7 0x1b8c370886b0922 0x1adc09d828d1c6e) (w 0xbdc2fe86410006 0x1f2c00841b583a2 0x8641d880b68023 0x17b414e844702c2)) (q (w 0x67c27481010e42 0x6d43f88ae51112 0x58c03088c300fa 0x30a42de82c503a2) (w 0x443ad82f70bfa 0x58c08b8d8f006a 0x30a42de82c503a2 0x18601a85fd05ee))) (q (q (w 0x35aa05bc04f1db9 0x6d608b81619786 0x1840e881631202 0x30a401585bd058a) (w 0x18601a85fd05ee 0xb140e881b502c5 0x16f403090810cda 0x17f417b8c290056)) (q (w 0x63c3f84061806a 0x225c420889e82c7 0x67c08081aa831f 0x1f40b18db7031e) (w 0x16f446182c50022 0xac01a80611776 0x18606380b68023 0x18741d880f3048a)))))))) (q (q (q (q (q (q (q (w 0x3940cf853f04b2 0x6dc36089a9013e 0xa6c19a88831c0a 0x1d6c004860105ee) (w 0x259406c8727006a 0x36dc21f82b70116 0x27e008802b0386 0x258406288410669)) (q (w 0x70c49f866d013e 0xbfc015808b0022 0xc2c1d2823e8023 0x189c0fd83d705f6) (w 0xac450a84468057 0xf5c17d80911a22 0x2de01a8011013f 0x6c401a82fb00f1))) (q (q (w 0xe5a03cc0b70022 0xc7c67280e501da 0x51c25f8595044a 0x2edc330872712c2) (w 0xfac0d8807900a6 0x14e17f80b70022 0x1c3426985f10701 0x3ad41eb81c916ee)) (q (w 0x1d0c53b842280f3 0xe746d68422816f 0xdcc30e80d701a6 0x67c19182590286) (w 0x10fc06f81b709d2 0x1c9c7868e0505ae 0xbfc0e382b70122 0x365405b83350b96)))) (q (q (q (w 0xbec02980790bfa 0x2de00480350022 0x17f43ad864507b6 0x31e008803505f6) (w 0xd406381fb016d 0x67c13185f4816f 0x1f2c72d81310e86 0x21047868335087e)) (q (w 0xadc05b89610cc2 0x1e42e582ff038e 0x2401a801105f6 0x4618080530116) (w 0x1f2c39d8e5b01c1 0x240a029c5bd0eb6 0x444a882ff1b0a 0x220c1a1824a80f3))) (q (q (w 0x239c4a740b79c0a 0x1e40088196818f 0x4417f8903018e 0x1e62dc84228023) (w 0x1b32008c0110601 0x5dc03283f10df6 0x38f4370849b0d52 0xcf41a38c430d6e)) (q (w 0xa943bb87830672 0x4e0f58012818f 0x358c39380c71b15 0x3c0c840c78022) (w 0x6e434a40d386d2 0xa9409f836b01a6 0x3ac2c2889481af 0x170c2e0844701ae))))) (q (q (q (q (w 0x25b439b8013018e 0x250409782a51ac6 0x240f8896f120e 0x1c3ae87f90e4e) (w 0x1fa063c01116aa 0x37c7b98101040a 0x1fe483858f06c2 0x31e00880c7007e)) (q (w 0x1fe406381f112bd 0x4c06940c781b6 0x21246c5807f1282 0x25bc4ba82a5052a) (w 0x31c01f892112e2 0x7c2009c0110e4e 0x25ba03fc011045a 0x4c3a6807f113a))) (q (q (w 0xedc14240138022 0x1d7428985110e2a 0x389c8108c2280ff 0x12147cf86110662) (w 0xc417486b7050e 0x1f2c73f81b312ce 0x33ba018c5bd0eba 0x1c1443f8171055e)) (q (w 0x3ac6b1889f12fe 0x31e00382271296 0x18543908481113d 0xa9400480c713ce) (w 0x4bc383871909a2 0x1d744888e271632 0xc446187f90b7a 0x1c9c00980110cba)))) (q (q (q (w 0x194c15540318012 0x28ec233844709d2 0xd1c4358041055e 0x362c40a8985067a) (w 0x16f444482a51092 0xa0c10340c795ca 0x19e03387c91e32 0x4bc38a871d1b7e)) (q (w 0x31c069ce271632 0x1fe400385bd0eba 0x4401880130cba 0x395408b807e8063) (w 0x1d2400985bd0062 0x34a018c0110cba 0x242a063c5bd0eba 0x4401880c71c46))) (q (q (w 0x36fc5f340318026 0x26bc13040c78f96 0x26b440a8f19027a 0x1b8434b87a51466) (w 0xa0c13e86b71bca 0x1f2c1528fc115ae 0x31c2df813101c6 0x44234865d0ebe)) (q (w 0x24fa069c0111b7e 0x13a471e900d092a 0x10451d84670d76 0x20541a3833d04c2) (w 0xa9432e8965123a 0x4423489850116 0x11941ce825281af 0x12cc04c8697092a)))))) (q (q (q (q (q (w 0x9840208a3b1c7a 0x20541a3833d1ef2 0x16fc07184e9087a 0x258421f898501ae) (w 0x140c57288491b16 0x259448e80d3066a 0x22c15284690cba 0x9d400880310026)) (q (w 0x21b449140d38062 0x211402480230372 0x7a472a8d051e5a 0x259415280d3056e) (w 0xc41f28469123a 0x4439380130116 0x1f2c1e981b28027 0x40442338a3a8063))) (q (q (w 0x984806853f09d2 0x362c1a3833d102a 0x1c240e58f188093 0x2a0434b8c6d0e0e) (w 0x1b2436586e11036 0xce444a82110d6e 0x245fb8d8b0316 0x4415287770cde)) (q (w 0x4bc3fc801303e2 0x37c13440d380ea 0x35e15a82cb05b2 0x8045408f7302e5) (w 0x206c06b8f1903fa 0x95c19c88950132 0x2fdc6c581890316 0x36e0ce8cf081af)))) (q (q (q (w 0x1c9c00481f101ad 0x1d409787f90026 0x34c2e185c1088e 0x7c44ba40d38022) (w 0xc92069c7f901a6 0x1e0c6c587d10672 0x3c49140d7825e 0x1bc1de83f681c3)) (q (w 0x292c4a0806f892a 0x281407080471ee6 0x22541a3833d06d2 0x26140c48257007e) (w 0x21246c586c117ee 0x1fe433780070e4e 0x1704223843d15ca 0x4bc06980d70b86))) (q (q (w 0x44711801100ea 0x34e711801080eb 0x35e3a683430d25 0x1c74075c31d02a9) (w 0xce41048b190e2a 0x4c00885bd1b16 0x8cc135807580ea 0x1aac0eb40ed8022)) (q (w 0x205476c413d8e6e 0x290c10b804b01ca 0x6fc0888a8b1bda 0x31c071813d12c2) (w 0x4c415282330cde 0x12e3ad8e5b0022 0x23c071809904f5 0x1bc49f84b50092))))) (q (q (q (q (w 0x28ec0708467008e 0xcf41b482610082 0xdac40a8985068e 0x1b04424843f033e) (w 0x2474337872715ca 0x12c19a82a512ca 0x4411980ed0026 0x8bc483401380ea)) (q (w 0x441828e230022 0x27ec01840418026 0xc6049805312ce 0x954024c0a51ee9) (w 0x5c457d80950182 0x1c1443584ad0102 0x24042238fa51212 0xc14485875d0556))) (q (q (w 0x40c77b83730e42 0x9ea025c8c30b7a 0x25473c82550092 0x205443584b515f6) (w 0xdcc02582f30112 0x230c2de81031dee 0x27a44444049860a 0xa9401880490097)) (q (w 0x4402083050012 0xc14025819f0026 0xc600980410022 0x1b243bf83191885) (w 0x3ec0b585351166 0x2e04a800b0b7a 0x1c543be88bf088d 0x1b2c13c8c428093)))) (q (q (q (w 0x20404a800b0642 0x12408388c30b7a 0x2054008400b8e42 0xc14004800b10d6) (w 0x16f401882c50026 0xc14025819f0082 0x388c00980410022 0x33a403f400b8022)) (q (w 0x3e9c196403183d2 0x1063a68343045a 0xd0c71080311131 0x1cfc19380268063) (w 0x14e3e58182804f 0x2e0c5bb871500cd 0x3452033c5bd0eba 0x8cc0ed406f822e))) (q (q (w 0x2e00580130022 0x2a009c2a51bed 0x38c2f9400b81a6 0x1f2c3a18b3304c6) (w 0x2c117895080eb 0x154c0c2407f8022 0xce407580668113 0x2c6438a871d1b16)) (q (w 0x2c48185bd025e 0x42033c07f0022 0x2c4a880670026 0x29639480d6812b) (w 0x102060c0670022 0xdcc00f8171022e 0x68c44889f71dee 0x79c1a188711c42))))))) (q (q (q (q (q (q (w 0x30404a85bd1186 0x7e008800b00ce 0x291c7f885bf00f1 0x1fc3e5801f0012) (w 0x3d945e840418eee 0x17e430580250d3a 0x6fc394866f1b96 0x382c7f68954804b)) (q (w 0x290c10b80df004a 0x1044a981bf1516 0x1204448902d033e 0x1f2c48c89570012) (w 0x1d7c008866f054a 0x96182800b00fe 0x14c1b7818b1121 0x9448188e70686))) (q (q (w 0x1fc152801f129e 0x2c4ad80110016 0x131c0de80f0804b 0x14040ac87eb05b2) (w 0x6041a3892d1376 0x21241b8872302f6 0xdca020c74b1b16 0x17f431886750c86)) (q (w 0x24644ab804080a7 0x94005801f129e 0x4415284810022 0x28ec3704041860a) (w 0x7a423785a905a2 0x19346c482bd03c6 0x48c4998ad51f4e 0x19e152866f0686)))) (q (q (q (w 0x24643d580411206 0x2c00f894f004a 0x99c044400b8022 0x360c19e83710802) (w 0xa3c04440118326 0x64c6fb8c890892 0x37ac6b88272803f 0x164c29f80258a26)) (q (w 0x64c24f8d3d0bbe 0x1ce426589071202 0x37ac11040418fa2 0x1e6265875d0f32) (w 0x1fe39c80831bb5 0x1e4044c1170161 0x1d7403f82810a26 0x2563bb800b0996))) (q (q (w 0x1d743e880410602 0xb9401240418016 0x177c69e853f0b26 0x127c00584cb0eba) (w 0x241c48080258326 0x22428940b18082 0x2c265875d0486 0x220c1248d6a8113)) (q (w 0xd0c71080ef1c0a 0x1364012896f12ea 0x9604a81870016 0x38144cb824b1105) (w 0x1364012894b1786 0x2c402080950016 0x33c3cc40258602 0x243ae8e090502))))) (q (q (q (q (w 0x8f416d89108083 0xdcc084887a812b 0x2be46f58dff0252 0x111c1cd84cb0eba) (w 0x2c60058a23052e 0x5340d2823b0175 0x143406e82390446 0x103c20b89e707b2)) (q (w 0x13bc230824f008a 0x216406f81b71a42 0x24a404884cb1c22 0x254058885f0736) (w 0x1f445df8297088e 0x288c0178fe50082 0x24005802507d6 0x2a022c2ff004b))) (q (q (w 0x363c488409599f6 0x2ee4cb88948163 0x11741b9843b1211 0x132c36982db1186) (w 0x1d9c0b440c18012 0x35ac19c8c430e06 0xd9c08b84cb0182 0x2c3ae8799090a)) (q (w 0xd9c08b80b10e52 0x2c3cc84851cfe 0x61c0058cfb0eba 0x30600584cb0066) (w 0x242c480813307e5 0xeb44618372818f 0xe1447785e91a02 0x1b4c0858741160a)))) (q (q (q (w 0x23bc67f800b0996 0x61c14f80c70016 0x13c429f80930e46 0x42c3a08b05070a) (w 0x3044c6800b0996 0x1e6424283b71cfe 0x132c3ae80450066 0x6c02240338016)) (q (w 0x35c2019c00b0066 0x132c1628ddd1042 0x2c01980c18e72 0x1fe4008891081a7) (w 0x21ec64840d781b2 0x35ac5598339070a 0x240206bc00b01ae 0x25b206bc0d702c2))) (q (q (w 0x35c4838975060e 0xedc0848363022e 0x1d743cc82c50a26 0x2c01987b70996) (w 0x66407f40d381a6 0x111c3558a5881af 0x20843c9831b144e 0x271a06ec5fd0eee)) (q (w 0x2c2658d6b022e 0x3743e881490672 0x42045dd85fd1852 0x132c3ae80d30c96) (w 0x34e00580330f6e 0x244454a8ab51211 0x17b424886e281bb 0x18d4001828d0276)))))) (q (q (q (q (q (w 0xce40f087c90d6e 0xe1406e8d6b17a6 0x124223856709de 0xab408483631182) (w 0x230c15082c500fa 0x22fc3ae87990da6 0xd9c08b80330996 0xdca001c00b01a6)) (q (w 0x4741b18447019a 0x1b4c45f80031776 0x1edc26584f901a6 0xe004800b0066) (w 0xa019c0df09c9 0xe180800b19f6 0x7b44f38a1b0c29 0x1260048a23069e))) (q (q (w 0x222203ec9cd1221 0x8ac07440d39b0a 0x64c1b683390f1a 0x34e06985570e52) (w 0x1f406980bb120d 0x1fe4008890080fb 0x25f465240bb81b2 0x44c02489a7058e)) (q (w 0x37ac28785ff13ce 0x1e2069c02f134a 0x45c05887771b7e 0x1d7400584cb0a26) (w 0x1f4404440798006 0x29c03c87830176 0x136427c83e70852 0x1d746f587990006)))) (q (q (q (w 0x1f203cc00b0996 0x19bc03c80410092 0x2c3ae8799076e 0x3e0c00c40418006) (w 0x252c488849f1566 0x2cfc61c40198cde 0x32440af870310f6 0x1f4405d8d6b0672)) (q (w 0x377406080190016 0x144c08b8799076e 0xb14084875d0996 0x2c02087b70006) (w 0x25b41ad89748033 0xb14084843b0032 0x104001800b0182 0x2aca00cc00b19f6))) (q (q (w 0x1e6449483b7070a 0xc339875d0016 0x2f0c6fa40418032 0x33ec0018041054a) (w 0x24a024c00b0083 0x1d74024850f019e 0x2400c800b0996 0x1d743db80d28093)) (q (w 0x1e600487410996 0x322467e88251959 0x10203ec5530612 0x2c024878300f2) (w 0x37744b740418032 0x15bc08b882d088e 0x144c6ed814f076e 0x1d743cc882b0216))))) (q (q (q (q (w 0x643a080030996 0x25402089070016 0x10610480028033 0xdca024c0c70125) (w 0x21e446181a3208a 0xfd40398049105a 0x14fc1b381170036 0x24c391847b090e)) (q (w 0x39d41db8b05070a 0x376c22388bf053e 0x44c3a084f10ace 0x1d743cc86d30082) (w 0x64339800b0996 0xc2024c0090006 0x1d0447788fb05ea 0x42421d891f0082))) (q (q (w 0x1b4c00188c306e6 0x6c02489010996 0x2c67d800b0032 0x164c7aa89068007) (w 0x2a00cc0030b7a 0x36144ba403180fe 0x2c26580190062 0x170c2e084470b7a)) (q (w 0x4241b940198006 0x6617f80188063 0x20aa020cb3f08f1 0x170c2e084470afe) (w 0x64049800b0006 0x12605d89068033 0x1c8c26c80d7016d 0x108410d896c80f3)))) (q (q (q (w 0x19b41678895060e 0x132c03c8025132e 0x3642e185c1088e 0x16f41f580190092) (w 0x6617f800b0006 0x1d04265810b1bb5 0x17042238019004b 0x6600580030b86)) (q (w 0x64c00185931a79 0x1e65fb80188093 0x414580804112d9 0x1e40c5889511c6) (w 0x1704223800b004a 0x12400c86730b86 0x97200cc0030b7a 0x252c39c8ddb1ae2))) (q (q (w 0x106265809f059e 0xdb41a3881117d9 0x1261848c890802 0x177429f80410526) (w 0x164c00580450bb2 0x170c2e084470b7a 0x2fdc00380190006 0x111c00580250326)) (q (w 0x9600185c30b82 0xbfc4b68307120d 0x25047048975005e 0x1704223800b0032) (w 0x9400185bd0b86 0x640128941048e 0x25b2020c0030b7a 0x38244ba802f04da))))))))) (q (q (q (q (q (q (q (q (w 0x111c00580191282 0x16f401285c30b82 0x106020866f0006 0x2504020835900b1) (w 0x16f42e18019004a 0x2572001c00b0006 0xc69e85a50352 0x2d44ae40198c2e)) (q (w 0x640ab893c804b 0x1a2429687f88033 0x64c00c40418d1a 0xd5413787b48033) (w 0x6417f9080808b 0x1e6001905480b3 0xd5c35b8f151d35 0x1d842fe85a51822))) (q (q (w 0x1e432581871776 0xfa00cc0590032 0x186a00cc019014a 0x674525403f85ee) (w 0x17602e896e80b3 0x1e61a28419067d 0x1fe2db85bb0ad9 0x212a044c0091501)) (q (w 0x247cf40958012 0x29600480cc813f 0x2312053c0090c21 0x2417640b18012) (w 0xde0048036816b 0x10aa05bc009125d 0x244f340bb8012 0x31e00482648183)))) (q (q (q (w 0x2d2004c0090039 0x1f6200ec6ef09a6 0xcda066c11f0232 0x33e3b083dd0b76) (w 0x16ec03f8573088d 0x34e058851480ff 0xc5c28f803b01e5 0x3f41b98259075a)) (q (w 0x1c0c27b403b8e7a 0x17f439e803e81af 0xc607c8030807f 0x25c57080570151) (w 0x5cc07989a304a2 0x1dcc05a84f0812f 0x411c006873d0012 0x54c21484330916))) (q (q (w 0xb040e784d9033e 0xbc4bf4009820a 0x282c80186da8153 0x260206ec2a50d72) (w 0x2572070c94d005e 0x5144c340198032 0x227c057889281d3 0x420c021844681d7)) (q (w 0x1cdc2fe82f7002a 0xd440bc83128087 0x1da43a382b903ea 0x242c01f890881db) (w 0xb5434b8699036e 0x5f402240f189ca 0x5d41b640458196 0x13c0228fb30242))))) (q (q (q (q (w 0x294c1a283291f4e 0xc3a022c747056e 0x1d1c0fa8a010ede 0x41b440cb8696) (w 0xc48940018302 0xc4b140f3920a 0x16dc22340f99312 0x264c001896881f7)) (q (w 0x257c001897681fb 0x41e15c8e2e81ff 0x4264b28003131d 0x38c2088c27f1221) (w 0x2262089c72903be 0x3b1202ec98700ba 0xb5a08ece71009e 0x255208fc7291906))) (q (q (w 0x251407489791c9a 0x48e1318c4a8243 0xc4b041319d6a 0x2c0e041339302) (w 0x1ed437980d08277 0xd14020852d010a 0x1c6038893e810b 0x25344bb801b12b9)) (q (w 0x274c092401b8006 0x9c44f581670e1e 0x97c13185eb01c6 0x27543a187cb00ea) (w 0x1ce401c896b03ae 0x4ec2448071015e 0xc4a640758036 0xc44940d1927e)))) (q (q (q (w 0x2c4ae41259142 0x4fe25f83fa827b 0xce34c80330375 0xdf406a84d3152d) (w 0x16dc03f40d58ec2 0x6ba03fc363058a 0x78405986410d6e 0xd140898a7f009e)) (q (w 0x25840488130828f 0x19843258bbb1fb2 0x28fc25484148263 0xacc0fc806a8293) (w 0x8e407a837307b6 0x2fac0f081170c62 0x67c0a4809114fe 0x100c6db889300d7))) (q (q (w 0xbc048800b129e 0x192c0d8893f120a 0x526098866d05fe 0x29e405d821f0285) (w 0x111c1f18d1b0177 0x3c742f680cf0b4e 0x252c39b80150086 0x36dc844819f0336)) (q (w 0x41543b085fd0c96 0x1fc49e90810006 0x524336802b1282 0x172015c2ff0262) (w 0x242c07c8db70336 0x61c017895505fe 0xae015866112f2 0x2bd4027904906d5)))))) (q (q (q (q (q (w 0x29bc00281c5175a 0x3a7c00387291c0a 0x4c615b8f030006 0x48e04882fb0245) (w 0x242c0cd8dc100b9 0x24c202ec0f905fe 0x31a440441498ed2 0x53e0038729107e)) (q (w 0x224c04882fb00d5 0x24140628dc1127e 0x1eac0a4896905fe 0x3ca035c9610362) (w 0x274c0fd81371e32 0x4140188b731c22 0x1ce438e825f01be 0x2f1c5168b970072))) (q (q (w 0x25a46cb87cb0eee 0x25ac00589610066 0xac4b181b100d6 0x24675a812280d7) (w 0x21ac0d38a3914e9 0xfe479a8823009a 0x6dc1d78abb06ea 0x21c39081010922)) (q (w 0x16ac16285ed029e 0x2a9c06585930b66 0x67c2be89031202 0x24246e0888915e2) (w 0xccc02080071222 0x17404882ff0056 0x104022404d80d6 0xb3c150404d809a)))) (q (q (q (w 0xf2c59140878996 0x111c06f8ea9087a 0x2ac0c681dd023a 0x35ac44081170232) (w 0x2eb46d08af5009e 0x574092819f0afa 0x3f4043895d1b6e 0x1d8408480070262)) (q (w 0x3a7c079809101a2 0x4cc00180f905fe 0xae035802b009a 0x25c417f8045120d) (w 0xae015804d81fe 0xbfc48289650089 0x9140028060808b 0x6dc014803f0d6a))) (q (q (w 0x384406f87ef14de 0x180400387290f06 0x1d0c04d4005856e 0x144b48d971cb6) (w 0x25ac00582ff120a 0xac4b28963008a 0x40847e786b2800b 0x143405d403f9112)) (q (w 0x33c2d3844707c6 0xfc0cf857d0bda 0x244439b8043002a 0xbdc00189030666) (w 0x1fc2fe82ff0ec2 0xbdc0018041028e 0xac00285fd0ec2 0x4640ca401580ba))))) (q (q (q (q (w 0x3e9c0278d6b0166 0x1c3948bad15ea 0xc74f87610212 0xbdc2fe82ff01e6) (w 0x1804002801501f2 0xcd2002c04d0056 0x13e40cd801593be 0x1fc2015c7ab000a)) (q (w 0x3cf400280af0666 0x52400a403f800a 0x254c00287ab09f2 0x14016808b007e) (w 0x24245db8032802b 0x239c01fc4f90222 0x22c00a813d05fe 0x7ba00ac005005a))) (q (q (w 0x21aa021c1890346 0x6340368045967a 0x234022404d8286 0xaa47b8404580da) (w 0x46c2af832e80bb 0x32241a38369046e 0x62c71080e70802 0x2fa030c74b000e)) (q (w 0x834118803b043a 0x18444485770ee6 0x45c022805d10d6 0x29ac1c28043009a) (w 0x420407880df0fde 0x1804088890d047a 0x1cf405785fd05ee 0x54017802d05fe)))) (q (q (q (w 0x14473800509f2 0xac17f81c6802b 0x13e400a800b12ba 0x56002802d0116) (w 0x242c27c8b2f01d1 0xbfc473890a8057 0x3ca00ac005002a 0xbfc482403b85fe)) (q (w 0xee765803a8087 0x122022c625002a 0x355c45e8193000e 0x5412d81930b3e) (w 0x12602280af0c4a 0x124017803f0089 0x361400a404585fe 0x11602280498c4a))) (q (q (w 0x1ca416b824905b1 0x14a2030c04f009b 0x2c4ae896b106a 0x3b2c0228625002a) (w 0xea022c625002a 0x54024804509f2 0x134178403b8c4a 0xadc4cb834301de)) (q (w 0x34426c80458cb6 0xec1f288e701f2 0x4cc32780328093 0x239c07c8049005e) (w 0x361403a40338076 0xfac26c803312d2 0xce01d88e70092 0x260c00a80111289))))))) (q (q (q (q (q (q (w 0x7ca008c03b000e 0xbfc4804015800e 0xec0088187002a 0xbfc08840118066) (w 0x460198011002b 0x440178033007d 0x46019804305fe 0x2e6408840339612)) (q (w 0xce17f80110066 0x1a9408f84750191 0x14847088b4d13ea 0x11449f802f12c2) (w 0x259426c82b7068a 0x444b180430ed2 0xce019803b07ca 0xd146e0806117d5))) (q (q (w 0x5400882b709b2 0x351c0d840118066 0xd44ae84031226 0xaa019c03b0022) (w 0x732015c0330076 0xac79e8903027e 0x8a401980110b3a 0x442015c0330022)) (q (w 0xbfc019802b1e7a 0xdb41268bea8057 0x27d42ac86c30296 0xadc00381f71f02) (w 0x25941a2876914e2 0xec01a896b12c6 0xce0158011129e 0x1440768ae31021)))) (q (q (q (w 0x1c394834b173a 0xcc021403f8ed2 0x3b2c4b540338056 0xec00880350056) (w 0x202c00783ec8087 0x1bcc37a876f18c2 0x2d845178f91010a 0x1c39480430d72)) (q (w 0x44c019896507ca 0x13c4b182b7021e 0xec01a896b068a 0x44015894f1b6e) (w 0x4401983350342 0x3e01980150076 0x3c27c8d8501e5 0x44022801a8023))) (q (q (w 0x13e4079898909b2 0xec00780031de6 0x2d3200acecb0023 0x2d1c225834b007e) (w 0x1da40d6801ba01e 0x3bcc02080050057 0x3c27c803b0006 0xd603c80048067)) (q (w 0x326a01fc00f09f2 0xcc01f891115e2 0x46008800f002a 0x7c200ac7690035) (w 0x25740078003131e 0x4400780031d96 0x3c27c80350037 0x17b4248803c8067))))) (q (q (q (q (w 0x3e9c7c885930272 0x1ae47d58b2102ca 0xd2c444857d033e 0x3bcc02080051b82) (w 0x241c27c803b0006 0x6c0198911001e 0x3cc04182388067 0x41a01ac19f09f2)) (q (w 0x3340c6880b01be 0x36847d3815d1102 0xbc408b803501a2 0x34144c780070686) (w 0x4940cf8005056e 0x3bcc008895d1b6e 0x3fc079803b0006 0x3c27c80330036))) (q (q (w 0xc779802a8067 0x3c27c80050076 0xae01982930036 0x381407288410219) (w 0xcc015895d01e6 0x13e4008801b000a 0x12008c00f0006 0x3c27c8ecb0caa)) (q (w 0x19544c440058022 0xc01d8011000a 0x824002c2ff001e 0x3c4c6a580c0801f) (w 0x33ec2e38ecd0a6e 0x254456388ac8023 0x4147b98533097a 0x16405880d301be)))) (q (q (q (w 0xd2c4de82d310ea 0x3c09787650006 0x6e76580050e52 0x2c7c16683dd088d) (w 0x1ec04a835305fa 0xb9c0018143003a 0x67409781710eca 0x25bc10082028057)) (q (w 0xac7b98141067e 0xd2c4de82d310ea 0x14007812f0006 0xc4200dcecb0036) (w 0x342015c005051e 0x376407e801100fa 0x1c2658d5b0ef6 0x1fe40978765000a))) (q (q (w 0x25dc27c819305ce 0xa9c44040118006 0x14008801900b2 0xc4bb8193025e) (w 0x1ce465e80fc8023 0x37642c98ecd09e2 0x1d9427c84cb19f6 0x660018977025e)) (q (w 0x644ae80250041 0x13e40c98011024a 0x2572008c00312ee 0xb9c3fc810503e2) (w 0x66008800312ee 0x1ca401880470a45 0xb9c3fc8005000e 0x942da402181be)))))) (q (q (q (q (q (w 0x37c00c802112ba 0xc4bb81930022 0x249a008c00f0036 0x56c00387290056) (w 0x36c2234019800a 0x15200dc19f0156 0x5fc0be8dc3076e 0xdac500820b0b26)) (q (w 0x6416a834b173a 0xb6437b82e70ff2 0x12010c0050e52 0x16417040258c46) (w 0x940978003000a 0x1e6c5a54031801e 0xedc00d809707ea 0x2c7c5cf809910b6))) (q (q (w 0x1ec48b8353088e 0x220440c8171003a 0x1401880d1102a 0x774173800309f2) (w 0x4bc0a1806d0eca 0x94008819f001e 0x763e6885a8037 0x11c06f80410031)) (q (w 0x6c07a810106e6 0x9640a80048033 0xc012801d1101 0x1d940ee80170032) (w 0x4470d812d001e 0x6c07a810106e6 0x1c1c3588ea6803b 0x2fc428a80891eea)))) (q (q (q (w 0x2e402b80630142 0x9444088190132 0x7740a08017003a 0x1400c800f0eca) (w 0x4470d819f0006 0x3d40808373025a 0x5444f40178036 0x10400b802b1b82)) (q (w 0x18ec31c8a788033 0x8d4181889703b2 0x53418c8b37088e 0x352c1db85bb1a62) (w 0x2c7c77682cb09a6 0x20403d888f06e6 0x50c525889100da 0x1d940ee80051cea))) (q (q (w 0x83c010401b825e 0x218c00d80df06d6 0x37041a582d31e66 0x5c0078019000a) (w 0x27a409240118022 0x5c27c80050022 0x4433780048023 0x4476581b08023)) (q (w 0x6c41178004802f 0xd7404f40198022 0x16c1818dab12d6 0xdcc05a84a110e6) (w 0x34387871d0f2a 0xb043b9877b041a 0x1ce4007819f020a 0xa944a789690aea))))) (q (q (q (q (w 0x3600c80050022 0xa9400684811125 0x512006c011000a 0x164c07a8fab00a6) (w 0x4ec806808f0286 0x6e2be819f0022 0x136400286230275 0x360088969001a)) (q (w 0x14003807d127d 0x760c9801112ca 0x861d188cd069d 0x2f544b0802f0039) (w 0x440d8800d000a 0x253c151896a803b 0x340d8801d0016 0xd6c002401d8022))) (q (q (w 0x544113849c804b 0x17ec3e682350516 0x1a442980b5171a 0x1dcc10687950e32) (w 0x1cf43f783ad09e2 0x15dc0128961005e 0x1e0c00281050582 0x74449819f001a)) (q (w 0x52012c011001e 0x2c20188b105d6 0x444b2801d004a 0x141528481001a) (w 0x49c0108838801b 0x414173808f0286 0x83459f4015833a 0x44148401d8e7a)))) (q (q (q (w 0x5481b894a8043 0x3c00881b10042 0xe4a010c00d015e 0x1f1c0df80c7017a) (w 0x2bc00780050152 0x219400880eb001a 0xe1400680af000a 0x9600880eb0582)) (q (w 0x262bb84ad0011 0x2400e8b0112fd 0x15dc012887f002a 0x3ac08280210582) (w 0x2bc002800f0022 0x1ec1b94009801a 0x1c740f284a0802b 0x13c406383730e1e))) (q (q (w 0x41439e83ad0ee6 0x128200ec5770582 0x863e3808f018e 0xb9c00381f30001) (w 0x2fdc6c58849001e 0x600680050e96 0x17443b80211286 0x2bc12d800f003a)) (q (w 0x362c19c801906b6 0x660028009001a 0x13f40178001111d 0x1412d80090032) (w 0x12000c00d015e 0x2572000c00113d2 0x1dc000800b002e 0x36ac4ae4009801a)))))))) (q (q (q (q (q (w 0x3403b80010016 0xeea00bc005054a 0x4ac3f186751136 0x23c80b801b028a) (w 0x67c00b81d3096a 0x2c4ae800f04ee 0x44ad801100e2 0x3704004800d00ee)) (q (w 0x1dc000800b12ba 0x1bec032400f801a 0x11a45ab870b01ba 0x180400789df08ee) (w 0x143948011000e 0x44ad800b12ba 0x242e5800d00ee 0x16c41a581348013))) (q (q (w 0x2574394874b000e 0x244a981bf0016 0x14000800d00ee 0x4005895d1612) (w 0x14337800d00ee 0x22641a2816e8003 0x16947a840059112 0x8f4090834503d2)) (q (w 0xc74f810b09b2 0x300c51540098002 0x242ef84990082 0x2bc400380050332) (w 0x20ac41084670a7e 0xc02002c0010126 0xf7402f40098002 0x382006c761059e)))) (q (q (q (w 0x13e40028125080a 0x20ac29f809315e2 0x25ba002c0010006 0x1448389770b0e) (w 0x34004899f0c02 0xd34049882b1042 0xc1400080030996 0xcac6e840058002)) (q (w 0xcac16e400f8002 0x29a007c001001e 0x3d244b587cb01c6 0x1c3c3f7800f1126) (w 0xe447d80d709de 0x44415280130362 0x1cfc0578301060a 0x400280930216))) (q (q (w 0x3e0008092800b 0xdcc052800d167d 0xd3449484cb059e 0xff4002400d8002) (w 0xb9c06c801e8023 0x1401780d10212 0x22040d18c088027 0x2b2001c0030f9a)) (q (w 0xaf415f8a9b0586 0x4540b686f70df6 0x4244228f2d0046 0xa943a687230ce6) (w 0xe5483080b6802f 0x85434b857703c2 0x20c403981d5024a 0xa9401780d10ce6))))) (q (q (q (q (w 0x1fbc22386c90bfa 0x25ac3ad89b10216 0x2fba00cc001001a 0x362c3c686e70682) (w 0x21cc05185ed0a7e 0x25ac08a80e30032 0x119c00b80f9001a 0x3fc4d887ef088e)) (q (w 0x36406882a50026 0x1c8c017810b05ce 0x19a006c001000a 0x3400282e701b2) (w 0x23ea006c0110012 0x4600080f31692 0xc12009c00103b5 0x1400880178002))) (q (q (w 0x4600680130996 0x1c0d8819300f9 0x8f4004890d09f2 0x140088601001a) (w 0xefc0ff890a800b 0x1b428283f5006e 0xe140858143016a 0x1e00087190e1e)) (q (w 0x164c04e80a30bd9 0x1c08b8501136a 0x2dc38e84bd004e 0x15dc3b983ad11f6) (w 0x111c39f819f0582 0x44d8810b0fde 0x8f433980050096 0x1d2c00680090c02)))) (q (q (q (w 0x3ca002c0170022 0x240a003cd851d96 0x8cc4ae400d8466 0x1c004800d18f6) (w 0x3da006c0050016 0x439f40118002 0x66000832a8027 0x40a00dc0010215)) (q (w 0x79c44040018002 0x46094801100b2 0x40a181710029 0xe340148a28802b) (w 0xd0c07787df05de 0x30c10a82130532 0x40a1801500da 0x1d5c32e806f0d16))) (q (q (w 0x3ec162401583d2 0x2ac0008ac301b6 0xd146c58008803b 0x2c0458976803f) (w 0x8e01680fe8043 0x40cf801105e5 0x4620581248003 0x3e40f4806f0002)) (w 0x7c00580d101aa 0x600482a5000a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,8449622213878404939831),(1,9298172441277164929040),(2,1876181),(3,12214607958),(4,40),(5,2089172),(6,15369420897),(7,2064508),(8,702630816874160176),(9,2007269),(10,26587744613043764812273930179969474601),(11,183),(12,16980091037),(13,1745045),(14,571996308344734779611391697041),(15,1040439),(16,954832396678258773),(17,15033417824),(87,16980287575),(108,1491011),(158,14228111444),(221,959348092879831141),(365,959335447892131941),(513,1144038014773264510),(540,6510272567),(628,123709890871453),(785,1040425),(821,9003042489464432959505),(930,9445746396616157536401),(1483,9445872501804441968788),(1503,16913301621),(1809,450601)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2749055 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (w 0xa00ec1a30039 0x1f32001c4e90afa 0xc3a2801d0032 0x68c39380151312) (w 0x2c33580111102 0x7c09e80d90026 0x433882a5000a 0x3400f80230012)) (q (w 0x400584028003 0x1400f800d0046 0x7c09e800d0042 0x188c4894001800a) (w 0x1400580010012 0x188c0044001802e 0x1621c80228007 0x12006c0030279))) (q (q (w 0xc01180070006 0x242400d81ba800b 0x1c057800f000a 0x4004866f0046) (w 0x19bc00440058006 0x4f400b8004800f 0x388c48940058006 0xe0048003002e)) (q (w 0x43e5801b172d 0x471189088023 0x3c00382db0012 0x5c0008011177e) (w 0x13640068003000a 0x400580028003 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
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
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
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
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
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
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h15 h28 h30 h32 h44 h56 h60 h64 h76 h92 h108 h120 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3394 u210 210)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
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
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3501,(R u1 Z3 1),(R u1 Z3 1)⟩,Z982,Z1850,Z2541⟩,⟨⟨(R u76 Z178 76),Z3917,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u85 Z1167 85),(R u101 Z1988 101),(R (R Z2698 u120 120) u124 124)⟩,⟨⟨(R u76 Z496 76),Z4053,(R u76 Z496 76),(R u76 Z496 76)⟩,Z1384,(R (R Z2193 u44 44) u171 171),(R u121 Z2930 121)⟩,⟨⟨(R u15 Z734 15),Z4147,(R u15 Z734 15),(R u15 Z734 15)⟩,(R u101 (R u65 Z1703 65) 101),Z2373,(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3645,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u92 Z1030 92),(R u37 Z1880 37),Z2592⟩,⟨⟨Z332,Z3960,Z332,Z332⟩,(R u56 Z1198 56),Z2029,(R u56 Z2768 56)⟩,⟨⟨(R u15 Z530 15),Z4085,(R u15 Z530 15),(R u15 Z530 15)⟩,Z1532,(R u37 Z2284 37),Z2946⟩,⟨Z818,Z1752,Z2390,Z3206⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3765,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1073 85),(R u37 Z1907 37),Z2642⟩,⟨⟨Z405,Z4008,Z405,Z405⟩,Z1256,(R u57 Z2070 57),(R u56 Z2815 56)⟩,⟨⟨(R u92 (R u76 Z605 76) 92),Z4105,(R u92 (R u76 Z605 76) 92),(R u92 (R u76 Z605 76) 92)⟩,(R u32 Z1558 32),Z2330,(R u121 Z2982 121)⟩,⟨Z899,Z1774,Z2420,Z3259⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3872,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1112 85),(R u101 Z1940 101),(R u60 (R u56 Z2658 56) 60)⟩,⟨⟨Z465,Z4033,Z465,Z465⟩,(R u92 Z1325 92),(R (R Z2141 u44 44) u170 170),(R (R (R u56 Z2881 56) u64 64) u184 184)⟩,⟨⟨Z700,Z4125,Z700,Z700⟩,(R (R Z1602 u79 79) u96 96),Z2351,(R u121 Z3039 121)⟩,⟨Z936,Z1810,Z2464,Z3327⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3519,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z989,Z1857,(R Z2562 u178 178)⟩,⟨⟨(R u76 Z182 76),Z3945,(R u76 Z182 76),(R u76 Z182 76)⟩,(R u85 Z1171 85),(R u101 Z1998 101),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u76 Z500 76),Z4057,(R u76 Z500 76),(R u76 Z500 76)⟩,(R u92 (R u76 Z1434 76) 92),Z2207,(R u121 Z2934 121)⟩,⟨⟨Z777,Z4153,Z777,Z777⟩,Z1724,Z2377,(R (R Z3179 u64 64) u190 190)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3665,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1044 21),(R u101 Z1889 101),Z2610⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z3985,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u56 (R u32 Z1202 32) 56),Z2042,Z2778⟩,⟨⟨(R u76 Z542 76),Z4089,(R u76 Z542 76),(R u76 Z542 76)⟩,Z1544,(R Z2299 u173 173),(R u60 (R u57 Z2950 57) 60)⟩,⟨(R u21 (R u1 Z842 1) 21),Z1756,(R u15 Z2395 15),Z3210⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3813,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1080 21),(R u37 Z1912 37),Z2646⟩,⟨⟨(R u1 Z415 1),Z4018,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u121 Z1274 121),Z2086,Z2849⟩,⟨⟨(R (R Z665 u69 69) u79 79),Z4109,(R (R Z665 u69 69) u79 79),(R (R Z665 u69 69) u79 79)⟩,(R u32 Z1562 32),Z2336,(R u60 (R u57 Z3001 57) 60)⟩,⟨Z906,Z1785,(R Z2434 u79 79),Z3263⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3901,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1133 21),(R u37 Z1959 37),(R u60 Z2662 60)⟩,⟨⟨Z477,Z4038,Z477,Z477⟩,Z1353,Z2152,(R u57 Z2917 57)⟩,⟨⟨Z715,Z4131,Z715,Z715⟩,(R (R u32 (R (R Z1627 u28 28) u30 30) 32) u160 160),Z2358,(R u57 Z3106 57)⟩,⟨Z945,Z1817,Z2476,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3525,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z1011 u28 28) u148 148),Z1867,Z2579⟩,⟨⟨(R u76 Z187 76),Z3950,(R u76 Z187 76),(R u76 Z187 76)⟩,(R u56 Z1189 56),Z2011,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z504,Z4063,Z504,Z504⟩,(R u21 Z1462 21),(R Z2218 u108 108),(R u121 Z2938 121)⟩,⟨⟨(R u15 Z786 15),Z4161,(R u15 Z786 15),(R u15 Z786 15)⟩,Z1729,Z2381,(R (R Z3183 u30 30) u190 190)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3689,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1060 85),(R u101 Z1894 101),(R Z2619 u179 179)⟩,⟨⟨Z372,Z3992,Z372,Z372⟩,(R (R Z1233 u96 96) u120 120),Z2050,Z2799⟩,⟨⟨Z554,Z4093,Z554,Z554⟩,(R Z1548 u96 96),(R u101 Z2311 101),(R u57 Z2954 57)⟩,⟨(R u85 (R u65 Z868 65) 85),Z1760,(R u15 Z2401 15),(R (R Z3233 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3820,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1104 85),(R u101 Z1932 101),Z2650⟩,⟨⟨(R u65 Z440 65),Z4023,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1288,(R u121 Z2102 121),(R Z2853 u120 120)⟩,⟨⟨(R (R Z670 u69 69) u79 79),Z4115,(R (R Z670 u69 69) u79 79),(R (R Z670 u69 69) u79 79)⟩,(R u15 Z1569 15),Z2342,(R u57 Z3011 57)⟩,⟨Z925,Z1796,Z2444,(R (R (R Z3316 u96 96) u120 120) u124 124)⟩⟩,⟨⟨⟨Z157,Z3907,Z157,Z157⟩,(R u21 Z1143 21),(R u37 Z1970 37),(R u56 Z2666 56)⟩,⟨⟨(R Z481 u12 12),Z4042,(R Z481 u12 12),(R Z481 u12 12)⟩,(R (R Z1364 u28 28) u155 155),(R Z2166 u108 108),(R u57 Z2922 57)⟩,⟨⟨Z721,Z4135,Z721,Z721⟩,(R (R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64) u160 160),Z2365,(R u57 Z3118 57)⟩,⟨Z957,Z1825,Z2485,Z3420⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3632,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u92 Z1020 92),(R u37 Z1873 37),Z2588⟩,⟨⟨Z288,Z3954,Z288,Z288⟩,(R u32 Z1193 32),Z2022,(R u56 Z2764 56)⟩,⟨⟨(R u15 Z524 15),Z4081,(R u15 Z524 15),(R u15 Z524 15)⟩,(R u85 Z1487 85),Z2222,(R u121 Z2942 121)⟩,⟨(R u32 Z793 32),Z1737,(R u15 Z2386 15),Z3198⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3746,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1065 85),(R u101 Z1901 101),Z2630⟩,⟨⟨Z401,Z4000,Z401,Z401⟩,(R u57 Z1242 57),(R Z2060 u120 120),(R u56 Z2811 56)⟩,⟨⟨(R u76 Z593 76),Z4101,(R u76 Z593 76),(R u76 Z593 76)⟩,Z1553,(R u101 Z2320 101),(R u121 Z2978 121)⟩,⟨Z894,Z1770,Z2411,Z3245⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3854,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1108 85),(R u101 Z1936 101),(R u56 Z2654 56)⟩,⟨⟨(R u65 Z449 65),Z4027,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R (R Z1311 u28 28) u30 30) u154 154),Z2117,(R u56 Z2863 56)⟩,⟨⟨Z684,Z4119,Z684,Z684⟩,(R u15 Z1573 15),Z2346,(R u57 Z3015 57)⟩,⟨Z930,Z1800,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3321⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3911,(R Z165 u12 12),(R Z165 u12 12)⟩,(R u85 Z1157 85),(R Z1983 u167 167),Z2683⟩,⟨⟨(R u76 Z489 76),Z4048,(R u76 Z489 76),(R u76 Z489 76)⟩,(R u92 Z1375 92),Z2170,(R u57 Z2926 57)⟩,⟨⟨(R u15 Z728 15),Z4141,(R u15 Z728 15),(R u15 Z728 15)⟩,(R u37 (R u1 Z1677 1) 37),Z2369,(R u121 Z3137 121)⟩,⟨Z971,(R (R Z1844 u44 44) u164 164),(R u57 Z2490 57),Z3495⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3505,(R u1 Z5 1),(R u1 Z5 1)⟩,Z983,Z1851,Z2548⟩,⟨⟨Z179,Z3942,Z179,Z179⟩,(R u85 Z1168 85),(R u101 Z1995 101),(R (R Z2699 u120 120) u124 124)⟩,⟨⟨(R u76 Z497 76),Z4054,(R u76 Z497 76),(R u76 Z497 76)⟩,Z1393,(R (R Z2194 u44 44) u171 171),(R u121 Z2931 121)⟩,⟨⟨(R u15 Z736 15),Z4148,(R u15 Z736 15),(R u15 Z736 15)⟩,(R u101 (R u65 Z1704 65) 101),Z2374,Z3158⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3651,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u92 Z1033 92),(R u37 Z1882 37),Z2593⟩,⟨⟨Z333,Z3982,Z333,Z333⟩,(R u32 Z1199 32),(R u56 Z2030 56),(R u56 Z2769 56)⟩,⟨⟨(R u15 Z531 15),Z4086,(R u15 Z531 15),(R u15 Z531 15)⟩,Z1533,(R u37 Z2285 37),(R u60 (R u57 Z2947 57) 60)⟩,⟨(R u76 Z821 76),Z1753,(R u15 Z2391 15),Z3207⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3769,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1908 37),Z2643⟩,⟨⟨Z406,Z4014,Z406,Z406⟩,(R u121 Z1265 121),(R u57 Z2074 57),Z2823⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z4106,(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,(R u32 (R u15 Z1559 15) 32),Z2332,(R Z2998 u124 124)⟩,⟨Z901,Z1775,Z2425,Z3260⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3896,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1129,(R u101 Z1941 101),(R u56 Z2659 56)⟩,⟨⟨Z466,Z4034,Z466,Z466⟩,(R u92 Z1328 92),(R (R Z2143 u44 44) u170 170),(R (R (R u56 Z2884 56) u64 64) u184 184)⟩,⟨⟨Z702,Z4126,Z702,Z702⟩,(R (R Z1603 u79 79) u96 96),Z2353,(R u121 Z3040 121)⟩,⟨Z941,Z1811,Z2469,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3521,(R u65 Z19 65),(R u65 Z19 65)⟩,Z990,Z1863,(R Z2563 u178 178)⟩,⟨⟨Z183,Z3947,Z183,Z183⟩,Z1180,(R u101 Z1999 101),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R u76 Z501 76),Z4058,(R u76 Z501 76),(R u76 Z501 76)⟩,(R (R (R u92 Z1442 92) u96 96) u124 124),Z2209,(R u121 Z2935 121)⟩,⟨⟨(R u32 (R u15 Z780 15) 32),Z4158,(R u32 (R u15 Z780 15) 32),(R u32 (R u15 Z780 15) 32)⟩,Z1726,Z2378,(R (R (R Z3180 u30 30) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3666,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1046 21),(R u101 Z1890 101),(R Z2615 u179 179)⟩,⟨⟨Z353,Z3986,Z353,Z353⟩,Z1214,Z2044,Z2796⟩,⟨⟨(R u76 Z546 76),Z4090,(R u76 Z546 76),(R u76 Z546 76)⟩,Z1545,(R u101 Z2304 101),(R u57 Z2951 57)⟩,⟨(R u21 (R u1 Z847 1) 21),Z1757,(R u15 Z2398 15),Z3211⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3814,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1083 21),(R u37 Z1913 37),Z2647⟩,⟨⟨(R u1 Z420 1),Z4020,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u121 Z1277 121),(R u121 Z2093 121),Z2850⟩,⟨⟨(R (R Z666 u69 69) u79 79),Z4112,(R (R Z666 u69 69) u79 79),(R (R Z666 u69 69) u79 79)⟩,(R u32 (R u15 Z1563 15) 32),Z2339,(R u60 (R u57 Z3002 57) 60)⟩,⟨Z908,Z1787,Z2435,Z3293⟩⟩,⟨⟨⟨Z139,Z3902,Z139,Z139⟩,(R u21 Z1140 21),(R u37 Z1960 37),Z2663⟩,⟨⟨Z478,Z4039,Z478,Z478⟩,Z1355,Z2161,(R u57 Z2918 57)⟩,⟨⟨Z718,Z4132,Z718,Z718⟩,(R (R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64) u160 160),Z2359,(R u57 Z3111 57)⟩,⟨Z946,Z1818,(R Z2482 u108 108),Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3559,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1013 u28 28) u148 148),(R Z1868 u108 108),Z2580⟩,⟨⟨Z190,Z3951,Z190,Z190⟩,(R u32 Z1190 32),Z2016,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z505,Z4064,Z505,Z505⟩,(R (R Z1470 u30 30) u157 157),(R Z2219 u108 108),(R u121 Z2939 121)⟩,⟨⟨(R u32 (R u15 Z787 15) 32),Z4167,(R u32 (R u15 Z787 15) 32),(R u32 (R u15 Z787 15) 32)⟩,Z1732,Z2382,(R (R (R Z3184 u30 30) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3690,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1061 85),(R u101 Z1895 101),Z2625⟩,⟨⟨(R Z377 u136 136),Z3994,(R Z377 u136 136),(R Z377 u136 136)⟩,(R (R Z1234 u96 96) u120 120),Z2052,(R Z2802 u120 120)⟩,⟨⟨Z558,Z4094,Z558,Z558⟩,(R Z1549 u96 96),(R u101 Z2313 101),(R u57 Z2955 57)⟩,⟨(R u85 (R u65 Z873 65) 85),Z1761,(R u15 Z2402 15),(R (R Z3234 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3823,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1105 85),(R u101 Z1933 101),Z2651⟩,⟨⟨(R u65 Z443 65),Z4024,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1296,(R u121 Z2106 121),(R Z2855 u120 120)⟩,⟨⟨Z671,Z4116,Z671,Z671⟩,(R u15 Z1570 15),Z2343,(R u57 Z3012 57)⟩,⟨Z927,Z1797,Z2450,Z3317⟩⟩,⟨⟨⟨Z160,Z3908,Z160,Z160⟩,(R u21 Z1144 21),(R u37 Z1971 37),(R u60 Z2667 60)⟩,⟨⟨(R Z482 u12 12),Z4043,(R Z482 u12 12),(R Z482 u12 12)⟩,(R (R Z1365 u28 28) u155 155),(R Z2167 u108 108),(R u57 Z2923 57)⟩,⟨⟨Z723,Z4136,Z723,Z723⟩,Z1659,Z2366,(R u57 Z3124 57)⟩,⟨Z959,(R (R Z1839 u44 44) u164 164),(R Z2486 u108 108),Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3635,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u92 Z1024 92),(R u37 Z1874 37),Z2589⟩,⟨⟨Z291,Z3955,Z291,Z291⟩,(R u56 Z1195 56),(R u56 Z2023 56),(R u56 Z2765 56)⟩,⟨⟨(R u15 Z525 15),Z4082,(R u15 Z525 15),(R u15 Z525 15)⟩,(R u85 Z1490 85),Z2276,(R u121 Z2943 121)⟩,⟨(R u32 Z797 32),Z1749,Z2387,Z3199⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3749,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1066 85),(R u101 (R Z1904 u69 69) 101),Z2636⟩,⟨⟨Z402,Z4002,Z402,Z402⟩,(R u57 Z1245 57),(R Z2061 u120 120),(R u56 Z2812 56)⟩,⟨⟨(R u92 (R u76 Z597 76) 92),Z4102,(R u92 (R u76 Z597 76) 92),(R u92 (R u76 Z597 76) 92)⟩,(R u32 Z1554 32),(R u101 Z2322 101),(R u121 Z2979 121)⟩,⟨Z896,Z1771,Z2413,Z3247⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3866,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1109 85),(R u101 Z1937 101),(R u60 Z2655 60)⟩,⟨⟨(R u65 Z450 65),Z4028,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1312 u28 28) u154 154),Z2135,(R u56 Z2869 56)⟩,⟨⟨Z689,Z4122,Z689,Z689⟩,Z1592,Z2347,(R u121 Z3036 121)⟩,⟨Z932,Z1801,(R (R Z2459 u64 64) u176 176),Z3322⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3912,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u85 Z1158 85),(R u101 Z1985 101),Z2689⟩,⟨⟨Z491,Z4049,Z491,Z491⟩,(R u92 Z1377 92),Z2188,(R u57 Z2927 57)⟩,⟨⟨(R u15 Z730 15),Z4142,(R u15 Z730 15),(R u15 Z730 15)⟩,(R u37 (R u1 Z1678 1) 37),Z2370,(R u121 Z3138 121)⟩,⟨Z972,Z1845,Z2511,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3506,(R u1 Z9 1),(R u1 Z9 1)⟩,Z984,Z1854,Z2551⟩,⟨⟨Z180,Z3943,Z180,Z180⟩,(R u85 Z1169 85),(R u101 Z1996 101),Z2700⟩,⟨⟨(R u76 Z498 76),Z4055,(R u76 Z498 76),(R u76 Z498 76)⟩,(R u92 (R u76 Z1423 76) 92),(R (R Z2195 u44 44) u171 171),(R u121 Z2932 121)⟩,⟨⟨(R u15 Z743 15),Z4149,(R u15 Z743 15),(R u15 Z743 15)⟩,Z1712,Z2375,Z3166⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3661,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u92 Z1035 92),(R u37 Z1885 37),Z2594⟩,⟨⟨Z336,Z3983,Z336,Z336⟩,(R u56 (R u32 Z1200 32) 56),(R u56 Z2031 56),Z2770⟩,⟨⟨Z532,Z4087,Z532,Z532⟩,Z1536,(R u37 Z2287 37),(R u60 (R u57 Z2948 57) 60)⟩,⟨(R (R Z827 u79 79) u96 96),Z1754,(R u15 Z2392 15),Z3208⟩⟩,⟨⟨⟨Z87,Z3773,Z87,Z87⟩,Z1076,(R u37 Z1910 37),Z2644⟩,⟨⟨(R u1 Z408 1),Z4016,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u121 Z1268 121),(R u57 Z2076 57),Z2824⟩,⟨⟨Z651,Z4107,Z651,Z651⟩,(R u32 Z1560 32),Z2333,Z2999⟩,⟨Z903,Z1782,(R Z2430 u79 79),Z3261⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3899,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1130 21),Z1957,(R u56 Z2660 56)⟩,⟨⟨Z469,Z4036,Z469,Z469⟩,Z1339,Z2148,(R (R (R u56 Z2885 56) u64 64) u184 184)⟩,⟨⟨Z705,Z4127,Z705,Z705⟩,(R (R Z1604 u79 79) u96 96),Z2354,(R u121 Z3041 121)⟩,⟨Z943,Z1813,Z2471,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3522,(R u65 Z21 65),(R u65 Z21 65)⟩,Z992,(R Z1865 u108 108),(R Z2565 u178 178)⟩,⟨⟨(R u76 Z184 76),Z3948,(R u76 Z184 76),(R u76 Z184 76)⟩,Z1182,(R u101 Z2000 101),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z502,Z4059,Z502,Z502⟩,Z1447,Z2214,(R u121 Z2936 121)⟩,⟨⟨(R u15 Z781 15),Z4159,(R u15 Z781 15),(R u15 Z781 15)⟩,Z1727,Z2379,(R (R (R Z3181 u30 30) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3668,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1057 21),(R u101 Z1891 101),(R Z2616 u179 179)⟩,⟨⟨Z370,Z3989,Z370,Z370⟩,Z1220,Z2046,Z2797⟩,⟨⟨(R u76 Z547 76),Z4091,(R u76 Z547 76),(R u76 Z547 76)⟩,Z1546,(R u101 Z2307 101),(R u57 Z2952 57)⟩,⟨(R u21 (R u1 Z849 1) 21),Z1758,Z2399,Z3231⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3816,(R u1 Z92 1),(R u1 Z92 1)⟩,(R (R Z1102 u30 30) u150 150),(R u37 Z1914 37),(R u56 Z2648 56)⟩,⟨⟨(R u65 Z434 65),Z4021,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u121 Z1280 121),(R u121 Z2096 121),Z2851⟩,⟨⟨(R (R Z668 u69 69) u79 79),Z4113,(R (R Z668 u69 69) u79 79),(R (R Z668 u69 69) u79 79)⟩,(R u15 Z1565 15),Z2340,(R u60 (R u57 Z3003 57) 60)⟩,⟨Z922,Z1788,Z2437,(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩,⟨⟨⟨Z141,Z3904,Z141,Z141⟩,(R u21 Z1141 21),(R u37 Z1961 37),(R u60 (R u56 Z2664 56) 60)⟩,⟨⟨Z479,Z4040,Z479,Z479⟩,(R (R Z1362 u28 28) u155 155),(R Z2164 u108 108),(R u57 Z2919 57)⟩,⟨⟨Z719,Z4133,Z719,Z719⟩,(R (R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64) u160 160),Z2361,(R u57 Z3112 57)⟩,⟨Z954,Z1819,(R Z2483 u108 108),Z3415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3560,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1014 u28 28) u148 148),(R Z1869 u108 108),Z2583⟩,⟨⟨Z284,Z3952,Z284,Z284⟩,(R u56 (R u32 Z1191 32) 56),(R u56 Z2017 56),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z510,Z4079,Z510,Z510⟩,(R u85 Z1475 85),(R Z2220 u108 108),(R u121 Z2940 121)⟩,⟨(R u32 Z791 32),Z1734,Z2383,Z3192⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3703,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1062 85),(R u101 Z1896 101),Z2626⟩,⟨⟨(R Z378 u136 136),Z3996,(R Z378 u136 136),(R Z378 u136 136)⟩,Z1235,Z2055,(R Z2803 u120 120)⟩,⟨⟨(R Z564 u79 79),Z4099,(R Z564 u79 79),(R Z564 u79 79)⟩,(R Z1550 u96 96),(R u101 Z2316 101),(R u57 Z2956 57)⟩,⟨(R u85 (R u65 Z875 65) 85),Z1763,Z2403,(R (R Z3235 u64 64) u191 191)⟩⟩,⟨⟨⟨(R Z113 u131 131),Z3824,(R Z113 u131 131),(R Z113 u131 131)⟩,(R u85 Z1106 85),(R u101 Z1934 101),(R u60 (R u56 Z2652 56) 60)⟩,⟨⟨(R u65 Z446 65),Z4025,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R (R Z1309 u28 28) u30 30) u154 154),(R u121 Z2109 121),(R Z2856 u120 120)⟩,⟨⟨Z675,Z4117,Z675,Z675⟩,Z1571,Z2344,(R u57 Z3013 57)⟩,⟨Z928,Z1798,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3318⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3909,(R Z162 u12 12),(R Z162 u12 12)⟩,(R Z1154 u151 151),(R u37 Z1972 37),Z2676⟩,⟨⟨(R u76 Z486 76),Z4044,(R u76 Z486 76),(R u76 Z486 76)⟩,(R (R Z1366 u28 28) u155 155),Z2168,(R u57 Z2924 57)⟩,⟨⟨(R u15 Z725 15),Z4139,(R u15 Z725 15),(R u15 Z725 15)⟩,(R u37 (R u1 Z1666 1) 37),Z2367,Z3129⟩,⟨Z962,(R (R Z1842 u44 44) u164 164),(R Z2487 u108 108),Z3489⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3641,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u92 Z1026 92),(R u37 Z1876 37),Z2590⟩,⟨⟨(R Z296 u69 69),Z3956,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u32 Z1196 32),(R u56 Z2025 56),(R u56 Z2766 56)⟩,⟨⟨Z528,Z4083,Z528,Z528⟩,(R u85 Z1493 85),(R u37 Z2278 37),(R u121 Z2944 121)⟩,⟨(R u76 Z814 76),Z1750,Z2388,Z3204⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3752,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1068 85),Z1905,Z2639⟩,⟨⟨Z403,Z4004,Z403,Z403⟩,(R u57 Z1248 57),Z2064,(R u56 Z2813 56)⟩,⟨⟨(R u92 (R u76 Z599 76) 92),Z4103,(R u92 (R u76 Z599 76) 92),(R u92 (R u76 Z599 76) 92)⟩,(R u32 (R u15 Z1556 15) 32),Z2325,(R u121 Z2980 121)⟩,⟨Z897,Z1772,Z2414,Z3257⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3868,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1110 85),(R u101 Z1938 101),(R u60 Z2656 60)⟩,⟨⟨Z455,Z4029,Z455,Z455⟩,(R (R (R Z1314 u28 28) u30 30) u154 154),(R (R Z2138 u44 44) u170 170),(R u56 Z2875 56)⟩,⟨⟨(R (R Z692 u30 30) u142 142),Z4123,(R (R Z692 u30 30) u142 142),(R (R Z692 u30 30) u142 142)⟩,Z1597,Z2348,(R u121 Z3037 121)⟩,⟨Z933,Z1808,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3323⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3913,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u85 Z1159 85),(R u101 Z1986 101),(R (R Z2694 u120 120) u124 124)⟩,⟨⟨Z492,Z4051,Z492,Z492⟩,Z1379,(R (R Z2191 u44 44) u171 171),(R u57 Z2928 57)⟩,⟨⟨(R u15 Z731 15),Z4143,(R u15 Z731 15),(R u15 Z731 15)⟩,(R u101 (R u65 Z1692 65) 101),Z2371,(R u121 Z3143 121)⟩,⟨Z980,Z1847,(R u121 Z2516 121),Z3498⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3517,(R u1 Z11 1),(R u1 Z11 1)⟩,Z985,Z1856,Z2560⟩,⟨⟨(R u76 Z181 76),Z3944,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u85 Z1170 85),(R u101 Z1997 101),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u76 Z499 76),Z4056,(R u76 Z499 76),(R u76 Z499 76)⟩,(R u92 (R u76 Z1428 76) 92),(R Z2196 u171 171),(R u121 Z2933 121)⟩,⟨⟨(R (R u15 Z748 15) u143 143),Z4152,(R (R u15 Z748 15) u143 143),(R (R u15 Z748 15) u143 143)⟩,Z1723,Z2376,Z3175⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3663,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1038,(R u37 (R Z1888 u5 5) 37),Z2600⟩,⟨⟨(R (R Z350 u69 69) u79 79),Z3984,(R (R Z350 u69 69) u79 79),(R (R Z350 u69 69) u79 79)⟩,(R u56 Z1201 56),Z2033,Z2771⟩,⟨⟨(R u76 Z541 76),Z4088,(R u76 Z541 76),(R u76 Z541 76)⟩,Z1543,(R u37 Z2290 37),(R u60 (R u57 Z2949 57) 60)⟩,⟨(R u21 (R u1 Z836 1) 21),Z1755,Z2394,Z3209⟩⟩,⟨⟨⟨Z88,Z3774,Z88,Z88⟩,(R u21 Z1077 21),(R u37 Z1911 37),Z2645⟩,⟨⟨(R u1 Z414 1),Z4017,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u121 Z1271 121),(R u57 Z2080 57),Z2832⟩,⟨⟨Z654,Z4108,Z654,Z654⟩,(R u32 (R u15 Z1561 15) 32),Z2335,(R u60 (R u57 Z3000 57) 60)⟩,⟨Z904,Z1784,(R Z2432 u79 79),Z3262⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3900,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1131 21),Z1958,(R u60 Z2661 60)⟩,⟨⟨Z476,Z4037,Z476,Z476⟩,Z1341,Z2150,(R u57 Z2915 57)⟩,⟨⟨Z709,Z4128,Z709,Z709⟩,(R u32 Z1614 32),Z2356,Z3105⟩,⟨Z944,Z1814,Z2475,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3524,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1001,(R Z1866 u108 108),(R Z2567 u178 178)⟩,⟨⟨(R u76 Z185 76),Z3949,(R u76 Z185 76),(R u76 Z185 76)⟩,(R u32 Z1187 32),Z2009,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z503,Z4060,Z503,Z503⟩,(R u21 Z1458 21),(R Z2217 u108 108),(R u121 Z2937 121)⟩,⟨⟨(R u32 (R u15 Z785 15) 32),Z4160,(R u32 (R u15 Z785 15) 32),(R u32 (R u15 Z785 15) 32)⟩,Z1728,Z2380,(R (R (R Z3182 u30 30) u64 64) u190 190)⟩⟩,⟨⟨⟨(R Z61 u130 130),Z3670,(R Z61 u130 130),(R Z61 u130 130)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1892 101),(R Z2618 u179 179)⟩,⟨⟨Z371,Z3991,Z371,Z371⟩,(R (R Z1230 u96 96) u120 120),Z2048,Z2798⟩,⟨⟨(R u76 Z548 76),Z4092,(R u76 Z548 76),(R u76 Z548 76)⟩,(R Z1547 u96 96),(R u101 Z2310 101),(R u57 Z2953 57)⟩,⟨(R u85 (R u65 Z862 65) 85),Z1759,(R u15 Z2400 15),(R (R Z3232 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3817,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1103 85),(R u37 Z1915 37),(R u60 Z2649 60)⟩,⟨⟨(R u65 Z437 65),Z4022,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1282,(R u121 Z2100 121),Z2852⟩,⟨⟨(R Z669 u69 69),Z4114,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1566,Z2341,(R u57 Z3010 57)⟩,⟨Z924,Z1791,Z2439,(R (R (R Z3315 u96 96) u120 120) u124 124)⟩⟩,⟨⟨⟨Z151,Z3905,Z151,Z151⟩,(R u21 Z1142 21),(R u37 Z1969 37),(R u60 (R u56 Z2665 56) 60)⟩,⟨⟨(R Z480 u12 12),Z4041,(R Z480 u12 12),(R Z480 u12 12)⟩,(R (R Z1363 u28 28) u155 155),(R Z2165 u108 108),(R u57 Z2921 57)⟩,⟨⟨Z720,Z4134,Z720,Z720⟩,(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2362,(R u57 Z3117 57)⟩,⟨Z956,Z1822,(R Z2484 u108 108),Z3418⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3613,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z1015 u28 28) u148 148),(R Z1870 u108 108),Z2586⟩,⟨⟨Z287,Z3953,Z287,Z287⟩,(R u56 Z1192 56),(R u56 Z2019 56),Z2753⟩,⟨⟨Z512,Z4080,Z512,Z512⟩,(R u85 Z1481 85),(R Z2221 u108 108),(R u121 Z2941 121)⟩,⟨Z792,Z1735,Z2385,Z3197⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3742,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1064 85),(R u101 Z1898 101),Z2627⟩,⟨⟨Z400,Z3998,Z400,Z400⟩,(R u57 Z1239 57),(R Z2058 u120 120),Z2806⟩,⟨⟨(R u76 Z592 76),Z4100,(R u76 Z592 76),(R u76 Z592 76)⟩,(R Z1552 u96 96),(R u101 Z2317 101),(R u121 Z2977 121)⟩,⟨Z883,Z1765,Z2409,(R (R Z3236 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3825,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1107 85),(R u101 Z1935 101),(R u56 Z2653 56)⟩,⟨⟨(R u65 Z447 65),Z4026,(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R (R Z1310 u28 28) u30 30) u154 154),Z2112,(R u56 Z2862 56)⟩,⟨⟨Z678,Z4118,Z678,Z678⟩,(R u15 Z1572 15),Z2345,(R u57 Z3014 57)⟩,⟨Z929,Z1799,(R (R Z2457 u44 44) u176 176),Z3319⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3910,(R Z163 u12 12),(R Z163 u12 12)⟩,(R u85 Z1156 85),(R u37 Z1974 37),Z2677⟩,⟨⟨(R u76 Z488 76),Z4045,(R u76 Z488 76),(R u76 Z488 76)⟩,(R u92 Z1373 92),(R Z2169 u108 108),(R u57 Z2925 57)⟩,⟨⟨(R u15 Z727 15),Z4140,(R u15 Z727 15),(R u15 Z727 15)⟩,(R u37 (R u1 Z1672 1) 37),Z2368,(R u121 Z3132 121)⟩,⟨Z969,(R (R Z1843 u44 44) u164 164),Z2488,Z3491⟩⟩⟩,⟨⟨⟨⟨Z35,Z3644,Z35,Z35⟩,(R u92 Z1029 92),(R u37 Z1879 37),Z2591⟩,⟨⟨(R Z298 u69 69),Z3959,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u56 (R u32 Z1197 32) 56),(R u56 Z2028 56),(R u56 Z2767 56)⟩,⟨⟨(R u15 Z529 15),Z4084,(R u15 Z529 15),(R u15 Z529 15)⟩,Z1496,(R u37 Z2281 37),(R u121 Z2945 121)⟩,⟨(R u76 Z816 76),Z1751,(R u15 Z2389 15),Z3205⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3756,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1069 85),(R u37 Z1906 37),Z2641⟩,⟨⟨Z404,Z4007,Z404,Z404⟩,(R u57 Z1251 57),(R u57 Z2067 57),(R u56 Z2814 56)⟩,⟨⟨(R u92 (R u76 Z603 76) 92),Z4104,(R u92 (R u76 Z603 76) 92),(R u92 (R u76 Z603 76) 92)⟩,(R u32 Z1557 32),Z2329,(R u121 Z2981 121)⟩,⟨Z898,Z1773,Z2416,Z3258⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3870,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1111 85),(R u101 Z1939 101),Z2657⟩,⟨⟨Z459,Z4032,Z459,Z459⟩,(R u92 Z1315 92),(R (R Z2140 u44 44) u170 170),(R (R (R u56 Z2880 56) u64 64) u184 184)⟩,⟨⟨Z698,Z4124,Z698,Z698⟩,(R (R Z1600 u79 79) u96 96),Z2349,(R u121 Z3038 121)⟩,⟨Z934,Z1809,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3325⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3916,(R u76 Z176 76),(R u76 Z176 76)⟩,(R u85 Z1166 85),(R u101 Z1987 101),(R (R Z2695 u120 120) u124 124)⟩,⟨⟨Z495,Z4052,Z495,Z495⟩,Z1381,(R (R Z2192 u44 44) u171 171),(R (R u57 Z2929 57) u185 185)⟩,⟨⟨(R u15 Z733 15),Z4146,(R u15 Z733 15),(R u15 Z733 15)⟩,(R u101 (R u65 Z1698 65) 101),Z2372,(R u121 Z3144 121)⟩,⟨Z981,Z1848,Z2537,Z3500⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
