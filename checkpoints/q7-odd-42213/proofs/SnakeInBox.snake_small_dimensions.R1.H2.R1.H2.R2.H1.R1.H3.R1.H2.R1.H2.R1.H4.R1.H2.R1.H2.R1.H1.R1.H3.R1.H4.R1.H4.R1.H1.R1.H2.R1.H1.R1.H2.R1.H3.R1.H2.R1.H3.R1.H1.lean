import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def s2450659 : Store4 := (node (node (node (node (node (lf 57349) (lf 15906218125) (lf 14966989007) (lf 3326221)) (node (lf 2951695242168969052168) (lf 4279914870218672078868) (lf 8523604055) (lf 3342691)) (node (lf 33537319477269) (lf 139100906021045) (lf 8389501029) (lf 116560312827956)) (node (lf 125906229436549) (lf 1630403) (lf 16577781943) (lf 138553766936676))) (node (node (lf 4630618117) (lf 12819226791) (lf 522468140014780436) (lf 3309861)) (node (lf 46731190509587) (lf 34088551759894) (lf 4280131071041755430980) (lf 13422952464)) (node (lf 6375858209) (lf 69823350956091) (lf 140203773452463) (lf 12214689846)) (node (lf 127005338443943) (lf 12027736546106338197510) (lf 68727732019261) (lf 127005338443943))) (node (node (lf 11208302727) (lf 4362477609) (lf 1843401) (lf 3178813)) (node (lf 117110136348821) (lf 8254873627) (lf 468430992672604198) (lf 10469859356)) (node (lf 12953329821) (lf 140200686117051) (lf 549502932790951986) (lf 14362894422)) (node (lf 97318121808009) (lf 876623) (lf 9445872510601273245884) (lf 97318121808009))) (node (node (lf 7379454313395251101828) (lf 92484965266054652776169490) (lf 51132995575837) (lf 3162443)) (node (lf 1319061) (lf 35738221977629) (lf 860261) (lf 16912769148)) (node (lf 55528357437477) (lf 35738289045536) (lf 958549) (lf 15034122324)) (node (lf 1417261) (lf 5167947789) (lf 141304224555201) (lf 1417261)))) (node (node (node (lf 1106053) (lf 3288719375) (lf 16040845519) (lf 3227925)) (node (lf 7674638256168252833928) (lf 1098981675319574692) (lf 15101321437) (lf 3285391)) (node (lf 51129237020685) (lf 139101174472885) (lf 68726792429613) (lf 12080472116)) (node (lf 1368103) (lf 55531042086981) (lf 8389615675) (lf 16912449643))) (node (node (lf 11074084997) (lf 1450033) (lf 1761367) (lf 3227943)) (node (lf 46732801122309) (lf 1107989974220161174) (lf 9003074085041039229124) (lf 138548129792016)) (node (lf 6375858203) (lf 4362592303) (lf 7315726385) (lf 13423345728)) (node (lf 127005875364007) (lf 127008023109831) (lf 563017031416119388) (lf 127005875364007))) (node (node (lf 13356032135) (lf 97318524493969) (lf 6241869851) (lf 3326269)) (node (lf 47832446984211) (lf 12819325083) (lf 9076870068535266394310) (lf 12080930868)) (node (lf 15100813457) (lf 140200551866551) (lf 2007251) (lf 15436636262)) (node (lf 1044931881915957384) (lf 1679555) (lf 69827176415294) (lf 1044931881915957384))) (node (node (lf 918828891648401540) (lf 12550856883) (lf 123709890977949) (lf 3293515)) (node (lf 6107144219) (lf 68723839311901) (lf 128108608659657) (lf 105564391079976)) (node (lf 55528894341157) (lf 141300197728433) (lf 8389566517) (lf 15772336214)) (node (lf 4094009381) (lf 15906513101) (lf 3195139) (lf 4094009381)))) (node (node (node (lf 1335431) (lf 7449468967) (lf 6107603027) (lf 3244315)) (node (lf 3025491222364862709779) (lf 1098981675319459988) (lf 6913040483) (lf 3219847)) (node (lf 6936696433977169445004) (lf 103915996946589) (lf 1067481769849749676) (lf 12214362166)) (node (lf 30239321546759) (lf 125908377215173) (lf 114248139091603012690067514) (lf 30239321546759))) (node (node (lf 13221798021) (lf 35737416622097) (lf 47834259308566) (lf 3195179)) (node (lf 99516339626131) (lf 4228358203) (lf 9003074083391570215076) (lf 100066027552796)) (node (lf 423372451980984334) (lf 69823216705591) (lf 59380607877168) (lf 12885778496)) (node (lf 26940786663461) (lf 14027399367) (lf 563013732344234044) (lf 26940786663461))) (node (node (lf 1188972292462395396) (lf 797232803100295312) (lf 14967087323) (lf 3227973)) (node (lf 12282159251) (lf 1548349) (lf 9076870068535266164902) (lf 1638563)) (node (lf 417827) (lf 1581121) (lf 2023635) (lf 14362935382)) (node (lf 483375) (lf 1794243) (lf 9445881521099734106302) (lf 483375))) (node (node (lf 113261375774854) (lf 33538661834789) (lf 139103322218653) (lf 3178845)) (node (lf 102265051635858) (lf 68723570745373) (lf 893035) (lf 125355600674856)) (node (lf 99517413531813) (lf 9445602264933595480224) (lf 16980549813) (lf 15436873830)) (node (lf 3984766962290204639244) (lf 15906480269) (lf 3293443) (lf 3984766962290204639244)))) (node (node (node (lf 873787397950718084) (lf 11879702695) (lf 8043744303020015894674) (lf 3178789)) (node (lf 14161207443) (lf 34638307581975) (lf 59930162520133) (lf 85771570872336)) (node (lf 6375612443) (lf 7084401006900703232156) (lf 7449927727) (lf 117659958689846)) (node (lf 88859811084653856798556166) (lf 7822338331541218279556) (lf 17114816731) (lf 88859811084653856798556166))) (node (node (lf 4764852231) (lf 3288703017) (lf 1843415) (lf 3227955)) (node (lf 14295474325) (lf 4228341811) (lf 56631493189671) (lf 116558702215196)) (node (lf 4362346513) (lf 8523341879) (lf 1007667) (lf 1638467)) (node (lf 468400752277372936) (lf 647245) (lf 9445872513900345131196) (lf 468400752277372936))) (node (node (lf 11342520453) (lf 3557187603) (lf 1810525) (lf 3211591)) (node (lf 1237141) (lf 33539064504349) (lf 7047274597) (lf 1835171)) (node (lf 1466531) (lf 292768064666468384) (lf 1728691) (lf 1638507)) (node (lf 1532077) (lf 6241787981) (lf 9408965512754617893054) (lf 1532077))) (node (node (lf 44532435656713) (lf 270245118056103956) (lf 69825364451415) (lf 3162467)) (node (lf 1286173) (lf 106115557187765) (lf 1941739) (lf 100067638165556)) (node (lf 125906229469349) (lf 581699) (lf 1135041811574325428) (lf 17047486590)) (node (lf 12684992677) (lf 7449731143) (lf 3211529) (lf 12684992677))))) (node (node (node (node (lf 155653) (lf 1433647) (lf 16040730831) (lf 3244303)) (node (lf 6493974569610265067656) (lf 522450545680875540) (lf 140202833862875) (lf 3195245)) (node (lf 51129505521685) (lf 139100906021021) (lf 8389501005) (lf 15033860148)) (node (lf 6641602578041397330052) (lf 1728707) (lf 2056315) (lf 139653278580836))) (node (node (lf 2483200005) (lf 11745419407) (lf 522464291522641940) (lf 3326245)) (node (lf 46732801122323) (lf 105015642742935) (lf 4280131071041755430948) (lf 116557896908816)) (node (lf 1812127759) (lf 35738356211759) (lf 131407143362735) (lf 138550679928886)) (node (lf 100616656707719) (lf 127007486189767) (lf 68727731888189) (lf 100616656707719))) (node (node (lf 11208351879) (lf 3288670225) (lf 123159665344712) (lf 3195197)) (node (lf 117110136283269) (lf 4501284810151336230938) (lf 495453140528185382) (lf 138548935098396)) (node (lf 15100813469) (lf 106115691372719) (lf 2023669) (lf 1835075)) (node (lf 792726454291169416) (lf 876635) (lf 2089087) (lf 792726454291169416))) (node (node (lf 9887797121271134789636) (lf 12282405043) (lf 68725718556701) (lf 3195211)) (node (lf 87970997764232) (lf 68723839311925) (lf 7047258153) (lf 17046986878)) (node (lf 29139809902597) (lf 35738154827808) (lf 958517) (lf 15772319828)) (node (lf 3288703013) (lf 7315628109) (lf 141304157438144) (lf 3288703013)))) (node (node (node (lf 1204357) (lf 7449485359) (lf 1712209) (lf 3277077)) (node (lf 1543675923) (lf 1098981675319574676) (lf 17248821469) (lf 3309935)) (node (lf 51131384569877) (lf 106115557073053) (lf 110016824868412175078228012) (lf 138550545711156)) (node (lf 30239724216359) (lf 55531042021381) (lf 8523833435) (lf 16913358972))) (node (node (lf 11074117765) (lf 35737416622121) (lf 52232641372183) (lf 3309863)) (node (lf 10182836931262867980292) (lf 1107986125593821334) (lf 9003074085041039229092) (lf 10940022812)) (node (lf 6375530511) (lf 69823350956079) (lf 60480388137040) (lf 15033958464)) (node (lf 127005875298439) (lf 127008023044231) (lf 563017031416119356) (lf 127005875298439))) (node (node (lf 7305658333200028598407) (lf 106114751766697) (lf 6376087635) (lf 3244351)) (node (lf 5838659591) (lf 16845889723) (lf 9076870068535266394278) (lf 12215148598)) (node (lf 15101075617) (lf 140200551833775) (lf 2007219) (lf 16913031292)) (node (lf 1044931881915941000) (lf 1794253) (lf 69826371108926) (lf 1044931881915941000))) (node (node (lf 3154255887) (lf 12282388627) (lf 139103053766813) (lf 3342667)) (node (lf 3959644179) (lf 33538661785629) (lf 128108608659625) (lf 13087604776)) (node (lf 55528894275589) (lf 869299194305052832) (lf 7852564533) (lf 138552827412566)) (node (lf 3020201997) (lf 15906480325) (lf 3227907) (lf 3020201997)))) (node (node (node (lf 1597575) (lf 7449600047) (lf 5704933395) (lf 3326235)) (node (lf 10134659219) (lf 1499191) (lf 106993846205060452603936802) (lf 3277179)) (node (lf 8117414157133615939732) (lf 139100905971885) (lf 1135037413930401964) (lf 13087719478)) (node (lf 56628540153895) (lf 125907571875973) (lf 17114833147) (lf 56628540153895))) (node (node (lf 1105927) (lf 4362477615) (lf 51682885550102) (lf 3244331)) (node (lf 117110136283283) (lf 4094124083) (lf 9003074085041038983332) (lf 105563585773596)) (node (lf 1318945) (lf 8523341883) (lf 958515) (lf 15772155968)) (node (lf 22542605918217) (lf 15638012103) (lf 139105067180221) (lf 22542605918217))) (node (node (lf 11342520455) (lf 1466419) (lf 14832853147) (lf 3260741)) (node (lf 12282159239) (lf 35738222026805) (lf 9076870067985174806694) (lf 14228414548)) (node (lf 811043) (lf 35738356260913) (lf 2023603) (lf 1835208)) (node (lf 876603) (lf 1053962173398220994) (lf 9445881521099733975230) (lf 876603))) (node (node (lf 26939175854089) (lf 33538661834773) (lf 9298167940976811344076) (lf 3277149)) (node (lf 119857237680274) (lf 95507501207548606221221916) (lf 909419) (lf 126455112319016)) (node (lf 95119098552453) (lf 1153027620231053472) (lf 16443547861) (lf 1835115)) (node (lf 11879686309) (lf 5436465223) (lf 3326211) (lf 11879686309)))) (node (node (node (lf 1089541) (lf 12819243183) (lf 1744981) (lf 3195173)) (node (lf 14161240211) (lf 34088551858214) (lf 59930162520101) (lf 10939924496)) (node (lf 2214780943) (lf 9298010295745849426076) (lf 8523735087) (lf 15033876534)) (node (lf 88859811120685952352403462) (lf 1630279) (lf 17114816699) (lf 88859811120685952352403462))) (node (node (lf 2617434119) (lf 35737416605713) (lf 1761481) (lf 3277107)) (node (lf 12147925125) (lf 4228341787) (lf 61029808136231) (lf 117658213859356)) (node (lf 35736342732817) (lf 8523341871) (lf 811091) (lf 1638595)) (node (lf 468400752277356552) (lf 745549) (lf 9445872513900345000124) (lf 468400752277356552))) (node (node (lf 11342585993) (lf 3959873587) (lf 68725718605909) (lf 3227975)) (node (lf 1319063) (lf 68723570860085) (lf 57731273498665) (lf 15302156388)) (node (lf 1859747) (lf 35738289143856) (lf 9224480056518695862450) (lf 1925320)) (node (lf 1532079) (lf 7315529805) (lf 141304359002337) (lf 1532079))) (node (node (lf 1771031555610981269512) (lf 522450545680990244) (lf 6376087639) (lf 3195235)) (node (lf 33537051025429) (lf 106115557187741) (lf 1958123) (lf 105565196386356)) (node (lf 125905424130181) (lf 680003) (lf 17114783975) (lf 126459138850916)) (node (lf 11611185293) (lf 5302181903) (lf 3227913) (lf 11611185293))))) (node (node (node (node (lf 155655) (lf 3288719399) (lf 14966972615) (lf 3293455)) (node (lf 7674566190327676371080) (lf 103915996881045) (lf 140202833862863) (lf 3309933)) (node (lf 51131384602653) (lf 106115557138605) (lf 8389500973) (lf 125356405981236)) (node (lf 8412490009117514285188) (lf 1859779) (lf 8523849851) (lf 138553901154406))) (node (node (lf 4630683653) (lf 16040452263) (lf 522468140014665748) (lf 3162407)) (node (lf 46731190509573) (lf 855784546461073558) (lf 4280113054993776934948) (lf 117657408552976)) (node (lf 4228079639) (lf 4362592311) (lf 1076488969238724782) (lf 139650191573046)) (node (lf 127005875314855) (lf 127008023060679) (lf 68727329366109) (lf 127005875314855))) (node (node (lf 11208417415) (lf 4362477585) (lf 6376104027) (lf 3244349)) (node (lf 1237015) (lf 12819341499) (lf 131407277777063) (lf 139648446742556)) (node (lf 106113677893777) (lf 140200686117047) (lf 2056437) (lf 1835203)) (node (lf 1044931881915957412) (lf 12175328519692063703106) (lf 69827176546398) (lf 1044931881915957412))) (node (node (lf 86321394720901) (lf 12550840499) (lf 12839492372788972978204) (lf 3244363)) (node (lf 1946378259) (lf 35738221912093) (lf 7047258153) (lf 98967321215016)) (node (lf 55528894308389) (lf 106115691421873) (lf 8389566565) (lf 139652204838996)) (node (lf 4094042157) (lf 6241755149) (lf 3162371) (lf 4094042157)))) (node (node (node (lf 1335429) (lf 4228243495) (lf 1513254010252525584) (lf 3293461)) (node (lf 3422724115) (lf 1098977826827436180) (lf 17248821457) (lf 3252619)) (node (lf 2213753419977885646860) (lf 139101174472877) (lf 139104127590605) (lf 139650057355316)) (node (lf 25841275035655) (lf 11953940561512599404548) (lf 8523833403) (lf 17046683755))) (node (node (lf 11074183301) (lf 26941189333009) (lf 51682885648454) (lf 3326247)) (node (lf 10537312403) (lf 1107989974220062870) (lf 8707908163813707907236) (lf 92369446043676)) (node (lf 6375858191) (lf 8523358271) (lf 60480388137008) (lf 125357211287616)) (node (lf 8486285992611741450374) (lf 7896134315035445444742) (lf 563017031415988284) (lf 8486285992611741450374))) (node (node (lf 1122313) (lf 97318390276241) (lf 8255168603) (lf 3350935)) (node (lf 5838921751) (lf 16845856923) (lf 8781695141208057757862) (lf 12886237248)) (node (lf 303139) (lf 864796144299327662) (lf 2056439) (lf 17047249022)) (node (lf 385069) (lf 1695939) (lf 140204578824383) (lf 385069))) (node (node (lf 3154239495) (lf 12550824083) (lf 139103322218701) (lf 3178833)) (node (lf 10404369013426366930962) (lf 68723570810925) (lf 128108608430249) (lf 13423149096)) (node (lf 88255274378863047984037892) (lf 1153027620231151792) (lf 7852433461) (lf 139652339056726)) (node (lf 7315234853) (lf 15906611405) (lf 3252619) (lf 7315234853)))) (node (node (node (lf 1335443) (lf 7449468943) (lf 14698602707) (lf 3244321)) (node (lf 14161191059) (lf 34638307680279) (lf 15504023779) (lf 3309947)) (node (lf 8117414157133615939724) (lf 139100905971869) (lf 1957999) (lf 13423263798)) (node (lf 56627600613383) (lf 125907840311429) (lf 16980599003) (lf 56627600613383))) (node (node (lf 1543577607) (lf 35737416605737) (lf 122609976533143) (lf 3309867)) (node (lf 10537312389) (lf 4094124059) (lf 1892455) (lf 13087506460)) (node (lf 2214830097) (lf 4228309039) (lf 1007715) (lf 138551351017536)) (node (lf 468400752277372964) (lf 15638077641) (lf 141304224653501) (lf 468400752277372964))) (node (node (lf 9731907717) (lf 3691421747) (lf 14698569883) (lf 3293509)) (node (lf 14429905047) (lf 35738222026781) (lf 1908841) (lf 14362632278)) (node (lf 1351843) (lf 35738356162593) (lf 2056371) (lf 15302459492)) (node (lf 10994736881380318609442) (lf 1679437) (lf 9445881521099197104318) (lf 10994736881380318609442))) (node (node (lf 44531361898505) (lf 29140480991253) (lf 8265136760400524181660) (lf 3342685)) (node (lf 119859250954395) (lf 95509714830349899919622172) (lf 876643) (lf 138549740404776)) (node (lf 125905692598437) (lf 1153027620096835744) (lf 16443547829) (lf 1925344)) (node (lf 12685025453) (lf 6376005711) (lf 3350935) (lf 12685025453)))) (node (node (node (lf 1409359877) (lf 11879702671) (lf 51132995510293) (lf 3227941)) (node (lf 7748434236364146507923) (lf 34088551858198) (lf 55531981545509) (lf 92368640737296)) (node (lf 4228128791) (lf 1564735) (lf 110621361574202983892762670) (lf 125356540198966)) (node (lf 100617059377319) (lf 56630687948871) (lf 2072701) (lf 100617059377319))) (node (node (lf 4764917767) (lf 4362477613) (lf 1843413) (lf 3309875)) (node (lf 14295670933) (lf 8254906427) (lf 495453140528414790) (lf 15033663516)) (node (lf 1297071879269613584) (lf 96114251527134608856891438) (lf 811059) (lf 14228676692)) (node (lf 97318121824421) (lf 876621) (lf 9445872513899808129212) (lf 97318121824421))) (node (node (lf 13490069641) (lf 3691405331) (lf 51133398294557) (lf 3293511)) (node (lf 1237129) (lf 68723570860061) (lf 860263) (lf 15436374118)) (node (lf 1351717) (lf 35738289143840) (lf 1024117) (lf 16913072252)) (node (lf 1532067) (lf 6241755205) (lf 141304359002305) (lf 1532067))) (node (node (lf 2951695233922430500872) (lf 522450545680990228) (lf 69825364418639) (lf 3228003)) (node (lf 51129237069845) (lf 139101174472891) (lf 2056427) (lf 13087703092)) (node (lf 99517413499013) (lf 811075) (lf 17114783927) (lf 15301697636)) (node (lf 15906218149) (lf 7449862223) (lf 3326217) (lf 15906218149))))) (node (node (node (node (lf 9518817198302440767492) (lf 4228259887) (lf 16040714439) (lf 3178773)) (node (lf 7674638256168252850316) (lf 846776247694688404) (lf 1008928926708973774) (lf 3342701)) (node (lf 33537050976269) (lf 106115557138589) (lf 68726792429645) (lf 126455917625396)) (node (lf 8412526040113556504708) (lf 1613893) (lf 8389615707) (lf 139653412798566))) (node (node (lf 4630814725) (lf 16040583343) (lf 117112149942421) (lf 3211559)) (node (lf 46732801187861) (lf 1107989974220161190) (lf 4280131071041755185188) (lf 15033565200)) (node (lf 6375563279) (lf 69823350956087) (lf 1144045712696787118) (lf 13087801408)) (node (lf 127004935774343) (lf 127007083520135) (lf 68726792364093) (lf 127004935774343))) (node (node (lf 13355901063) (lf 106114751783081) (lf 8255152219) (lf 3309885)) (node (lf 5838659603) (lf 16845873339) (lf 128108608413863) (lf 11275624488)) (node (lf 123708011454621) (lf 140200686117039) (lf 2007267) (lf 15302418532)) (node (lf 1044928033423917192) (lf 1695949) (lf 69827176546366) (lf 1044928033423917192))) (node (node (lf 95118293082253) (lf 12148170899) (lf 139103322218715) (lf 3260747)) (node (lf 3959660571) (lf 68723839311917) (lf 860201) (lf 100066832859176)) (node (lf 55528088969221) (lf 141300197744817) (lf 8389566549) (lf 15034138710)) (node (lf 7315267629) (lf 14832771277) (lf 3187075) (lf 7315267629)))) (node (node (node (lf 1597573) (lf 3154436111) (lf 5839167571) (lf 3326229)) (node (lf 3422740499) (lf 9002857884217955877012) (lf 9445746397716005126304) (lf 3187075)) (node (lf 3394471143134332141580) (lf 139101174472861) (lf 139104127590573) (lf 105565330604086)) (node (lf 56628003282983) (lf 125907840344261) (lf 8255135803) (lf 139654889193596))) (node (node (lf 13221666949) (lf 3288719401) (lf 51682885648406) (lf 3162411)) (node (lf 12147925139) (lf 9076653868811560468630) (lf 9003056068993060733092) (lf 98966515908636)) (node (lf 279240770828025870) (lf 4228341815) (lf 60480119504944) (lf 126456722931776)) (node (lf 1384489) (lf 13490512069) (lf 4612235521360850026556) (lf 1384489))) (node (node (lf 1188959098322862084) (lf 106114751733905) (lf 4501428942933745877018) (lf 3178821)) (node (lf 47832446984199) (lf 9224227824150620029082) (lf 9076843046387410583718) (lf 1638435)) (node (lf 319523) (lf 1144019871287689390) (lf 2023651) (lf 14228717652)) (node (lf 483373) (lf 1794255) (lf 9445881521099734106334) (lf 483373))) (node (node (lf 9961593105863934074886) (lf 1482805) (lf 123709890863261) (lf 3342673)) (node (lf 102814874558611) (lf 68723570810909) (lf 128108474212521) (lf 15033761832)) (node (lf 88255274414894044026257412) (lf 1153027620231151776) (lf 16980549861) (lf 15302656100)) (node (lf 7315365933) (lf 14832738445) (lf 3260675) (lf 7315365933)))) (node (node (node (lf 1597587) (lf 4058562945784431820814) (lf 14698569875) (lf 3326241)) (node (lf 10403111059) (lf 30239992635415) (lf 1876069) (lf 3342715)) (node (lf 8117414157133615890572) (lf 139100905906333) (lf 8523735143) (lf 116560447045686)) (node (lf 56628540203047) (lf 125908377182341) (lf 16980598971) (lf 56628540203047))) (node (node (lf 4764803079) (lf 26941055115281) (lf 1761493) (lf 3326251)) (node (lf 12147990677) (lf 8254890043) (lf 61029808365639) (lf 13423050780)) (node (lf 4362346525) (lf 69823216672815) (lf 1007699) (lf 139650862661696)) (node (lf 468396903785332744) (lf 8560226109437932765320) (lf 9445872513900345131228) (lf 468396903785332744))) (node (node (lf 110510650499205) (lf 3959857203) (lf 9224371956933029675162) (lf 3342661)) (node (lf 963870385950048390) (lf 68723839311931) (lf 7047274597) (lf 1835043)) (node (lf 1368227) (lf 35738221944865) (lf 1859763) (lf 15436677222)) (node (lf 1433773) (lf 5436448837) (lf 9445881518900173848766) (lf 1433773))) (node (node (lf 26940249612297) (lf 33538661720085) (lf 1826911) (lf 3318163)) (node (lf 119859250946194) (lf 95509714816837451367415836) (lf 1007723) (lf 139649252048936)) (node (lf 99517145063557) (lf 565315) (lf 16443416757) (lf 16913268860)) (node (lf 15906250925) (lf 6375989319) (lf 3178761) (lf 15906250925)))) (node (node (node (lf 4630585349) (lf 16040468655) (lf 522468140014780484) (lf 3260709)) (node (lf 1220629) (lf 30239925518358) (lf 59930162274341) (lf 13087408144)) (node (lf 6375612439) (lf 4362592315) (lf 140203773452495) (lf 126456051843126)) (node (lf 96218610196615) (lf 56630687883271) (lf 68727732019293) (lf 96218610196615))) (node (node (lf 4765048839) (lf 35737416572945) (lf 1745097) (lf 3326259)) (node (lf 99516339626117) (lf 3959840795) (lf 495453140528414758) (lf 125354795368476)) (node (lf 10805813393) (lf 106115691405495) (lf 679987) (lf 14362001475)) (node (lf 92919941079177) (lf 745551) (lf 9335178535360133824700) (lf 92919941079177))) (node (node (lf 13490266249) (lf 3959840787) (lf 68725718556749) (lf 3342663)) (node (lf 10805747849) (lf 35738221977645) (lf 7047274537) (lf 1335403)) (node (lf 29140078370853) (lf 292768064666468384) (lf 958565) (lf 17047289982)) (node (lf 1053944579064430754) (lf 7315497029) (lf 141304358772929) (lf 1053944579064430754))) (node (node (lf 2951695242168969052172) (lf 522446697188851732) (lf 6376054863) (lf 3309923)) (node (lf 51131384569883) (lf 103916399665309) (lf 1941613) (lf 13423247412)) (node (lf 125906229502117) (lf 1614019) (lf 16577781975) (lf 15772450916)) (node (lf 15906349229) (lf 6375989263) (lf 3244301) (lf 15906349229))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd722c8c4f70b21 0x1c7a3c8c137064a 0x154c156479389ba 0x152c14842a5854a) (w 0x5f41888287850e 0x98c15442ad817e 0x2fc0bb82868f2b 0x1e662c285c88f2f)) (q (w 0x103c217479b8672 0x7e40fd81108f3b 0x16a429b841e8f3f 0xd041a381de8f43) (w 0x1e8e29b85c88683 0x16f23d2c4ed076d 0xa2a2dec5c10a8a 0x89415745c1860e))) (q (q (w 0xc5c0ef834b0ba2 0x12ca3d3c5bd0606 0xa72256c4ad0a8e 0x14fc21744b38a72) (w 0x33412a829c8f53 0x1eb620784208f57 0x10c23d7c5850b59 0x1ece20787b1819a)) (q (w 0x1ed62c985dd0b75 0x1ed23dbc5930b75 0x16ea3dcc3090ae2 0x1eee2ed85930626) (w 0x1d4c3dec43f0ec1 0x110421e874e8f7f 0x10ec3b347c18f7e 0x11043a847c38ea6)))) (q (q (q (w 0x1f0e3e187518872 0x9fa3e2c5850b89 0x14dc2e247c784aa 0x10962b084248f93) (w 0x1f2e39484410e55 0x1f363af84410ef1 0x1eda3e7c5930b71 0x2f435c47b78bb6)) (q (w 0x154c14547d18d5e 0x1f5612581de8fa7 0xd823e3c5630f8d 0x110435e47d7863a) (w 0x14cc13c47d98d6e 0x2f437f42798506 0x19dc33442838e9e 0x14ce0ea83c50c6a))) (q (q (w 0x16ea3edc171050d 0x1f7e2b887dd8612 0x18de0ea85f50c6d 0xa923f0c57d0551) (w 0x103c21147e38346 0x5c41a0836c8fcb 0x14f425247e78612 0xc542b885ba8fd3)) (q (w 0x1fb62cb81de8fd7 0x1f4405b80b90e01 0x1c060f981de8173 0xa923e8c3150515) (w 0xd240ef47ef833a 0x1c0c0a586fa8fe3 0x50c0a0872a8fe7 0x5540ab81c68feb))))) (q (q (q (q (w 0x1fe627f85bc8fef 0xaaa3f2c5610fc9 0x18d40ea47fb8afa 0x1ff628b85ca8c6b) (w 0x16da3ffc4710fd5 0x72a3d3c7a70a96 0x10ba400c24b02e2 0x15c43e848038f46)) (q (w 0x34400c47d184c6 0x20163a6872501a6 0x201e0a0830f06e9 0xdaa404c3270535) (w 0x12ba405c2210432 0x164c2e743918722 0x203e34685ea901b 0x144a408c0070c66))) (q (q (w 0x204e25484af03fa 0x2056180831303bd 0xf14003880f0cc9 0x205e3468664901f) (w 0xa2a286c50d0951 0x95414d481985a2 0xc0c18b81de9037 0x17ce2fa85f28607)) (q (w 0x17d620f853b0941 0x6d240ec2690ab5 0x9a40ef481f82ca 0x208e2c285a89043) (w 0xd8a2cdc59b03bd 0x14142d5482585c6 0x17b42f58006904f 0x17b61ef85a88bd7)))) (q (q (q (w 0x55c0d488210551 0x20ae13182889053 0x752416c1a103bd 0x5fc41548119022) (w 0x18ce31981d4905f 0xf12418c5350941 0xbe40ef46658cca 0xc4417f81de9067)) (q (w 0x7e60fc828a85ff 0x172241ac50f0955 0x179400348378a72 0x13f42cd45e58bce) (w 0x166e1c3841e89fb 0x17422f3c3250541 0xe5c25748398b26 0x14fe29f8430872f))) (q (q (w 0x16b241dc067010d 0x20fe13e883d8a72 0x20a420c09f0841 0xc1441940838446) (w 0x12bc1f584aa9067 0x120419685c89087 0x9fc29e84a2908b 0x29c23187ac908f)) (q (w 0x88c03848498ad2 0xdbc28783408447 0x212e2c983090b72 0x16e42aa81f30511) (w 0x145c2e2484d83ee 0x21462318420909f 0x214e07380e90a65 0x21560eb81d9069d)))))) (q (q (q (q (q (w 0x77a42bc52103bd 0xdcc1b781f505f6 0xdd40f9828690b3 0xc243c5883290b7) (w 0xbec18581de8f17 0x217e24884be90bb 0x159c2c284630b59 0x9940c2828890c3)) (q (w 0x124155486383b2 0x5741434049808e 0x219e203852690cb 0x132a29dc53b0981) (w 0x12043cd4869892a 0x86406981ac8f37 0x21ae15382a902ae 0x1e3a436c5010b55))) (q (q (w 0xa1a437c76b0902 0x8641b94871816e 0x16ec2aa828a90e7 0x107c2118459013e) (w 0x21de0d482a690eb 0x10c23d7c55d0f5d 0x12043cc453b8a76 0x15f41a282a690f3)) (q (w 0x21f628a84c890f7 0x118c207855d0841 0x137e26f875690ff 0x994380c21b0e01) (w 0xa461ba828b0522 0x1f12440c56110a1 0x12043ce48838a2e 0x151c2ab8288910b)))) (q (q (q (w 0x22262bd84ce910f 0x222e2a385570519 0xdca446c57f09a5 0x87c2e8488f843e) (w 0x1a448c34106e6 0x21cc15345f38be6 0xc7443c48738686 0x22560d582aa9127)) (q (w 0x354437879d0ed5 0xb141a7476b818a 0x1fc61a587f0869f 0x21be2ba81810519) (w 0x174444bc225054d 0x22662be85930696 0x98c3ca82210555 0x21de2c088768443))) (q (q (w 0x10b244dc5810f29 0xd3a025c04b0736 0xa321a7c7950442 0x2406b41f983f2) (w 0xc7415240098016 0x22762e580d78312 0xa92432c2d110c9 0x1fc43ca489f8432)) (q (w 0x228e24884c09143 0xa2a452c5851089 0x22821a7c263069e 0x15f43ca48a18afa) (w 0x226440a48a7868a 0xbf40ef489984c6 0xe6c43e48a9861a 0x15b4053885090fb))))) (q (q (q (q (w 0x75c0ed831a90a3 0x22a410f88388637 0x22b62aa85d09157 0x227e1a1889f06e5) (w 0x1942457c51509a5 0x205e1c683c5102e 0x1c8a458c5010a06 0x13e42dc48b3819a)) (q (w 0xdbc14582910aaa 0x15342eb42918612 0x7ec0c245d58baa 0x10c11141fb8056) (w 0x7ee0aa81fa8087 0xeb2111c4fb0a49 0xe0c20c43ad8702 0xe661bf83988707))) (q (q (w 0x149a0d6c1570359 0x13e4288441989f6 0x13e627c85128a23 0x60a0c2c1550309) (w 0x5540c3418382aa 0x144e0aa8700830f 0x1702292c4fb10cd 0x13c42854527816e)) (q (w 0x66e0a7819a8a17 0x9820a7c14f0331 0xddc1c6415182a2 0x9861bc83a08333) (w 0x124a1c6c4f30a39 0x5340b643a189ea 0x5360a6816e82db 0x20120b7c5710f75)))) (q (q (q (w 0x15cc1c844938dc6 0x14762b788348723 0x179a1cbc573072d 0xc4c4264573819a) (w 0x175e2c088288b83 0x22aa0eec1dd10c5 0x13c4458436986d2 0x1c060aa87e68bcf)) (q (w 0x1e9a3ddc56f1095 0x15c443a47a78b26 0x17c62f880068fcf 0x1a2f4c5e9000d) (w 0x18bc0ea40078bde 0x75631881d48bdf 0x542317c63902a1 0x18f40a846318c76))) (q (q (w 0x54631f81508c73 0xf1231dc6610789 0x199c1e2463d8cc6 0x198633483c48c7f) (w 0xe821e2c66b0789 0x1a041d046638cfa 0x19a633d83a08ccf 0xe82335c67f0741)) (q (w 0x1a4c2c843a18cf2 0x19ee34b85908cf3 0x18922c8c6950b21 0x1a3c2f746258d1e) (w 0x18ee347863a8bdf 0x186a1d0c68f0741 0x1a44321461b8d22 0x19f634886828c87))))))) (q (q (q (q (q (q (w 0x7522f4c6910bd1 0x1a4431e41d58d22 0x19a634886688c7b 0x18222fdc68d0bf5) (w 0x1a3430e46098d1a 0x18a634686288c3b 0x196a328c68d0ca1 0x1a34317465b8d1a)) (q (w 0x198e34686628c5f 0x194a30fc6890c3d 0x1a2400346538d12 0x18fe344863e800f) (w 0x1832302c6770c09 0x19dc32a460d8cee 0x197633b865c8cab 0x19822f8c6770be1))) (q (q (w 0x193431146618cee 0x184e32686128c47 0x17f2316c64d0c59 0x193430745fd8c9a) (w 0x192632686488c1f 0x185a300c64d0c01 0x19340a846178c9a 0xf361e6801882a3)) (q (w 0x621bfc37f0031 0xe1400c43818702 0xf261e48018870b 0x621e8c3d10031) (w 0x1d1c00c464d8dd6 0x19fe39d80188cef 0x62340c73d0031 0x1d2c00c46838e4e)))) (q (q (q (w 0x1a363a680188d13 0x62347c7410031 0x1d2400c46918e26 0x1a563a280188d27) (w 0x6234bc6fd0031 0x1ad400c469f8d3e 0x5e00b83d28033 0xf4a007c00f07a5)) (q (w 0x56c1c240138026 0xf4e0a98666870b 0xe82333c1530cd5 0x54c33443a182a6) (w 0x54e0a986628cd3 0x19da326c6c70c99 0x1b4433f46638db6 0x19de36986808cd7))) (q (q (w 0x1a2233fc6cd0d05 0x1b8c34646818dc2 0x1a2636a868e8d07 0x1a4a346c6cb0d21) (w 0x1b6434a468f8dba 0x1a4e36486968d23 0x6234ac69b0d3d 0x15c42e040198d56)) (q (w 0x175e2eb82a48b83 0x179a1b2c36506d1 0x17743dd436986ee 0x1a5e2be87a68bcf) (w 0x19fa34dc165108d 0x12c234fc0d301a2 0x1eaa35ac5b109fe 0x59425346eb864a))))) (q (q (q (q (w 0x5943f4827a8dfb 0x1c9e01481848e27 0xd8a389c56b0e25 0x33414e473b85c2) (w 0x21b23a0c3250e7b 0x160426747458aca 0x217a3a4c1a50e8f 0x16ea3a5c517113a)) (q (w 0x1eaa3a6c51103fe 0x95413e47a78672 0x1fa63f887e08f77 0xb84402c32d06b9) (w 0x174c113834c9053 0x19821a6c593101a 0xd8241ac47f08f6 0x5dc1464847848a))) (q (q (w 0x1c1627087049097 0x1d52426c4e10f05 0x1d342db486389c2 0x219e066879c8e9b) (w 0x1e42436c4810dce 0x344349487585d2 0xd1c1b9489d81a6 0xdca1a3c8a906ca)) (q (w 0xd1c1b743658686 0x22ae0168288868f 0x86c0ef81dd04ca 0xa441ba836f0b82) (w 0xa1c0fd811683bb 0x128c29a85a89163 0x104440748b58aca 0x7f428844118826)))) (q (q (q (w 0x16e42dd828907da 0x1fb2209c54d0aa6 0x7de2de85bb03ee 0x1fb60c781951021) (w 0x772407c5930ba5 0x6120eec3090ae2 0xa24145802d03fa 0xb62de85bb0aaa)) (q (w 0x217a0c2c31d06d5 0x13cc29641fd8326 0x1a14285481189e2 0x97414e46858cc2) (w 0x22e60cd81b4916f 0x14ba3fcc4590ff1 0xb941b148bb8a2a 0x4c00b867e917b))) (q (q (w 0x15c04448bf801e 0x1774407405780ca 0x230e27f852a9183 0x14aa199c3330b91) (w 0x3dc08a48c58a2e 0x13dc2d58788822b 0x190417948c789e2 0x16a427b82b70bde)) (q (w 0x13dc2d448c98b62 0x233612d85409197 0x16b2467c32906c1 0x234e16e88d18b12) (w 0x2356103820b0b8d 0x235e1bd8377083d 0x2366103820b0b95 0x129a46dc5dd0f9d)))))) (q (q (q (q (q (w 0x98c14548dd804a 0x238627a84a291bf 0xa82471c53d0981 0x1502472c207040a) (w 0x13c446548e78566 0x23a624885409197 0x17d2475c1e50b61 0x2342283c5070712)) (q (w 0x81442f45f585ae 0x1244251420b8416 0xe24208455f8abe 0x104646b8421084a) (w 0x109618483070d85 0x23462b8830911bd 0x237246bc0ed0261 0xc2441548dd82ce))) (q (q (w 0xf8c25348ed8ae2 0x13cc2e248ef87ba 0x16342e448f189ee 0x1ee43c648f38642) (w 0x128247ac7890e62 0xb5408648f787c6 0x238627888e091f3 0x23ee2cf849b0a81)) (q (w 0xdfa418c8310b55 0x82446b40318062 0x23f601181b691af 0x3c00b80130cc5) (w 0x23ae0f388ea91ff 0x1e2a480c5e30ba5 0xc23c5c3090dc2 0x1ccc45f403182aa)))) (q (q (q (w 0xf5c1ed87a08e67 0x1e862c385ac87b7 0x22fe11582350c69 0x5c00780130d11) (w 0x6240db47698ed2 0x7f41fc84c09207 0x13060c9849109b6 0xc2482c1e70945)) (q (w 0x14542e549078026 0x242e20385d89213 0x24360ac81550511 0x24320a2c14506e9) (w 0xa2a487c6ab060e 0xbfc14548ab9156 0x8c446740c18182 0x244617185aa919f))) (q (q (w 0x11c20284350759 0x244e05b828a886b 0x177c1a0830510b5 0xa462b8829090b7) (w 0x15f41a349158bc2 0x160444a4347868a 0x245e2808830912b 0x159628085651061)) (q (w 0x177c1a2889f10b1 0x15ac17189169063 0x1bc627086f090b3 0x20e21a3c5dd068d) (w 0x224442e49178bba 0x222c25748918616 0x246e062879c9233 0x24762f2864f0331))))) (q (q (q (q (w 0x247e2b0809f0f59 0x14ca490c3f904c1 0x17241fc851b0b1a 0xa2a491c42d0b96) (w 0x89c44b49258aee 0x249e2048222912f 0x6a429088ad10f5 0x11602281ac915b)) (q (w 0x17542e9889709f9 0x1ee437a49298fe2 0x24b6188882e9257 0x128a497c0bf10dd) (w 0xd8a26bc49109ae 0x171a498c2e711d6 0x112c21045c78b0a 0xb24289444b888a))) (q (q (w 0x1ec2499c37506de 0x13221bdc37b06f2 0xe8e2bd851f0746 0x1c423d8c179050d) (w 0xc94423471186f6 0x29c170827c926b 0x24e618785bc926f 0x16e2499c933050d)) (q (w 0x143c2b78593061a 0x24f630e816c9277 0x174a49fc05b01c5 0x12ba166c2cd0592) (w 0x10ec39c49418732 0x2222388c7110e7e 0x1cfe1d38495034e 0x12ba444c3070f61)))) (q (q (q (w 0x17843ee4943892a 0x120c2cc84568fbb 0x100420185d488af 0x166617388268803) (w 0x14ba413c1f30a39 0xb8c13d49458482 0x50405b8112928f 0x1d0c22087389293)) (q (w 0x252e1a282a48e73 0xa324a6c1a50555 0x20a24a7c0bd0aee 0x15d41464829826e) (w 0xa324a9c26312a3 0x25562ba8179015e 0x19da4abc17912a5 0x1d8c009800f002e))) (q (q (w 0x5e413282888ec7 0x1f5612387d492b3 0x10c24adc581054d 0x11141e2495d881e) (w 0x160440e495f87c6 0x258624a8748903b 0x258e05180a90be5 0x16dc0ff82c503bd)) (q (w 0xbb42d649658b76 0x25a605d81f892cf 0x25ae071805d0885 0x16c24b0c4eb12c1) (w 0x25b6176827b03da 0x2174448855510e5 0x15f41a285df06de 0xa7c01f843090e7)))))))) (q (q (q (q (q (q (q (w 0xfcc1304891819e 0x1646330859092df 0x212a4b8c0bb10dd 0x2282061c5770186) (w 0x1f5c3f0484b83f2 0x1b3c22086d68faf 0x1b5e23b842e8d9f 0x1eb2434c1a910d1)) (q (w 0x1f2421747ad8ac2 0x25ce16887908f93 0x16e24bac0cd053d 0x1472236c46d0a22) (w 0xfac1cc45b982fe 0x15d417c895887d7 0x132c20383ac92ef 0x34c02980e292f3))) (q (q (w 0x25e64bc874892f7 0x15bc1f882010a21 0x16f62dd85bd022e 0x25f6071805f0885) (w 0x228a434c58110d1 0xb443fc48a389b2 0x199e1be86668ff3 0xf4a0a9c37d02a5)) (q (w 0xdf41d043d386fa 0xdf61be86688743 0x24b2334c5dd1275 0x15c43ee492d8aea) (w 0x24ee18389488fbb 0x25624a4c4f112bd 0x15ac37e49598aea 0x136626c855e8dfb)))) (q (q (q (w 0x1c022afc139119d 0x150c20947018bba 0x1a1627886848827 0x302283c5670a0d) (w 0x15c401640c18aee 0x22b62c088ac805b 0x1a6a439c14110e5 0x159c1ed469b8ad6)) (q (w 0x16962d288fa87b7 0x24a2418c1471061 0x15ec48048cf8afa 0x13342a784d091f7) (w 0x99e1338954899b 0x1eea0fec4db03f9 0x117c28344d18ac6 0x141e1a588ac89b7))) (q (q (w 0x23b21edc45f07b5 0x15ac252456382e2 0x241a2b5c49102ca 0x137c37647bb802e) (w 0x147c24285ce89bf 0x6d2242c5450a86 0x5ac13f451f8416 0x22b6367891c82d7)) (q (w 0x1aca406c5db1019 0xacc14d490188e2 0x7f437749078562 0x23fa48ec71b0ee2) (w 0x15f42ad477f8efe 0x68c0e348ff8b26 0x97414f492980a6 0x17b420f49558192))))) (q (q (q (q (w 0x8441c645ed88be 0x179430380aa92bf 0x78c0a6497f8d9e 0x260e21f87529303) (w 0x33424083391005 0x134c27d88568673 0x33c4bf44fb8af6 0x84429748038192)) (q (w 0x69443d4857840a 0x14bc0f38684930b 0xb9c2d649878a56 0x162c23c85c49313) (w 0x263632f82609317 0x1d363a6850f0b6d 0x1fb2429c6cf10a5 0x1b3c2f247ed8d9e))) (q (q (w 0x1e36780068bcb 0x17ca2f4c6cf0bd1 0x1b3c2f545f38d9e 0x17c636785f08bd7) (w 0x18da31ac6cf0c69 0x1b3c31946378d9e 0x17be36785ee8c67 0x10420eac6cf03a9)) (q (w 0x1b3c46444118d9e 0x14ce36785329193 0x248a45fc6cf117d 0x1b3c4b149238d9e) (w 0x258e22884868d9f 0x263e02981a30391 0x4c24c8c5f10c69 0x13ac265406f80de)))) (q (q (q (w 0x17da4c9c495034a 0x17c431049958bca 0x184446b499782da 0x235e2f885eb0c6a) (w 0x16424ccc47d0b95 0x10462a08411088e 0x5c00780130d21 0x17cc1e245918eea)) (q (w 0x72401481c49337 0x154c27684ca933b 0x7fc08b499f8aae 0x55c41649a18402) (w 0x9f40118996905b 0x22c4bf49a384f6 0x1fa40ce8820934b 0x29c41f4821854a))) (q (q (w 0x1fc42ec483f88c6 0x15b62b689368bb3 0x1dd249bc5811299 0x260a3adc75b0882) (w 0x196c1304775887a 0x64c0dc494d8cca 0x164621e8590934f 0x11615380450551)) (q (w 0x134a4c6c5f31319 0x9544ba43b38766 0x245e2bd89169353 0x26ae13185710519) (w 0x17ca4d6c8370535 0xa9a4d7c3c5018e 0x10ac15049b184c6 0x26ce12987408857)))))) (q (q (q (q (q (w 0x26d60f481ef0945 0x20260c988e31011 0x14ea471c995009d 0x6d229dc39f019e) (w 0x10ac4d649958fda 0x10ae0c983271012 0x6da404c25704f5 0x8d40dd49b78976)) (q (w 0xe2c25249b982c2 0xe7c451416782ce 0x8c2524195832a 0x26ee120835a9147) (w 0x161e2c384450b51 0x8f6173823d06b5 0xb0a3f2c3870fc9 0xfc2f942c384ae))) (q (q (w 0x26fe1ec8530937b 0x14aa4e0c3d90a55 0xc8431a49c38a02 0x103c2f643218656) (w 0x271616882868657 0xf124e3c15f0fd9 0x11c449c49c987f2 0xc743d549398bc2)) (q (w 0x213c29a84be9397 0x6444bf49cd8a2e 0x274618e8846939f 0x6e24e9c3f90a5d) (w 0x27561308037007e 0x275e1fe83f50a5d 0x27661b182e50641 0x10b44edc03d1349)))) (q (q (q (w 0x277639c840f0f3a 0x274a4efc94d0861 0x17cc32f89d512de 0x103c3ce842d007a) (w 0xd84080835a93a7 0x1e7406489d293c3 0x140c298437b86f6 0xacc1ad43db87b6)) (q (w 0x113a4f1c6390572 0x23dc20f49e5857e 0x18c42a048f78712 0x1192318c4f703a6) (w 0x11924f3c63f0ce6 0x13d431849e9877e 0x158422d87a093d7 0x2554279899a8f43))) (q (q (w 0x18e20fec19303fa 0x1aca4f2c53913ca 0x27b636286b1114e 0x66a15cc2b90c71) (w 0x27be0db81bb040a 0x18ea4f8c5df06dd 0xfc0db49f387ee 0xc242f0802c93eb)) (q (w 0x27e6338846493ef 0x66a4fdc5890b55 0x26040a681b9039a 0x18b44f749fd93de) (w 0x12ec1fc83c513ff 0x177c38d4a0189e6 0x189c31089fc9407 0x6da502c5e90be2))))) (q (q (q (q (w 0x18840c989a71302 0x1c924d3c5f1131a 0x27c2503c7230f72 0x1e0c1838147068a) (w 0x51e35f871d0ede 0x27c60db89810371 0x14c411788eb1191 0x282600f88ac9193)) (q (w 0xaac2c0857d0f0d 0x22fc4ec83609417 0x12ec2e5436191e6 0x28361e1846493b3) (w 0x14ca507c4bb13dd 0xde43e288f107f2 0x284e1ce85329423 0xf1250ac5f10c71))) (q (q (w 0x11e423e85850656 0x189c25e89ee88f3 0x81429981d507fa 0x283a50bc1b70376) (w 0xde41e289870c5a 0x5a413c4987836e 0x111c4e44a1985be 0x17c419085c90b96)) (q (w 0x1e641098a109393 0x73417a4a118f8a 0x111c42287ca9437 0xd6c4dc8320943b) (w 0xd8409d8105009e 0xf1433085fd117e 0x2662082c8f30e72 0x1c3c2c08795063a)))) (q (q (q (w 0x10b41ce872f07f2 0x24140da49b9881e 0xa6419b863502c2 0x17144cc85350b1a) (w 0x17cc1e283f91372 0x1ce42b080c70be2 0x103c216803d018a 0x4144fc43378716)) (q (w 0x2662082c7390c76 0x41608283f9065a 0x10b401e83dd066e 0xcde1c5879d081e) (w 0x196c04788e904c1 0xfe41e286650be6 0x241601e87c50b0a 0x241419b81050df5))) (q (q (w 0x10841ee8739143a 0xe2c3ce842d007a 0x4162b0840f0846 0x23c2f8824113c5) (w 0xd6a19bc4910a82 0x73410682f785ee 0x8fc0da819b03a2 0x17f424e89ef009e)) (q (w 0x197c2a086430c5a 0x2634130808f0cb2 0x10b401e8739066e 0x6d40b082f6866f) (w 0x150414a825b117e 0x263432384910326 0x1f2c19b80c90be2 0xbde216803d0e72))))))) (q (q (q (q (q (q (w 0x1c0c19bc4410dfd 0x117422d82f68c8f 0x103c2b083bf088e 0x26ba17bc38b0f3a) (w 0xf421083dd0e72 0x158420784230716 0x1cdc0b788a09373 0x1d6c36687350e1e)) (q (w 0x282c0ab88a093c7 0x278a4fcc75b04c6 0x1e7422c80c5128a 0x26e41fc83f310ce) (w 0x1584210842305ee 0x103c216879d020a 0x6ac0578690943b 0x282c4b481f9143f))) (q (q (w 0x1dc43bc826313f2 0x282e433871a92d3 0x28743bb857112d2 0x1e7406289b9073a) (w 0x108c08282f7085a 0x41620785610842 0x25a61f983f91289 0x1ce408286fb135e)) (q (w 0x1e74216803d07ba 0x108421182f70716 0x26ba082c40f0ac2 0x22c24dcc03d073a) (w 0xfe44e14a1d8622 0x4144dc894d07e6 0x10841ee873905ee 0xe2c3ce842d007a)))) (q (q (q (w 0x4162b0840f0846 0x27dc17bc4410eb9 0x1d2c28b891c9373 0x22ac50f474b896a) (w 0x98c46f85810556 0xefc1988922923b 0x263446c82390c6a 0x1c6c064837b0be2)) (q (w 0x1de43a58771123a 0x1ddc2b883090f72 0xf406287391372 0x125c3ce840f085a) (w 0x22c2198c6470716 0x27b21bdc0b7060e 0xd440a5837b10ce 0x1af43fa837a8e97))) (q (q (w 0x241432383510e96 0x414198887f08b6 0x10b43ce80c50e72 0x125c21083dd08b2) (w 0x158420784230716 0x18c40fe898c820b 0x13d42a0808f000e 0x41427b83c10786)) (q (w 0x108c1ee87390716 0x10b401e85610842 0x1502082c79d081e 0x111c4c58261096e) (w 0x12ec0cd4331877e 0x9040dd43c1836a 0x18c606388ac8787 0x18c23a5c0b70fa1))))) (q (q (q (q (w 0x1ce4318c03d07ba 0x103c216879d0fa3 0x16044ec872e920b 0x98c15282ab063a) (w 0x2424266491d8312 0xa640c9872f09d2 0x1cb4394891d0e1e 0x10b41cd80c50df6)) (q (w 0x284a484c189081e 0x18cc317819b0662 0x172a0eac1d50c4e 0x754193842b1242) (w 0x23cc11a88bf0cba 0x6ec0db82051212 0x2414001801f004e 0xf41ee87390ac2))) (q (q (w 0x7563ce840f085a 0x1bec39580cd13c5 0x27fc1e94331818a 0x199a215c1b70972) (w 0x111c13085410cba 0xf0c198462f877e 0x1e743e8801f004e 0x754207842d08b2)) (q (w 0x2dc131884a8663 0x1cdc4f6870f0aea 0x1d6c37d86cd0e5a 0x212e16b89fa8fa3) (w 0xf0e00f80270785 0x18c606287d10c62 0x64c4568027036d 0x219c31849059412)))) (q (q (q (w 0x1ce40ea833110fe 0x10b42b084210846 0x756082879d081e 0x150431184b913e1) (w 0x66404784470cae 0xf41ee88ad102e 0x18c6121840c8663 0x18ec33681bb130e)) (q (w 0x9c0db84bb1316 0xf41ee85610662 0x103c216839d0f3a 0x150425b898a8663) (w 0x282440b808f088e 0x15841ce8331003e 0x103c216803d07ba 0x188c4fe43318f3a))) (q (q (w 0x66432786570c4a 0x8e4285852a8c47 0x1974130896f07f2 0x27bc313862b0cfa) (w 0xf7431180270376 0x31c5044623807a 0xf7419886230c4b 0x1e74207842d007a)) (q (w 0x25341fc89988663 0x6dc14c82970c5e 0x241450488ad004e 0xcc41ee803d0192) (w 0x1e74207842d0ac2 0x1e3c2a687dc852f 0x98c45382ab0ef2 0x252c37c4331940e)))))) (q (q (q (q (q (w 0x1792198c3310e1a 0x9c4c08619018e 0xf439c81b9036e 0x1ce419881890c4a) (w 0xf41ee8459018a 0xc242f083748a9b 0xa5c433854c8c47 0x1e74207842d0e72)) (q (w 0x9c4db8260852f 0xfe433288170cb6 0x103c216803d0f8a 0x280c392454d8f3a) (w 0xc1c2ba893311be 0x51c3fa80b71276 0x51e3ad835113da 0xd143f081591061))) (q (q (w 0x1c0c38686f90d5e 0x219c0a3c75b028e 0x116406287390a9a 0xa5c22d879d07ba) (w 0xfe43e281468a9b 0x7c50488170192 0xa5c43f845b0a9a 0x1164062873903aa)) (q (w 0x1584210842307ba 0x1e74207842d007a 0x90440841d5820a 0xdbc2cb8512852f) (w 0x1f742f086230512 0x1b0444087890612 0xa5c398814b0a4e 0x1df42a0857504a6)))) (q (q (q (w 0x13dc27a87730e12 0x108422c810503aa 0x4163ad840f0ac2 0x1c3a0eac5f31391) (w 0x153639a86b30e96 0x18961ce818f0a65 0x18be362874b0e49 0x230a33ec54d0df5)) (q (w 0xdea3eec3f307f2 0xd14154437b8282 0x273406b87fc9023 0x230e0d584ce9063) (w 0x62484c37b0d7d 0x55c0ef491d81a6 0xaa4155833f0686 0x11844cd49218eb6))) (q (q (w 0x23f2491c0a508ba 0x8c0dd48fd803a 0x261e120896f803a 0xfe4491899993ba) (w 0x22c39c83270b96 0x1e74207842d007a 0xe7439749b791e2 0x15341a789230b02)) (q (w 0x1cc404f87390e1e 0x31443385710b3a 0x10b401e81050116 0x15362e1879d081e) (w 0x6dc3158299141d 0xfe400e80230cc2 0x116c3e2879913ba 0x153439a846308be))))) (q (q (q (q (w 0xf408287390e62 0x15363ce840f085a 0x18a44f7832d13b1 0x6dc11582350c66) (w 0xf400e802312de 0x40c08588049387 0x23cc4db89c3134a 0x41439c854d11e2)) (q (w 0x1e74207842d007a 0x7401189028217 0x118c13189dd0ff6 0x31422c89e30e1e) (w 0x1cac43387370f3a 0x1ac42ed87fe8a9b 0x1fea402c5930e36 0x1c8c3c7890384c6))) (q (q (w 0x6e403f804e936f 0xca418f819b117e 0xfcc1fd839d0262 0x17e431389eb1246) (w 0x3f42f485f1000e 0x266405281030212 0xf404587390ac2 0x26663ce840f085a)) (q (w 0x13d627b84f50a81 0x42c2a688671331 0x1784403410b820a 0x1dc24e4c71b0d62) (w 0x154c2ab85cb115e 0x64c3f3828b0bc2 0xc2446889c90532 0x10b41cd85610ae2)))) (q (q (q (w 0x237a3f3c189081e 0x1c8c1bd88af8aea 0x1f121bdc4250d86 0xdec22f845b1402) (w 0xf422c809f0e72 0x277400e8023036e 0x103c216826f020a 0x8a43f388670f3a)) (q (w 0x74011896f036e 0x41420e809f13ba 0xdee137810b0f3a 0x10961f983f90a55) (w 0x13d42df87dd1245 0xc2414582530aaa 0x27c39c85610ae2 0x1f76207842d08b2))) (q (q (w 0x1f743f3c2f70eed 0x10b401e837b08c6 0x103c3ce810b0116 0xd82085c26f020a) (w 0x27ac3e58361826e 0xf400385f104de 0x22c4338739085a 0x42c20f8025134a)) (q (w 0x103c216803d0e72 0x158413781050f3a 0x1f76109863286f7 0x1f143cc88d305e2) (w 0x243414849c990c2 0x15c438d814b0bc2 0x18ca4e6c8d10612 0x219c4e649d9845a))))))))) (q (q (q (q (q (q (q (q (w 0xdec1378105013e 0x12ec3e2875c93c7 0x1d720d8c1b113de 0x6dc4f8849f1046) (w 0x38c220804d0362 0x158420f80c50296 0x1e74207842d007a 0x234c47587dc8363)) (q (w 0x1ddc3eec7c50f32 0x1d720d8c5610362 0x57414382d110c2 0x38c220804d0376) (w 0x1dda4f6c0c50296 0x6c44f689c99392 0x1c2b0826f13d6 0x17c431085e90c4e))) (q (q (w 0x103c216803d0bd6 0x1d720d8c7390f3a 0xf42f585610fba 0x1f763ce840f085a) (w 0x208e27888230f11 0x1d740dc82990f31 0x38c220804d0fba 0x208c3ce80c50296)) (q (w 0x6c441189c90ac2 0x26942f5837b13c6 0x107c2168025007a 0x103c2b0879d0116) (w 0x9bc082809f0e72 0xb7c13c410b8216 0xd4c41b41b182be 0x9c13f82790376)))) (q (q (q (w 0x8443194299803e 0x172c13b82df036a 0x17c445f832d06b6 0x1ce405480a30bd6) (w 0xf7414c81d486f7 0x7562b084230362 0x270c4d285f106c1 0x23cc045803d0e72)) (q (w 0x41438486fb10ce 0x1e74207842d0216 0x57c0f282788533 0xcce2c6833286c3) (w 0x1f761b088d90c65 0x17241fc858b0789 0x26d450448238b96 0x9fc13c81bb0a7a))) (q (q (w 0x208c19d863302be 0x108c1ee83330fba 0x17cc2f585610842 0x1e74207842d007a) (w 0x236647887dd8e72 0x172c2c583f913cd 0x19540cc49c38b92 0xc862b689c30642)) (q (w 0x23663ce80c711b1 0x1f1c4e4c1651159 0x1e74216803d0192 0x1584210842307ba) (w 0x213c4f749e3881e 0x79410286330c52 0x6ec0db853904ae 0x7c3e3827f04f2))))) (q (q (q (q (w 0x158421188d902c6 0x1e74207842d007a 0x146c2e5484f91e2 0x20da28dc6330676) (w 0xbd4319827b0676 0x8e41e048d98c8a 0xf8c4e043c1839a 0x23641e0898b08ca)) (q (w 0x1f2c479837a8783 0x103c216803d11e2 0xa6614c884f0f3a 0x278a085c10b0c8d) (w 0x1f721bdc7c702c6 0x23ce3ce88d9818e 0xf124e0c14b01c5 0x6dc1ce84bb1316))) (q (q (w 0xe244e0804d13de 0x1bf43fc87129317 0x15840b2898b083e 0x26323fcc5e1081e) (w 0xee41eb83df118a 0x195c05180a90332 0xccc28d48c58d9e 0x2a447885eb02be)) (q (w 0x103c216803d0146 0x1fe4462451b8f3a 0x2a42f4862711e2 0xf404f86cf0146) (w 0x1e74062840f085a 0x107c19983c08ff3 0x1584478851b0ff2 0x17ac05383510b3a)))) (q (q (q (w 0x17a431386cf0cea 0x103c216803d0152 0x1ce442780a30f3a 0x146e03f88e28783) (w 0x42c14c88670781 0x9fc12c87dc8783 0x103c21181650716 0x58c46c47f98ac2)) (q (w 0x20da427c7730f3a 0x96450481b701ae 0x1c6c3fc884f04fe 0x10b401e80c50e72) (w 0x108c1ee87730f3a 0xdec20785610842 0x271c4e940d78e72 0x90c19981bb0372))) (q (q (w 0x38c4b5804d0d4e 0x31439c84290836 0x2a404f87730f3a 0x29c35e87f50146) (w 0x42c1e0835101ae 0xc8439a40d78532 0x108421183dd085a 0xa662b088f1081e)) (q (w 0xa6422d82db1421 0x57c3ee825904fa 0x10b439c816302ca 0x1584210842307ba) (w 0x284214cc8f1081e 0x75439a845b05da 0x9fc13c825904ae 0xf439c88f10532)))))) (q (q (q (q (q (w 0x108c1ee879d085a 0x75620785610842 0xa6627987c50f11 0x18943e2845d05e9) (w 0x18a432089ef0976 0x8141b086330bde 0x9e40db81bb04ae 0xf40b1801f04fe)) (q (w 0x108c1ee879d085a 0x23cc20785610842 0xa6439c81d506a2 0x199422d844e83ab) (w 0x1f142f6812507f2 0x17ac3f385850f32 0x15840ea80a90146 0x103c216803d0e72))) (q (q (w 0x42c43382990f3a 0xfe433040d781ae 0x14e441b85c50572 0x18a44f7410b91e2) (w 0x4960db86330c4a 0x7562c682b10b91 0x272214cc32906b5 0xc861ee873902c6)) (q (w 0x238c0dd437b807a 0x17c431988bf0abe 0xf0601e87390bd6 0x18141df844900dd) (w 0x8fc1a98357024a 0x6dc0dd8205117e 0x9e412b83c1003e 0x1ce40d8837b04fe)))) (q (q (q (w 0x274a0d8c03d07ba 0x8bc22e81b50c4a 0x26d42d3863305ea 0x17ac32288ad0d36) (w 0xf4210842307ba 0x9e43ce840f085a 0x158413f82570a7a 0x117422d82f4847f)) (q (w 0x8142f781250c82 0x7c0db81bb06c2 0x9fc13c8257047e 0xf7439c81b10642) (w 0xf42b084210846 0x6c63ce840f085a 0x119433986530331 0xe741d0423f87ba))) (q (q (w 0x15040cc88170c9e 0xc861ee823f0b46 0x6c63ce80c70361 0x20441a9c2970e61) (w 0x1e3427a857d04a6 0x1e7406281b10e42 0x35c2078561020a 0x238c09c8358820b)) (q (w 0x22fc31981b90652 0x1fb439c85f10bd6 0xef450641b18e72 0xd862be82ae86af) (w 0xdee358830f0e1d 0x1d6c1a286cd0fe1 0x8e41178632889f 0x117c22d86648b1b))))) (q (q (q (q (w 0x8de11b89d88b93 0x1e3436088730e61 0x1d6c36f87730e42 0x1d4c23886b68bdb) (w 0x22fc0f881b08c0b 0x1ce42f8825704e6 0x1906480872a8363 0x1b6c35f88730e59)) (q (w 0x194e3ad871d0ede 0x1f2a3eec13d00dd 0x1c3a1b0c361068a 0xd823fcc71b1382) (w 0x3142b0827b04a6 0xd860da81890f3a 0x8dc10288e3036d 0x204639c85eb0c66))) (q (q (w 0x66a404c2db1011 0x20de0e882b711d2 0x213e18f83290c65 0x1ac10788e30371) (w 0xb5407d86330262 0x17ac427813706b2 0xfec09843598e72 0x3f608180fd1246)) (q (w 0x1bea462c3310cf9 0x240c387454d8a9a 0xb742d748d98df6 0x226414542dd8b12) (w 0xca40cd48e984c6 0x9cc45f81b506b6 0xee44f448f184ae 0x1504139836291e7)))) (q (q (q (w 0x6d447184b90272 0xb0a480c7390376 0x8d445f884f05a6 0x17ac22384491202) (w 0x2652161c7390be2 0x9ec16f82d3117e 0x11941f283e30362 0x26341ab85f10586)) (q (w 0x26ea161c73911e6 0x262e0af8277109e 0x158420783570586 0x1b3c33a85eb014e) (w 0x1ce4045803d0152 0x231c4b483c48587 0x167417187a108be 0xf436785610586))) (q (q (w 0x17ac4c542c38e72 0xf021abc7390116 0x9ec1e0c2df05a6 0xf844c683570362) (w 0x22b41dc83bd07be 0xf439c808b0152 0x23c445f89008363 0xf0413d853904ae)) (q (w 0x107c0d8816511c2 0x17c42b0840f0586 0xf405485e90c4e 0x4c20d8c7390116) (w 0x4c2161c20d041e 0xb0c0da8209040e 0xd5c19e806e86af 0x81c09e813080df))))))) (q (q (q (q (q (q (w 0x14aa104c2370412 0x150425b852d0c62 0x2634232850b088e 0xd5e39c803d11e6) (w 0x1ac10b811d00fd 0x1ae39c81b911c6 0x3b42a084b70412 0x184433d87ed0c66)) (q (w 0x1ce401e85eb0c2a 0x85e28d81b88413 0x1f609e811b00f9 0xb0415e82430fb9) (w 0x14aa08dc1d10a82 0x824298811b096e 0xf941f183d90237 0x57c13a83570776))) (q (q (w 0x185430186870cde 0x19d4479898d0bd6 0x7460458739007a 0x1ce43f688110369) (w 0x1e603c852e8413 0x1e409880750a5d 0x6ec0da88e30976 0x4f403740758e72)) (q (w 0xcf403a806f846e 0x192c12b8209039a 0x17b42f586150c06 0x4c203ac739131a) (w 0x1dc03982370562 0x10ac25c88e3036a 0x112403a827b0a82 0x17b42f58465088e)))) (q (q (q (w 0x1d639c88f3131a 0x3b4104806f03e1 0x180c325825704e6 0x1ce42f586150c22) (w 0x12e40da406f8bda 0xbd433d81e50a82 0x1dc039813080f3 0x12e447181b503cb)) (q (w 0xac415a85410856 0x9ec03c81f1856e 0xeec1f283e300de 0x23cc4c681d100ea) (w 0x22c2f586450cea 0x1d62f68739007a 0x1ac0d9807d0585 0x1ae39c85eb0c2a))) (q (q (w 0x8dc103813d11ad 0x1624076863300d6 0x57c13a80630a82 0x17ac30a86110bfe) (w 0x274a035c7390116 0x238c2f685eb046e 0xf42f4862713de 0x1ce43ce840f085a)) (q (w 0xe74333806b1012 0x116c2e483f307f2 0x17ac367807508be 0x1ce404580a90be2) (w 0x10b40d885ed007a 0x29c3ce840f0ac2 0x9dc2d8811a80d7 0x1854301815f04ea))))) (q (q (q (q (w 0x1ce401e898d0bd6 0xbb403c40758116 0x1ce42f586450412 0x1d4037827b03e2) (w 0xf5c1ef83e1131a 0x107c45683b90776 0xf405486cf00d6 0x6c42f687390116)) (q (w 0x1e742078561085a 0x169c479406b814e 0x1bf42b58713131a 0x19d405480a7083a) (w 0x286c0cd406f8d9e 0x1fe411b81b506c2 0x19144f7804d11c6 0x27c06287cd02ca))) (q (q (w 0x17a431381b10bda 0x1ac05380a90bd6 0x22c216803d01ae 0x103c39c81050f3a) (w 0xd8402687f880eb 0x8240f781e70376 0x3143e6816509b2 0x2a40d885ed013e)) (q (w 0xf406b806b014e 0x4143ce808b085a 0x16842a04079881e 0x8dc24c836104e6) (w 0x13447188b50ff2 0x59403c89ef00ea 0x107c04f80c50f9a 0x189c0d885ed00de)))) (q (q (q (w 0x29c05485eb0bd2 0x10b401e80d700d6 0x1ce4082879d0116 0x238a037c561081e) (w 0xad440f81b703ca 0x95c13d88370562 0x189c035816500de 0x35c39c80a90bd2)) (q (w 0x10b401e81050116 0x1ae3ce840f0ac2 0xd72037c999083d 0xd6442788bf05aa) (w 0x4dc39c85f10bd6 0x1d411a88bc80eb 0x2774003813713d6 0x10b401e808b0e72))) (q (q (w 0x1d63ce840f0ac2 0x41403a802500dd 0x1be035840f0ac2 0x14aa03ac739042d) (w 0x90c47140798936 0x199c03c807d93de 0x81c19e82bd0a82 0xae4198818900ea)) (q (w 0xfcc1fc83fb073a 0x424081892301fa 0x31422c854d08c6 0x189c2f5864b0be2) (w 0x277400389eb0bd2 0x22c207842d007a 0x1e62b087390f3a 0x4d403f8123021d)))))) (q (q (q (q (q (w 0x150425c81b911c6 0x18e42d8898d0cf6 0x7ac1dc83bb07ae 0x22b40e781e903da) (w 0x17c431085f3029a 0x4c207ec03d0e72 0x238c1098215026a 0x26343f681b910be)) (q (w 0x17ac31983bf01d2 0xfcc29840e98e72 0x4262c785408207 0x40c1e289e501d2) (w 0x58424e8389093e 0x27ac2f885f301fa 0x103c39c803d000e 0x229c4e0870281d3))) (q (q (w 0x1340c488d90ff2 0x1f3407481bb036a 0x42431940e9818a 0x26341e2820b13ca) (w 0x27ac2f885eb0be6 0x127c21280fd800e 0x78c4c0849d0712 0x1ce42f88621081e)) (q (w 0x19ec21585408207 0x204411b88eb11c6 0x17c42f585f30c72 0x42639c800713d6) (w 0x238c4f884bb0a55 0x46e39c85f10c42 0x4c42a080730855 0x43c15882b3056e)))) (q (q (q (w 0x424073811b026a 0xf5c1ef83e1131a 0x1ce445683b90776 0x1ce42f5858c80e7) (w 0x17a4313807c81cf 0x124407e407d8e72 0x39c0e7807d073a 0x3a408180730712)) (q (w 0x1c4f58079083e 0x22c04f873913ba 0x103c2b0842d007a 0x140446e40078f3a) (w 0x11642a688c5028e 0x8c0db841f0312 0x1c052801d004a 0x1584062810501ae))) (q (q (w 0x1bc035879d081e 0x6d40c58632800f 0x108c1ee88ac80d7 0xadc33d406f8842) (w 0x58c3e34073888e 0xf7c2d840798152 0x35e103863280fb 0x1de438187b90eed)) (q (w 0x3a647a870881cf 0x241c14d82bb021d 0x238c03b823704b6 0xf844c689a70326) (w 0x17ac20e88ad0772 0x14e42d440778e72 0x1a081c29b01fb 0x944ed400790ce))))) (q (q (q (q (w 0x15843ce841f085a 0x1c92082c739081e 0xa1a084c70d11a2 0x4243c7410f8f16) (w 0x10c401b89f48213 0xf14367811b8196 0x48e207847f08f6 0x4841ad41318712)) (q (w 0xf744f382e10e76 0x158421084230896 0x6c612089d7052e 0x6ce1eb83df0a61) (w 0x11ec05489d7102e 0x279c1f189be839f 0x11ec0e7841f03a3 0x79605389d7081e))) (q (q (w 0x7464eb844503a1 0x90414b81e50361 0x1c39c840f0ac2 0x15f41a288c08363) (w 0x7ae38e872d03cf 0x7b613c8163102d 0x164c0f5856f0b75 0x1c840a5834683d7)) (q (w 0x1dcc3c687310f12 0x15020f7c75b0dbe 0x84433381b504e2 0x1a14117852d0a32) (w 0xb6417586370cf2 0x7b41e289e70c7e 0xf74207847f106a 0x7c62f0877883db)))) (q (q (q (w 0x1084211844b03d9 0x7b60f78739081e 0xd1422786410e99 0x8562c9857d101e) (w 0x1ac40f584710e35 0xf543e6821506f6 0x11fc23d881703d7 0x29c23b87390ade)) (q (w 0x55c15342158152 0x15f4439821782b2 0x1c8c3bb86c3068a 0xa6e3ad878f0e6a) (w 0x1caa158c6530f05 0x1cda15ac5dd0bb6 0x279a0f8c2b503e2 0x11fc23d841f03d6))) (q (q (w 0xac42b781f1042a 0x7bc0f680a70536 0x158423b8739081e 0x1c24081b1000e) (w 0x252412c85f28363 0x108c34d827f0716 0x103c23f81650842 0x238409841eb8e72)) (q (w 0x46c39c856103d6 0x1192098c40f02ca 0x4c420f88ef088a 0x7ac05386cf0cea) (w 0x15840d881650236 0x4c60038739081e 0x1bc0d8c0c90121 0x9f4448807901fe)))))))) (q (q (q (q (q (q (q (w 0x103c2b0842104aa 0x1084211844b047e 0x7b6207856100f2 0x10c414f81931319) (w 0x95420780cd08fe 0x8fe39c82158146 0x224403c800703da 0x1ce4098840f04aa)) (q (w 0x59411f87c683db 0x95403c889103da 0x4c6003840f0262 0x205c1fa83fd1289) (w 0xb8c13c88c702c6 0x12042f641ed8b3a 0xad623f83c4847f 0x1ce412c85f3047e))) (q (q (w 0x10c423f89ae847f 0x8fc27a827d0642 0x108422f81ed10a2 0x103c39c84230896) (w 0x1674463423f8ac2 0x664328858c856f 0x10c401a803b0372 0x9c415b881707ee)) (q (w 0x9c608d873904ae 0x130c0cc86550ccd 0x150421883fd0076 0x9f42d18321102e) (w 0x214411f827109ea 0x108c225842108be 0x8fe2b0840f0e72 0x17b40a581850b8d)))) (q (q (q (w 0x61627987730e62 0x8140c28125142d 0x95c16882ed0452 0x9e40db81bb0a7a) (w 0x40b1801f04fe 0x112c22f81ed047e 0x1ce42b084210846 0x48a092c40f10a2)) (q (w 0x10742d784f107be 0x1ce413a82730a72 0x117c39c812282c7 0x58c20f88c7030b) (w 0x16742b0827504e6 0x174a0b1c125081e 0x16c20f6c57d068a 0x47c03f420584ee))) (q (q (w 0x6d40278431041e 0x82440889ef04c2 0x9ec16d82ed0c6a 0x17942fb85f1040a) (w 0xf8439c85e90c4e 0x6641dc83d707be 0x1ce436786570cbe 0x58c27a80a30152)) (q (w 0x49420e8561081e 0x83e05488168413 0xe842a085890b19 0x130c0cc864f0ca2) (w 0x10c401a803b0372 0x1ce410783f707fa 0x1f420784f50152 0x82408d82770f42))))) (q (q (q (q (w 0x15842078163083a 0x1f60038131024a 0x82639c86cf0569 0x9041ad812106c5) (w 0x81c09e812e847f 0x162429980ed045a 0xe40dc81530a82 0x10c401b803f073e)) (q (w 0xf1430b86130196 0x1ce42e484f50e72 0x11142b0840f09ea 0x82411f847f08be) (w 0x117c0c2815f04ee 0x13d403e841f088a 0x158409280a302c6 0x103c0988851000e))) (q (q (w 0x46c09181ea80fb 0x1f40b284db11c2 0x1c39c840f0ac2 0x324456407d8262) (w 0x9f422f83210862 0x214421084230896 0x22442b084f500f2 0x1722076c40f04aa)) (q (w 0x854076412388fe 0x1e409880070e72 0x1f420782551122 0x207c103881a81db) (w 0xbb42f886350316 0x1f1c13d80a305b6 0x13d444880ed02ca 0x4c403e825500f2)))) (q (q (q (w 0x1e639c840f0ac2 0x1c3c39b869f0ff5 0x21ec50386f880fb 0x1f603e83310926) (w 0x119408681370902 0x1ce431f867308b2 0xafc15981b70312 0x9c00f80210c72)) (q (w 0x193c0cc801b0006 0x94c39c86610c76 0x108421183dd0896 0x3b623f840f0ac2) (w 0x1c6c39588ed0e05 0x34c348410d8eee 0x1e40768006824b 0xa5c24081ee81db))) (q (q (w 0x242076c0ed000e 0x23e2072c0e5018e 0x63c11a88bf10a6 0x844f781b70376) (w 0x3942f98027003e 0xf144f3862b026e 0x1ce423f83dd0cc2 0x1c22580ed09ea)) (q (w 0x103c2b084210846 0x4c600088168043 0x4f60cc86550c41 0x10c401a803b13e2) (w 0x440b800107ee 0x1bec1a2880e82bf 0x1c3a0b1c70d0df2 0x7c40b182630fbe)))))) (q (q (q (q (q (w 0x1c8a0b1c5550aa6 0x1f40b1870b04c6 0x9c00f81b70312 0x1ce407285f30036) (w 0xf144f3848108ee 0xf740af802108b2 0x13d4211844b0842 0x1c03c856101da)) (q (w 0x1c23f840f0e72 0x10c41cf89d48043 0x248c08d80cb1302 0x188432c80a1014a) (w 0x103c330863d13ce 0x1f423081d080fb 0x111423f82970482 0x34c340407d8e72))) (q (q (w 0x7e40aa88a101a2 0x15d4131895310de 0x1c2c3c087230f1e 0x57c4cd40ed8eb6) (w 0x205a0b1c47b08fe 0x59623d847f004a 0xa5c0c2c2410366 0x103c03e841f0e72)) (q (w 0x164c0f6407d8ac2 0x66638686f90df6 0x1c3c36688e90e6d 0x7c40cc8571139a) (w 0x27c23b80ed00fa 0x57408d407d8eb6 0x23450a895301db 0x1ce40e984f50efa)))) (q (q (q (w 0x120403e41b3813e 0x860108079000e 0x1c3437d85dd0331 0x10c40c9894c80fb) (w 0x103c066847f0ae6 0x58c12e80e483a7 0x64414b81d281cb 0x108c1ee844b0ae6)) (q (w 0x7ae20785610842 0x1964001890504c1 0x57c4f3863d01ca 0x11fc21881eb01d2) (w 0x116422580cd0902 0x1584210842307ba 0x14844064003881e 0x22da072c8150af6))) (q (q (w 0x39439740e98192 0x15c43dc87b70d9a 0x7c0db40e58eb6 0x7e4aa85f3004e) (w 0x25fa001c7390005 0x1ce4120896f13c2 0x7ae012898c836f 0x15cc0748191036d)) (q (w 0x52c14841b7864a 0x7c437187790e6e 0x85623f881683df 0x1d6c0a5885b06dd) (w 0x1f2c184890d045b 0x8d60f7857103e2 0xd0414585531181 0x1b6439586690612))))) (q (q (q (q (w 0x8d43ad85710ede 0x12040db864703de 0x1f9c23b8003013e 0x8d601b89f0836f) (w 0x8d421842718322 0x186c2f480cf0322 0x60e2878182846b 0x1e4139c1b70041)) (q (w 0x7bc3864275800e 0xad63ad834083df 0x1a5a0efc75b03bd 0x1d6c38042b78eb6) (w 0xaee3ad85d68573 0xbfa15ec75b0605 0x1d6c40942bf8eb6 0xb0e3ad88328583))) (q (q (w 0x179a16ac75b10b9 0x1d6c28942db8eb6 0xbfe3ad87f085eb 0x2052181c75b1151) (w 0x1d6c44c43318eb6 0xd063ad88a0867b 0x3a1abc75b0fd1 0x1d6c0ee400f8eb6)) (q (w 0x7de3ad81f683bb 0x5a009c75b0025 0x1d6c06040178eb6 0xd663ad885a8183) (w 0x233a1a3c75b068d 0x1d6c49943618eb6 0xee63ad88728743 0x1f521ddc75b12c9)))) (q (q (q (w 0x1d6c3dd43bd8eb6 0xf063ad85d8877f 0x20821f2c75b1059 0x18742c644258eb6) (w 0x224413889d504b6 0x103c11a81eb0cb2 0x167413a4235804a 0x23f40554271835e)) (q (w 0x7a445c442b92aa 0x18b417981cd11d6 0x98432c865f0c86 0x73639c89a50862) (w 0x1c82092c0d10249 0x27c20d9c7090366 0xee218803b006a 0x3ee07d8101025d))) (q (q (w 0xb742f782070b62 0x18840f1860d0156 0xfc4f881b90c32 0x32c21880370072) (w 0x1fa01cc0050236 0x17ac16e88e3046e 0x47c09589a5140a 0x16c203fc7390116)) (q (w 0xdf42a08589039a 0x984050808d0cb2 0xe403f843103d6 0x5941eb83df07c2) (w 0x107401281b308fe 0x1c39c8561081e 0xe60d780790042 0x18ec30f83f70075))))))) (q (q (q (q (q (q (w 0x2ac0d986070c16 0xee39c80050002 0x98c3e8892f0d3d 0x14c203fc70f0d66) (w 0x47e295838d045e 0x1ce42f689a513bd 0x7401189ee8257 0x17b42e486290256)) (q (w 0x117c01d848108fe 0xe420f8463088a 0x1e42b0840f0042 0xe60d780070e72) (w 0x8b41b9821f0585 0x4ae2ea85df0296 0x1ce440b412f8bbe 0x11ec0e6c47f004a))) (q (q (w 0x20620f5c1af000e 0x16bc10fc2530aea 0x13dc38484f50efa 0x28411a422f89e2) (w 0x10c423f87391192 0x7ac1ef83d7019a 0x107400381b7045e 0x6bc03c809f0072)) (q (w 0x14b20f5c40f0ac2 0xcbc2cf86350472 0x8d604680e90a82 0x25ba11bc5891199) (w 0x8d405542398472 0x62c11b86350472 0x54c345842b12be 0x117c2e488350c12)))) (q (q (q (w 0x120423f81b708c6 0x7ac20f873900f2 0x1c2b0840f0072 0x149c3604039835e) (w 0x54e129857508c6 0x13d43be87890e62 0x7ac20f80390e12 0x6bc03c8561081e)) (q (w 0x1fc396403984e2 0x17ac0a6811a80ff 0xf6c475858d0c3a 0x1ce403c8561081e) (w 0x5941ef82dd035e 0x2840d780070e72 0x103c231841f014a 0xc1c46f41b78ac2))) (q (q (w 0x8d639286c503d7 0x8e60a0814b0d79 0x7ae38d81eb0d79 0x8e4095c3590255) (w 0x8d40f5837d8bbe 0xac403f8575121e 0xdcc2aa886a83d7 0x177c2be834503da)) (q (w 0x1be437d87f30e1a 0x6dc24081eb0e06 0x6bc003847700f2 0x6de01c84b5013e) (w 0x484096807700e9 0xa8421883d707c2 0x1c20780cd02c6 0x1e439c88fd12fe))))) (q (q (q (q (w 0x64c4aa853b035e 0x23f44bf8463083e 0x6dc0c989550a76 0x1ce403c8561081e) (w 0x8ba01cc039035e 0x13d43be873102a6 0x158420780390e12 0x9cc04f81af00f2)) (q (w 0xe60d78079000e 0xe4207888100fd 0x1cd40d780790df6 0x6bc003848104e2) (w 0x7c0c9826080ef 0x10c42e483c50cb6 0x117c0af80cd08fe 0x1cc413887350842))) (q (q (w 0x158401c844b0846 0x1ce4003807900ee 0x1af200fc40f035e 0x15d4131887f0a4e) (w 0x1e43b787030e36 0x1de01c801f035e 0x2ec057891d0d61 0x1fe0f58147016e)) (q (w 0x51c1dc800d1139 0x1fc37c870d0d5e 0x1dc210887f08b2 0x11dc03c8561081e) (w 0xe400f81af000e 0x6c409480e880ef 0x24144a6407f84ba 0x1e4003840f02be)))) (q (q (q (w 0xdf2090c1af0e72 0x1dcc3c686c1016e 0x11fc218807f0242 0x24242ba890f019a) (w 0x112c211801f08ee 0x116443f81af000e 0x158403b842108be 0x1e43238039081e)) (q (w 0xc010401f835e 0x6bc03c8007003e 0x15d429340038072 0x1c2408002803f) (w 0xf7c0b24003835e 0xba40d9841f0b62 0x158420780a508c6 0x6bc39c8079000e))) (q (q (w 0x32c4d240218006 0x22bc38d40398e72 0x61400340778ede 0x6bc001841f0e72) (w 0x199a03fc561081e 0x5342a081b50972 0xb5c17385a3117e 0x1724330861d047e)) (q (w 0x2694046843107ee 0x1e42b0840f12fe 0x1c22280030e72 0x261c090c45f035e) (w 0x1fc222845f0076 0x1e40038561081e 0x860108003035e 0x13d43be821f118d)))))) (q (w 0x158420780210e12 0x27c0d7827100f2 0x8443a80028043 0x15cc07489ce8077) (w 0x103c20f8025064a 0xc39c80790ac2 0x1fe01d8021035e 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,3837373175128784371753),(3,6198574434810541547561),(4,117659959222405),(7,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(15,1031430429688086685),(16,309516445582395723725683367957),(22,77380587534779238151790760),(24,108312969494662),(28,3209967671400791711748),(29,309516445582395723724810854421),(33,13825794191),(34,74357424264358147099312296),(36,1107994922022486151),(37,411041433000469680566739591250),(43,62871559003799854209179781),(53,8032096677768601368518669711515684),(55,2353007127724150075320391033733124),(57,15053110685878018875453),(58,141570757892725433503970415326413419757572),(59,8264988121267560022070),(60,6198574430962116370473),(62,76472749255711228795732020),(63,309516445582418242825412222997),(65,53199193175658590463164552),(92,81919253839900),(96,7859128224801036189853),(97,959366238378991749),(107,14610298722576975142956),(114,631425892895669318738854592576),(115,8265132243051229446196),(116,47832917008403),(118,6087893966519657635847),(125,2287671000661649170446),(126,563013732344234035),(129,37783211994021603777634342),(130,28413151353713248478396437),(132,76773910655343426886090804),(133,21103401202440462021043841292199944210),(134,8264880003534784217140),(135,7121258459652959666300),(138,544759510679549847462585974924),(141,3837314625581896466439),(143,906210193905181372408134221865),(144,1393940871913730840701906957454464998323568644),(145,980486293957021771605970952258),(146,123157584470148),(149,5192928275965131749456557758480532),(151,631417430304120931010506670228),(152,262473514794756239832709087239),(158,1319609671501783044),(162,9445602263833278390417),(167,10847144907794660253702),(168,15089697890763104739346),(179,35062686146509021791985669),(181,4280099517803394138117),(182,10773348923201055662084),(183,9408979012007419617453),(193,76473302878739515617616004),(195,1026919682631049348),(202,463926292795170823),(204,633901772863370411977147334708),(205,10847144912193109417990),(214,1035923583082487942),(216,26297162090371741957390355),(230,262473514979277729813116788757),(231,144297005566899307684722681585186231418901),(232,307041170114344756276019724316),(233,144295509982560145972425429766382654136326),(234,69825297096763),(238,633901773084789917900367741088),(239,102266259734690),(242,1382804110941530512587899683829794320622682133),(243,1148557008100139191),(246,9445881521098123124919),(247,9372085481522493653044),(248,141304223744064),(251,633901773675207329297907171490),(252,1098977826827509908),(253,125355601207437),(254,140213118500505720982149428001397092171780),(258,37783211994021603173507093),(260,2150170653798582344836374688079878),(261,468430992873758767),(263,17614299407965400106087485633599021077),(266,2150183034710243162629052733865988),(267,135252682399907),(272,1107986125795221654),(273,131407076245678),(278,633902377437019264621860896916),(283,4612208489865736052791),(284,12953329692),(286,68723839320109),(304,1468229558850871302),(307,125906229469331),(312,9334520930639700205609),(314,50779459684774047973548073),(316,32988905898004),(321,109961162686516),(323,103366241058964),(328,77380587377131808972079252),(331,58830851940393),(332,35738154827823),(333,9297726534876679028764),(338,104465886920854),(342,99517413433477),(346,1148524020670759074),(347,5192928284428129117191315299475606),(348,77078355922228152618000549),(349,1040435979809554582),(350,1139514621251829917),(351,851279847053607069),(352,76171329691790631067287748),(353,869298644079460514),(358,9445881518899099820187),(362,869298643609600157),(365,77078356084364336608592032),(366,4612208495363965280285),(378,105015844151461),(379,16913277052),(383,1148522920622260386),(385,1139516821281816738),(397,1135011022027219100),(400,86811188807868163272391820441345203007983935327272964),(405,4612235521359440683085),(408,1139514621721690274),(409,8523595835),(411,15100969012),(412,8523538487),(414,77380661434328480908484770),(416,9408663735841026490518),(419,9408978994412750389408),(422,633902378470275642222282490038),(423,628947897897755379059177734292),(425,105560297766953),(427,9408663734191759048854),(428,631417429234200762587020525716),(432,77380661294713593589498018),(434,9445602261084499468448),(436,4612176960270029594628),(445,9334903781686459678748),(447,887298196832829572),(448,896305396087570564),(449,981902380739747986),(450,124804368744580),(456,8560320698775009566884),(459,8560320698775009263749),(460,954875284611965060),(464,77378373745324965554774164),(465,9408884439714182586569),(470,963883583378350214),(473,74357719605944501929582758),(476,9408852893623184015517),(477,633901773896676362166604251298),(478,869296994543542434),(479,981897982156251301),(480,631424986976139917556459077794),(481,468412298760101893),(482,15053020595190753755202),(484,923326993851793540),(486,932334193106534532),(488,986377388634980484),(489,224307217989731),(493,563007133730840624),(498,1040433780048076967),(501,1067469673342738564),(512,1153061706366836926),(520,6328078753869232509845562166845425766568632177058751040241668),(521,9445872512250003554485),(524,139654017433774),(530,77076031587433920668647574),(538,122608969900183),(549,522469789684899860),(555,9408852908469007302810),(566,5192923331761572794916313897599148),(572,8275537592843072004576358370549826),(578,9445881518349948297423),(598,1062977070777794724),(601,67624126308374),(608,463926292258414633),(614,1071984270166769830),(616,32989040254996),(619,522476937315917860),(621,563007134804648013),(623,126457260343401),(634,63778855731250),(636,138554371571884),(637,631419243840446821342454792354),(638,1148555905367113890),(643,9445881510650816422063),(646,76473561146694288360972484),(648,130307430383788),(654,9335097462319832473764),(655,31435871794148946349441060),(658,139654017376430),(665,262470492037476332793191841836),(671,47833453846550),(687,4362461201),(689,9334921796642577686697),(690,563007134804508732),(694,382841706011574301),(697,47833118335014),(707,563013732344258651),(712,119861063303372),(716,563017031415767085),(717,887272904441110610),(722,37782953708079925550268453),(732,9335097462319832539309),(734,633901773896568258181280800916),(736,1153060604975915181),(739,69827377872958),(740,119688268305299409180672066),(754,1751936540138848260),(756,1769950938648330244),(757,1787965337157812228),(759,1751958533056086060),(760,1823994134176776196),(761,1842008532686258180),(762,563013731270271035),(765,3252489),(766,3350793),(768,3350797),(770,139103053611036),(772,3252501),(774,3318037),(775,3350805),(785,9335065917328211706016),(786,144296839210555928168030771995941166981159),(788,3252519),(790,3350823),(791,9372085499664435429404),(792,12396576851988689854505),(793,1783483730447679532),(794,1819512527466643500),(795,1842030525603495980),(797,14352044320389790793794),(803,1474612),(804,3350845),(806,756685010740740136),(813,3252551),(814,3318087),(816,14942340130748496445506),(817,1026900988382969956),(818,14610298737421724516418),(820,1148557008569901229),(821,109960961769604),(827,954843394345042004),(829,15053110685878018850874),(830,7084108205846258155548),(831,864771401797632064),(832,1134987379439861884),(833,1143994578694602878),(836,963850593599782998),(838,819735405523927094),(839,1035908187637710950),(840,123155101302916),(841,810728206269186100),(842,657604719426961424),(847,864791743903596608),(858,4949474988140540958171541778694204),(871,15089819494550180372486),(875,122601385639958),(885,47833118335029),(888,125355600715816),(898,125356406022196),(904,1491011),(915,1026915284316102793),(921,981897982156210240),(924,67),(926,47832917008434),(927,77077581330140232613699719),(928,47833118335026),(930,68727664844860),(931,8560329705973257527462),(932,8560329705973257527465),(933,139100503318685),(934,77380587633871626241147053),(936,1843286),(945,981901280825409620),(948,981902380337037398),(949,9372080997165997981781),(954,213),(959,1026940575633997924),(965,869298644079460476),(968,35738154885149),(969,126456051867702),(970,1107989974220185750),(971,846776247090651269),(972,69827377741886),(973,69827377684535),(974,51682885672982),(975,6383316631413488566420),(976,68725584339004),(977,69825297276990),(978,69823140833611887920095368),(979,69824827285557),(980,51682885394454),(981,47832917008437),(982,50583374045204),(983,69827377725500),(984,1031427680908943508),(985,47834460635191),(986,9408979022452780179644),(987,9408979022453115945148),(988,1148557007965921461),(990,15034032212),(991,1835092),(992,84),(993,86),(994,69827377872990),(995,30240126828564),(996,572017632124526614),(997,1572928),(998,2080894),(999,9445881522748867313852),(1001,1112523260997050516),(1003,77075773310486788989911072),(1004,1277980),(1005,846776247359185044),(1008,1148522370866495638),(1009,855784545856962695),(1010,108307734503444),(1011,2064508),(1013,9445872513898734067869),(1015,855784546259771542),(1017,98966851551284),(1018,10805813312),(1019,127554691555464),(1021,1148518522240155798),(1022,69825901346878),(1023,9445872513899069612189),(1024,8560158544446727987336),(1025,215421516141055859897210675204),(1026,9408978988365301334044),(1027,1153060605781213341),(1028,563013729055580196),(1029,869298093920936096),(1030,9408979023553500029150),(1031,9445881522749001416894),(1032,17614380458364770611592071022116913156),(1035,262473514794756239832709087236),(1038,75566866777478066511241399),(1041,1010197459362776192571587182654),(1042,562985691106377760),(1043,9335097462319832506541),(1044,69823350874141),(1045,1098981675453816996),(1047,9003042535651304448173),(1048,6752183940747769995358),(1050,14942340133497879494722),(1052,9445881522749001547966),(1053,62870636653085369849487502),(1054,563013731270230067),(1055,4612208482717434028061),(1056,671100122327326802),(1057,9003056068993060806820),(1058,69827176357953),(1059,35738288914449),(1060,562997787881807901),(1061,563013732344012859),(1062,139653278580841),(1063,1783483730917580844),(1064,562996688168853533),(1066,139650863194285),(1067,57179973738535),(1068,4612154448318535573557),(1071,495453140528439334),(1072,572025877857533981),(1073,15302459497),(1074,99515734925349),(1075,51682885673015),(1076,8781695141208258961583),(1077,74357424264358147099336872),(1078,6715371517392502562856),(1079,1031423832416747653),(1080,103366241058973),(1082,68723839262749),(1083,1040435979809603759),(1084,69827377684542),(1085,1148524020133937318),(1086,9076843046387409870919),(1087,562997787881611284),(1088,562996688168656916),(1089,69827377815646),(1090,69824827531286),(1091,124807187701924),(1092,8449478080004202143892),(1093,124806717800596),(1094,8781690634858913120422),(1095,9445809432165856174240),(1096,391858251249369095),(1097,105011884302423),(1098,1040432131183132807),(1099,1108016912255041711),(1101,1040435979809628310),(1103,9445602261084432236694),(1105,35062686146509020650971141),(1106,69827377684545),(1107,1148524020133961878),(1109,1098981675319574661),(1110,30225949706249592599789572),(1112,564567155771003225575670390932),(1113,1135007169977704471),(1114,4612172464368527310884),(1117,131398619496496),(1119,14905446628855839596585),(1121,74357498236005667501957255),(1123,138546250604604),(1125,68727262240860),(1128,1139516820879220884),(1129,563013731270221853),(1130,69827176046639),(1133,9408979022453853921468),(1134,35062833733974056664997893),(1135,1098981675453816980),(1136,522476387627212836),(1138,30239858483222),(1139,4501528025423478759483),(1145,1567320846287626268),(1147,35062686146509021792321613),(1149,631425591586592153365460287678),(1150,468396903785209861),(1151,77078356151936474907336882),(1153,1148518522441482390),(1157,77078245480477032680317118),(1158,134153036538019),(1160,4612235521360849805365),(1161,1098981675319574685),(1162,76472859994752709356159124),(1163,9408979019154983493822),(1164,73753035317174659844440212),(1165,83019436843093),(1167,81919790997589),(1168,9076667379610442629270),(1170,959370086871089300),(1171,131407076384942),(1172,1044935730206638215),(1173,77077138437119287250354216),(1174,1031424932129906845),(1176,4612208486566060204064),(1178,35737819152401),(1179,1040432131183288470),(1180,1139540463197888669),(1181,990898033041580186),(1182,14647165178680061501444),(1183,761196308023378065),(1184,4949482416688578056024804088381572),(1185,9003056070092773687460),(1187,4612208471721847963684),(1189,1148524020133838998),(1190,262474119257666047147430658054),(1191,117110136520868),(1192,1031423832416878740),(1193,1031424932129833108),(1194,47832447107091),(1195,1031424932129874068),(1196,1031427681311695017),(1197,1040435979809603750),(1198,47834460635158),(1200,1040457421293019305),(1201,1008928926910300366),(1203,4612235521359775965229),(1205,67707742059733873471946897),(1206,4612208486565254938669),(1208,125906229543045),(1209,103908211351581),(1210,47832447205414),(1211,1031430430090764457),(1212,40878466961410820634091620507504132230),(1213,824251651279978631),(1214,67707742059738821945376916),(1215,19949194611137382822494212),(1217,1835221),(1218,9408879915220948369577),(1219,468410098126069765),(1220,4612235521359776063533),(1223,1044935730676441223),(1224,262463237744553761983627837444),(1225,9076870067985376010409),(1227,247607956756593339174915981316),(1230,1044931881915957381),(1231,8781690621112601616550),(1232,8744747577974843482260),(1233,19275834343267866352692088810019897350),(1234,19949194611138482535448580),(1236,47832447229990),(1237,1139511323186725012),(1238,572008833883758630),(1240,1107989974220185766),(1241,98412129689655),(1242,4280113054993776877613),(1243,76169005104756330836492342),(1244,68917073743765065298149500),(1246,15089756444154457636868),(1249,21104009714348093806178778924079104028),(1250,99516809379901),(1253,105009199374389),(1254,1139516820744732726),(1256,105007722790929),(1258,98531291680769657035685929),(1263,17614339972785212019921104479910543366),(1264,292768063861006357),(1267,307041169708493860410606764060),(1271,727940178934492589958258294790),(1273,117571947095157761389420610),(1276,77075773324009688204820582),(1277,563013732343971899),(1283,66498041341771702936240182),(1285,1008906378398064725),(1290,163425616602537183589726994436),(1292,454899300049461268),(1294,564567155512712779746717704340)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2450659,get4 s2450659 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2450659 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc09081910ae5 0x261c03f803b0042 0x8600182970006 0x112c21187390429) (w 0x84210845f000e 0xee0d7840f0ac2 0x158401083c30845 0xe01d840f0006)) (q (w 0x94c2ba82d11225 0x13d43be88c70d82 0x158420780030e12 0x8443f827100f2) (w 0xe0d78275035e 0x10c2010c87b0d19 0x16c201ac1b9006a 0xee28088b510ca))) (q (q (w 0x3ec218820713a9 0x17ac03681950196 0x1b633285330cb6 0x126408d8a150a81) (w 0x1fe2268587093e 0x58424f806d0b61 0x234c33285eb0236 0x1ce403c807f08fe)) (q (w 0x29405081af000e 0x103c20f800309b6 0xbca036c56111a6 0x147c299407f936a) (w 0x189428f40fb8c4a 0xfdc07d894c8243 0x142408d89a50862 0x16b42d88589093e)))) (q (q (q (w 0x1ce403c80070f42 0x107c1c584db035e 0x3ee0018561081e 0x12442a0858900fd) (w 0x2ac002808d129a 0xe430486490862 0xe639c8665078a 0x46c2a0808d12fd)) (q (w 0x11342c3849f0932 0x11fc01c41298e72 0x1c03c80fb0252 0xe2c26d806d035e) (w 0xc2b0840f083e 0x159400140398f5a 0x2532036c039083a 0x22c218812d87ee))) (q (q (w 0x111439c840f000a 0x1284248845f000e 0x6bc01c841d0b4e 0x18ea0a3c0030ac2) (w 0x51c055860708fe 0x158403685a711ba 0x117c00384450e72 0x6bc03c800308c6)) (q (w 0x8342e3406d8072 0x161446a81b50422 0x59c24889ee828f 0x2ac000801d0046) (w 0x97c09086348003 0x128c2cf85090a82 0x146442f401d8922 0x239c4fd4121831e))))) (q (q (q (q (w 0x127c09085330b12 0x2534248801d02c2 0x1ce433080c70862 0x1c23f8005088a) (w 0x103c036842308be 0xc2b081af0072 0x2754318811e8243 0x46c065849f0862)) (q (w 0x17ac345866d032a 0x1994330863b0cb6 0xc1c58739081e 0x1c222812108fe) (w 0x103c036842308be 0x47e2b081af0072 0x10c42d5849f0039 0x150412f808f00fe))) (q (q (w 0x90c0da407f8922 0x51c4f7819b009e 0x10c40478541093a 0x1614002807f129a) (w 0x54203fc7390cc2 0x127c2a085ab0566 0x1fc2f9811b093a 0x11e431685fd0c92)) (q (w 0xe2c08f847d0b0a 0x118c22f806d0846 0x15842078039088a 0x6bc39c8079000e) (w 0x57447040398006 0x1b605b8307050e 0x1b436084631195 0x158401c87090e62)))) (q (q (q (w 0xe600181af00f2 0x22fc2af804f0371 0x199433085330bf6 0xfdc027c94d0c4a) (w 0x1ce4002808b0862 0xfdc0c6803480ff 0x183431d85ef117e 0x1ce4055897f0c0e)) (q (w 0xe2c173812900fe 0x1eb420f85f501f6 0x1e40038561081e 0xd60d7800309b6) (w 0xafc03fc8970781 0xa3414385450622 0x1af42be8263016e 0x1b6438187790e36))) (q (q (w 0x212c39c804e811f 0x253400e8161093e 0x1ce433080c70862 0x103c23f8005088a) (w 0x6bc26d80070ac2 0xc1c58039006a 0x275442588be809f 0x65408d8431093e)) (q (w 0x198432d85eb0196 0xe2c027847f0cca 0x136c39c8561081e 0xe401a84450006) (w 0x1282027c1af000e 0x2534248801d0b4a 0x23421883f70cc2 0x7622280050116)))))) (q (q (q (q (q (w 0x48c30486290001 0x103c0278423003a 0x136c39c80790ac2 0x1c01c80350006) (w 0x8343194001835e 0x20442f589e1036a 0x29424f85090236 0x21fc20f85b10142)) (q (w 0x423182e911a6 0xc39c8561081e 0x21c436040018072 0x231c0ae846305a2) (w 0x438488e11196 0xc0d780790ac2 0x11ec4a640018b3a 0x144aa8193003b))) (q (q (w 0xc00084db0e72 0xd60d7800707ee 0xa840b080d70371 0x64408d803704b6) (w 0x2ac4bf86091122 0xe2c4018431006a 0x15842078421083e 0x40d7873900f2)) (q (w 0xcbc29940358006 0x10c40c9812c806f 0x103c00280c912aa 0xc00084db0e72) (w 0xe60d78007088a 0x46c027c5eb0245 0x6bc0038739081e 0xc1c580350072)))) (q (q (q (w 0x1c39c804e81af 0xe2c01a8039035e 0xcd401b404f8006 0x64421882a107ee) (w 0x35c0b0804f019e 0x426d8739081e 0x1c01a84450006 0xdc39e404f835e)) (q (w 0xc00084db0e72 0x25fc47e818b08fe 0x129408d85090a7a 0x111439c8079094e) (w 0xd401c81af000e 0x4207804f0846 0x181a06bc5610006 0x200c055843113e6))) (q (q (w 0x13c21180d70046 0x103c01a84450072 0x1ce403c80070ac2 0xc00084db035e) (w 0xd6408806a8047 0x17ac24c8509046e 0x17ac01a40398e72 0xbc42d740358e72)) (q (w 0xb7425180350a6a 0x199201ac11b0072 0x1c26d849f0b0e 0x29401a87390bd6) (w 0x118c20f88810142 0x103c2b081af0046 0x16c201cc0010006 0x40a027c56108c6))))) (q (q (q (q (w 0x4040838075040e 0xe41fa83ff009e 0x1ce42f586330316 0x127411b8161000e) (w 0x2840528035093e 0x103c20f81af1102 0xc000802308c6 0x3f444840398ac2)) (q (w 0x29401a849f0072 0x118c440841f0142 0x42b0840f0046 0x27c4e240018006) (w 0x1b0423188810b5e 0x1cc4470815d00da 0x427884f70e12 0x6bc03c8561081e))) (q (q (w 0x14f43a040238006 0x8c14b8000806b 0xa6c4e6807c8003 0x27c05084810cfa) (w 0x1e42b0840f0842 0x40d7800708ee 0x1c8c28387848047 0x1c2a01cc9cd021e)) (q (w 0x4242ef80390332 0x26ac3874039821a 0x57401c86fb0e6a 0x19942f5811b032a) (w 0x11dc39c847f08f6 0xe2c1c480230902 0xc0d78079000e 0x1584210809f0002)))) (q (q (q (w 0x1584207841f081e 0x64c1fb801c8047 0x1406489550862 0x1992002c739081e) (w 0xe2439c847f08f6 0x81c23d8036803b 0xa840b083f713aa 0x64408d81950862)) (q (w 0x7432d85eb019e 0xe2439c838b000a 0xc2078561083e 0x6bc0038023000b) (w 0x8e073872a803b 0xb201cc07d0e15 0x1c3c39b81f1067a 0xe44dc86cd0e6a))) (q (q (w 0x7422c84770046 0x1e400184970002 0x1c24081af000e 0x125c4dc402d835e) (w 0x7422c80230006 0xcdc0d780790002 0x400e84590046 0x7f201cc1af00f2)) (q (w 0x13040ca88f702ce 0x1ce42b0840f0922 0x39439b404f8006 0x8c01c86fb0e6a) (w 0x1164000847700f2 0x74222802d009e 0x1c24081af000e 0x2684288401d835e))))))) (q (q (q (q (q (q (w 0xb608b85bf07e2 0x32c218824113a9 0x43f34039832a 0xf0444b8330809f) (w 0x15f42c981f90516 0x1c6c36c877904c6 0xe42f5406b8ae2 0xe2c21088050142)) (q (w 0xe2423f86650cb6 0x1584207801d083e 0x1ce4003847b0006 0x5541b04039835e) (w 0xe413181f9051a 0x27c00384770bb6 0x6bc20785610842 0x3b42f540398ae2))) (q (q (w 0x18bc13180a1051a 0x199403580390e4a 0x1ce42b8847f08f6 0x108404f800708ee) (w 0x6bc20f83890716 0x13c0018561081e 0x12040d780790c8e 0x1a0201cc1af000e)) (q (w 0x34c3eb406d81a2 0x1af434881370482 0x98c3a580af0176 0x1d638d877900d6) (w 0x1fea03ec4410e29 0x5540ab828d01b2 0x15c42ed816f06c2 0x1f43e680a184c6)))) (q (q (q (w 0x116400e804f00ea 0x6bc00384770072 0x12040d780790c8e 0x23da01cc1af000e) (w 0x158420789e7006a 0x7400080030e72 0x6bc00384450072 0x164c2b8802c806b)) (q (w 0x14003402d862a 0x74a002c039035e 0x15cc01a819108c2 0xe400e873908fe) (w 0x6bc0038005088a 0x7740a58772800b 0x1e341a986df0bba 0x1e43848003092e))) (q (q (w 0x40028789035e 0x60d780070902 0x1b1c3778359025d 0x1612a88908007) (w 0x11043af40078d9e 0x52c4208002803b 0x42b0840f0dde 0x27c2b0803a8007)) (q (w 0x52c370812a806b 0x27c01a87770bbe 0xdd418282b4806b 0xad41b7403986e6) (w 0xe4123824b0586 0xd601a87ac8073 0x158428082051169 0x1bfa027c7030f5a))))) (q (q (q (q (w 0x140445a85b104ee 0x1eb402785610882 0x1f3423b80350fce 0x13e2208728806b) (w 0x246201ac0350f95 0x222435e40758aea 0x92c15a40798ede 0xa067c36f06ea)) (q (w 0xf6c456400388ee 0x272c16883710452 0x954002896d1346 0x1bbc2ef83b90dce) (w 0x29c05186ad0282 0x107c01280030dca 0x1b1c37b86f50842 0xd40008561081e))) (q (q (w 0x254436d40038e72 0x4aa06bc15902aa 0x1ad2072c5df0296 0x222c168841f070e) (w 0x1ddc0bc85750f62 0x3942b0840f0ede 0x39623b809f01ae 0x1fcc073c0a70471)) (q (w 0x3ee3d5871a81db 0xdac2ef831d068a 0x8a42d882d1019e 0x103c20f81cf06d2) (w 0x11ec23f80a90ac2 0x3b432387390fce 0xe001803501ca 0x4436c84410cd5)))) (q (q (q (w 0xc01ac015001a 0x222c16886b48007 0x3960bc85750f62 0x82001c0030f99) (w 0x564006801102ae 0xc3d64021802a 0x9941de40038f96 0x2434143828b0572)) (q (w 0x193207ec5710612 0x1bb2080c00f002e 0x41e37781038882 0xef41b941098002) (w 0xc3417e810d856a 0xd4087c5dd019e 0x3b604f80fd01da 0x200411184c50385))) (q (q (w 0x173c0eb824b02e2 0x11d41e784130a22 0x33c1f6814b01be 0x3f448688db016e) (w 0x164c2b883090f72 0x3b421040df8bba 0xc2b0840f0212 0xef415a836c81db)) (q (w 0x37c4bb890d0cd2 0x37e2ee85710612 0xdbc08982c90779 0x1b141878471100e) (w 0x1b8c04f81ef014e 0x3f63bc814b03e2 0x7dc4bb859708d9 0x188c12385c1077a)))))) (q (q (q (q (q (w 0xef2089c5710612 0x46e1ba836f067e 0xbf418183bd06c9 0x3f4210411f8236) (w 0x158420780ed0dee 0x237a001c0030002 0xd32076c571067a 0xa2c07ec55304ca)) (q (w 0x16f2090c0ed0ae2 0x24dc11141238b26 0x366247840301b2 0x1f4a001c0030f95) (w 0x103c00341298a86 0x17d44988634800f 0xd8c103835c8257 0xb8c2d8412b8256))) (q (q (w 0x4be37c8723025b 0x39639180e50e39 0x1d740bc84ef00e9 0x14e413d40758f02) (w 0x1b9c01d80e4828f 0xe1c3d6809f0002 0x5362b0840f083e 0x21d430780e90155)) (q (w 0x1a820a8c3c5064a 0xc8c150415380b6 0x25fc303803f0bde 0x18dc1e940ab8156) (w 0x150419184990972 0x2ac04680e912aa 0x262417488030862 0x54422685870f42)))) (q (q (q (w 0x17d40a6808d88fe 0x9413787110006 0x1eb42b0840f083e 0x3a44de84308157) (w 0xf1419280cd0ae6 0x1c8c0a8c47f08f6 0x9438880030156 0x1eb42b0840f083e)) (q (w 0xcac29c87408157 0x39403a815f8ac2 0x107c1c48387013e 0x1b9a03ac561081e) (w 0x2ac03a86f502be 0x1d63d680030002 0x1c7a055c4eb1285 0xff425684bd09d6))) (q (q (w 0x127c107871d07ee 0x14e429a827b02ba 0xb8c27f85ad0f42 0x437386f9025e) (w 0x107c1c384210e22 0x1584207800300ea 0x9ec24f89a281cb 0x95409682e312da)) (q (w 0x107c21080a3000a 0x3940468561081e 0x107c01287110002 0x15842fa840f0842) (w 0x57c097408d8006 0x1d420f808d07be 0x2362b0840f0006 0x18d2072c4b9029d))))) (q (q (q (q (w 0x1c2a097c2d305be 0x1d404687230dd6 0x27c01d40758006 0x107c0e685610f5a) (w 0xee3d68561081e 0xa2c2ba84410ea9 0xf7c2d882d100ee 0x27c149803b0712)) (q (w 0x1584207841f0f5a 0xee23d807504c6 0xb8c24f81470b59 0x1d62b08647025a) (w 0x5b203bc03b0c8d 0x14e44b6827b027a 0x4b417183df0b5a 0x9401d807500ee))) (q (q (w 0x158420787ad083e 0xee3f380030002 0x1aa03ac3150f61 0x554146407780fa) (w 0x54403b408d82b2 0xc23b840f013e 0xe241c587390076 0x1584207841f0f5a)) (q (w 0x15c407e828c825b 0x176c48f80fd82f2 0x1c94373871b0e3a 0x12c209ec3510002) (w 0x1ec407e888b0b6a 0x1afa07ec57102f2 0x176c3ff812112e6 0xd442c980fd0ede)))) (q (q (q (w 0xa32090c571011a 0x4843c181791366 0x27c2b884770212 0x4f4210841f070e) (w 0x11dc2b0840f025a 0x1fa090c03b0006 0x3b203fc5930afa 0x15c4035808d0bb6)) (q (w 0x4843e6891f0526 0x1c6a035c03b08ee 0x1ac32340ed80fa 0xc07686eb00d7) (w 0x4b62ab84ce8243 0xd8c1c482df0a65 0x9142af831f03ca 0x4cc09f86a7108e))) (q (q (w 0x29c35e85610e72 0x22ea09ec47b08fe 0x2674266840b0452 0x51e0d284ed0f4a) (w 0x13bc0bd82290395 0x8241c4876f03ca 0xe6c0a38771073e 0x31406884310d22)) (q (w 0x17c09e897b01c6 0x103c377847b0ea6 0x158404f87390002 0x211c34c413d870e) (w 0x51e09981430292 0x57e00a800d0cd5 0x181435b8123057a 0x51c083897b0882)))))))) (q (q (q (q (q (q (q (w 0x176c407831d0696 0x107c03580a7027a 0x103c2be87ad013e 0xc23b80010ac2) (w 0x1f34090803b0b3a 0xee03f83308007 0xe82016c0750059 0x2dc49d83070bbe)) (q (w 0x1d64be86ee80d7 0x18d203fc92b0dd1 0x20d41ae855f05ce 0x211c353412188be) (w 0x1fd409f8325027b 0x135c4ef41618266 0x1404348815d0066 0xc1c03c8097050e))) (q (q (w 0x2dc01687771276 0x4e409040338d7a 0x166442b853280f3 0x1d0412d8079081a) (w 0x1cac19284b30ae6 0x117c31d866d0066 0xb403a87770012 0x106c35e80b702c2)) (q (w 0x11642b0840f0852 0x1bbc23f8711088a 0x2638d80cd0002 0x17c0bc84ef038d) (w 0x108c1c587530ede 0x15cc0a88189014a 0x2423184610046 0x158420786ef0e36)))) (q (q (q (w 0x1c4400184590002 0x1e416b835c8013 0x5243598699064a 0x118c099814b0286) (w 0x15d40bc80aa8047 0x1164035804e8067 0x65c11e853280f3 0x1d0412d803f129a)) (q (w 0x1e4192895d0ae6 0x1f401180cd088a 0x1c44004847f08be 0x177c01c40238006) (w 0x118c01187d88073 0x86c20040238006 0x67c1f481c30026 0x11dc03b407988ae))) (q (q (w 0x123c029807880ef 0xa14070868d01e2 0x154403b80af0176 0x16dc1808331069a) (w 0x20142ed87b701f2 0x1c8c50385930ae2 0x11dc00086e70d96 0x8c004800308b2)) (q (w 0xb443c886ac80ef 0x15c42ed87b70fd6 0x437a807f0b26 0x1a6203cc00308b2) (w 0x1f2a03fc6b3126a 0xb943c840e18296 0x96c4a681970a66 0x15cc3a08431007e))))) (q (q (q (q (w 0x1fc23080e101e3 0x4cc0a581430292 0x11fc0018445081e 0x1cd203fc711019a) (w 0xb605b806b005a 0xb436187b90d65 0x1d7407e8754805b 0x23dc00d84410732)) (q (w 0xfc29e897f013e 0x1d0407484230862 0xb41a883250ae6 0x106c4f383d507ba) (w 0x1c4422c8561081e 0x1b8401c402d819a 0x118407887cb0f72 0x33403c807f005a))) (q (q (w 0x11fc004802300ee 0x116423b840f0e22 0xd02004c003088a 0x1b640b88177024a) (w 0x20ac189803a8047 0x23c23187770ae2 0x437786d90046 0x98c149800308ee)) (q (w 0x24b450e402d8012 0xfe00081028077 0x1f6a035c0c512b9 0x1de1a582ff057e) (w 0x67415f87970cd5 0x1dc3ca82a701a2 0x57c05b857d04c6 0x2dc0a1844112f6)))) (q (q (q (w 0x1fe0d187fa80f3 0xfc03c84410d6d 0xb4004800308c6 0xfc05082f6807f) (w 0x11dc0018459005a 0xc2c08640098012 0xb62ef80cf05f6 0x48a01fc0090e05)) (q (w 0xfa047c5db057a 0x23a004c009066e 0xeec2a5880d01b2 0x176c2c985d30696) (w 0xc7c299403f8afa 0xd8c1ae82310476 0x11fc35380a185c6 0x1d0c099813f0fea))) (q (q (w 0xcd41768036819f 0xf1400387ab09a2 0x694276812c806f 0xe7c3a98771130a) (w 0x15f406584310736 0x14cc105807a81b3 0x46409380eb00c6 0x96426b809102d2)) (q (w 0x17ac0288369102e 0x10c4348894d0036 0x25ec07180c501a2 0x1d0c1e286010bf6) (w 0x1f8a031c6ef00be 0x18c221407b81a6 0x2d434840638852 0xed44ce4091815a)))))) (q (q (q (q (q (w 0x110c348819d00ae 0x25ac1b580d105aa 0x24403186a7049e 0x364367842300f6) (w 0xf1401b871b068a 0x103c214841b0b92 0x117c06786d90e86 0x437784450012)) (q (w 0x158400184630d7a 0x15943b7405788fe 0xe6c1cf877112c2 0x107436780cb0862) (w 0x43778743081e 0x17ac24f813080c7 0x14e412c80270b56 0x18c211827d04f2))) (q (q (w 0x17241e280370e36 0x1d0c22f8445081e 0xc02b872b05c6 0x15e23f85610012) (w 0x1042010c021068d 0x17ac12c827d05a6 0x18e211838b0922 0x1b6439587f5068d)) (q (w 0x1a9c12281d0816b 0x1c6c35e80b5027e 0xc39c80570eee 0x19c18b8116819f) (w 0x91428a86a70782 0x27c06781d10a56 0x11642b0840f0846 0xf8c2be85930db2)))) (q (q (q (w 0x11fc4f383dd07b2 0xc39c844508ee 0x1ddc38d86bd016a 0xca429940b580ae) (w 0xd8c1ae825703c6 0xb84053856d04f2 0x79c39580cf826e 0x1c6c23f80b508c2)) (q (w 0x24001844508ee 0x2d602b87770e72 0x1d0439587f5021d 0x9543bb86d90d7a) (w 0x17ac23f866481b3 0x108c01380ff0362 0x29c23087c704fa 0x2d4002825501b2))) (q (q (w 0x103c02b87390dde 0xc22280010ac2 0x85c01640578012 0x1c3a05ac3450afa) (w 0x1b2c37386b1005a 0x1ab41dc86e8805b 0x1fd401640d98d8e 0x50c359402d8d62)) (q (w 0x2d43e540e98296 0x4075c02d01b2 0x92c27e40f181d2 0x46c0f683730636) (w 0x1acc07ec5df068a 0x9bc2ce80f10d56 0xb406c84770012 0x3c602b80e90002))))) (q (q (q (q (w 0x79c35986cd007d 0x36407480f10536 0x116423b8001005a 0x282078c0570006) (w 0x274440740a188be 0x15f405086c30bb6 0x524358869908fe 0x111423b81330286)) (q (w 0x1f402b40a18e72 0x21644b08754821b 0x10c41cd839f0eae 0x107410484410196) (w 0x111422f8103081e 0x127c40b41198002 0x9e429c80270b56 0x11fc08c842304fa))) (q (q (w 0x1584207845f05c6 0x15c0788739088a 0x46608680030012 0x176c407834b011d) (w 0x23e2be86c70dea 0x11043ae815f007d 0x108c04f808f12f6 0x46423f89e707ba)) (q (w 0x42b0840f021a 0x1ce4222845908ee 0x2402b80f10142 0x15a047c7d90006) (w 0x11fc06740a181c2 0x282078c739019f 0x2439c8445019e 0x286001808f08c2)))) (q (q (q (w 0x1b2c387810f0e45 0x1b9c0f386e8819f 0x3f439a410d8dea 0x79c02740fd8dc2) (w 0x408680cf01fa 0x3e402b826f08ee 0xc04784630012 0x23c23080f10142)) (q (w 0x15e0048003088a 0x1c44222847f006d 0x15c001845f0526 0x3942a040378012) (w 0x1c2f4867b0c4e 0xf7421180a90146 0xa7c2188335065e 0x11fc06687ab13ce))) (q (q (w 0xc2228001006e 0x1c4412a840f000a 0x242b080570526 0x150424e816c800f) (w 0x17cc2f2867b0c32 0xb6407f82eb0362 0x1f1c13e8423004e 0x1c4400380a708c6)) (q (w 0x15c149800504aa 0x42b0840f0012 0xe3e68003088a 0x1ba43ce80c5114d) (w 0x1e00086e50dce 0x203c41c8409090d 0xde17f84248013 0x17cc24e80730a81))))))) (q (q (q (q (q (q (w 0x108c13f827d02d6 0x1ce03b879480af 0x23e38189570edd 0x1c3c37c814b0071) (w 0x13a01cc71b0d96 0x314453872b114e 0x13e00380390f3a 0xdcc125891b006d)) (q (w 0x1b2438185df068a 0x1c01c87f30df6 0x1e0018867009e 0x1b2a01cc57d00e5) (w 0x13e0ac81570ff6 0x2942f881370255 0x1084174808b0e72 0x10840828561081e))) (q (q (w 0x103c2b0842d007a 0xe438d40738f3a 0x1b6435e80b710ce 0x1e435b40398dde) (w 0xea03cc4410e2a 0x1ab41a080b70286 0x403c804f0dce 0x1fe131807e80f3)) (q (w 0x118c22c80c500f1 0x3140008039019a 0x191c03984630f3a 0x8c18982888073) (w 0x15c436c82630682 0x1ce066871a8047 0x1ddc3ce80c50046 0x1d72011c0010dde)))) (q (q (q (w 0x98c1a081f90ae2 0x1104062804f0e2a 0x3343ce891f00f3 0x1c01c80230f3a) (w 0x1e52050c6470006 0x176c06282210776 0x1e742be85930ae2 0x436386e70dea)) (q (w 0x3960d18680814b 0xe401180790f39 0x26da03cc003000e 0x12a072c72301ca) (w 0x14c0cf81c3043a 0xcf414283310d1a 0x3942b885db0f6e 0x13c03c80af0176))) (q (q (w 0x103c052879d018a 0xe4050802308b2 0xc4338003000e 0x9c03740078c8e) (w 0x1af4048897c8047 0xc341b640398472 0xe442487770bba 0xd1401b807b0496)) (q (w 0x1cac36c84290836 0x12e48d80010dde 0x116c2a0849d0641 0x108c21680270b46) (w 0x1f1c13e88510842 0x1e74025807280f3 0x1ce427835c8097 0x2a44be85eb0266))))) (q (q (q (q (w 0x31420d809f0116 0x127c03740a185c6 0x14e412c80270b56 0x103c13e82790846) (w 0x78405040a58ac2 0x1b643a1871b006e 0xb8c05280cd018a 0x437787430852)) (q (w 0x4fc09e40a1807a 0x1af42f5884f0266 0x22c05380a912fa 0x1d0c214841b013e) (w 0x31436c803703c2 0x39600086ef0e36 0x17ac129802704fd 0x3c618e884f0fc2))) (q (q (w 0x108413f80570045 0xc5c2df40238846 0x1dbc35e856f0a1e 0x18cc299806308ba) (w 0x6241ce84bf0a32 0x95c49b82ab0ee2 0x1d0c01182530a7a 0xdc0f0857d0b26)) (q (w 0x116438d80c50db2 0x108421180c707ba 0xf4050877701ca 0x4377840f085a) (w 0x1c025879d0ac2 0xc3ce80cd0006 0x1adc05a87288097 0x401680d90882)))) (q (q (q (w 0x12c00380a701d2 0x3aa031c00310ce 0x92c1b940a181d2 0x1aca05ac5df068a) (w 0x13c01b80b50142 0x3a401680d91236 0x12c001887f0002 0x95403c402d80c6)) (q (w 0xc2b0840f005a 0xb60318739000e 0x1b9c37a814b0041 0x2d43e540218dd2) (w 0x1e74062804f006e 0x401080e1019e 0x7a402b89968043 0x9f42108423004e))) (q (q (w 0x143ce80c90f8e 0x18c016802104aa 0xc0008561081e 0x1639c804b000e) (w 0xd8c1ae823b109d 0x52434c40218272 0x24fc350402d8286 0x40c016844100c7)) (q (w 0x17ac04f80c50042 0xb8c05280a30152 0x1ce4000840f10a2 0x213c0a34079807a) (w 0x1ac4355803703c2 0x4bc01040a18286 0x268415b40218abe 0x1aa2052c5db08e2)))))) (q (q (q (q (q (w 0x29435b40b58042 0xdc071805b016a 0x2842208715009e 0x1e406280010206) (w 0x17ac2f880a7013e 0x1ce4051803d0152 0x1e74207842d019a 0x1c02580050006)) (q (w 0x18d411880808143 0x286402883f307f6 0x17ac03785f90cca 0x9e401385e90be2) (w 0x15b4170845d04ae 0x1ce4356869d018e 0x108c21083dd007a 0x51a028c561081e))) (q (q (w 0x31c01b81e101e2 0x31439c86b10d56 0x50c2b0840f0846 0x1bc50c80728103) (w 0x96413c80270bd6 0x144040856d05c2 0x409981430292 0x103c211803d0e72)) (q (w 0x4c08040518ac2 0x120c056811480df 0xfc05283170402 0x94c1548349056e) (w 0x176c39c80c70046 0x1c5402780370afa 0x108422c82f70882 0x110435b80c5081e)))) (q (q (q (w 0x24dc3ab4023807a 0x11043328715073a 0x96413c80270bd6 0x15b4170845d04a6) (w 0x1ce402881090046 0x10b403c803d018a 0xf7402580030f3a 0x103c05084230842)) (q (w 0x8e2b08007000a 0x15c01382df132d 0x95406487c704fa 0x28421084230046) (w 0x1e74216803d00f2 0x1c0258739000a 0xc0008561081e 0x1619f81de8007))) (q (q (w 0xc00e80030ef1 0x46c44f83028007 0x761318936800f 0x13b449b85570e91) (w 0x9e24080028047 0xfe34784ed0e91 0x1dda025c5e10225 0x1c8a027c71b11a2)) (q (w 0x2212028c6cb0096 0x12dc4a64057819a 0x31c08580738a82 0xfe41bb803d0ac2) (w 0x1e6207842d0b8a 0xfe403c829500e5 0x10b42e28377007a 0x1e7422f845b0846))))) (q (q (q (q (w 0x103c2c287990f5a 0x77a039c0030ac2 0xef40e54079859e 0x2060bc897709de) (w 0xb4406281290f29 0x1e6c442831d029a 0x16743cc846310c2 0x28402b804e8143)) (q (w 0x12050c14b0472 0x158c03d80058686 0x1b6434887771416 0x2bc05d8073014b) (w 0xc0a580a1013e 0xdaa050c0270212 0x1f6205ac2870382 0x2d4168830710c2))) (q (q (w 0x1e7418e80c501c6 0x9c05080030f32 0x1b449040b58212 0x2734028826312f6) (w 0x5dc0b88129009e 0x246c03a404f850e 0x14600084290836 0x12c036c8b30f39)) (q (w 0x554027829300a2 0x1dac3f7404f850e 0xc243c5806d0686 0xc2e180b5009e) (w 0x13e08480270142 0xbdc2b8890d0095 0x14c0e14051814a 0x1b8434083bd033e)))) (q (q (q (w 0xc2417c878b050a 0x2bc05d807300a2 0x424050804f013e 0x25f2027c7cb004e) (w 0x146214841b1236 0x1b600380cd0df1 0x9c3f9833700a1 0x1c0a028c04f0212)) (q (w 0x3140364075809e 0x1d42f088850d92 0x14404f80730e16 0x9c02786fb0fe6) (w 0x882027c0030212 0x197413040518b02 0x12ec108814f0c56 0xc9c2e589ad07f2))) (q (q (w 0x103c216803d0002 0x19aa036c0030f3a 0xa3a01fc385007e 0x11043b74073857e) (w 0x23c38d40758eaa 0x23c4ab807c811f 0x94451407580ea 0x1d447b83c50be6)) (q (w 0x14d42c585cb07f2 0xde40848845065a 0x1584207842d007a 0x13c013879d0116) (w 0x17cc41140258006 0x1d41c5832d018e 0x103c216803d06f2 0x943d6842307ba))))))))) (q (q (q (q (q (q (q (q (w 0x9c3ce8561081e 0x960848003009e 0x172c1fc87fd1299 0xde4422832d0b16) (w 0x1e74207842d007a 0x1eb421183dd0006 0x103c0138025013e 0x9c0368561009e)) (q (w 0x14944c94025809e 0x191a027c58112c2 0x3bc04e4025804a 0x110433586b7015a) (w 0xe40ab81df0aa2 0x1ec15287ef0552 0x220c130403981da 0x1f141fc85c90cb6))) (q (q (w 0x103c39c842d007a 0x28c054899080db 0x1ebc210896703aa 0x1f1401e821300da) (w 0x1e6439c879d085a 0xc2b0840f0b0a 0x18a036c027004a 0xb62208021005a)) (q (w 0x77c13480390e51 0x1fbc319815703c2 0x10a418e833b054a 0x172c28b82608073) (w 0x3a407180590072 0x196433888f3005a 0x17942f885eb0666 0x2a401e84410bd2)))) (q (q (q (w 0x10b404f80a3014e 0x106c3ce80c50846 0x940018561081e 0xe639c806d004e) (w 0x18e0ac89370db9 0xbdc3e586d1000d 0x8435340078882 0x17ac35e87f5027e)) (q (w 0x2a401e897d0be2 0x10b404f80a3014e 0x1e74062842300eb 0x158420784290836) (w 0xe439c8027004a 0xfc44d080688073 0x1c3c1bd8939022e 0x38c016805900b6))) (q (q (w 0x17ac358814308b2 0x29c054803d0be2 0x108c216809f0146 0x1584207879d018a) (w 0x1c8c39c8027004a 0xe438d806d0072 0x20a419689c2805b 0x103c21683dd06ee)) (q (w 0x1c2f087ca8073 0xe4070800785ee 0x94001879d018a 0xb6016806d004e) (w 0x106c22180230ee1 0x31421688310736 0xc20784290f3a 0x1f4016c02d004e))))) (q (q (q (q (w 0x54a016c02d0e36 0x50c00380e30042 0xf42f585f10d6e 0x1e740628441085a) (w 0x27c39c806d004e 0x108405480a70146 0x94016840f0ac2 0x1eb40628074800f)) (q (w 0x1ce4214841b0f3a 0x1c010c40f004a 0x82003c02d004e 0x1c01387150882) (w 0x40818007805a 0x600080070dde 0x401287a70005 0x1d6422087728003))) (q (q (w 0x7d417f40018002 0xe2be82a70386 0x267c15282270a49 0x1e0d28023126e) (w 0x1472010c01b0be1 0x14740ef402382ea 0x9e0a5804a804b 0xcc44ac88870049)) (q (w 0x960e381cb0432 0xb60bc805f09de 0xe625783eb0955 0xf605b82bf050d) (w 0x960bc87f70049 0x12bc255802f07d5 0x11a423780168097 0xfb4228847480db)))) (q (q (q (w 0x22e28a84cc80eb 0x213a047c0490701 0x34415540a1927a 0x22e1cd808a8147) (w 0x1ee03d8367131d 0xad2052c4ef0e7d 0x102440740a98cd2 0x12056c5930ba2)) (q (w 0x2dc14840b5904e 0x2d41ba40c98282 0x223c43440b586de 0x2d41868303000a) (w 0x60c25740b5892a 0x12ba067c56f0952 0x1bc206cc3930302 0x139c37640e189ce))) (q (q (w 0x52c05a886c81cb 0x135427386c70dde 0x3b2074c00101c2 0x17c3fb811b00ae) (w 0x36c00340eb89aa 0x3ac0a580570e36 0x15c38a40db8b86 0x1b443a9814b0236)) (q (w 0x36e00080e901b6 0x3ae3fb83bd0391 0x52c02b80b50e29 0x17c43186d10ea6) (w 0xc3417e83e501d6 0x426a80e901b6 0x36e27386f2816b 0x47c074c14b0ee1)))))) (q (q (q (q (q (w 0x1b7406d80570e3e 0x1bda05ac001016a 0x139c36340ed89ce 0x3c1bf80ce81df) (w 0x2b42288013002e 0xfb407780a9101e 0x3b42bd87b50f9e 0x1354070856f092a)) (q (w 0xc0c2908916819f 0x38407680ef0152 0x13843b740cf819e 0x2134087814b01e3) (w 0x203c228800881f3 0x15bc2bd80a90f6a 0x1f34004c10f0296 0x1fda07cc42901f2))) (q (q (w 0x132a07ec6d100be 0x1d7c2bd80ff8a42 0x7240c3805f092a 0xef41f2899d038a) (w 0x3e418682fd0606 0x9bc26a80cf01fa 0x1bcc074810e81f3 0x3e43c386dd09ce)) (q (w 0x1b92074c001016a 0xf940e240f989ce 0x25dc0bc8023077a 0x52c4b14101892a) (w 0x1ee416d880f015a 0x38407680a90af6 0xc240678571121a 0x1c12054c0db019e)))) (q (q (q (w 0x1f3a004c70d0012 0x21343dc80df00ea 0x15c401380c90202 0x1354214841b0012) (w 0xb4270877a8013 0x722013c7570e0e 0xef41f286ff00be 0x2418682fd0612)) (q (w 0x2d405480fd004e 0x426a842901d2 0x1406882ba8013 0x1d627386ee804f) (w 0x2a600480010bc2 0x2ae1c9817b0155 0x1c6c03d80270d21 0x15bc2f080ab00ae))) (q (q (w 0x110c26a84950046 0x1784214841b01e2 0xf94075402783e2 0x3f4013800880f7) (w 0x1dc400084d50152 0x1ea004c0090bc2 0x1374000402780be 0x19aa004c00900f7)) (q (w 0x4e00b800f0026 0x200bc4dd0ef5 0x1a7c00340a989c2 0x1cbc05580570e1e) (w 0x427386e909ba 0x1cb42b787290b86 0x3fa003c0090152 0x2a62bd81df07ca))))) (q (q (q (q (w 0x1ccc056c38f0a19 0x2a4136855b082e 0x2ac33f80230746 0x15bc052857b092a) (w 0x138426e872d0e5e 0x1ca400387370b26 0x135436684e70dd2 0x16fa003c0090002)) (q (w 0xc62004c59508d6 0x164c3db874d058a 0x2ae2908868814b 0x26e04d84550705) (w 0x2d6134881d059e 0x25c2061c2630185 0x15d406c40c984c6 0x3662be83c0819f))) (q (q (w 0x244206fc5c313f1 0x13b401340e98ad2 0x3ae27281b4804f 0x8b207fc569107d) (w 0xbbc07f41018bbe 0x40e43e85ca81ff 0xabc269843501b1 0x2ac0d4852109d2)) (q (w 0x15f424a80b503be 0x36613480b585fe 0x3bc05583310169 0x98c2b880ed0b26) (w 0x137406d84950b72 0x77a05ac4d501c2 0x241df40d981b2 0x364287851d0952)))) (q (q (q (w 0x164c24a856f057a 0x29440740098156 0x139c037848308ce 0xe8c00480750bb6) (w 0x1c1a8841b0852 0x39424a80ad01de 0x1604070856f09aa 0x2600084dd01b6)) (q (w 0x15ca037c4e70dcd 0x25741cd84cf0312 0x15ec066800109aa 0x36c24a80ed00eb) (w 0x1bc00380e109ba 0x24375806e814b 0x26000800701f2 0x89c1cd806b0575))) (q (q (w 0x16040d48869099e 0x1ae24a800109aa 0xcb424081030859 0x1354055c40f0b02) (w 0x36c24a800901da 0x400380e109ba 0x1be02b806e815b 0x400480ed015a)) (q (w 0x2405a80a48013 0x2600084290836 0x137406d84950155 0x2400084d501c2) (w 0x4004806f000e 0x5e27080168013 0x4431844101e1 0x155c13480a880df))))))) (q (q (q (q (q (q (w 0x2960d282ff12b6 0x292054c4dd0e0d 0x257402780c500c6 0x12d400084d500d6) (w 0x125401189610736 0x24037800109aa 0x13e26e87708047 0x1c6a031c0010046)) (q (w 0x1c03187030dd6 0x2a4375879280c7 0x1374220875680d7 0x8e000802300c6) (w 0x8c03186eb00f9 0x1d43864063800e 0x125403186f900ae 0x1ac003802300de))) (q (q (w 0x1e00380230002 0x1bc00387e50065 0x14c1bf40238012 0x99c01280d700b2) (w 0x13540198023013e 0x1bc24b80090002 0x13743ab4023800e 0x8c07e802d004b)) (q (w 0x1bc004800109aa 0x6a40ef4007800e 0x125427483908013 0x6942c089788047) (w 0x134c2ab895a805b 0x1e8c1cd8515063a 0x160421784330f92 0x15e00282ba80a7)))) (q (q (q (w 0x174a031c3390e35 0x4dc35e406b8dae 0x1d608e87a880df 0x1d4a03ec1ab12b5) (w 0x16044d840a5887a 0x20c0e140a9834a 0x1940bb803d0492 0x2ae02d813f001a)) (q (w 0x2b628084e30a59 0x2d62a1854f0581 0x35e3ba80070ced 0x125426981570011) (w 0x1da400387628013 0x1f14045842c81b3 0x36e00387be8117 0x133a070c55d128d))) (q (q (w 0xe94076c15702b6 0x223207cc6d50afe 0xd6a081c15b02ae 0x15dc147410585c6) (w 0xb8c17486c90172 0x19dc0aa815905a2 0x2e60088015001a 0x2b2084c01102bd)) (q (w 0x13b4331864d0482 0x44006801509d2 0x421f8676815b 0x5405680f90217) (w 0x3ba056c011001a 0x1b7405684d501fa 0x4400680150cfe 0x10ec34440ad8212))))) (q (q (q (q (w 0x145405686e101ae 0x424008800d002a 0x3be1d28102815b 0x2e401187450cc5) (w 0x1b740aa80010cee 0x4406b86e10b0a 0x1b82011c00d002a 0x3bc36a80d70f36)) (q (w 0x1b7400680150022 0x8e26a80228173 0x132c2c080b90d19 0x4400680150046) (w 0x3bc36a815b02ae 0xecc26540238dba 0x2b401186830af6 0x56c0ab86dd0212))) (q (q (w 0x4400680150cfe 0x10fc03d86d28047 0x3400a866b0046 0x4e434a40ad8022) (w 0x3be21d866a8173 0x1a24008800d002a 0x2b4008800d002a 0x2b624088828023)) (q (w 0x3e60ad81551085 0x135426e84cf0d1d 0x3f601a8381070a 0x133c26482250831) (w 0xdbc17a83748207 0x1384160877e8213 0x15d43bf410d89aa 0x42a087c4e1021a)))) (q (q (q (w 0xf34077876909ce 0x4c01a83d10792 0xd41e483cd07a2 0xf341e885908227) (w 0x1a3208ac0350792 0x3f401f81891352 0x1dfc05a800109ba 0x44c326838106fe)) (q (w 0x45406c87690cee 0xf341e483d101de 0x15e4086403f806a 0x1da41bf83850002) (w 0xf4407780d90cee 0x125c01a83cd0792 0xfe08a826f007e 0xfc05ac4d50001))) (q (q (w 0xf341e880ef0ed2 0x45433b80350792 0x1a4c087810a807f 0x35c1c2837f007e) (w 0xf4400980ef0ed2 0x4e01a83c9079a 0x249201fc0d300fd 0x20f4140407f817a)) (q (w 0x25c08840d78ace 0x114c07b40d98126 0x1f12085c11701fb 0x89c20c410d8902) (w 0x2bc0bf8952821f 0x1014485411381be 0xe9c4614115875a 0x7fc41541178b02)))))) (q (q (q (q (q (w 0x15d424a817f0956 0x12540bf803909d2 0x89c15740398aea 0x4662c081a910d2) (w 0x226a08dc2c511bd 0x15d404a811b0132 0x237c049889a8133 0x2642ad82c70596)) (q (w 0x15d413184950b02 0xa3c05980388133 0x77c0bf84ab03fe 0x15d413184950352) (w 0x2e04c80150016 0xabc2ad85cd021d 0x15d41318093012a 0x2c2658747080e))) (q (q (w 0xa3a01cc581092a 0x15d40bf84ab03fe 0x25444b81de812b 0x26400584cb0072) (w 0x98c24a8581002a 0x33c025886e8017 0xf3200ac5750302 0x23c26781030356)) (q (w 0x98c24a8581002a 0x77a00ac0350016 0x25414784f90602 0x12bc255804b072a) (w 0x6ac1c08181019e 0x132c264886902ae 0x15d413184950b02 0xcc403c40398016)))) (q (q (q (w 0x164c29082ff0136 0x12542dc801511fe 0x5601c857504c6 0x60401881170731) (w 0xf2c27c82c10956 0x160427e855b0706 0x2c2ba8263092a 0x45c1bf4079802a)) (q (w 0x254257802f0096 0x15d4131849502fe 0x1243a340998016 0x98c24a85810356) (w 0x1a0c08686808093 0x145400580490d12 0x26403c80150072 0x33c1d640158192))) (q (q (w 0x4643a380470702 0x125400a81a90a46 0xd401c800b04c6 0x12bc1cb837e802b) (w 0x6ac1c081810073 0x15d424a84cb0992 0x160400a80350016 0xe40c080128093)) (q (w 0x109c25740398aea 0xbfc2ad817f012a 0x46415785250b9a 0xe40d58747008e) (w 0x2c2ba8263092a 0x1242c08015006a 0x230a01cc437002b 0x13e2024c5810756))))) (q (q (q (q (w 0xe5414784ab0602 0x12541bf802f0062 0x604077402f8aea 0x2640ef802f095e) (w 0x160426780ed0352 0xe4005857504c6 0xbe24a80150092 0x10542ad85b309f1)) (q (w 0x12c1ca828f001e 0xe040c084af0956 0x15d413185810132 0x125402480390016) (w 0x5401783a9074a 0x55407c89408017 0xbc1d2800b001a 0x15d424a80150072))) (q (q (w 0x324051808e8017 0x2c01a84c704c6 0x225c004400b8b02 0x7e417c82c30013) (w 0x15d4131858111be 0x20ba006c00b006a 0x3e2ba80050586 0x98c00ac0d31129)) (q (w 0xbc0648012805f 0x1f444b800e805f 0x6ac269803504c6 0xc600584950b02) (w 0x160444d8221001d 0xc14004400f806a 0x4c45582f90586 0x34018800f0126)))) (q (q (q (w 0xd42ba82630b02 0x44c1a740098016 0x15d42c084b501a2 0xd3a004c02f0012) (w 0x2e13181f906ae 0x2600480af005d 0x3605880bf0025 0x24a2007c1390d4d)) (q (w 0xbe275803702ea 0x1f12018c0350569 0x2a01bc7990426 0x874038400b811a) (w 0xca01cc089010a 0x39407f86ff0b36 0xce231802510c6 0x25840168047005d))) (q (q (w 0xe6c3d9402f892a 0x218c012802f0e2a 0x10a426a803501ca 0x1ca024c0010882) (w 0x1bfc2ba8179001a 0x218c072825304aa 0x6240d381a112ea 0xbc38a8049099e)) (q (w 0x15ec3ae80330d6e 0x3944318025092a 0x15840038429006a 0x110400084d5081e) (w 0xb43cd8714801b 0x125426a80e50852 0x1c3ae802510c6 0x1204045402d8002)))))))) (q (q (q (q (q (w 0x1d743af802d034e 0x103c00380e5004a 0x34012c00109aa 0x14153400d8882) (w 0xbe05d8286805b 0xa72019c00d0eed 0xf3c23940498a7e 0x224c152404b878e)) (q (w 0x77c27e881c80e7 0xc427e82ce80f3 0x17c040403183be 0x206068801280fb) (w 0x2163b6800d0ec9 0x22635d800d0d71 0xba045c10b0221 0x36c3b3408d82fa))) (q (q (w 0x24e29c80e8811f 0x51204ac34b10ed 0xc1c3234099849e 0x28e05b86468137) (w 0x191a058c3110c8d 0xa3432340b382e2 0x2fe1568646816f 0x191a064c7950c8d)) (q (w 0xbe432340cf8516 0x396182864681b7 0x191a05ec0bd0c8d 0x2bc32340e9850e) (w 0x2ee05d8646815f 0x191a076c5770c8d 0x5dc32340ef8aea 0x3fe131864681f3)))) (q (q (q (w 0x191a081c2650c8d 0x5fc323410b82f2 0x43e15f8646821b 0x191a089c34f0c8d) (w 0x237c32341178682 0x30606086468233 0x191a08dc8b10c8d 0xe84323411d8f62)) (q (w 0x4864a78646823f 0x191a091c93b0c8d 0x30c323412592a6 0x49e11086468187) (w 0x191a095c74b0c8d 0x40432340df81be 0x4b648186468203 0x191a097c89b0c8d))) (q (q (w 0x74323401f803e 0x1460288646803b 0x191a098c9150c8d 0x1dc323403b8076) (w 0x4a6094864680ef 0x191a01ec03d0c8d 0x2a4323407f80fe 0x2ae05586468153)) (q (w 0x191a01fc03f0c8d 0x24323400b8016 0xbe01786468013 0x191a046c08d0c8d) (w 0x1d443b3407d80fa 0x4fe03b80a8827b 0x2da003c0070065 0x4a019c5430aa6))))) (q (q (q (q (w 0xedc0718047012e 0x25e07c80e8808f 0x1c6c38b800d0e31 0x5160e581068287) (w 0x51e2a38557019d 0x3a2085c10b020d 0x23204dc0a30136 0x40c17a408d81ca)) (q (w 0x26c00f837506de 0x1554067409b8282 0x3c400041498a8a 0x1efa0a7c761029b) (w 0x54e27381518002 0x4740a741578f86 0x5543e181011306 0x4040ab415981d2))) (q (q (w 0x56408380e902aa 0x53e4c1814e8203 0x55c08341598f86 0x1a208ec159023a) (w 0xac0fd83ef0132 0x47c0ec81230222 0x504074809b0212 0x2143cd814280d3)) (q (w 0x248204cc7c30852 0x26407f897b0102 0x2060598097087a 0x4c43f381010252) (w 0x4740a580e902aa 0x26407f801e812f 0x404245843d0236 0x3a40aa81310fce)))) (q (q (q (w 0x47404b80690296 0xe41e780f2803f 0x12340ef8251059e 0xb41b7836b1016) (w 0x344009808d000a 0x3fc0a580d301ba 0x3d41e78070800b 0x18404e848d010e)) (q (w 0x7cc02080130212 0x49c155802903b2 0x7ec00280e31242 0x3fc08c854901de) (w 0x4a421e84410132 0x4c43f381010292 0x4740a580e902aa 0x4c43f38081003e))) (w 0x554094811d0296 0x2c10101d2 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,6980034645),(1,5172482445580949881309593787973768),(2,106115489759284),(3,8322211925),(4,127008962437172),(5,74357940782199408342237236),(6,15100207189),(7,123154966519841),(8,1573027),(9,9798992004),(10,127005875388551),(11,15436906601),(12,702641815212294172),(14,1040432130579152948),(16,1824030971037630470),(17,12886237286),(18,139651399213141),(19,8523301091694270054569),(23,103365099954228),(24,631407757643117854173751951514),(25,135800693096500),(26,163),(27,69827377741871),(29,544748932025144832452728094772),(30,783716505988866100),(31,1148518521635921972),(33,13825794191),(34,74357424264358147099312296),(35,4706034071859284536523292970909828),(36,391851654649405462),(37,1135030266232471759),(39,15436873833),(40,1040432130981806132),(41,69822218338743175975985174),(43,8523265057398753345686),(49,123157517164631),(53,633902378359595160180791853078),(54,1013431426018943123),(55,123155771826209),(57,6752256010987735326807),(58,423386197956911137),(59,631407152995700067127346233396),(60,5172618633494152180603390147264674),(61,6912925781),(62,8449514115398290915380),(63,117110606282804),(65,53199193175658590463164552),(66,1144038014773264510),(68,1013427578130890780),(69,56826376431345253139759244),(71,16980377814),(72,123155839623302),(73,563009331411722291),(74,1148544910854865071),(80,262473513872351464558688509956),(81,10537312308),(82,1745096),(84,1040435979809529908),(85,761194658420269108),(86,69827377815639),(87,10000425012),(88,103915459944500),(89,95119098552372),(90,15637078101),(91,1098976176620339252),(92,5387097861545668386849),(93,10000310324),(94,14295408692),(95,95118292983860),(96,7859114711802325475380),(97,959367337286344756),(100,1107989974219931700),(103,1098981675118002228),(107,37782326446705681499455508),(108,6936696433976968110220),(109,106115557187636),(111,9408663730891747278900),(112,562985691106394148),(114,106115557072948),(115,869283244473229333),(116,103365100077108),(117,454889953395261476),(118,16443416628),(119,16443547700),(120,15302656105),(124,92919806599220),(125,1008906377928097845),(126,121508518387858),(127,12282388532),(129,12550823988),(130,562985691710398512),(131,1376296),(133,125905154768936),(134,125905692565556),(135,851275997957562420),(137,628947897897755379057097343028),(138,631424986976031819071848169606),(139,9408663730892552978484),(141,564567155770944674382266662964),(144,117109935079476),(146,1031424930988851252),(147,1107986125392363572),(149,139100503121972),(150,1148518521434718260),(151,1040435979809374260),(158,1753174),(159,631419242253896213419093295156),(162,1044931881580167208),(163,124807187431476),(164,138001326964788),(166,125359358664789),(167,15302656087),(168,15033237591),(169,15033098281),(214,1035923583082487942),(239,102266259734690),(253,125355601207437),(267,135252682399907),(284,12953329692),(321,109961162686516),(332,35738154827823),(338,104465886920854),(358,9445881518899099820187),(362,869298643609600157),(378,105015844151461),(383,1148522920622260386),(409,8523595835),(427,9408663734191759048854),(578,9445881518349948297423),(623,126457260343401),(637,631419243840446821342454792354),(697,47833118335014),(716,563017031415767085),(794,1819512527466643500),(840,123155101302916),(885,47833118335029),(915,1026915284316102793),(972,69827377741886),(974,51682885672982),(975,6383316631413488566420),(990,15034032212),(991,1835092),(992,84),(993,86),(1008,1148522370866495638),(1011,2064508),(1028,563013729055580196),(1042,562985691106377760),(1050,14942340133497879494722),(1053,62870636653085369849487502),(1058,69827176357953),(1066,139650863194285),(1077,74357424264358147099336872),(1084,69827377684542),(1085,1148524020133937318),(1087,562997787881611284),(1088,562996688168656916),(1106,69827377684545),(1138,30239858483222),(1149,631425591586592153365460287678),(1171,131407076384942),(1189,1148524020133838998),(1198,47834460635158),(1201,1008928926910300366),(1217,1835221),(1236,47832447229990),(1241,98412129689655)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2450659 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x1f0c00684410e9d 0x10a4221801f887a 0x2014c41b0f86 0x1f0c03e8027002e) (w 0x5e01a80db01ca 0x41c013c4e70001 0x1401487c3002e 0x1af409a86a6800b)) (q (w 0x1600287c0802f 0x28c04f88810d79 0x342078007000a 0x2f43b080298f86) (w 0xa41418441000a 0x71c0834005800a 0xb606a81168053 0x85c153819d021d))) (q (q (w 0x364045403981fe 0x1860ec80b100ce 0x1af400084390d75 0xf426a81370d72) (w 0x93405981cb0242 0x19e02d80ff03ae 0x30c05580890d79 0x45c06881370026)) (q (w 0xd440088067005a 0x22400b402d807e 0xc06a82a30072 0x30c02c802f01c6) (w 0x4cc07f80bb01f2 0x22422140038afa 0x2c02f807701da 0xbe2be80c901c6)))) (q (q (q (w 0x1dc0178439002d 0x2e406880c9015e 0x15f409983510006 0x440168137007e) (w 0x20c022400386a2 0x15417f886b054e 0x1a44051806500c2 0x34400f86bd0d4e)) (q (w 0x442be80ff01a6 0xc09b813906a2 0x10e404440178266 0x38c05180bd0d7a) (w 0x49c09681ad0082 0x4cc0018137002e 0x122c16640038afa 0x46c08881df0912))) (q (q (w 0xf408780bf0056 0x5405180950026 0x15f409980ff006a 0x1da00bc0030012) (w 0x5c05480350146 0x22200bc0d10006 0x35400b8137087a 0x23ec1a480fc802f)) (q (w 0x12c0fd89630222 0x30401e81490236 0x28c04a813f021e 0x3fc01180d10256) (w 0x2425a813306a2 0x2600b80d50006 0x26004801700dd 0x11cc1f3883b001d))))) (q (q (q (q (w 0x1e7c02584530086 0x30401e803b05ea 0x3fc037812b0146 0x8c028801d0266) (w 0x764097812d06a2 0xc25a800901be 0x3dc242806c802f 0x2c3cf84690916)) (q (w 0x15f4051803d0076 0x7640118051003a 0x22200ec4b501be 0x3b4011c439026e) (w 0x5c00e857d0016 0xd4409980030012 0x2bc09b80188017 0x5c00e800b0176))) (q (q (w 0x3fc0018009002a 0x8a001c13306a2 0x343514009887a 0x6fc393400b8d4a) (w 0xaac077803d10aa 0x3fc08981270192 0x212006c0a30022 0x10e421e813d10f2)) (q (w 0x16c09c800a8023 0x6ea005c439087a 0x41c008835509be 0x1604019815d0016) (w 0xc1a88441001a 0x2409587e70146 0x1f0a005c0dd009a 0x1f9c0018085114a)))) (q (q (q (w 0x10f407180d50256 0x2405181330016 0xcb43cc87e68013 0x1de43b3808f0902) (w 0xe00480d50006 0x28c071805d0ea5 0xc09b800f0d7a 0x1a001c1330012)) (q (w 0x39c002400790fe 0x2e2b488088013 0x41a006c24b020d 0x2cc083400f82e6) (w 0x5627581068023 0x41a00bc4ef020d 0x6f4083401989da 0x8e02d8106803b))) (q (q (w 0x41a015c05f020d 0x674083402d80b2 0xce0d28106805f 0x41a01ac175020d) (w 0x68c083403982f6 0xf60e181068077 0x1fa01fc09301c1 0xcc43d404181fe)) (q (w 0x11641a86348087 0x1d3a025c0c500a5 0x962e18025014a 0x252a007c00f0079) (w 0x77a01dc0d30076 0xbfc13482a5005e 0x2b43bb402f86ae 0x1dda01ec429011e)))))) (q (q (q (q (q (w 0x12c214808f00e6 0x10fc012404b8ee2 0x96240879d0ec2 0x9ac31a80210d21) (w 0x31c02b82a903c2 0x6ac01280c50196 0xccc395831d0096 0x12044228879006e)) (q (w 0x16143b986d90e86 0x1ddc01e87710b02 0x860318429011e 0x8ac0c580eb0edd) (w 0x460ae8011021a 0x51c3b080b5099d 0xe6c3b8857b00fe 0x15cc0248189032e))) (q (q (w 0x440ef8103019a 0x1de436c832301d2 0x532008c2030042 0x104067876101de) (w 0x8c071402581fe 0x239411586a7018a 0xd741ad81330276 0x94008871a806f)) (q (w 0x1d8400386bc8023 0x1e04f80bd0146 0x44168823306bd 0xe1948003000e) (w 0xc38d8323006d 0x44168810f0d7a 0xe10186d9000e 0xc17182330531)))) (q (q (q (w 0x10a404787770e56 0x4619a871a8007 0x35a012c4d502a1 0x1ec3b0403788c6) (w 0xa201ec7711306 0x1c6c06b803302ba 0x2419a82ef08c6 0x42004c0050472)) (q (w 0xc2008c0290066 0x1a44048804704da 0x133c1d383b1075e 0x15ec16a836b003a) (w 0x7636c81df0056 0x1af417780a7006d 0x57401a8039003a 0x1d4c01580090022))) (q (q (w 0x401380f1092a 0x9418e80050406 0xf4214808f0eee 0x1efc01087790006) (w 0x34016800e8013 0x156413580790026 0xec019854b0aae 0xf407d800d8086)) (q (w 0xc002800902a6 0x843bc86d90406 0x260c4ae87608007 0x5424a84cf0736) (w 0x53c01087790af6 0x6244d44009819a 0x160a980050012 0x452004c0270f81))))) (q (q (q (q (w 0x155c27d84cb0032 0x75c0ed85210aaa 0x34021803b0066 0x1c6c00483450af6) (w 0x1de421486d9000a 0x1ef2002c04f0042 0x163a980050002 0x414412804500e9)) (q (w 0x1414281800b01c2 0x14a40a8400b807e 0x1dcc3a1803f0016 0x10a404787770006) (w 0x1d4a001c0050e56 0x8c1148145002e 0x1439582450d4e 0x1dbc004800302ba))) (q (q (w 0x14375872a8017 0x14dc062806a801b 0x7842cc802f0b06 0x6c050400f8afa) (w 0x1dcc06980d10d22 0x174c49385d08023 0xa940eb85550066 0x3c008802f0fc2)) (q (w 0xc74006871b0afa 0x24001800b020a 0x843bc855d0db2 0x23c2f187770e56) (w 0x1c6a001c0050852 0x42c09280b71366 0x3bc002872b000e 0xe0a9876f0006)))) (w 0xc27080010f81 0x7c3003e 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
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
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h28 h36 h44 h48 h56 h59 h60 h64 h76 h92 h108 h120 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u79 := (R u15 Z724 15)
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
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2450659 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1112 85),(R u101 Z1986 101),Z3380⟩,⟨(R Z378 u136 136),(R Z1313 u154 154),(R u15 Z2401 15),Z3774⟩,⟨Z683,Z1533,(R u56 Z2764 56),Z4039⟩,⟨Z929,(R u101 (R u65 Z1698 65) 101),(R u121 Z3040 121),Z4146⟩⟩,⟨⟨(R u1 Z42 1),(R u85 Z1166 85),(R (R Z2140 u44 44) u170 170),Z3495⟩,⟨Z466,(R (R (R Z1366 u28 28) u59 59) u155 155),(R Z2562 u178 178),(R Z3906 u36 36)⟩,⟨(R u15 Z734 15),Z1557,Z2850,Z4059⟩,⟨Z969,(R Z1788 u36 36),Z3167,Z969⟩⟩,⟨⟨(R u65 Z117 65),(R u56 Z1200 56),(R u108 (R u76 Z2267 76) 108),Z3598⟩,⟨Z504,(R u21 Z1467 21),(R (R Z2618 u59 59) u179 179),Z3955⟩,⟨(R u76 Z815 76),Z1583,(R (R (R u57 Z2929 57) u59 59) u185 185),Z4084⟩,⟨Z1027,(R u37 Z1880 37),Z3210,Z1027⟩⟩,⟨⟨Z190,Z1256,Z2347,Z3661⟩,⟨(R u108 (R u76 Z604 76) 108),Z1512,(R u60 (R u56 Z2658 56) 60),Z4014⟩,⟨Z896,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u60 (R u57 Z2949 57) 60),(R Z4115 u48 48)⟩,⟨Z1076,(R u37 Z1912 37),Z3306,Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u21 Z1132 21),(R u101 Z1998 101),Z3415⟩,⟨Z405,(R Z1336 u92 92),(R u108 Z2462 108),Z3823⟩,⟨Z689,Z1539,Z2771,Z4044⟩,⟨Z936,Z1729,(R u57 Z3112 57),Z4158⟩⟩,⟨⟨(R u65 Z64 65),Z1182,Z2170,Z3501⟩,⟨Z479,(R Z1390 u92 92),Z2588,Z3916⟩,⟨(R u15 Z740 15),(R u15 Z1561 15),(R u56 Z2872 56),(R Z4067 u36 36)⟩,⟨Z980,Z1808,(R (R Z3179 u64 64) u190 190),Z980⟩⟩,⟨⟨(R u65 Z130 65),Z1214,(R u37 Z2285 37),Z3604⟩,⟨Z528,(R u85 Z1487 85),Z2641,Z3984⟩,⟨(R u76 Z821 76),Z1592,(R u121 Z2933 121),Z4090⟩,⟨(R Z1040 u92 92),(R u101 Z1890 101),(R (R (R Z3234 u59 59) u64 64) u191 191),(R Z1040 u92 92)⟩⟩,⟨⟨(R Z296 u69 69),(R u121 Z1274 121),Z2359,Z3668⟩,⟨(R u15 Z622 15),Z1516,Z2676,Z4019⟩,⟨Z901,Z1647,(R u57 Z2953 57),Z4128⟩,⟨(R u21 Z1081 21),(R u101 Z1934 101),Z3319,(R u21 Z1081 21)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u21 Z1142 21),(R u57 Z2070 57),Z3445⟩,⟨(R Z429 u137 137),(R Z1340 u92 92),(R u57 Z2490 57),Z3868⟩,⟨Z718,Z1543,(R Z2802 u120 120),Z4051⟩,⟨Z944,Z1752,Z3129,Z944⟩⟩,⟨⟨(R u65 Z71 65),Z1190,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3519⟩,⟨Z491,(R u21 Z1449 21),Z2592,Z3945⟩,⟨(R (R u15 Z748 15) u143 143),Z1566,(R (R (R u56 Z2885 56) u64 64) u184 184),Z4073⟩,⟨Z990,(R u108 Z1849 108),(R (R Z3184 u64 64) u190 190),Z990⟩⟩,⟨⟨(R (R Z165 u12 12) u36 36),(R Z1231 u120 120),(R u101 Z2304 101),Z3635⟩,⟨(R u76 Z541 76),Z1500,Z2645,(R Z3994 u36 36)⟩,⟨(R u21 (R u1 Z847 1) 21),Z1606,(R u121 Z2937 121),(R Z4104 u36 36)⟩,⟨(R u21 Z1050 21),(R u101 Z1898 101),Z3259,(R u21 Z1050 21)⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z1293,Z2371,Z3742⟩,⟨(R (R Z665 u69 69) u79 79),Z1520,(R u37 (R u21 Z2710 21) 37),Z4026⟩,⟨Z920,Z1656,(R u121 Z2979 121),(R Z4134 u48 48)⟩,⟨(R Z1102 u150 150),(R u101 Z1941 101),Z3325,(R Z1102 u150 150)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1156 85),Z2112,Z3488⟩,⟨(R u65 Z447 65),Z1358,Z2547,Z3896⟩,⟨(R u15 Z728 15),Z1547,(R u56 Z2813 56),Z4055⟩,⟨Z959,Z1760,(R u121 Z3143 121),Z959⟩⟩,⟨⟨(R u1 Z101 1),(R u56 Z1195 56),(R u108 (R u76 Z2256 76) 108),Z3557⟩,⟨(R u76 Z498 76),(R u21 Z1458 21),Z2610,Z3950⟩,⟨(R u15 Z785 15),(R u15 Z1572 15),(R u57 Z2925 57),(R Z4079 u36 36)⟩,⟨(R (R Z1014 u28 28) u148 148),(R u37 Z1873 37),Z3206,(R (R Z1014 u28 28) u148 148)⟩⟩,⟨⟨(R u76 Z181 76),(R u57 Z1245 57),Z2329,Z3644⟩,⟨(R u108 (R u76 Z595 76) 108),Z1506,(R u60 Z2649 60),(R Z4000 u48 48)⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R Z1627 u28 28) u160 160),(R u121 Z2944 121),(R Z4108 u36 36)⟩,⟨(R u85 Z1062 85),(R u37 Z1907 37),Z3263,(R u85 Z1062 85)⟩⟩,⟨⟨Z371,(R (R Z1309 u28 28) u154 154),Z2394,Z3765⟩,⟨Z671,Z1527,(R u101 (R u85 Z2736 85) 101),Z4034⟩,⟨Z924,(R u37 (R u1 Z1672 1) 37),(R Z2998 u124 124),(R Z4140 u48 48)⟩,⟨(R u85 Z1107 85),(R u37 Z1970 37),Z3352,(R u85 Z1107 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1129,(R u101 Z1987 101),Z3385⟩,⟨Z400,(R (R Z1314 u28 28) u154 154),Z2411,Z3811⟩,⟨Z684,Z1536,(R u56 Z2767 56),(R Z4041 u48 48)⟩,⟨Z930,(R u101 (R u65 Z1703 65) 101),Z3105,Z4147⟩⟩,⟨⟨(R u1 Z43 1),(R u85 Z1167 85),(R (R Z2141 u44 44) u170 170),Z3496⟩,⟨Z469,Z1384,(R Z2563 u178 178),Z3907⟩,⟨(R u15 Z735 15),Z1558,Z2851,Z4063⟩,⟨Z970,Z1797,Z3168,Z970⟩⟩,⟨⟨(R u65 Z126 65),(R u56 Z1201 56),(R (R u108 Z2270 108) u124 124),Z3599⟩,⟨Z505,(R Z1470 u157 157),(R (R Z2619 u59 59) u179 179),Z3959⟩,⟨(R u76 Z816 76),Z1584,(R u121 Z2930 121),(R Z4085 u48 48)⟩,⟨(R Z1036 u92 92),(R u37 Z1885 37),Z3211,(R Z1036 u92 92)⟩⟩,⟨⟨(R Z272 u5 5),(R u121 Z1265 121),Z2348,Z3663⟩,⟨(R (R u76 Z612 76) u92 92),Z1513,(R u56 Z2660 56),Z4016⟩,⟨Z897,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u60 (R u57 Z2950 57) 60),Z4119⟩,⟨(R u21 Z1077 21),(R u37 Z1913 37),(R (R Z3316 u120 120) u124 124),(R u21 Z1077 21)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u21 Z1133 21),Z2011,Z3417⟩,⟨(R u1 Z408 1),(R Z1337 u92 92),(R u108 Z2473 108),Z3824⟩,⟨Z690,Z1540,Z2778,Z4048⟩,⟨Z941,Z1732,(R u57 Z3117 57),Z4159⟩⟩,⟨⟨(R u65 Z67 65),Z1187,Z2188,Z3505⟩,⟨(R Z480 u12 12),(R Z1391 u92 92),Z2589,Z3942⟩,⟨(R u15 Z742 15),Z1562,(R (R (R u56 Z2880 56) u64 64) u184 184),(R Z4070 u48 48)⟩,⟨Z982,Z1811,(R (R Z3180 u64 64) u190 190),Z982⟩⟩,⟨⟨Z139,Z1219,(R u37 Z2287 37),Z3609⟩,⟨(R u15 Z530 15),(R u85 Z1488 85),Z2642,Z3986⟩,⟨(R u76 Z822 76),Z1597,(R u121 Z2934 121),Z4100⟩,⟨(R Z1041 u92 92),(R u101 Z1891 101),(R (R (R Z3236 u59 59) u64 64) u191 191),(R Z1041 u92 92)⟩⟩,⟨⟨(R u15 Z308 15),(R u121 Z1277 121),Z2365,Z3670⟩,⟨(R u15 Z630 15),Z1517,Z2677,Z4021⟩,⟨Z903,(R Z1653 u92 92),(R u57 Z2955 57),Z4131⟩,⟨(R u21 Z1082 21),(R u101 Z1937 101),Z3321,(R u21 Z1082 21)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u21 Z1144 21),(R u57 Z2074 57),Z3449⟩,⟨(R u65 Z434 65),Z1341,Z2511,Z3870⟩,⟨Z720,Z1544,(R Z2803 u120 120),Z4052⟩,⟨Z945,Z1754,(R u121 Z3132 121),Z945⟩⟩,⟨⟨Z88,(R u56 Z1191 56),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3521⟩,⟨Z495,(R u21 Z1452 21),Z2593,Z3946⟩,⟨Z777,(R u15 Z1569 15),(R u57 Z2918 57),Z4074⟩,⟨Z992,(R u108 Z1852 108),Z3193,Z992⟩⟩,⟨⟨(R u76 Z175 76),Z1235,(R u101 Z2311 101),Z3637⟩,⟨(R u76 Z546 76),Z1501,Z2646,Z3996⟩,⟨(R u21 (R u1 Z849 1) 21),Z1608,(R u121 Z2938 121),(R (R Z4105 u36 36) u48 48)⟩,⟨(R u21 Z1057 21),(R u101 (R Z1904 u69 69) 101),Z3260,(R u21 Z1057 21)⟩⟩,⟨⟨Z359,Z1294,Z2376,Z3746⟩,⟨(R (R Z666 u69 69) u79 79),Z1521,(R u37 (R u21 Z2716 21) 37),Z4027⟩,⟨Z921,(R Z1657 u92 92),(R u121 Z2980 121),(R Z4135 u48 48)⟩,⟨(R u85 Z1103 85),(R u37 Z1959 37),Z3327,(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1157 85),Z2117,Z3489⟩,⟨(R u65 Z450 65),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2548,Z3899⟩,⟨(R u15 Z729 15),Z1551,(R u56 Z2815 56),(R Z4056 u48 48)⟩,⟨Z962,Z1765,(R u121 Z3144 121),Z962⟩⟩,⟨⟨(R u1 Z102 1),Z1196,(R u108 (R u76 Z2258 76) 108),Z3559⟩,⟨(R u76 Z499 76),(R u21 Z1461 21),Z2613,Z3951⟩,⟨Z791,(R u15 Z1573 15),(R u57 Z2926 57),(R Z4080 u36 36)⟩,⟨(R (R Z1015 u28 28) u148 148),(R u37 Z1875 37),Z3207,(R (R Z1015 u28 28) u148 148)⟩⟩,⟨⟨(R u76 Z184 76),(R u57 Z1248 57),Z2335,Z3645⟩,⟨(R u108 (R u76 Z598 76) 108),Z1507,Z2651,Z4002⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u121 Z2945 121),(R Z4109 u36 36)⟩,⟨(R u85 Z1066 85),(R u37 Z1908 37),Z3293,(R u85 Z1066 85)⟩⟩,⟨⟨(R Z374 u136 136),(R (R Z1310 u28 28) u154 154),(R u15 Z2395 15),Z3767⟩,⟨Z677,Z1529,(R u101 (R u85 Z2742 85) 101),Z4035⟩,⟨Z925,(R u37 (R u1 Z1677 1) 37),(R u121 Z3036 121),Z4141⟩,⟨(R u85 Z1108 85),(R u37 Z1971 37),Z3353,(R u85 Z1108 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u21 Z1130 21),(R u101 Z1995 101),Z3388⟩,⟨Z401,Z1331,Z2416,Z3816⟩,⟨Z687,Z1537,(R u56 Z2768 56),Z4042⟩,⟨Z932,(R u101 (R u65 Z1704 65) 101),(R u57 Z3106 57),Z4152⟩⟩,⟨⟨(R u1 Z44 1),(R u85 Z1168 85),(R (R Z2143 u44 44) u170 170),Z3498⟩,⟨Z477,(R Z1388 u92 92),(R Z2565 u178 178),Z3908⟩,⟨(R u15 Z736 15),(R u15 Z1559 15),(R Z2855 u120 120),Z4064⟩,⟨Z971,Z1799,Z3175,Z971⟩⟩,⟨⟨(R u65 Z128 65),(R u56 Z1202 56),(R u37 Z2278 37),Z3601⟩,⟨Z512,(R u85 Z1475 85),Z2627,Z3960⟩,⟨Z817,Z1586,(R u121 Z2931 121),(R Z4086 u48 48)⟩,⟨(R Z1037 u92 92),(R u37 (R Z1888 u5 5) 37),(R (R (R Z3232 u59 59) u64 64) u191 191),(R Z1037 u92 92)⟩⟩,⟨⟨Z284,(R u121 Z1268 121),(R Z2353 u48 48),Z3665⟩,⟨(R u15 Z619 15),Z1514,(R u60 Z2662 60),Z4017⟩,⟨Z898,Z1634,(R u57 Z2951 57),Z4123⟩,⟨(R u21 Z1078 21),(R u37 Z1914 37),Z3317,(R u21 Z1078 21)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u21 Z1140 21),(R (R Z2033 u36 36) u48 48),Z3418⟩,⟨(R u1 Z414 1),(R Z1338 u92 92),(R u108 Z2478 108),Z3854⟩,⟨(R Z692 u142 142),Z1541,Z2796,Z4049⟩,⟨Z942,(R Z1735 u36 36),(R u57 Z3118 57),Z4160⟩⟩,⟨⟨(R u65 Z69 65),Z1188,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3506⟩,⟨(R u76 Z486 76),(R Z1392 u92 92),Z2590,Z3943⟩,⟨(R u15 Z744 15),(R u15 Z1563 15),(R (R (R u56 Z2881 56) u64 64) u184 184),Z4071⟩,⟨Z985,Z1813,(R (R Z3181 u64 64) u190 190),Z985⟩⟩,⟨⟨Z141,Z1220,(R u37 Z2290 37),Z3613⟩,⟨(R u15 Z531 15),(R u85 Z1493 85),Z2643,Z3988⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1600 u79 79),(R u121 Z2935 121),Z4102⟩,⟨(R u21 Z1044 21),(R u101 Z1894 101),Z3252,(R u21 Z1044 21)⟩⟩,⟨⟨(R u15 Z317 15),(R u121 Z1280 121),Z2369,Z3689⟩,⟨(R Z643 u5 5),Z1518,Z2683,(R Z4022 u36 36)⟩,⟨Z906,(R Z1654 u92 92),(R u57 Z2956 57),Z4132⟩,⟨(R u21 Z1083 21),(R u101 Z1939 101),Z3322,(R u21 Z1083 21)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u21 Z1145 21),(R u121 Z2102 121),Z3471⟩,⟨(R u65 Z441 65),Z1353,(R u121 Z2516 121),Z3871⟩,⟨Z721,Z1545,Z2806,(R Z4053 u36 36)⟩,⟨Z946,Z1757,(R u121 Z3137 121),Z946⟩⟩,⟨⟨(R u1 Z90 1),Z1193,Z2214,Z3524⟩,⟨(R u76 Z496 76),(R u21 Z1455 21),Z2594,Z3948⟩,⟨(R u15 Z779 15),(R u15 Z1570 15),(R u57 Z2923 57),Z4077⟩,⟨(R (R Z1011 u28 28) u148 148),(R u108 Z1861 108),Z3199,(R (R Z1011 u28 28) u148 148)⟩⟩,⟨⟨(R u76 Z178 76),(R u57 Z1239 57),(R u101 Z2320 101),Z3639⟩,⟨(R u76 Z548 76),Z1503,Z2647,Z3998⟩,⟨(R u85 (R u65 Z862 65) 85),Z1614,(R u121 Z2941 121),(R Z4106 u36 36)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z1905,Z3261,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z360,Z1296,Z2377,Z3749⟩,⟨(R (R Z668 u69 69) u79 79),Z1524,(R u37 (R u21 Z2719 21) 37),Z4032⟩,⟨Z922,(R Z1658 u92 92),(R u121 Z2981 121),(R Z4136 u48 48)⟩,⟨(R u85 Z1104 85),(R u37 Z1960 37),Z3328,(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1158 85),Z2135,Z3491⟩,⟨Z455,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2551,Z3900⟩,⟨(R u15 Z730 15),Z1553,Z2832,Z4057⟩,⟨Z967,Z1782,Z3158,Z967⟩⟩,⟨⟨(R u1 Z103 1),(R u56 Z1197 56),(R u108 (R u76 Z2262 76) 108),Z3560⟩,⟨(R u76 Z501 76),(R u21 Z1462 21),(R (R Z2615 u59 59) u179 179),(R Z3952 u48 48)⟩,⟨(R (R Z803 u12 12) u48 48),Z1575,(R u57 Z2927 57),Z4082⟩,⟨Z1016,(R u37 Z1876 37),Z3208,Z1016⟩⟩,⟨⟨(R u76 Z185 76),(R u57 Z1251 57),Z2336,Z3649⟩,⟨(R u108 (R u76 Z600 76) 108),Z1510,(R u60 (R u56 Z2652 56) 60),Z4004⟩,⟨Z883,(R (R (R Z1629 u28 28) u64 64) u160 160),(R u60 (R u57 Z2947 57) 60),(R Z4112 u36 36)⟩,⟨(R u85 Z1069 85),(R u37 Z1910 37),Z3294,(R u85 Z1069 85)⟩⟩,⟨⟨(R Z376 u136 136),(R (R Z1311 u28 28) u154 154),Z2399,Z3769⟩,⟨Z678,Z1530,(R u101 (R u85 Z2746 85) 101),Z4037⟩,⟨Z926,(R u37 (R u1 Z1678 1) 37),(R u121 Z3038 121),Z4142⟩,⟨(R u85 Z1109 85),(R u37 Z1972 37),Z3359,(R u85 Z1109 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u21 Z1131 21),(R u101 Z1996 101),Z3412⟩,⟨Z403,(R Z1335 u92 92),(R Z2430 u79 79),Z3817⟩,⟨Z688,Z1538,Z2770,Z4043⟩,⟨Z934,Z1712,(R u57 Z3111 57),Z4153⟩⟩,⟨⟨(R u1 Z45 1),(R u85 Z1170 85),Z2152,Z3500⟩,⟨Z478,(R Z1389 u92 92),(R Z2567 u178 178),(R Z3909 u48 48)⟩,⟨(R u15 Z739 15),Z1560,(R Z2856 u120 120),Z4066⟩,⟨Z972,Z1801,Z3178,Z972⟩⟩,⟨⟨(R u65 Z129 65),Z1213,(R u37 Z2284 37),Z3603⟩,⟨(R u15 Z525 15),(R u85 Z1482 85),Z2630,Z3982⟩,⟨Z819,Z1588,(R u121 Z2932 121),Z4088⟩,⟨(R Z1039 u92 92),(R u101 Z1889 101),(R (R (R Z3233 u59 59) u64 64) u191 191),(R Z1039 u92 92)⟩⟩,⟨⟨Z287,(R u121 Z1271 121),Z2358,Z3666⟩,⟨(R u15 Z621 15),Z1515,(R u60 (R u56 Z2665 56) 60),Z4018⟩,⟨Z899,Z1641,(R u57 Z2952 57),(R Z4124 u48 48)⟩,⟨(R u21 Z1080 21),(R u101 Z1933 101),Z3318,(R u21 Z1080 21)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u21 Z1141 21),(R u57 Z2067 57),Z3420⟩,⟨(R u1 Z420 1),Z1339,Z2485,Z3866⟩,⟨(R Z695 u142 142),Z1542,Z2797,Z4050⟩,⟨Z943,Z1750,(R u57 Z3124 57),Z4167⟩⟩,⟨⟨(R u65 Z70 65),(R u56 Z1189 56),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3517⟩,⟨(R u76 Z488 76),Z1393,Z2591,Z3944⟩,⟨(R (R u15 Z745 15) u143 143),(R u15 Z1565 15),(R (R (R u56 Z2884 56) u64 64) u184 184),Z4072⟩,⟨Z989,(R u108 Z1846 108),(R Z3183 u190 190),Z989⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),Z1225,(R Z2299 u173 173),Z3632⟩,⟨Z532,Z1496,Z2644,(R Z3993 u36 36)⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1603 u79 79),(R u121 Z2936 121),(R Z4103 u36 36)⟩,⟨(R u21 Z1046 21),(R u101 Z1895 101),Z3258,(R u21 Z1046 21)⟩⟩,⟨⟨(R Z323 u5 5),Z1288,Z2370,Z3696⟩,⟨Z650,Z1519,Z2689,(R Z4025 u48 48)⟩,⟨Z908,(R Z1655 u92 92),(R u121 Z2977 121),(R Z4133 u48 48)⟩,⟨(R u21 Z1085 21),(R u101 Z1940 101),Z3323,(R u21 Z1085 21)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1154 u151 151),(R u121 Z2109 121),Z3475⟩,⟨(R u65 Z443 65),Z1355,Z2541,Z3872⟩,⟨Z723,Z1546,(R u56 Z2811 56),Z4054⟩,⟨Z954,Z1758,(R u121 Z3138 121),Z954⟩⟩,⟨⟨(R u1 Z92 1),Z1194,(R u108 (R u76 Z2253 76) 108),Z3525⟩,⟨(R u76 Z497 76),(R u21 Z1456 21),Z2606,(R Z3949 u36 36)⟩,⟨(R u15 Z780 15),Z1571,(R u57 Z2924 57),Z4078⟩,⟨(R (R Z1013 u28 28) u148 148),Z1867,Z3205,(R (R Z1013 u28 28) u148 148)⟩⟩,⟨⟨Z180,(R u57 Z1242 57),Z2325,Z3641⟩,⟨(R Z564 u79 79),Z1504,(R u56 Z2648 56),(R Z3999 u48 48)⟩,⟨(R u85 (R u65 Z868 65) 85),Z1620,(R u121 Z2943 121),(R Z4107 u36 36)⟩,⟨(R u85 Z1060 85),(R u37 Z1906 37),Z3262,(R u85 Z1060 85)⟩⟩,⟨⟨Z370,Z1305,Z2382,Z3756⟩,⟨(R (R Z670 u69 69) u79 79),Z1525,(R u37 (R u21 Z2720 21) 37),Z4033⟩,⟨Z923,(R u37 (R u1 Z1666 1) 37),(R u121 Z2982 121),(R Z4139 u48 48)⟩,⟨(R u85 Z1106 85),(R u37 Z1969 37),Z3351,(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1159 85),(R (R Z2138 u44 44) u170 170),Z3493⟩,⟨Z459,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2560,Z3905⟩,⟨(R u15 Z731 15),(R u15 Z1556 15),Z2849,Z4058⟩,⟨Z968,Z1785,Z3166,Z968⟩⟩,⟨⟨(R u1 Z104 1),Z1199,(R u108 (R u76 Z2264 76) 108),Z3561⟩,⟨Z502,(R u21 Z1464 21),(R (R Z2616 u59 59) u179 179),Z3953⟩,⟨(R u76 Z814 76),Z1580,(R u57 Z2928 57),Z4083⟩,⟨Z1018,(R u37 Z1879 37),Z3209,Z1018⟩⟩,⟨⟨(R u76 Z187 76),(R u57 Z1254 57),Z2346,Z3651⟩,⟨(R u76 Z602 76),Z1511,(R u60 Z2656 60),Z4007⟩,⟨Z894,(R (R Z1630 u64 64) u160 160),(R u60 (R u57 Z2948 57) 60),(R Z4113 u36 36)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u37 Z1911 37),Z3300,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R Z377 u136 136),(R (R Z1312 u28 28) u154 154),(R u15 Z2400 15),Z3773⟩,⟨Z681,Z1532,Z2753,(R Z4038 u36 36)⟩,⟨Z927,(R u101 (R u65 Z1692 65) 101),(R u121 Z3039 121),Z4143⟩,⟨(R u85 Z1111 85),(R u37 Z1973 37),Z3375,(R u85 Z1111 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
