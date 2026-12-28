import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1
import Mathlib
namespace Q7.Orbit123444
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 5 z).toNat + (adjacent 6 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 5) +
      (l.filter w.contains).countP (adjacent 6) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 5 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 5, 6, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 5, 6, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 5 (by decide)
  have h2 := bound 6 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit123444
namespace Q7.Orbit123444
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
    (ports : Ports p a b c d e len = [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit123444
namespace Cert123444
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
end Cert123444
namespace Cert123444
open Q7.Orbit123444
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 5, 6, 56]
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
end Cert123444
namespace Q7.Orbit123444
open Cert123444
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
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444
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
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 5 6 56 = [1, 2, 3, 4, 4, 4] := by decide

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
end Q7.Orbit123444

namespace Q7.Orbit123444
open Cert123444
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit123444


open Q7.Orbit123444 Cert123444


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
private def s2475980 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3391851) (lf 286725) (lf 286725)) (lf 1400875) (lf 5167996997) (lf 7584194637)) (node (node (lf 1695903) (lf 14362386518) (lf 1695903) (lf 1695903)) (lf 3691405331) (lf 12544200348022960848916) (lf 25502253148)) (node (node (lf 13745439023113) (lf 15436226662) (lf 13745439023113) (lf 13745439023113)) (lf 33539064504349) (lf 6510321741) (lf 3277077)) (node (node (lf 123705863954585) (lf 117660629778496) (lf 123705863954585) (lf 123705863954585)) (lf 5167947843) (lf 6913024035) (lf 3440961))) (node (node (node (lf 172037) (lf 3391859) (lf 172037) (lf 172037)) (lf 7315365933) (lf 7449747535) (lf 61030076833871)) (node (node (lf 1812127763) (lf 10201653272) (lf 1812127763) (lf 1812127763)) (lf 34638307581975) (lf 122610110881991) (lf 17249018081)) (node (node (lf 3959644179) (lf 126454038577176) (lf 3959644179) (lf 3959644179)) (lf 105565801250972) (lf 123709890928797) (lf 3440927)) (node (node (lf 11476983971) (lf 14227947604) (lf 11476983971) (lf 11476983971)) (lf 56630151028807) (lf 13208364209366475784230) (lf 3457353))) (node (node (node (lf 40134926082057) (lf 3391869) (lf 40134926082057) (lf 40134926082057)) (lf 7449600047) (lf 62127843434569) (lf 1657386792662171728)) (node (node (lf 83417800140907063963435012) (lf 14362402902) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12953510041) (lf 136903762043033) (lf 3293443)) (node (node (lf 14832345237) (lf 100067638165556) (lf 14832345237) (lf 14832345237)) (lf 12819292335) (lf 14967038159) (lf 3424553)) (node (node (lf 1368103) (lf 16643981418) (lf 1368103) (lf 1368103)) (lf 7896134315035445444742) (lf 132506789404841) (lf 3490133))) (node (node (node (lf 1417373) (lf 10201636888) (lf 1417373) (lf 1417373)) (lf 91880723694654925561987088) (lf 8855378520966094717072) (lf 811091)) (node (node (lf 47832447049751) (lf 12080783412) (lf 47832447049751) (lf 47832447049751)) (lf 1116998272919437480) (lf 6376104019) (lf 3244301)) (node (node (lf 14966595743) (lf 123157516910646) (lf 14966595743) (lf 14966595743)) (lf 9445602264933595480224) (lf 141302345490641) (lf 3408183)) (node (lf 127005875298467) (lf 128107132035271) (lf 61030076604459) (lf 3473761)))) (node (node (node (node (lf 1204357) (lf 3162479) (lf 1204357) (lf 1204357)) (lf 10994520702001000833058) (lf 7315497029) (lf 893005)) (node (node (lf 139273) (lf 15436128358) (lf 139273) (lf 139273)) (lf 33538661834789) (lf 990910679573102740) (lf 208914457788476)) (node (node (lf 1261021641035644936) (lf 16107315312) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 35738221977645) (lf 761941) (lf 3277079)) (node (node (lf 8264866511433774596240) (lf 131954281152576) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 5704851525) (lf 7315677221) (lf 3457347))) (node (node (node (lf 1220741) (lf 3539315) (lf 1220741) (lf 1220741)) (lf 15906218149) (lf 7449731143) (lf 13503516619794991923246)) (node (node (lf 82814444134824463330082835) (lf 12080701492) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1396146124410372118) (lf 118761685827734) (lf 17248821441)) (node (node (lf 1946378261) (lf 98967321215016) (lf 1946378261) (lf 1946378261)) (lf 35738356244527) (lf 6510338135) (lf 3277089)) (node (node (lf 2751766563) (lf 126458199326806) (lf 2751766563) (lf 2751766563)) (lf 98530627489893313900199942) (lf 131407277777095) (lf 3342667))) (node (node (node (lf 6198790635083801870468) (lf 3506557) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 12819226791) (lf 62128917192781) (lf 1657386792527724592)) (node (node (lf 117110136316053) (lf 15436144742) (lf 117110136316053) (lf 117110136316053)) (lf 16711606425) (lf 136903762026697) (lf 3416479)) (node (node (lf 2214846487) (lf 116560312827956) (lf 2214846487) (lf 2214846487)) (lf 35738356162593) (lf 53332690051105) (lf 3162411)) (node (lf 56628003282983) (lf 44535120453701) (lf 136905372803273) (lf 3424599))) (node (node (node (lf 253969) (lf 12080685108) (lf 253969) (lf 253969)) (lf 132504104607919) (lf 5704933443) (lf 2039929)) (node (node (lf 118207768879251) (lf 1187898) (lf 118207768879251) (lf 118207768879251)) (lf 33539064487963) (lf 6241738779) (lf 3162383)) (node (node (lf 1318945) (lf 136351656640566) (lf 1318945) (lf 1318945)) (lf 5570601027) (lf 9445746397716005191888) (lf 3522871)) (node (lf 8486322021408760414342) (lf 8560226109437932765320) (lf 13355929156955920744490) (lf 3375461)))) (node (node (node (node (lf 1335431) (lf 3342703) (lf 1335431) (lf 1335431)) (lf 1417261) (lf 14832771277) (lf 15906472108)) (node (node (lf 1187977) (lf 16107217008) (lf 1187977) (lf 1187977)) (lf 1387141674136125476) (lf 990910679573102740) (lf 2105535)) (node (node (lf 10805780631) (lf 98966247473176) (lf 10805780631) (lf 10805780631)) (lf 4362575901) (lf 53332555767885) (lf 3473689)) (node (node (lf 2885984291) (lf 123158724870216) (lf 2885984291) (lf 2885984291)) (lf 117111747322053) (lf 195720318304292) (lf 3293509))) (node (node (node (lf 73735) (lf 3424633) (lf 73735) (lf 73735)) (lf 3288719403) (lf 14966989007) (lf 16175194319)) (node (node (lf 29138736029715) (lf 1105978) (lf 29138736029715) (lf 29138736029715)) (lf 12282290327) (lf 119311441764553) (lf 141303419248833)) (node (node (lf 4093911069) (lf 109962437656616) (lf 4093911069) (lf 4093911069)) (lf 34638576148527) (lf 53332690001951) (lf 3227941)) (node (node (lf 29140078370853) (lf 126458870415456) (lf 29140078370853) (lf 29140078370853)) (lf 127007083520195) (lf 130857454854342) (lf 3211601))) (node (node (node (lf 368669) (lf 1105925) (lf 368669) (lf 368669)) (lf 1450033) (lf 101553901350691461298487312) (lf 132507192074417)) (node (node (lf 1237015) (lf 16107233392) (lf 1237015) (lf 1237015)) (lf 12148088985) (lf 123709622395033) (lf 3547567)) (node (node (lf 4228112411) (lf 12080463924) (lf 4228112411) (lf 4228112411)) (lf 1441187619047604256) (lf 12986944728738600452128) (lf 3211569)) (node (lf 88858040197222780681601030) (lf 1477224663142154308) (lf 1080992019110232232) (lf 3359067))) (node (node (node (lf 9961593105864873607174) (lf 1089594) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7084346957107568115856) (lf 5839151123) (lf 3080313)) (node (node (lf 118209782145171) (lf 13422960712) (lf 118209782145171) (lf 118209782145171)) (lf 11584834534455803985946) (lf 5570650139) (lf 3293455)) (node (node (lf 53330676293663) (lf 14362001466) (lf 53330676293663) (lf 53330676293663)) (lf 97322144410151951708749891) (lf 9445746397715736690848) (lf 3522875)) (node (lf 22542605918217) (lf 1663051) (lf 62129722712141) (lf 3506533)))) (node (node (node (node (lf 1597603) (lf 3457393) (lf 1597603) (lf 1597603)) (lf 4094042157) (lf 1695823) (lf 62129856929871)) (node (node (lf 1204243) (lf 1187847) (lf 1204243) (lf 1204243)) (lf 12685058197) (lf 12617996332616565440534) (lf 1827007)) (node (node (lf 17044376608787) (lf 109961363914776) (lf 17044376608787) (lf 17044376608787)) (lf 106115557138605) (lf 6510321693) (lf 3277083)) (node (node (lf 6644097059) (lf 136352864600136) (lf 6644097059) (lf 6644097059)) (lf 1630279) (lf 1892455) (lf 3342663))) (node (node (node (lf 1122439) (lf 3539321) (lf 1122439) (lf 1122439)) (lf 4228243499) (lf 16040845519) (lf 1080995317645164718)) (node (node (lf 29139004497941) (lf 13422878792) (lf 29139004497941) (lf 29139004497941)) (lf 12282405033) (lf 136904298930391) (lf 3219847)) (node (node (lf 6241624093) (lf 126455112319016) (lf 6241624093) (lf 6241624093)) (lf 106115691372703) (lf 15101321431) (lf 3227943)) (node (node (lf 88253503491431971867082756) (lf 15435907174) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 118211393151171) (lf 1071984270166769830) (lf 3375445))) (node (node (node (lf 1679505) (lf 1187845) (lf 1679505) (lf 1679505)) (lf 35737416605737) (lf 123709085556937) (lf 8892402629997261095088)) (node (node (lf 47830836387863) (lf 10201735192) (lf 47830836387863) (lf 47830836387863)) (lf 16711688361) (lf 9150593986187843240088) (lf 3227913)) (node (node (lf 6375858207) (lf 105565330604086) (lf 6375858207) (lf 6375858207)) (lf 12953575585) (lf 141302345490653) (lf 3473717)) (node (lf 127004935774371) (lf 114912455614661) (lf 61030211084331) (lf 3318163))) (node (node (node (lf 1302663) (lf 13422862408) (lf 1302663) (lf 1302663)) (lf 3557187619) (lf 46734814781461) (lf 17249018073)) (node (node (lf 7896026202252887867526) (lf 14362484822) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 35738222026805) (lf 1558296054108602394) (lf 3522835)) (node (node (lf 53330676293657) (lf 16107044922) (lf 53330676293657) (lf 53330676293657)) (lf 42336097181763) (lf 811075) (lf 3309887)) (node (lf 1333091880732508168) (lf 7181262915) (lf 7315742765) (lf 3424615))))) (node (node (node (node (node (lf 548869) (lf 3441003) (lf 548869) (lf 548869)) (lf 58827831877675) (lf 5436448837) (lf 7584194605)) (node (node (lf 1695919) (lf 15033171973) (lf 1695919) (lf 1695919)) (lf 3959840803) (lf 1531274456545656852) (lf 25502253116)) (node (node (lf 18143619768329) (lf 868369) (lf 18143619768329) (lf 18143619768329)) (lf 4094124085) (lf 794717) (lf 3326229)) (node (node (lf 123708011454623) (lf 123158187999296) (lf 123708011454623) (lf 123708011454623)) (lf 5704818755) (lf 7181459523) (lf 3473729))) (node (node (node (lf 303109) (lf 3424627) (lf 303109) (lf 303109)) (lf 90673421238059478307651620) (lf 5302214727) (lf 61030076833839)) (node (node (lf 3422740499) (lf 11274616839) (lf 3422740499) (lf 3422740499)) (lf 11437260579116744491030) (lf 122609976533143) (lf 17249018049)) (node (node (lf 10404224882845128286226) (lf 10201415704) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 103915929829532) (lf 123160135041180) (lf 3522847)) (node (node (lf 93469629776035) (lf 131955623329876) (lf 93469629776035) (lf 93469629776035)) (lf 56630687899719) (lf 1612345298024710182) (lf 3490121))) (node (node (node (lf 79790579942186610048679940) (lf 3416479) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 11879702695) (lf 62128917192783) (lf 1657386792662171696)) (node (node (lf 83418980732527781374738436) (lf 15033171975) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 16711688375) (lf 123709622493385) (lf 3318163)) (node (node (lf 14832607389) (lf 12080070708) (lf 14832607389) (lf 14832607389)) (lf 12819292319) (lf 14967038111) (lf 3457321)) (node (node (lf 30239321546787) (lf 136355548954736) (lf 30239321546787) (lf 30239321546787)) (lf 8486430125394151096454) (lf 136904835915977) (lf 3539285))) (node (node (node (lf 1679517) (lf 11274616837) (lf 1679517) (lf 1679517)) (lf 91882494582086001678942224) (lf 8855446076609906966672) (lf 811059)) (node (node (lf 84022336846697872777953286) (lf 12214255633) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1116998272919339160) (lf 6376104011) (lf 3260685)) (node (node (lf 12819095703) (lf 126456051843126) (lf 12819095703) (lf 12819095703)) (lf 1597507) (lf 123710025113761) (lf 3424567)) (node (lf 127005875364007) (lf 128107668906181) (lf 13355938164705535475786) (lf 3490145)))) (node (node (node (node (lf 1335429) (lf 3244399) (lf 1335429) (lf 1335429)) (lf 10994736874783114616866) (lf 7315628109) (lf 892973)) (node (node (lf 270353) (lf 868357) (lf 270353) (lf 270353)) (lf 33538661834773) (lf 120960776315028) (lf 208914457788476)) (node (node (lf 1261025489527685128) (lf 16643981329) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 35738221977629) (lf 6241820701) (lf 3375385)) (node (node (lf 8265006124671624773776) (lf 136352327729216) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 5704884293) (lf 6644342821) (lf 3178821))) (node (node (node (lf 1351813) (lf 3252619) (lf 1351813) (lf 1351813)) (lf 15906349229) (lf 7449862223) (lf 16175194343)) (node (node (lf 10134659219) (lf 12214255623) (lf 10134659219) (lf 10134659219)) (lf 1396149973036613654) (lf 999917878962077846) (lf 141303956250849)) (node (node (lf 4093878299) (lf 100066832859176) (lf 4093878299) (lf 4093878299)) (lf 35738356244511) (lf 6510338127) (lf 3522851)) (node (node (lf 29140078338083) (lf 14362165334) (lf 29140078338083) (lf 29140078338083)) (lf 98531217785703672605851654) (lf 131407277777063) (lf 3457357))) (node (node (node (lf 237585) (lf 3539325) (lf 237585) (lf 237585)) (lf 16040452263) (lf 62128917192777) (lf 132507192107241)) (node (node (lf 117110136348821) (lf 868359) (lf 117110136348821) (lf 117110136348821)) (lf 12953493673) (lf 119311307448473) (lf 3449251)) (node (node (lf 4228128799) (lf 117659824472116) (lf 4228128799) (lf 4228128799)) (lf 35738221944865) (lf 53332689952801) (lf 3195179)) (node (lf 56628540153895) (lf 40136939708425) (lf 136905372803241) (lf 3473751))) (node (node (node (lf 385041) (lf 12214255621) (lf 385041) (lf 385041)) (lf 132503030833321) (lf 5704933395) (lf 3080313)) (node (node (lf 118208171548823) (lf 12885426193) (lf 118208171548823) (lf 118208171548823)) (lf 33539064422427) (lf 6376022091) (lf 3211535)) (node (node (lf 35736342749213) (lf 12885426234) (lf 35736342749213) (lf 35736342749213)) (lf 5033746499) (lf 8302034753247350751392) (lf 3359035)) (node (lf 8486322024707295297670) (lf 8560262138234951729288) (lf 1941613) (lf 3391845)))) (node (node (node (node (lf 1597575) (lf 3375473) (lf 1597575) (lf 1597575)) (lf 3288703019) (lf 15906513101) (lf 131957301805228)) (node (node (lf 1319057) (lf 16643981317) (lf 1319057) (lf 1319057)) (lf 1387141674136125460) (lf 1761367) (lf 17248936159)) (node (node (lf 14563877015) (lf 100065759117336) (lf 14563877015) (lf 14563877015)) (lf 4094074925) (lf 6510321749) (lf 3490073)) (node (node (lf 3422855203) (lf 126457259802696) (lf 3422855203) (lf 3422855203)) (lf 918844288368394372) (lf 195719646969892) (lf 3342661))) (node (node (node (lf 188423) (lf 3449251) (lf 188423) (lf 188423)) (lf 3288719399) (lf 16040730831) (lf 16175194287)) (node (node (lf 46730922074131) (lf 12885426183) (lf 46730922074131) (lf 46730922074131)) (lf 105015642742935) (lf 136903762043093) (lf 3162371)) (node (node (lf 6241394717) (lf 116559507521576) (lf 6241394717) (lf 6241394717)) (lf 34638576148511) (lf 6376054863) (lf 3309861)) (node (node (lf 3020234789) (lf 15033253984) (lf 3020234789) (lf 3020234789)) (lf 118211393167559) (lf 130857454854310) (lf 3244369))) (node (node (node (lf 9887797121271134814212) (lf 1089543) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 35737416622121) (lf 123709085573321) (lf 132507191877809)) (node (node (lf 30238247673875) (lf 16643981319) (lf 30238247673875) (lf 30238247673875)) (lf 16711590057) (lf 136904298930329) (lf 3383707)) (node (node (lf 6375596059) (lf 131953475846196) (lf 6375596059) (lf 6375596059)) (lf 1441187618913386528) (lf 1585320401457250336) (lf 3375413)) (node (lf 88859811084653856798556166) (lf 1477220814650114056) (lf 1117020816129196200) (lf 3391835))) (node (node (node (lf 1302673) (lf 12885426181) (lf 1302673) (lf 1302673)) (lf 8855301943827497287824) (lf 680003) (lf 3080313)) (node (node (lf 118209782210711) (lf 14227767313) (lf 118209782210711) (lf 118209782210711)) (lf 11584825526706189451290) (lf 1558297154291384394) (lf 3326223)) (node (node (lf 35736342732825) (lf 15033172026) (lf 35736342732825) (lf 35736342732825)) (lf 13356277955) (lf 9445746396616225063072) (lf 3277117)) (node (lf 26940786647049) (lf 5302231115) (lf 62129722712109) (lf 3539301)))) (node (node (node (node (lf 873787397950718084) (lf 3482023) (lf 873787397950718084) (lf 873787397950718084)) (lf 7315267629) (lf 5436465227) (lf 62129856929839)) (node (node (lf 1543675923) (lf 1105937) (lf 1543675923) (lf 1543675923)) (lf 103366241058964) (lf 1540282755446358038) (lf 16040845503)) (node (node (lf 32437539397651) (lf 116558433779736) (lf 32437539397651) (lf 32437539397651)) (lf 106115557138589) (lf 6241820749) (lf 3490077)) (node (node (lf 6644129827) (lf 117661971955796) (lf 6644129827) (lf 6644129827)) (lf 47833655337027) (lf 61029808136231) (lf 3375433))) (node (node (node (lf 1237127) (lf 3187075) (lf 1237127) (lf 1237127)) (lf 7449468971) (lf 8781650092566125297862) (lf 1974385)) (node (node (lf 46731190542357) (lf 14227767303) (lf 46731190542357) (lf 46731190542357)) (lf 12282405017) (lf 123709622509721) (lf 3227907)) (node (node (lf 85837127663781805736280084) (lf 11275157544) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 12953575607) (lf 123710025162911) (lf 3309863)) (node (node (lf 99517145063587) (lf 131956831289446) (lf 99517145063587) (lf 99517145063587)) (lf 127007486173379) (lf 130857387475110) (lf 3391829))) (node (node (node (lf 1286277) (lf 1089553) (lf 1286277) (lf 1286277)) (lf 62125695672361) (lf 132506252353741) (lf 9445818464107209818288)) (node (node (lf 47832447000599) (lf 11274616849) (lf 47832447000599) (lf 47832447000599)) (lf 16711688345) (lf 9150562459341049888920) (lf 3260681)) (node (node (lf 86441664369572614550798358) (lf 109963377180726) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 17248559295) (lf 123710025212065) (lf 3506485)) (node (lf 127005338443943) (lf 128106595147973) (lf 59930565173323) (lf 3375457))) (node (node (node (lf 1433735) (lf 14227767301) (lf 1433735) (lf 1433735)) (lf 3557187603) (lf 1531274456545771588) (lf 16712016089)) (node (node (lf 7896026205551422750854) (lf 15033171985) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 35738222026797) (lf 1558297153620230170) (lf 3178773)) (node (node (lf 87045020344130017658339344) (lf 16643981370) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 46734143692867) (lf 811043) (lf 3350935)) (node (lf 1333091880732491784) (lf 12175328513094859710530) (lf 7315742797) (lf 3457383))))) (node (node (node (node (node (lf 548899) (lf 3457387) (lf 548899) (lf 548899)) (lf 58827831894059) (lf 6241787981) (lf 7584194637)) (node (node (lf 927837191354318982) (lf 15033475168) (lf 927837191354318982) (lf 927837191354318982)) (lf 3959840787) (lf 119311307415701) (lf 25502122044)) (node (node (lf 10330320810210796666888) (lf 1187946) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 4094124077) (lf 6510321693) (lf 3211543)) (node (node (lf 123708011454617) (lf 126456722931776) (lf 123708011454617) (lf 123708011454617)) (lf 46734412161093) (lf 7181459491) (lf 3522881))) (node (node (node (lf 565253) (lf 3473779) (lf 565253) (lf 565253)) (lf 12684992683) (lf 7449731147) (lf 13503521126143666798638)) (node (node (lf 3422773267) (lf 11275395112) (lf 3422773267) (lf 3422773267)) (lf 1396149973036711974) (lf 122060287959238) (lf 17248952545)) (node (node (lf 10604478619) (lf 131951596797976) (lf 10604478619) (lf 10604478619)) (lf 1564735) (lf 121510263619740) (lf 3211553)) (node (node (lf 1351717) (lf 136353669906516) (lf 1351717) (lf 1351717)) (lf 56630687883331) (lf 1612349146650951718) (lf 3539273))) (node (node (node (lf 79791760533807327459983364) (lf 3441021) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 12819243183) (lf 53331750395977) (lf 13577312605488510795824)) (node (node (lf 83418980840616371454885892) (lf 15033491552) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 12282306713) (lf 136904298930389) (lf 3326211)) (node (node (lf 1302559) (lf 105565196386356) (lf 1302559) (lf 1302559)) (lf 864796144030826654) (lf 1008928926440472734) (lf 3506473)) (node (lf 56627600613411) (lf 8486466157489704943750) (lf 136904835915945) (lf 3359063))) (node (node (node (lf 1679533) (lf 11275378728) (lf 1679533) (lf 1679533)) (lf 91882494649641645491191824) (lf 5839167571) (lf 679987)) (node (node (lf 84023517438318590189256710) (lf 12215001142) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 34638710399027) (lf 6241804363) (lf 3293453)) (node (node (lf 14966579351) (lf 12214681654) (lf 14966579351) (lf 14966579351)) (lf 4765294659) (lf 123709890961617) (lf 3473719)) (node (lf 6715398561535624495238) (lf 8560262142083443769540) (lf 13355938164705535475754) (lf 3514795)))) (node (node (node (node (lf 1597573) (lf 3285391) (lf 1597573) (lf 1597573)) (lf 96218878664867) (lf 100344827939109294114947140) (lf 16108069068)) (node (node (lf 401425) (lf 1089642) (lf 401425) (lf 401425)) (lf 29140480991253) (lf 118761551593620) (lf 2105583)) (node (node (lf 1261025489527668744) (lf 16644186232) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 4362575925) (lf 761933) (lf 3408153)) (node (node (lf 1335331) (lf 116561655005256) (lf 1335331) (lf 1335331)) (lf 97926090784102505085681668) (lf 7315431461) (lf 3195205))) (node (node (node (lf 1613957) (lf 3375481) (lf 1613957) (lf 1613957)) (lf 8707709976289488486564) (lf 100949364644900102929465414) (lf 132507192058063)) (node (node (lf 84672462880915) (lf 12214919222) (lf 84672462880915) (lf 84672462880915)) (lf 11437260579116744491030) (lf 122060220711062) (lf 141303956250817)) (node (node (lf 6241361947) (lf 11274764328) (lf 6241361947) (lf 6241361947)) (lf 35738356211759) (lf 6510338079) (lf 3178789)) (node (node (lf 3020202019) (lf 131955757547606) (lf 3020202019) (lf 3020202019)) (lf 98531217821735768159698950) (lf 128108608413863) (lf 3359055))) (node (node (node (lf 368657) (lf 3383707) (lf 368657) (lf 368657)) (lf 16040583343) (lf 101553310987325458780586000) (lf 141303419363561)) (node (node (lf 6641530511650192507012) (lf 1106026) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12953493657) (lf 136903762026649) (lf 3482023)) (node (node (lf 6375612447) (lf 123157382692916) (lf 6375612447) (lf 6375612447)) (lf 1441187619047702576) (lf 1585320401457348688) (lf 3457325)) (node (lf 56628540137507) (lf 44535120453641) (lf 132506789159081) (lf 3490135))) (node (node (node (lf 647185) (lf 12214902838) (lf 647185) (lf 647185)) (lf 132504104607917) (lf 712787) (lf 3080313)) (node (node (lf 118209782161559) (lf 12886089792) (lf 118209782161559) (lf 118209782161559)) (lf 11584834534455804051498) (lf 6376022043) (lf 3244303)) (node (node (lf 35736342749209) (lf 13422362682) (lf 35736342749209) (lf 35736342749209)) (lf 5570650179) (lf 9445746397716005191840) (lf 3391803)) (node (lf 1384489) (lf 8560262142083443769480) (lf 7584194667) (lf 3424613)))) (node (node (node (node (lf 1335443) (lf 3408241) (lf 1335443) (lf 1335443)) (lf 3020251173) (lf 14832738501) (lf 1957999)) (node (node (lf 1450129) (lf 16644087928) (lf 1450129) (lf 1450129)) (lf 1387137825643986964) (lf 47834326425623) (lf 1958111)) (node (node (lf 7969714099905612644488) (lf 10201022488) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 4094074909) (lf 53332555767837) (lf 3522841)) (node (node (lf 2886000675) (lf 13422641224) (lf 2886000675) (lf 2886000675)) (lf 954875284410613892) (lf 1603340847549022244) (lf 3211591))) (node (node (node (lf 319495) (lf 3473785) (lf 319495) (lf 319495)) (lf 4228259887) (lf 14966972615) (lf 16040911055)) (node (node (lf 46731190509587) (lf 12886007872) (lf 46731190509587) (lf 46731190509587)) (lf 104465886920854) (lf 119311441764505) (lf 3187075)) (node (node (lf 4093878293) (lf 117659019165736) (lf 4093878293) (lf 4093878293)) (lf 11732417495893935505438) (lf 6376054815) (lf 3162407)) (node (node (lf 3557105701) (lf 131956428636256) (lf 3557105701) (lf 3557105701)) (lf 127007486189767) (lf 1071984270166769830) (lf 3260753))) (node (node (node (lf 1286289) (lf 1106053) (lf 1286289) (lf 1286289)) (lf 62125695688745) (lf 132505178595529) (lf 9445818464107210014928)) (node (node (lf 47830433718291) (lf 16644104312) (lf 47830433718291) (lf 47830433718291)) (lf 16711590041) (lf 136903761928345) (lf 3178761)) (node (node (lf 4228112407) (lf 136351522422836) (lf 4228112407) (lf 4228112407)) (lf 12953575613) (lf 1585320401323032608) (lf 3391797)) (node (lf 88859811120685952419553286) (lf 1477224663142154248) (lf 1117024664621220008) (lf 3440987))) (node (node (node (lf 1433745) (lf 12885991488) (lf 1433745) (lf 1433745)) (lf 3691421747) (lf 679955) (lf 3080313)) (node (node (lf 6715326495144419672198) (lf 14228267092) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 11584834533905444192282) (lf 1558297154291384346) (lf 3391763)) (node (node (lf 53328528777241) (lf 15435874362) (lf 53328528777241) (lf 53328528777241)) (lf 111063963566275) (lf 843875) (lf 3244351)) (node (lf 1333091880732508196) (lf 7181279307) (lf 893035) (lf 3359079)))) (node (node (node (node (lf 1089541) (lf 3506545) (lf 1089541) (lf 1089541)) (lf 4094009381) (lf 5436465223) (lf 62129856897103)) (node (node (lf 1812111379) (lf 1187975) (lf 1812111379) (lf 1812111379)) (lf 1499191) (lf 1540278906820018198) (lf 140753462083774)) (node (node (lf 3959660571) (lf 117657945423896) (lf 3959660571) (lf 3959660571)) (lf 105565801316524) (lf 6241820701) (lf 3522845)) (node (node (lf 87650737709102135901454371) (lf 123159530176596) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 56629748359235) (lf 1612349146651181126) (lf 3408201))) (node (node (node (lf 1368199) (lf 3219847) (lf 1368199) (lf 1368199)) (lf 4228243495) (lf 1712209) (lf 62129856946257)) (node (node (lf 46732801155093) (lf 14228185172) (lf 46732801155093) (lf 46732801155093)) (lf 16711606453) (lf 136903762043081) (lf 3252619)) (node (node (lf 10805813397) (lf 131952670539816) (lf 10805813397) (lf 10805813397)) (lf 12953575599) (lf 15101321423) (lf 3375401)) (node (node (lf 99517413499043) (lf 136354877866086) (lf 99517413499043) (lf 99517413499043)) (lf 127008023044291) (lf 136905372803303) (lf 3424597))) (node (node (node (lf 1417349) (lf 1187973) (lf 1417349) (lf 1417349)) (lf 62126769446957) (lf 132506252353737) (lf 9445818464106941382832)) (node (node (lf 30238650327059) (lf 11275477032) (lf 30238650327059) (lf 30238650327059)) (lf 16711491737) (lf 9150593986187843141784) (lf 3178765)) (node (node (lf 10805829783) (lf 116560447045686) (lf 10805829783) (lf 10805829783)) (lf 12953559217) (lf 123710025179345) (lf 3522869)) (node (lf 127005875314855) (lf 110514274869385) (lf 61030076801099) (lf 3408225))) (node (node (node (lf 1695879) (lf 14228168788) (lf 1695879) (lf 1695879)) (lf 3959873587) (lf 1531274456545771540) (lf 140754200363224)) (node (node (lf 1253401) (lf 15033573472) (lf 1253401) (lf 1253401)) (lf 4362575931) (lf 1810525) (lf 3195157)) (node (node (lf 87046200935750735069642768) (lf 109964048269376) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 4899512387) (lf 7181492323) (lf 3375425)) (node (lf 11879653543) (lf 13691871426) (lf 7315742765) (lf 3539303))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3506539) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 58827831861283) (lf 6241755205) (lf 7584194605)) (node (node (lf 1187857) (lf 15435874309) (lf 1187857) (lf 1187857)) (lf 1482805) (lf 120960776315076) (lf 208914457788476)) (node (node (lf 1261025489527685140) (lf 16107044881) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 4094124061) (lf 6241820749) (lf 3227927)) (node (node (lf 7084274890716363292816) (lf 12885770304) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 5167980613) (lf 7315677253) (lf 3547567))) (node (node (node (lf 1122437) (lf 3506547) (lf 1122437) (lf 1122437)) (lf 15906250925) (lf 6375989319) (lf 13503521126143398363182)) (node (node (lf 5570256915) (lf 12080021511) (lf 5570256915) (lf 5570256915)) (lf 1396149973036711958) (lf 122060287959190) (lf 17248952513)) (node (node (lf 10470252690) (lf 136349643374616) (lf 10470252690) (lf 10470252690)) (lf 35738356244535) (lf 1826911) (lf 3244321)) (node (node (lf 29139809902627) (lf 123159664394326) (lf 29139809902627) (lf 29139809902627)) (lf 56630687948871) (lf 13208364209366475784230) (lf 3162443))) (node (node (node (lf 79791760605864921497911300) (lf 3473789) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 16040468655) (lf 62127843418185) (lf 1657386792661942320)) (node (node (lf 117110136283283) (lf 15435874311) (lf 117110136283283) (lf 117110136283283)) (lf 16711606441) (lf 123709622493337) (lf 3350935)) (node (node (lf 2214846491) (lf 109963242962996) (lf 2214846491) (lf 2214846491)) (lf 1581121) (lf 1843297) (lf 3522857)) (node (lf 30239724216359) (lf 1646665) (lf 128108608430249) (lf 3408215))) (node (node (node (lf 918828892453732484) (lf 12080021509) (lf 918828892453732484) (lf 918828892453732484)) (lf 132503030849705) (lf 696403) (lf 203416228479026)) (node (node (lf 84023517546408279781031942) (lf 475153) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 34638710399019) (lf 6241804315) (lf 3326221)) (node (node (lf 8191210140627843104918) (lf 131953610063926) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 5033730115) (lf 141302345474265) (lf 3506487)) (node (lf 8486285992611741450374) (lf 7969930299079227113608) (lf 13355938164705535279146) (lf 3539297)))) (node (node (node (node (lf 1204359) (lf 3309935) (lf 1204359) (lf 1204359)) (lf 11544125602) (lf 14027432133) (lf 16108069036)) (node (node (lf 663569) (lf 16107044869) (lf 663569) (lf 663569)) (lf 33538661720085) (lf 120960574849172) (lf 2105567)) (node (node (lf 10268893333) (lf 92369177608216) (lf 10268893333) (lf 10268893333)) (lf 4362575917) (lf 761885) (lf 3424537)) (node (node (lf 2617548835) (lf 117661166649416) (lf 2617548835) (lf 2617548835)) (lf 117111478853827) (lf 195720318304324) (lf 3227973))) (node (node (node (lf 1105927) (lf 3408249) (lf 1105927) (lf 1105927)) (lf 1433647) (lf 14027448519) (lf 132507192058031)) (node (node (lf 1220629) (lf 475143) (lf 1220629) (lf 1220629)) (lf 12819292311) (lf 123709622509781) (lf 141303956119745)) (node (node (lf 2214830101) (lf 105564391079976) (lf 2214830101) (lf 2214830101)) (lf 35738356211743) (lf 53332690001999) (lf 3195173)) (node (node (lf 3557072931) (lf 136353804124246) (lf 3557072931) (lf 3557072931)) (lf 118210990497987) (lf 131407143297191) (lf 3178833))) (node (node (node (lf 630801) (lf 57349) (lf 630801) (lf 630801)) (lf 8781505959783715651750) (lf 101553901283135817486237712) (lf 132507192074449)) (node (node (lf 7822122132367603810436) (lf 16107044871) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 16711688373) (lf 136904298930377) (lf 3514795)) (node (node (lf 2080595991) (lf 126455917625396) (lf 2080595991) (lf 2080595991)) (lf 1441187619047702560) (lf 1585320401457348640) (lf 3178801)) (node (lf 56628540203047) (lf 44535120437257) (lf 136904835670185) (lf 3539287))) (node (node (node (lf 647199) (lf 475141) (lf 647199) (lf 647199)) (lf 132504104607913) (lf 5839151171) (lf 3080313)) (node (node (lf 118208171532435) (lf 13422362641) (lf 118208171532435) (lf 118208171532435)) (lf 11584834534455804051482) (lf 6375956507) (lf 3260687)) (node (node (lf 53328528793625) (lf 14227767354) (lf 53328528793625) (lf 53328528793625)) (lf 6644392003) (lf 9445746397716005126304) (lf 3440955)) (node (lf 26940786663461) (lf 8560262142083443753096) (lf 7584194667) (lf 3457381)))) (node (node (node (node (lf 1597587) (lf 3441009) (lf 1597587) (lf 1597587)) (lf 3288703013) (lf 15906611405) (lf 62129856929895)) (node (node (lf 1712273) (lf 139271) (lf 1712273) (lf 1712273)) (lf 1387141674136010772) (lf 1540282755446358086) (lf 1958079)) (node (node (lf 1269787) (lf 105563317338136) (lf 1269787) (lf 1269787)) (lf 95507501207548606221221916) (lf 6510321741) (lf 3162395)) (node (node (lf 3422871587) (lf 131954818023496) (lf 3422871587) (lf 3422871587)) (lf 954875284611965060) (lf 195720318058532) (lf 3227975))) (node (node (node (lf 581639) (lf 3506553) (lf 581639) (lf 581639)) (lf 7449485359) (lf 16040714439) (lf 16040911023)) (node (node (lf 46732801122323) (lf 13422362631) (lf 46732801122323) (lf 46732801122323)) (lf 12953510069) (lf 123709622509769) (lf 3195139)) (node (node (lf 6241361941) (lf 123156577386536) (lf 6241361941) (lf 6241361941)) (lf 11732412989545260630046) (lf 123710025162959) (lf 3211559)) (node (node (lf 3557138469) (lf 136354475212896) (lf 3557138469) (lf 3557138469)) (lf 127008023060679) (lf 127558852591782) (lf 3342673))) (node (node (node (lf 1417361) (lf 139269) (lf 1417361) (lf 1417361)) (lf 62126769446959) (lf 132506252353743) (lf 9445818464107210014896)) (node (node (lf 30238650343447) (lf 10200743953) (lf 30238650343447) (lf 30238650343447)) (lf 12953395353) (lf 8265118743802991411352) (lf 3211529)) (node (node (lf 6375596055) (lf 12214288438) (lf 6375596055) (lf 6375596055)) (lf 12953575601) (lf 123710025212121) (lf 3424565)) (node (lf 88859811120685952352403462) (lf 1477224663142137864) (lf 61030211084387) (lf 3490139))) (node (node (node (lf 1695889) (lf 13422362629) (lf 1695889) (lf 1695889)) (lf 3959857203) (lf 1744981) (lf 17249018089)) (node (node (lf 7895918115861830975622) (lf 14362001425) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1548349) (lf 1558297154291318810) (lf 3490067)) (node (node (lf 53330676293661) (lf 868410) (lf 53330676293661) (lf 53330676293661)) (lf 1613893) (lf 876643) (lf 3277119)) (node (lf 1333088032240467976) (lf 7181295691) (lf 7315742797) (lf 3408231)))) (node (node (node (node (lf 73733) (lf 3359091) (lf 73733) (lf 73733)) (lf 7315234853) (lf 6376005711) (lf 62129856897071)) (node (node (lf 3422724115) (lf 10200743943) (lf 3422724115) (lf 3422724115)) (lf 30239992635415) (lf 1540282755446259734) (lf 17249018097)) (node (node (lf 3959676955) (lf 123155503644696) (lf 3959676955) (lf 3959676955)) (lf 105565801316508) (lf 123709890928845) (lf 3359007)) (node (node (lf 11208532131) (lf 126458065109076) (lf 11208532131) (lf 11208532131)) (lf 47834058006599) (lf 1612349146651181094) (lf 3424585))) (node (node (node (lf 1630343) (lf 3375485) (lf 1630343) (lf 1630343)) (lf 7449468967) (lf 53331750412361) (lf 62129856716849)) (node (node (lf 46732801187861) (lf 14362001415) (lf 46732801187861) (lf 46732801187861)) (lf 12953510057) (lf 119311441666201) (lf 3260675)) (node (node (lf 14832378013) (lf 136350717116456) (lf 14832378013) (lf 14832378013)) (lf 12953575583) (lf 15101321375) (lf 3408169)) (node (node (lf 810742502000967812) (lf 16107044970) (lf 810742502000967812) (lf 810742502000967812)) (lf 127008023109831) (lf 132506789404873) (lf 3473749))) (node (node (node (lf 1679493) (lf 10200743941) (lf 1679493) (lf 1679493)) (lf 62126769446953) (lf 8265082710607389065360) (lf 9445818463007429755056)) (node (node (lf 47832446984211) (lf 12080021521) (lf 47832446984211) (lf 47832446984211)) (lf 864791196094234776) (lf 9150593986187708924056) (lf 3195149)) (node (node (lf 12819112095) (lf 117659958689846) (lf 12819112095) (lf 12819112095)) (lf 17248559293) (lf 123710025179297) (lf 3359031)) (node (lf 127005338427555) (lf 119311039013063) (lf 61030076801067) (lf 3440993))) (node (node (node (lf 1433759) (lf 14362001413) (lf 1433759) (lf 1433759)) (lf 3691405347) (lf 1531270608053633044) (lf 7315628093)) (node (node (lf 18143619768341) (lf 15435874321) (lf 18143619768341) (lf 18143619768341)) (lf 33539064504365) (lf 6510321749) (lf 3227925)) (node (node (lf 87046201075363972919820304) (lf 116561118134336) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 46734412128323) (lf 6913024067) (lf 3408193)) (node (lf 8560081976655523119240) (lf 1679437) (lf 925805) (lf 3359083))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20b24e2c0ed0951 0x199c336881f109a 0x27263658844938f 0x1bac03849cb8d02) (w 0x1adc41e86ea939b 0x73c4e7c00700e2 0xe244c849d1839a 0x27561db84a493a7)) (q (w 0x17fc4ebc30d0d05 0x276e3fa859c93b3 0x1b724eec84d0ebd 0x14c35989df9076) (w 0x1a4f1c00713c3 0x185c2cf49e58d66 0x27a635c86de93cf 0x27b637589eb80a6))) (q (q (w 0x278600381b713c1 0x1ee24edc6d313b5 0x1eec23e49ef8da6 0x1d5414949f18d92) (w 0x274c4ce49f38d92 0x27be4f787c493a7 0xa9a4fac1cb0549 0x1b343f749f781b6)) (q (w 0x20d44fdc58f13f3 0x27fe40d87fa93fb 0xa942cf8a018eca 0x247c05e894c9407) (w 0x38406f89d0940b 0x2826421882e940f 0x185c4d84a0b8fd6 0x283e1268084941b)))) (q (q (q (w 0x20fc508c84d0ffd 0x7642e285b69427 0x15dc2f685e4942b 0x18dc21b8084942f) (w 0x283e21b8a0e9433 0x129a50dc2310411 0x15e40034a1d8966 0x199a50fc6b90d6e)) (q (w 0x15d42c84a2188ce 0x28961c485929447 0x1d4c513c84d0fe9 0x72c14a85a31453) (w 0xc0c1484a2b84ea 0x170c2db4a2d84ee 0xf5a518c3b7145f 0x1902519c3d3083a))) (q (q (w 0x1aac33e4a358bde 0x12e451cc5bd146f 0x9400f8a329477 0x282650487549467) (w 0x1aa425b85390ae1 0x28fe25884a8947b 0x16da520c46708fd 0x291624b8a438732)) (q (w 0x11b429983a7092d 0x29261d183d2948f 0x1bb4525c82b0f2d 0x125c215859c949b) (w 0x20d433a4a4f874e 0x1e84529c6cd14a3 0x1e8e36787a294ab 0x19d41d6883707a6))))) (q (q (q (q (w 0x1c437686bd0f2e 0x9400f8003109e 0xa54433400390ae 0x1fac2c94797859e) (w 0x29663d1874494af 0x7ec529ca530e85 0x29761db8a3e94b7 0xa5252fc2c310e5)) (q (w 0x9dc530c0230042 0x16e631585b894c7 0x20b433a4a658b7e 0x1dae369876a94cf) (w 0x1bb4534c82b0e71 0x4427807103ae 0x206c41a400190ae 0x15d42c9484f8f42))) (q (q (w 0x20bc36487eb10af 0x29ae01280230ce2 0x205a536c5030d09 0x282c3384a6f9066) (w 0x20b2539c59314e3 0xf4a53ac59d144e 0x1a8433e4a439486 0x1d6253cc4b914ef)) (q (w 0x29f62c98a7b93f2 0x1e7453fc8430f75 0x2a0e3f2875a9503 0x206c3df4a858f82) (w 0x2a2623f8a878fde 0x1f0252bc6c914ad 0x1d5414a4a8b8d9e 0x2a36338882f1086)))) (q (q (q (w 0x1b24547c82f0cdd 0x1d72549c7bb1523 0x18542d9475d8da2 0x2a5e29c84a6952b) (w 0x294c0fb4a99895e 0x2a76011801f1537 0x12e454b4a9f90c6 0x2a8e36487f69543)) (q (w 0x1d4a552c4ff0905 0x12f433e4aa793ba 0x1b4c39e81f69553 0x295c39f4aab8ebe) (w 0x940108a4094af 0x220c0bc8a5e9483 0x19f2556c86b1542 0x21043424aaf8d5e))) (q (q (w 0x2102558c5030d92 0x2ad64178ab39086 0x218a55bc6750d0a 0xae454f4ab983ee) (w 0x1d4c426881e953f 0x1b343a14abb8cce 0x2afe17e8684957b 0x94010846508fd)) (q (w 0x2b0e35088829583 0x288a562c30d052d 0x16f44474ac78bfe 0x72c0fd888704be) (w 0x19b2564c023003e 0x1e04565c6cb1062 0x173c0e58862959b 0x20cc3c04acf910e)))))) (q (q (q (q (q (w 0x20ec38b4ad19062 0x2b4e36588308e2f 0x28c60e08a31159d 0x1df63af884d0ef9) (w 0x19f2567c391090d 0x289c3ed4ad58b92 0x2b663f2871295af 0x210c3f54adb906e)) (q (w 0x12f4518867c95bb 0x8c01087969463 0x2b7e42187548f2f 0x1b3c570c8370cdd) (w 0x173c55c4ae38e26 0x1dfa572c023003e 0x16f433e4ae795be 0x2bae36587de95d3))) (q (q (w 0x1c32576c2490109 0x7c086829715be 0x16c2577c0230042 0x10dc32e4af1876e) (w 0x2bd656e873e95e7 0x97c2ba8a5703f5 0x218c439888f110e 0xb1c16185c90b86)) (q (w 0x94011801f0cfa 0x2bde351887294af 0x21ea57cc1dd0b65 0x15d42d14afb9582) (w 0x2bfe2ba859c95fb 0x1d5a580c9c90f79 0xadc4334b039392 0x940118856960b)))) (q (q (q (w 0x2c265818684960f 0x1d1a3a0c8330e81 0x1fd457e47478da2 0xa52585ca670da6) (w 0x17fc3404b0d84ea 0x149c281854e961f 0x2874552887a9623 0x1b2c3dd87df1622)) (q (w 0x434386870f0d92 0x7c350888302f2 0x21fc06880250042 0xdcc1e14b1195ee) (w 0x2b94518886a9627 0x1e841e9887714ae 0xe64012801f0e86 0x220a518c67d0952))) (q (q (w 0x1c4408681791532 0x8400f8a310d9a 0x1b243dd8aa495cb 0x5e458ac10d0e1a) (w 0x94010801f162f 0x2a5c58b88829633 0x8400f8ae510f6 0x2c4443f80d1004a)) (q (w 0x1b343ac8796952f 0xb0c43582751462 0x2a5c43982cf10ce 0x28c6588887f01a2) (w 0x94010801f1629 0xb3c13a8866952f 0x1b3c3ad8aad0f2e 0x2a5c27f84830f82))))) (q (q (q (q (w 0x2c6443980250042 0x12cc43d84b91106 0x1e5e43f80d11462 0x28c63dd88430fb9) (w 0x2bba54bcb07110d 0x2ab615e8867061a 0x2bda572caf710d6 0x2b0e5618ae502f2)) (q (w 0x7ec12983a30001 0x218c51983d303ee 0x8c52b82c710ee 0x1e843a1886b004a) (w 0x8408687110d9a 0x64358a5f003e 0x1b3444387ef160d 0xa5c44787590b7a))) (q (q (w 0x8c010834b04be 0x1b243aa8ac494af 0x218c52b81fb0e7e 0x8400f867d058e) (w 0x297c15e88670046 0x13d2000c86b0002 0x2b1252bc46d0a52 0x2b043e086cf0eb6)) (q (w 0x131443d82bd10ce 0x8455681791106 0xc0c1774aad8046 0x45568a5e95cb) (w 0x36c43580d91586 0x290443d40018f2e 0x21fc520ca990f2f 0x220c41786c90f76)))) (q (q (q (w 0x1b3c389810d02f2 0x84449866f106e 0x1b1c3794a5f803e 0xa841a846c780e2) (w 0x40688a5e8de7 0x2ab60e58a9c94bf 0x2a9601280211549 0x220a561c2cb10c5)) (q (w 0x1c4c08681791482 0x20dc36486cf0f76 0x8400f866f105e 0x71c0014aef90fe) (w 0x2b0c3d08a33153a 0x21fc4438a5d10ee 0x1eec552887b14d6 0x20bc41a86c90d9a))) (q (q (w 0xe57788730cde 0x20bc36487bb1481 0x21fc00188830cde 0x4449886701ae) (w 0x70454f400381a2 0x2c144394a33856a 0xe001886b14be 0x21ba520c2751519)) (q (w 0x297e548875514c6 0xe00088930006 0x17bc2b78457111d 0xbf4342868309fa) (w 0x298e29e86911116 0x2a3617e85ff0d05 0x15f454fc3a30b39 0x21bc53180849587))))))) (q (q (q (q (q (q (w 0x216442883430682 0x28cc562886694c7 0x5a40bc888314c6 0x1d544208713021a) (w 0x20bc41b86c90d9e 0x8c010801f0cde 0x21ac000889301a2 0x2ae2519c00301b6)) (q (w 0x1d0c15a82bf0382 0x8c00f88350d9a 0x28cc439866f0676 0x21ac000889301a2) (w 0x1dda000c00301b6 0x2a5a001c6ef101a 0x289c3f447778b7a 0x298e12f81fa9467))) (q (q (w 0x2ae600082d510bd 0x1f12564cac903ed 0x20cc3e44aef909a 0x1b2c42289d88f93) (w 0x1a7c14b888f0eae 0x219c0118021061a 0x2bde4498af71572 0x2b26011801f1591)) (q (w 0x1d54364873f0cfa 0x21cc4318275052a 0xb2416d82dd10d6 0x2ae443380230042) (w 0x2c16000885f0982 0x2b2433e84cd15f5 0x1b24367873f0f82 0x9d414a87550eb6)))) (q (q (q (w 0xb74435887310c6 0x8c01082c905b6 0x2ae44338b0510fe 0x224c57b800110be) (w 0x1b343f785929573 0x97c52d47ef8f7e 0x16ca52dc023003e 0x2b263158a9d0382)) (q (w 0x296c4478aad110e 0xb4443182bb10d6 0x442f82cd10e6 0xbdc3424af79572) (w 0x9400f8a4895f7 0x2c162fa888a9493 0x21dc1e983990b75 0x221c0e0864d0b7e))) (q (q (w 0x296c5568a9d111e 0xb44435887310c6 0x9400f82bb059a 0x1b343d0800110be) (w 0x2bdc55c866d106a 0xb14520886a8c9b 0x296e52f88669483 0x16c2326cab90c9a)) (q (w 0x206c3d04a5f8c5a 0x2ab6549847e953b 0x2bde00082d110bd 0x217a583c5eb0b2d) (w 0x2ae401080011482 0x29060118af710ce 0x2b2644785bf1591 0x12a257bc5bf0b65))))) (q (q (q (q (w 0x29ac55c4b11876e 0x7ec12f8ac894d7 0x19d441a86cd0e86 0x8c00f8a6b110e) (w 0x29ae52088631572 0x1e5c564c4b50951 0x1eec3d083d30732 0x20bc41a86c90d9a)) (q (w 0x344012801f0cea 0x29ac43b800110be 0x2c1c32d47979572 0x20bc36487eb0c56) (w 0x10f4524888704a2 0x223c01287a107ae 0x1b343a181fb04be 0x8c00f8675106a))) (q (q (w 0x29ac43b879710fe 0x2ae43268a4110c6 0x1d0e3308a248c9b 0x21ca3cbc62b0b61) (w 0x442f864d059a 0x15c2326cab914b6 0x13ac3334a4189a2 0x1b4c3ff881f0bc6)) (q (w 0xd82275c689107e 0x12b23ffc15d02c6 0x255a524c4a707be 0x43252dc27504ee) (w 0x184432f4a6b8082 0x2ae602b8059012e 0x269a583c62f0cb9 0x79258ac4bd099e)))) (q (q (q (w 0xef42d885b70c5e 0x3cc0424b178032 0x16c4256862f0c5a 0x184258bc3bd162e) (w 0xefc52f4b19882e 0xc7c030831c94bf 0xc7e41d87a6863b 0x278a3d3ca7b0b21)) (q (w 0x47409083f907ea 0x80c10384f509e6 0x163c543847a9637 0x2a444204b1d8712) (w 0x17bc590c681163f 0x2c964e587ec9647 0x2ca61c48b278b1e 0x1a12595c0bd0525))) (q (q (w 0x2a2c23e4b2d861a 0x17d43404b2f906e 0x20bc36488411663 0xe8c24b4b338cd6) (w 0x279635a89e4966b 0x163a59bc23b0411 0x2f423e4b398712 0x23c259ec4651677)) (q (w 0x272c4184b3f9672 0x1a9c59189089683 0x2d0e04a809306c2 0x2ce25a2c6dd00a5) (w 0xbe41484b478bda 0x641e24b4984ee 0xb1c25e81eb83d6 0x1b4c4168671121a)))))) (q (q (q (q (q (w 0x7041cc85a10fea 0x19740ff83e90c2a 0x1dc03a889d0b9a 0x166404b80950122) (w 0x1b343b282a89697 0x23843fd827501b6 0xb1c16985a111ca 0x7fc1d186150382)) (q (w 0x172c47c88d90cba 0x25404884b3099a 0x2c44e845a1812e 0xa9c08581090296) (w 0x9d444c8859010e 0x34c06b89d08ff7 0x2d3644c8859010e 0x5e447082cb11d9))) (q (q (w 0x1fee5a6810b0ff6 0x42c29380d10959 0xafc47681790aa6 0x23f446c87fb11ca) (w 0xe8447c84af096a 0xe641d183c90796 0x273a3fdc59d0b3e 0xaac0c9828101ae)) (q (w 0x226442c8087054a 0x2d4617c834e969f 0x1fec30a86110cb5 0x25c04a805900ae) (w 0x1b4c3fa875f06fa 0x20c436587df105a 0x19c441b86cf0e26 0xe2447a85a1121a)))) (q (q (q (w 0x6941bb8b4b11e2 0x15dc2c789050aee 0xa4a2d0c7eb120a 0x17d42d047fb8172) (w 0x140c34045a1920a 0x23f45a9c5f51697 0xd425aac8410d4a 0x16825abc171065e)) (q (w 0xa9a2d0c90516aa 0xcbc0708b5584ea 0x74413083a916b3 0x1cdc3a8879500e2) (w 0x8cc44c80870dd6 0xa4c09c847c8dd7 0xe3413d80b508d6 0x1b7c3c6800700a6))) (q (q (w 0x107437586b90d6e 0x190c1b284030792 0x205c2cf859d0c82 0x1b4c365875f0fea) (w 0x21c335882d1062 0x1eec3aa889910b2 0xb1c0f546df83da 0x12f42e781ff07d2)) (q (w 0x24403b8075113a 0x204a0f5c097012a 0xe8c225864113b6 0x12cc26288f911fa) (w 0x7ac478838911ea 0x4220f5c3770b32 0x1c023838d0166 0x2d3435986d70f22))))) (q (q (q (q (w 0x239435a86b90d86 0x1cb4397873311b2 0x23840dc82d10572 0xf2420e82170dbe) (w 0x190c0c783650806 0x1c4c2cf859d0c82 0x1b2c36787f5102e 0x20b441888370da6)) (q (w 0x163c0f5890d0cd6 0x69444c8859010e 0x17b430b81ed0fd6 0x24142bb85a11212) (w 0x7ae06d82a8808f 0x23b40b986fb0189 0xb2c084810b0d6a 0x1c47083cb0d66))) (q (q (w 0x64c1408275093a 0xdf406d82a90cca 0x12bc47888d911f2 0x226442c84c3098e) (w 0x85c1a945a191ea 0x2cdc2f446d7843a 0x1d2400383670bc6 0x6e439686b50d66)) (q (w 0x1b7e0c9827d0502 0x15c31586110cb1 0x1bae04b809500b2 0x1194399c0db0939) (w 0xfa446c88f90732 0xe2447884d1096e 0x170437545a18b42 0x1e4602389010eab)))) (q (q (q (w 0x2440ff81c10b41 0xddc0d28097012a 0x74c361873a8b43 0xa9c003823d0d82) (w 0x226442c866508e2 0x14c4ef87348d83 0x8dc09781d30d87 0x1904084810b042e)) (q (w 0x12741e483cb0c92 0x2164043818f0d82 0x1922360c0db1132 0x127436f83c9042e) (w 0x1b04154866504ea 0x12bc46c88f901b6 0xe1c1be88f5098e 0x16842e388f11672))) (q (q (w 0x1fac2bb889910b2 0x163448081ed1002 0x20b436987c50ebe 0x1c4c41886cb102e) (w 0x168633588370d9e 0x126a360c6650551 0x23f436089db8a52 0x9f447446c191f2)) (q (w 0x27b64f6807093bf 0x23b459bc32711d1 0x23644ef82a505ae 0x1d7c3e286c101b6) (w 0x23e4335882d0da6 0x14c4197815a8d83 0x1c40bb80df0232 0x1adc3768053000e)))))))) (q (q (q (q (q (q (q (w 0x1ad435c86bd0dba 0x74c39a87370e72 0x23b410b82370c32 0x112c16b86490c82) (w 0x23c426e838706fa 0x7040c781ff0b8e 0x24404388f90d82 0x69444c8859012a)) (q (w 0x1634334890103da 0x205c41686d30e3e 0x23f433588310d96 0x5d408341198b42) (w 0x1cb402981b90172 0x74c39a86b50dba 0x12d410b823711b2 0x112c47a86490c82))) (q (q (w 0x171c4788b39070e 0x21c0e0818f03fe 0x226442c80950122 0x163448081ed034a) (w 0x1ae60bc835289bb 0x87410b88d911da 0x238436f82d10596 0x226442c82a904ea)) (q (w 0x1fac2bb84dd03da 0x1b4c3af858d1002 0x1b2c40b8781105a 0x20dc36787131062) (w 0x13762d088fd0cd6 0x98235ec61913d9 0x1ba435a874f166e 0x23645a780d700e2)))) (q (q (q (w 0x190425a86190c36 0x2ce41be844b11ea 0x16342bb8899010e 0x205c41686d30ebe) (w 0x85c33588310d96 0x171c1db83e88d83 0x1ada36fc0970122 0x1c39b86b7907a)) (q (w 0x23640c781d301a6 0x190425a86c10c36 0xdf422588f50c92 0x137436f88f11672) (w 0x205c2d088fd0232 0x216433588310d96 0x7b43f585771132 0x4662c683771202))) (q (q (w 0x41c04c8157139d 0x13f424780af019a 0x15542a982570c32 0x112c0bc86490c82) (w 0x15442e84af11fa 0x236444c8859010e 0xd3c19282b489bb 0x1b7402981730616)) (q (w 0x35400386b30d6a 0x226442c808701a2 0x5cc05c81068b43 0x12741e581088d83) (w 0x1c23880b10dbf 0x14c36e86b50d66 0x137447c85a10d82 0x1e043ef88170e26))))) (q (q (q (q (w 0x1b4c36586cf0f8a 0x20dc0d781b711ea 0xe1c1be882d1062 0x23b447088d91672) (w 0xae416288f10cea 0x7740ff85c7057e 0x1e44484811911ca 0x24404383770b1a)) (q (w 0x15dc44c8859012a 0x24043f581a5120a 0x17b44844119808e 0xb162bb85c10b1e) (w 0x13762bb85ed0b1d 0xb1426e86eb1211 0x240408c89050fd6 0x1fac2c74119808e))) (q (q (w 0x23c41c488f4858b 0x2d122d0c4bd0966 0x23c435a86c1070e 0x1b4c26486b30e16) (w 0x11c43af88f5000e 0x199c154836908ca 0xb142d088f901b6 0x9d437589090bda)) (q (w 0x238446c81af036e 0xb4c16e88e511da 0x7fc0e081dd05b2 0x240408c890d0b8a) (w 0x2540488087008e 0x24142bb889910b2 0x1c3a023c821034a 0x97c085864914de)))) (q (q (q (w 0xb3c47288ed01b6 0x5e44764119857a 0x199a08cc2cf0232 0x112c08c42c584fa) (w 0x23e42c681b511c2 0x10426288fd0b42 0xe2447a84cd11b2 0x2ae208cc04711ba)) (q (w 0x46448486790cf6 0x2ec4f14119812a 0x226442c80870166 0x2394140866686d3) (w 0x1ad43598007057a 0x11f428a80530dba 0xe2c1c1846506d2 0x135447a88fd11b2))) (q (q (w 0x46447884c9099e 0x216404385a111f2 0x1eec48285771132 0x23840d481b31042) (w 0x46602388dd036a 0x163a33cc5f50d05 0x2134385471f8bea 0x1e4608587398ebe)) (q (w 0x24142bb81190e3d 0x7cc08641198fd6 0x1b3c3c0871306a6 0x19d441888370d96) (w 0xe2c2c74a6f82f2 0x278a5a6c5770bee 0x23d25a7c46908d6 0x12fc25a88f11672)))))) (q (q (q (q (q (w 0xadc06988e496b7 0x5e435988ed000e 0x1b7408681090d6a 0x123c0298713015e) (w 0x20dc27e85190d9e 0x216404386750d02 0x72c2d14b5d9132 0x2d8617b867896bf)) (q (w 0x2d8e27e8377091d 0x163c203837d16b9 0x12142bb85f50d02 0x1044828b610536) (w 0x12bc47e84b111e2 0x23e446e890d11c2 0x144c340448591b2 0x2ce447884b711fa))) (q (q (w 0x15dc24288f50bea 0x21043f581a5120a 0x23740d481b3036a 0x121647c8119008e) (w 0x23e424285f516b5 0x12163f589050aee 0x2bc14d82f70d0d 0x144c23d847d0b1a)) (q (w 0x2d6e47a8465034a 0x2640678b610535 0x1b7435a86b3000e 0xda423e851d00a6) (w 0xe0c47884d111b2 0x21742fa858f1672 0x226442c808700aa 0x23d45a684650aee)))) (q (q (q (w 0x1fac5ad81a511fa 0x6a40da88e1090a 0x210402388dd0366 0xa9a04cc9050f76) (w 0xda606d80cf864e 0x2d0a5adc5f50d11 0x1994192849b0a92 0xadc47282a90556)) (q (w 0x130c47e817911da 0x41c02081f111e2 0x101c02945498212 0x17d4188858f0d02) (w 0xb944744b438aee 0x1b7423789e496bb 0xd445ae8b430cce 0x23c426188fd14de))) (q (q (w 0x21c02081f30206 0x1fac2bb889910b2 0x6a40d988411042 0x35441886cb0f02) (w 0x36c47282b711da 0x1b3c38980af0a92 0x1b4c3af87c5106e 0x243404c8671105a)) (q (w 0x238424289050232 0x40e02388dd036a 0x29be1be839b07a5 0x17dc5a1c3870b1d) (w 0x1acc35a86dd00a6 0x130c4788a6f000e 0x4340bc817311fa 0x239415b88ed0206))))) (q (q (q (q (w 0x2bc2a480db01aa 0x15dc44c8859010e 0x6a40d987eb120a 0x1d7c04c81b511c2) (w 0x1e8441686d30f8a 0x1b3c38988350d9a 0x11c46e8671106e 0xa6c08c890d090a)) (q (w 0x23740da88e1034a 0x32414d4103808e 0x69408188d90233 0x237404c81b511c2) (w 0x24144208b61008e 0x192204cca91008f 0x112c32041038896 0x15264e487ec890b))) (q (q (w 0xa9a2fbc1ef0c85 0x36c46c46b384fa 0x23740da88e08d6b 0x26448682d9059e) (w 0x9d459b82a48dbb 0xb1c0ff88e50382 0x25404881b511ba 0x19e2389c67b034a)) (q (w 0x290c47847a18a92 0x23e448084bd0b42 0x36c0e081f10396 0xc9c13e82a7054a) (w 0x237447288d911d2 0x238416982bd05aa 0x1e743b0867b0e26 0x26448680470d92)))) (q (q (q (w 0x1652023c6dd11da 0x23d423283891512 0x165626784c511e2 0x211436587ed0b21) (w 0x1b763f485908b43 0x2a22368c6d10f09 0x2412389cb390712 0x15dc2c847858bea)) (q (w 0x1b243f585909393 0x23e23f5c66f105e 0x16da2cac4b90b2a 0x7842dd4a4383c2) (w 0x24142bb87ea9523 0x185454f8900966f 0x25455c865b0b7a 0x18444828577012e))) (q (q (w 0x2d2a308c05900ae 0x1fb43658b5d908a 0x165447e859116c3 0x16564828577008e) (w 0x24325b2c46508f9 0x11c3c28b370b2a 0x36c4724b37815e 0x2da6577875296cf)) (q (w 0x16525b5c6150b39 0x15322cac9050bea 0x2dbe2258b6d8a52 0xe245b8c46508f5) (w 0x172430888f096e7 0x2dd61c4847a8c23 0xa4a5bbc25f0c85 0x36c24d4b6996d2))))))) (q (q (q (q (q (q (w 0x2dee5498b6496f3 0x153a5becaef1059 0x1f6c2a74b7f82f2 0x126c5c0c7c50da6) (w 0x7e25c1c0db02f2 0x6d442b4b8584be 0xe8c47883e706ee 0x2e1e1cc80970122)) (q (w 0x242402081b514c5 0x24042e185bd11e2 0x2bac4184a63970e 0x20c60bc866f0a9e) (w 0x2bae02c80550a49 0xe2424b89ef08f5 0x20825c3c4650746 0xb145c4c7c71086))) (q (q (w 0x1b4c40f86669717 0x1f343f28766903f 0x40c367881c971b 0x207617c82ee8d9f) (w 0x2e3e2ba81cd0b3d 0x2f4597cb2f0ce1 0xa4453d8a249723 0x20cc3fc4b93836a)) (q (w 0x1d8e41987628ff3 0x167c551caa31041 0x15325cac1cb0cce 0x72c2cf4b978896) (w 0xa525cdc5751733 0x12f41f64b9d817a 0x2445cfc3b70b86 0x29340384ba1812e)))) (q (q (q (w 0x1b243dd8b74949b 0x2e8e2de865c8f77 0x288a5d2c37707cd 0xddc2464ba7836a) (w 0xb8406482e29753 0x16429c852285c3 0x1b3c3f14bab80aa 0x2eb62f689048d9f)) (q (w 0x206436687e10a99 0x2ea60578ba88d9b 0xa425b5c39916d5 0x15f42ce4baf84ea) (w 0x171446e4bb18c2e 0x2ed60da82909767 0x1a145dbcab30fb9 0x2eee1868bb98a9e))) (q (q (w 0x196c48085eb174d 0x25c04a867d0b7a 0x2efe1818ab6977b 0x204a5e0c5ff1211) (w 0x1d741484813909a 0x2f160da8bc39096 0x2f2646e8bc78d0a 0x227408780ab01e9)) (q (w 0x17fc5a04bcb80e6 0x24245e7c66d179b 0x1b24420868097a3 0x24042be890497a7) (w 0x2adc4864bd58c56 0xcec1b082c305ee 0xd825ebc0950126 0x24c02b80550646))))) (q (q (q (q (w 0x2ef446e4bd9812a 0x24343f682d90cf6 0x1a244228b1f0d96 0x196c47485eb0606) (w 0x23845ec869b0cba 0x23a234dc097012a 0x1b4c192875f0d66 0x19bc17b882d06c2)) (q (w 0x236458f80db0d0a 0x24c16782cd121a 0x2f5c472869b012a 0x1b4c41f86808d37) (w 0xe8c2d187f5177b 0x237447881cb0aea 0x172c2e485eb1202 0x25432e865b0b7a))) (q (q (w 0x17d45de4bd7812e 0x2ef60e5859f0fea 0x153c24f8aef0fb5 0x23f406d81790746) (w 0x132426288d911e2 0x23742e5867d099a 0x2f544808905177a 0x2ef65eb86150c56)) (q (w 0x241255cc0951571 0x17ac5a04bd79666 0x24325ecc65b0cd6 0x149c5de8bdb97ae) (w 0x2eac47c869b11da 0x16725dec4fd15d6 0x5e41d1854f15ae 0x236447888fd1202)))) (q (q (q (w 0x131430a862b17aa 0x19f432e84cd0992 0x238256bc097012a 0x18425eec30d057a) (w 0x1a1441f86d30fea 0x2f5c4868ad717ba 0x1a6c4768bbd11ca 0x23e4575852709fa)) (q (w 0x210459646119756 0x1a3c308469b8d92 0x2b5e27e8b0e8c23 0x24245dec4fd179d) (w 0xc0c3424bd78c22 0x13f42ff868a97bb 0x2f7e17b86111212 0x2f8636587571769))) (q (q (w 0x237413a8bc517bd 0xb3c16c82f711c2 0x1a8c04a809306c2 0x2f5c48682c311ca) (w 0xb6c35a82a6978b 0x1ad641f86d30ebe 0x1ad45ee82cf11c1 0x2f1419288e904fa)) (q (w 0x23945d588f909fa 0x1ad65eb890d0586 0x1674237861d140d 0x1fd424b849f0b46) (w 0x1a2c41f86d30f8a 0x23c42ff83a30aea 0x21c2e285cf1202 0xa423afc89910b2)))))) (q (q (q (q (q (w 0x1d7c5e44bc59612 0x23623afc30d04ea 0x11b45bc4bc985aa 0x1f1416a88d917bf) (w 0x23e4293883f0da6 0x2c3c5eb890d1756 0x1844484875f11c2 0x2f5c48686b511da)) (q (w 0x13f42938bab11f2 0x19f426285448ebf 0x2bac03b80730ebe 0x1a3c5d58bd7121a) (w 0x5e416488d88ebf 0x3fc24c4b0f8a9e 0x237412f8a6306a6 0xb1c236829311b2))) (q (q (w 0x13142ac867d0592 0x1d5c3f68b0f11fa 0x1f1439f877f0fba 0x211436986c90d96) (w 0x2afc13b883f1082 0x2eac47c852709fa 0x243457586111212 0xc343af88e517ae)) (q (w 0x238447486b511da 0x24343af88e5057a 0x344153455997ae 0x1ad658f8b2c8c23) (w 0x1642364ca130bc9 0x17bc34046cb8bda 0x1d7e3f287e28da7 0x1f1602a80590a45)))) (q (q (q (w 0x24041d18a750cd5 0x1f8e30a862b17aa 0x2f62531c3a30939 0x25c04a8bd10fc6) (w 0x159c27e84c311e2 0x1bb403845678f8a 0xa8615085a48ddb 0x24142f680991391)) (q (w 0x19ac3dd882e8133 0x1642b385248fc7 0x17b44e4456780aa 0x2424482804714eb) (w 0xe8c57f4aeb8c56 0x24342628524961f 0x1f1402a80590ace 0x2a4e549847a8acf))) (q (q (w 0x1f063e08a830525 0x159c47c84af0a49 0x159e02a80590f8a 0x125a3e2c81b1031) (w 0x11b459a48198732 0x23b455f88e89507 0x210c35888411757 0x19b45e7882f1212)) (q (w 0x13f404b80930ae2 0x159c02a80590a46 0x7642d94bd18ab2 0x2f44350890c97ab) (w 0x15402c85230ae2 0x156404b85670126 0x2f463e287828acf 0x15525ebc9ff0f95))))) (q (q (q (q (w 0x2f8e2258bd982f2 0x120a5f2c38907a1 0x17fc59c4be78712 0x1e1c3b44be98aea) (w 0x21143b182a68ed3 0x2fb6098854e97d7 0x27525f7c61515fd 0x20cc3cf4bf18962)) (q (w 0x9d45f58b2c8f3f 0x2fce3568ae897d7 0x1fb2387c8330e1d 0x168434047ed9066) (w 0x19045e988148b43 0x272e4e587bc97a7 0x2fde1c48bf588f6 0x2fda3dec8330f79))) (q (q (w 0x97c3244bf78bfe 0x2fee07f8b6497f3 0xa423f7c7ef08f5 0x20343844bfd84ee) (w 0x38e03880e30dde 0x123a377c83b1011 0x125a384c029005a 0x163a404c6671712)) (q (w 0xa42519c59d1466 0x27ec4124bff94f6 0x1ba641d86e893f7 0xe8c3338aa30b39) (w 0x300657a81f69547 0xb161628b8916f1 0x2e262ba85771371 0x2ffe0da8bff174d)))) (q (q (q (w 0x2882601c4110cb5 0x122a4fdc38913f6 0x12f456a4a218966 0x301e2338b74980b) (w 0x1232604c97f12fa 0x1972605c029005a 0x2bb2133c2670c66 0x2a041e94aed807a)) (q (w 0x15f45014a8188f6 0xf261e4854c9407 0xa92410c8210ccd 0x2c72606c27d064e) (w 0x104c22f4b1d8aea 0x25dc17e89868827 0x112c30b8a34981f 0x304634f867c946b))) (q (q (w 0x1a12609c41d092d 0x21143ef851917da 0x165c2bc838c97db 0x7bc2c84c158b22) (w 0x1834032860e982f 0x183e55988148c1b 0x167a60cc6430d06 0x117432e4c1b8aea)) (q (w 0x198424e4c1d8d62 0x1fd640987f4983f 0xf9a409c5ff1831 0x1672610c377087a) (w 0x80450b4c1f983e 0x30962f789a09847 0xcd2613c3af0951 0x187430f80710006))))))))) (q (q (q (q (q (q (q (q (w 0x16dc0e082a88007 0x210c42086829853 0x30ae06d891a9083 0x1e32616c3990b61) (w 0x8cc152478d907a 0x20ac3c74c2f846a 0x14c4f487508f1f 0x140c36949e984c2)) (q (w 0x1ade35b80069863 0x1a0a619cab30f8d 0x2b2c40b4c358bde 0x14c3ec86e49597) (w 0x2e418a82928dcb 0x90411f82a4986f 0x307e1d18c1e9873 0x20ba374c6e900e1))) (q (q (w 0x210c40048419082 0x1d5e41987569003 0x17bc420c8410cdd 0x201640d88049877) (w 0x16c261ec3bf0b75 0x5e41a74c3f885e 0x9fc0dc85909883 0xac0df4c438cc6)) (q (w 0xe5e0168396837f 0xe521c9c02d0725 0xf40f34395805a 0x7a601e81e883cf) (w 0x3ea0c5c0930315 0xf40f240fb8076 0x3e601d80f883cb 0x3d207bc03b01ed)))) (q (q (q (w 0xfc50740f58076 0x6260498188941f 0x12250dc2131435 0x24c0c340498072) (w 0x9ce04a8272830f 0x332138c09504e1 0x25c23040cd8052 0x118e04b846288c3)) (q (w 0xf0a22fc09708bd 0xfc1e043c3807e 0xf1601f83c48783 0x104a589c03f1625) (w 0x840604413812e 0x113e047844e8183 0x10a228c08f08a1 0x7c0224043803e))) (q (q (w 0x1136047844c808b 0xeaa1c6c0250719 0xdc1d643ab806e 0xea601b83a8875b) (w 0x7520ebc03503ad 0xd40e841d5806a 0x74e01a81d283a3 0x6e2073c03301cd)) (q (w 0x23413041b98046 0x31601080c484c3 0x5f2061c0210185 0x22c0bf417d8116) (w 0x5ee045817a82ff 0x992131c08d04c5 0xcc0724265811a 0x286601f8a1881cb))))) (q (q (q (q (w 0x2742622c6171585 0xcc50349d1806a 0x2c5e0098b16940f 0x1682519c5751465) (w 0x15dc4fd45a18bfe 0x1aee35d8006988f 0x1a35fc6bf000d 0x1b8c02940078d8a)) (q (w 0x1b8637080528d8b 0x1c2029c6e700a5 0x1bdc05440718de2 0x1b9e37c80a88dc7) (w 0x4ea054c6f50151 0x1c7409d46f18e36 0x1bd6390815a8277 0x6720adc72302b5))) (q (q (w 0x1d34111419d8e56 0xdc63c483708447 0x10b2206c7ab0819 0x2094333442d8f5a) (w 0x1be641186668def 0x199a38dc8270ccd 0x206c11146679052 0xdc640d83708447)) (q (w 0x1f32206c81b0819 0x1f943eb471d8fca 0x1b8e3f286e28e43 0x1c52378c7e50de1) (w 0x1e1c3b847158f0e 0x1b9e3c386e68e47 0x56a09dc7870275 0x1e1c0ce415b8f0e)))) (q (q (q (w 0x1cae42687d0833b 0x1db2216c84d0859 0x210c3e9474d9086 0x2a642180a88edb) (w 0x1be23b8c8431041 0x20ec39a46f99066 0x1d2641d87488e6b 0x1cba37ec83d0df9)) (q (w 0x20f43a5472f907a 0x1b6641586d88e97 0x1c1a37fc82b0dfd 0x20ac39847079056) (w 0x1aee41586ba8e63 0x1ed236dc80d0db5 0x203435f4787901a 0x1b1640686c48d7f))) (q (q (w 0x1c0a038c7d900e1 0x1dec00347038ef6 0x14e3bd8052800f 0x6a01dc03b0035) (w 0x214400d407d80fa 0xbe017801a8ef7 0x6a01cc0390035 0xfc00d403d807a)) (q (w 0x1e603c801a807f 0x6a03dc07b0035 0x227400d47899136 0x1eb6458801a8f57) (w 0x6a3dac8a50035 0x228400d47cd9192 0x1f4e454801a8fa3 0x6a3ebc8b90035)))))) (q (q (q (q (q (w 0x235400d47d9919a 0x2036462801a8fcb 0x6a40dc8ad0035 0x22f400d4821916a) (w 0x2096460801a9047 0x21200dc8d10035 0x44042400f801e 0x4e00980848023)) (q (w 0x10a042c8550109 0xc402240438062 0x10e0448042808b 0x122022c0890089) (w 0x743bd4049804e 0xbe429802e8ef7 0x1e2201cc0270071 0x21743d5478990b6))) (q (q (w 0x21642e80848f57 0x1ed23d6c8710f59 0x22243e647b590ca 0x1f4643087d08f9b) (w 0x1f5a3e9c8690fa5 0x22343ec47d790f2 0x1f9644a87e48fb3 0x206a406c8851019)) (q (w 0x21d4410481b90da 0x208e43e88229043 0x6a412c8811049 0x9d4621401b9122) (w 0x20a60d98a22904f 0xa94415c77d0699 0x20ce13e83270396 0x2ed241dc3270699)))) (q (q (q (w 0x6d4516483d84ee 0x244416489409087 0x168c24a82a8909b 0xf42dd44958ee2) (w 0x2c0c3414851807e 0xc0c2ff884310ab 0x2226281880c90bb 0x5062468141090d)) (q (w 0x26ca448c8431281 0x59407d489b941a 0x22761c883e681f7 0x26fa450cb8d0551) (w 0x163a452c5ff0bea 0x2e2438f48a98aee 0x22c630b85e2915b 0x154245ac5031365))) (q (q (w 0xec25448b982f2 0x148c38448bd807e 0x16ea460c05f00b6 0x5840c448c583be) (w 0x232602081fa8313 0x127a466c5f512c9 0x110c4f6449f81b6 0xbf41a648d18892)) (q (w 0x10d41f648d5864e 0x150c0094a0d8862 0x140c4db4bb58a82 0x312613e82a49887) (w 0x126a41ec2f91079 0x14a44a54c4b88da 0x313e2ba89a8989b 0x2e52628c575133d))))) (q (q (q (q (w 0xe2c23d4c538aea 0x1e6262bc51118ab 0xdc21183ab000e 0x5ec362872898b3) (w 0x316e21289cc82f7 0x31762ba857b18b1 0x1792111c5f90445 0x317e3958a111636)) (q (w 0x154a630c25f1065 0x19f2631c08f0116 0x319e2648c658b86 0x278a634c44b07a9) (w 0x80c1114c6b8242 0x88e0d982fb04b2 0x31b606186bf0e01 0x1dc2637c0ff0a9d))) (q (q (w 0x9543234c718aee 0x31d612f810298e7 0x11f263bc25f0699 0xbb263cc0bd09fe) (w 0x31ee3b787d51636 0x31f641b875f0a99 0x31fe4df844b1329 0x11d4239811f139d)) (q (w 0x320e12f86b89903 0x7ec0fc818f03ad 0xbfc0d8829083af 0x1404222854c85ff) (w 0x7240e289ce990b 0x32262398770990f 0x3b42534c8b8b06 0xa52647c4b5191b)))) (q (q (q (w 0x2b7456f85931752 0x32460bc810a9753 0x6d45d44c938082 0x23fc46389ec9753) (w 0x325e259867c992b 0x13da64cc3650759 0x1aea175c5e905d6 0xa9c4954c9b88ea)) (q (w 0x327e05e890e993b 0x2dd623384ff16e9 0x3286234846b13c9 0x328e1c487bd08f5) (w 0x1c42553caa71079 0x11e42c94711953a 0xbfa23cc2950cc2 0x14444f542ff84ee))) (q (q (w 0x6d42cb45118a2a 0x18042248640994b 0x329e02083d68c03 0xf2654c04103f1) (w 0xa4a655c013001e 0x9dc1808cad817e 0xbe40b8834e995f 0x32ce232849a9963)) (q (w 0x2f46208ae70525 0x11a42c186f8996b 0x32e626a8c64996f 0x244a65dc2db10c1) (w 0x26aa65ec2db0586 0x12f46324cbf8aee 0x11a41bf847a9983 0x8dc11f81f486ff))))))) (q (q (q (q (q (q (w 0xe243a1847a9987 0x33162bb89c08e87 0x331e044808d03f5 0x33260f083bf1955) (w 0x2c4607684bf1621 0x1ada36ec81f0db9 0x287a234c46908d6 0xdfc35b4a1f8af6)) (q (w 0x2ec059837f968a 0x332c2348b2e9997 0x144637489cd0a22 0x2442665c5bf15e1) (w 0x2ec0864ccd82f2 0x33462bb8950999f 0xdfe374837f1399 0x2e4a669c429092d))) (q (q (w 0x27fc37b4cd58aea 0x11ac05b847c99af 0x336e217865499b3 0x337623880a10935) (w 0x42266fc1a713c5 0x6010801f0002 0x153a00fc0af0915 0x234a670c8490ebe)) (q (w 0x443f24ce38cde 0x339e00887b499cb 0x14be0ac852f1399 0x33a621f839f07a9) (w 0x1a675c23503f1 0xfec3d48053112e 0x6a45a7847a912f 0x1d0e3a183890c12)))) (q (q (q (w 0x3c00980110fa5 0xe141eb4b4f91c2 0x33be17e8c4099db 0x20a2678c60b0d05) (w 0xc043fd4cf38c16 0x102c4f1430184ee 0x22da3fdc57b0af2 0x31a601b803118d2)) (q (w 0x1041ea8c9907ad 0x33d60da81f69933 0x16ea67bc031006a 0x10142a74cf983c6) (w 0x47427a4cfb8aa6 0x33fe17c8c4099fb 0x82a67ec50519f9 0x144c5df4d018e92))) (q (q (w 0xdcc1ed8392977f 0x34162ba86f89a07 0x1f6a683c2f918ed 0x12f44ea47db8e56) (w 0x342e3ca83a89a13 0x125a686c5c315e1 0x2a746344d0f88ca 0x23c4684d118f96)) (q (w 0x34562818bdc9a27 0x140c5ee8bb70a99 0x346623784969a2f 0x2f7268dcb030525) (w 0x2acc3b04d1d9606 0x348625884869a3f 0x3462691c0af091d 0x160c35d4d258736))))) (q (q (q (q (w 0x34a6233847a9a4f 0x34ae22484090c81 0x2f72696c6d10fcd 0x6cc60a4d2f99c2) (w 0x167a3c6c78d13d6 0x3122698c581038a 0x5e41a84d338396 0x7dc10b82649a6b)) (q (w 0x8fc0fc4d3783f2 0x2edc3404d39846e 0x2d946378cb29a77 0x31be3de87c90ebe) (w 0x1f243de8bfb1965 0xc14303868297f7 0x96e12d86489a7b 0x34fe28c83070d09))) (q (q (w 0x32324eac4b713a9 0x14c3db4d418976 0x1dc26a2c44d1a87 0x1b540224d478afa) (w 0xdc019849c808b 0x24c04b85709a93 0x25c2ac85729a97 0x331a2accd4b0126)) (q (w 0xe2426e4d4b836a 0x25c2b3856e9a9b 0x1f143204d4f8126 0x354e4fc86f69aa3) (w 0x355629d85371955 0x29d26abca8508fd 0x35663f68a75836a 0x356e3ac89f914e9)))) (q (q (q (w 0x15b2388c711194d 0x2a2c38d4d5d830a 0x3586391884a9abf 0x358e41f872b09e5) (w 0x24f26b2c0bd0211 0x35444234d678bfe 0x19bc50482929aa3 0x3326b4c0bd1413)) (q (w 0x119c27a4d6b8156 0x2241eb88ee9adb 0xddc24343d7811e 0x35c621a8b129adf) (w 0xb42484d738952 0x4c01d4d758052 0x15f44f34d778022 0x35e61be89e293cf))) (q (q (w 0x35ee058827b0525 0x35f6237839b0939 0x35fe153823d0551 0x109c6c0c1591399) (w 0xa4c542847c9b07 0x121a542c3030a12 0x27ac6c14d85895e 0x361e25984a49b07)) (q (w 0x1dc26c1c0371b05 0x33c26c4c57b04f2 0x6bc4f043138626 0x44007880c93c3) (w 0x354c2c7480d91fa 0xe36200838c99e3 0xa426c5c161030d 0x1d5c2c88d8d8cc6)))))) (q (q (q (q (q (w 0x10146a24d8f8fda 0x1a0c3408311061e 0x35fc19786e89a8b 0x5cc1a94d91854e) (w 0x1e343d84d938622 0x354c53a478d889a 0x2b7440a4d538aee 0x163a6cbcb771b2b)) (q (w 0x6d46c74d999ade 0x2b2c3204d9b861a 0x367617e8c609597 0xaa415281550005) (w 0xc3451389dd0b3e 0x2e9c5ff81cb0fd2 0x1d82001c2750aea 0x1dc43b049f393e6))) (q (q (w 0x21143f6858e9b3f 0x368e22e83ec9b43 0x119405e87c108fd 0x31e62338c789b4b) (w 0x369e1938d9f054d 0x36a61d283a7139d 0x7e408583490555 0x1f3c55e87150ed2)) (q (w 0xe8c02087330f96 0x168a1a4c1cb01b6 0x1aea5ebc49d17ae 0x72c2bf82a901be) (w 0x36b60db89c89b57 0x62a6d7c4af0915 0x34b41a7416182c2 0x2de44f78b3a9a5b)))) (q (q (q (w 0x20fa6d8c46513df 0x17fc00d4db3903e 0xe2c1c189e29b6b 0x1ed466a88789b6f) (w 0x16f42e585c90f9a 0x3356006800b0012 0x1a2a6dccd3b172d 0x5e41868555176e)) (q (w 0x36f60da87b49b77 0xd326dfca310a9d 0x6d412f8d8f0f02 0x2f45b48b789b83) (w 0x1c743994b6988ca 0x37162628c0a9b87 0x1e0241dc25f1075 0x21541494be197c2))) (q (q (w 0x371e5f487cc90ab 0x7d26e4cd9b0f69 0x19846ab4dcb84be 0x6d41c48a25052a) (w 0x15e42bd89e49aaf 0x373e33787e49b9b 0x11ea6e8c1750aa9 0x1a0453f87710b0e)) (q (w 0x11b44e345879566 0x144c38488229ba7 0x34005800909fa 0x375e22585549bab) (w 0x129a6ecc3031081 0x4d45b24ddb897e 0x4bc5b24ddd8272 0x37766ee834f0266))))) (q (q (q (q (w 0x377e201840516e1 0x37861a881310699 0x2e52658c32b1961 0x271a6f1c6170afa) (w 0x12bc4604de58afa 0x209441184a51bcf 0x2c004846d08ce 0x9f46f24de9801a)) (q (w 0x10dc21c8de910e2 0x2431a87cd10da 0x214446800d0016 0x378c16c88649bd7) (w 0x37a4432c87104fa 0x10e44368deb112a 0x1f34318801b086e 0x2c31a800d0012))) (q (q (w 0x1f926f5c085111a 0x2c00688651bca 0x2196438827d0012 0x379e4118de71815) (w 0x21946f48467078a 0x18cc00d80830d2a 0x2c31b87cd111a 0x21b46f5800d0012)) (q (w 0x21962578c0a878b 0x11b42338de71049 0x379e006800b0012 0x1f342be85f513f5) (w 0x12dc43c84610c56 0x21f4292856f0ada 0x1a3402d805f10ca 0x34005888d0d2a)))) (q (q (q (w 0x2196438827d0012 0x302a089c1130ad9 0x44c6f4c525098e 0x60c0b3886501f2) (w 0xcfc040886d00be 0x49c34a868d078a 0xa6a07cc05b0012 0x20bc4348ab315f6)) (q (w 0xa4015866f177e 0x49e05e8a848227 0x225465d82cf0fa6 0x2304444887d0226) (w 0x21c413e80f9110a 0x21b4006800b0012 0x1c7457040f99bce 0xf161d1873282cf))) (q (q (w 0xa4015835f0535 0x1b143b9831686bf 0xd7c1aa869c862f 0xd56014802b0536) (w 0x2f7441184fd0e11 0x340058009177e 0x38424d435f910a 0x2acc1af87ac8ee7)) (q (w 0x1a8c3f2866d105e 0x341aa87d30d52 0xd7a432c00b0012 0x2b862a3835f963e) (w 0x119c54280bd1975 0x225457dc8c110fa 0xd543e9827515c2 0x21c40058009001a)))))))) (q (q (q (q (q (q (q (w 0x11b40934cbb8a8e 0x12e4262888110fa 0x14941ac856c9bcf 0xb4014805f091a) (w 0xb6c3e88de700b6 0x24006800b10e2 0x49e23381268a4b 0xa9c1cc8dc30ecd)) (q (w 0x159423680db0876 0x123c60584af1102 0x21f221dc02d0052 0x10ee13a843b024e) (w 0x115c2b2cb230035 0x3400580090ade 0x10ec43081851bd2 0x22341fe85250fca))) (q (q (w 0x1f4c13a805b00be 0x2c004800d06aa 0xcfc0428871064a 0x2214432869d067a) (w 0x142443e405f9976 0x21b402f84fd0e12 0x15dc4e3405f81f2 0xb3c57d87d286ab)) (q (w 0xff6004800d0016 0x1f445b48dc51045 0xff429c82db1102 0x1f4c43882750606) (w 0x2c0068527059e 0x155c60543fd8012 0x10ee0168029091e 0x6141b082690ac9)))) (q (q (q (w 0x21f42848b6910c2 0x14fc04288810876 0x1f94293853d0a72 0x9f4446805f07fa) (w 0x2c006830310da 0xa1c19188710012 0x1f941af805d00b6 0x2c004805f07fa)) (q (w 0xc8e438886d001a 0x2304444811310f9 0x24005800d110a 0xd7e3b482a88227) (w 0x36c5bc81c11141 0x214440824f08da 0x44c29e85390a7e 0xa6c166835d0fa2))) (q (q (w 0x83c13e832310d2 0x174014802b10e2 0x17c1fe87e50a4e 0x34005800901f2) (w 0x21602f868f10da 0x21207cc5f51081 0x208a02fc05f0d32 0x15d44044085891a)) (q (w 0xc8e2598c0a8227 0x12721fecdd51109 0x10141e8443b96fa 0x35c1534525870e) (w 0x159604e81228aaf 0x1c2617b84fd0d09 0xaa23e9c1b113d5 0x168239cc1090e72))))) (q (q (q (q (w 0x371c43c4865836a 0x33542e785c50036 0x2c004867d05be 0x21b413a8287001a) (w 0x228602f8875061a 0x228435589d90035 0x1d643ab89f9108a 0x21d4006800b0012)) (q (w 0x302c43e80fd00be 0x21d418682930972 0x2f4436827500be 0x228625c8c0b10fa) (w 0x41c0b486a10ad9 0xa4c293875b15b2 0x124443e80bd16d2 0x36c13a802d0052))) (q (q (w 0xc3443688a11102 0x2cf2248c05f10ea 0xb7a3e0c0bd0f82 0x1f040424afb8b96) (w 0xb4014849109fa 0x21b4450888104ea 0x24005800d061a 0x1b7a042c05f10ea)) (q (w 0x1d4c3ad8aef15b2 0x2f42328da50526 0x1314267887d10f2 0x17c43a830d010a) (w 0x228444080db04ea 0x27dc440408590da 0x208c3c083230ec6 0x21b413a8cb5069e)))) (q (q (q (w 0xc34042888502f2 0x21d4004800b001a 0xe7c24f449180be 0x63c35b852f139a) (w 0x35ec14882a91afa 0x743ab87630f92 0x36c13a885b10a6 0x21141fe8b2c8a5f)) (q (w 0x132444088790a5e 0x2144428c0b0646 0x1244197832d061a 0xc8e436805f10ea) (w 0xa4c3ab88451659 0xff618680bd0a26 0x22141fe83231045 0x340058009010a))) (q (q (w 0x21b413a805f10ea 0xc8e19387ac810b 0x20e4368830d1882 0x21b402f88750cde) (w 0x2c00480850fca 0x14a45bc4491801a 0x21435a87e48a5f 0x21d4004800d0016)) (q (w 0xc346b446df80be 0x2da61c186ba9143 0xb401484af0911 0x1b841cf8524996b) (w 0x35f435b86bb139a 0x12242618879036e 0x214c0168029003a 0x13f465a888110b6)))))) (q (q (q (q (q (w 0x35fc154832f031e 0x35ec1488c37054e 0x2b7c54e89dd15de 0x19bc4178835105a) (w 0x32d444080db061a 0x2143f288a11046 0x2c02f887504ea 0x1b7c27e8009001a)) (q (w 0xb64368491110a 0x2c2414882dd1b79 0x2c00486b5112a 0xc344368275001a) (w 0x35d427e805f10ea 0x2184263802d10c2 0x1fec2c94085805a 0x214c00e8b710b2e))) (q (q (w 0xc8c153448990b6 0x34005800901a2 0x21b413a805f10ea 0x5a4191834e8923) (w 0x241868491022a 0xa4013800d0016 0x20b44ee802d10c2 0x21b433788390da2)) (q (w 0x2d42292c05f10ea 0x124408a46b5864e 0x2429287e48923 0x452292c00d0016) (w 0x377c67646df82d2 0x2b441a747fb93d6 0x1f4c02148a18cde 0x2dc41e883d3080a)))) (q (q (q (w 0x216c00e837b0736 0x6ac02187fa8737 0x741cd86b7034e 0xa4405b885b10a6) (w 0x20d456f8a9d0526 0x12221cdc671105e 0xe1423f80b7051e 0x741cd830913d6)) (q (w 0x29fc56e846510b6 0x32b2147c671105e 0x6ac148439b8616 0xdec37086b70612) (w 0x107c06f83d1070a 0x1ba41cf8497093a 0x7414786d50db2 0x21e4232885b10a6))) (q (q (w 0x20b45778835153a 0x19c44178adf0736 0xb4430852509a2 0x3400580090fca) (w 0x21b413a808510fa 0x337a0d5c05f10ea 0x107c5f244058362 0x6ac4e6839f092e)) (q (w 0x21e4232885b10a6 0x20b45778835153a 0x218429284d10ce2 0x2c00487e5005a) (w 0x6ae042887d001a 0x1c9439386d9051d 0xcb4617835102fa 0x1b441cd8b590356))))) (q (q (q (q (w 0x20b441c8adf13ba 0x134443c8671105e 0x2c00487e50a4a 0x9d402f8875001a) (w 0x21b42a3802d10c2 0x2f82042c08510fa 0x13f42b641ab861a 0x45406880fb17d6)) (q (w 0x9c0d5834f02d2 0x1ed443682750052 0x218424984d305ba 0x340058009005a) (w 0x21d418680850d42 0x24191408580be 0x21d4436800d0016 0x21604280fb80be))) (q (q (w 0x1dfa147ca6903a5 0xd3c28483238d36 0x45454c816910fa 0xc3425d8029004e) (w 0x15b43508dce8737 0x2fac3b484fd1072 0xe6c0688111054e 0x21441284bb0a72)) (q (w 0x2c006802d10c2 0x9d402f88750012 0xa8a042c0fb10da 0xb7406887b503de) (w 0x1b4408a8291069a 0x212c26087570ec6 0x2b845968895108a 0x21f4186851301f6)))) (q (q (q (w 0x2c00488c110e2 0x21d40148027001a 0xb4430886d04ea 0x21402d818b110a) (w 0x12d460540fb80be 0xe6e2e085b28317 0x129a23fc4b50919 0xa4013811502c2)) (q (w 0x21407d80eb00b6 0x3ee02f802d10c2 0x13043f28bbf10e1 0x240c5887d01f6) (w 0xb4430800d0016 0x2f7207dc085110a 0x20bc08acab30a26 0x278a0b0c085110a))) (q (q (w 0xe141bd818b842a 0x2dc45fe819905da 0x1be43b586d11bba 0x20fc42587bd0eae) (w 0x742898bdd108a 0x119417c885b10a6 0x9d462482a701be 0x135443c886d064e)) (q (w 0x22140b0866f112a 0x220402f8875010a 0x76016886101f6 0x221400e81150ec1) (w 0x2774248401d810a 0x19bc450882d02d2 0xb44308029004e 0x21d417c886d064e))))))) (q (q (q (q (q (q (w 0x1b7c35a411580be 0x144c5f581ab01a2 0x45444a82dd0f6a 0x340058009003a) (w 0x218413a8029004e 0xc9c0428885005a 0x76436805f10ea 0x2c00e8c0b1045)) (q (w 0x33a2013c009001a 0x1c0437486db0086 0x7bc61780c30df6 0x3124153834d0136) (w 0x27743688bfd0526 0x5dc0b88adf153a 0x20bc41a882d1072 0x1f9443c866f1142))) (q (q (w 0x208c01384cd0996 0x2419382f9003a 0x216c429800d0016 0x218413a805f10ea) (w 0x22040428885005a 0x98a00ec86d01f6 0xa4c1a981371bae 0x191a013c0510616)) (q (w 0x743d6402d8896 0x76006800b0012 0x11f2028c2f70535 0x1a12042c4670a12) (w 0x13f42b440fb8a12 0x4de13e87ac822b 0x17c02e805b0641 0x21a4014802b0536)))) (q (q (q (w 0x36c659401d803a 0x1761bd89e280b7 0x17e2aa841f089d 0x586140846b0ee1) (w 0xd320cccb8d0939 0x1a020d5c23d0466 0x2acc3bf432189fa 0xd34244c68308d7)) (q (w 0x14960c385708923 0x7234dc4650939 0x144c5b846d5858e 0x36e236fc3890db7) (w 0x276a393c5ff0a52 0x2edc59647d388da 0xff43328b3a8ff7 0x1b546e443fd8a26))) (q (q (w 0x214e1ce83d28dab 0x164a42dc3cf0c91 0x1f62430c37d0af2 0x3400580090aee) (w 0x21c62fa888c90db 0x6d4438886d0b21 0x21b633a882f15ba 0x6d46ab86631449)) (q (w 0xc5405c829690eb 0x21f613b87ac90f3 0x2b12440c0f30569 0x9dc5ff4885817a) (w 0x104429488d85f2 0x9640d981f490a7 0x276e29a8cb29183 0x56e08f832b02b5))))) (q (q (q (q (w 0x2124edc0d913b5 0xf0c2564a258166 0x2b462948496958b 0x2c261d18ae188da) (w 0xc2618481b7052d 0x21d25a8c4cf0cf9 0x1ed2544c3891512 0xb0c3f282bf10da)) (q (w 0x340058009003a 0x3400580091042 0x2efe2e08af890db 0x2b4c33a86d51129) (w 0x21c4006800b0012 0x1b5442289d68dab 0x1f6236ac86d10e2 0x19d44178ab30cf2))) (q (q (w 0x1b5443482bd0fca 0x340058009003a 0x21a4014802b00a2 0x347451640098daa) (w 0x3605e8a888017 0x133c632401d88ca 0xae2e48b508053 0xa52028c0db020d)) (q (w 0x278a36ac1af04f2 0x21b60d988698352 0x36424d814d020d 0x724661859e90e3) (w 0x7d410d89ea912b 0x21a2544cc87139a 0x126a414ca231052 0x2a22434c49d084e)))) (q (q (q (w 0x15d44368829112a 0xe2c1c189e09513 0x1a2e186868a93c3 0x19a5a8c41f1b01) (w 0x2442840678012 0xfe004803e90a3 0xf245ec0091179 0x2403e403d8012)) (q (w 0xee004803a80fb 0x1ea03cc00900f1 0x24655407b8012 0x2f960048cc897c3) (w 0x35525f5c0091aed 0xd9468c40098012 0x302e12e89ec97fb 0x321e4d48d3312e1))) (q (q (w 0x254c4a28c611285 0x32ae494894f1282 0xa9c0e580db1241 0x2542656cc87054a) (w 0x14542a74cb58c2e 0x9d41524cbb82ee 0x44e13a81129987 0x44009800f0fa1)) (q (w 0x282c26e47d191b2 0x16246c64a0b8cda 0x9401185968b13 0x117435885729993) (w 0x184e2e0861299ab 0x4400780131035 0x4c44f64cdf91ca 0x32142a6854f087e)))))) (q (q (q (q (q (w 0x2d0e3048b4299d3 0x33b62e081db0b65 0x346622e84c30ad1 0x326a68ecd8d0b25) (w 0x50c0334c9b88e6 0x12cc2434143882e 0xb4c16a80489a67 0x355e36388109aab)) (q (w 0x178a6b4c6d10699 0x1e9c41e4d758bda 0xbf44ab47a7836a 0x164c33182949aef) (w 0x3636064848a9b03 0x23a26d2c86d03ed 0x2eb43214dbd85fa 0x1d844fb4dc38c2a))) (q (q (w 0x14e46a74dc58ee2 0x12e42ac4dc791f2 0x373e2898b289b93 0xd3a6eac5130da5) (w 0x11c3654dd788d6 0x142434046cb920a 0x2fd62f78bf49bbb 0x113a593c5ff164d)) (q (w 0x14343404d439a86 0x379e2fa85909bbf 0x153a6f4c21b0699 0x17b43f54deb82de) (w 0x37b612f83528fd7 0x37be20f842b0c81 0x1a0a6f8c30f0699 0x14246944df385fa)))) (q (q (q (w 0x19d44178a7f1beb 0x12dc4788df78712 0x23e404b80930ad6 0x37e647c85390ace) (w 0x37e448686a11b91 0x19c44864dc991f2 0x2f365e686a11bf3 0x2f365e686a51211)) (q (w 0x2102669c42b19a5 0x2f326fdc30f0c0e 0x1aa44764dfd8a12 0x275c6cd88449bff) (w 0x238415b8baa9c03 0x23646e48509167a 0x2de44728ab314fe 0x20bc6e4846511b2))) (q (q (w 0x353a701c82d15de 0x353e6fe8e030a4e 0x2eaa3ddc4650f75 0x328c4224bab8586) (w 0x1f1c5bc88e51756 0x23c429385090f76 0x24c2b384cf0ade 0x372423288d9012e)) (q (w 0x353c6fc8dfd0ab2 0x2543158ba28f77 0x11943f14ba3812e 0x134c48684d111e2) (w 0x14246e387bb0ab2 0x2bac2dd47bb979a 0x2bae12b8c0a8fc7 0x11ea3ddc5090f75))))) (q (q (w 0x1a125d5c51b070a 0x1046d2451d8a3a 0x70409c850d11ba 0x16ec34086830c26) (w 0x18ac3c2865b0cba 0x349406a89010732 0x2bbc24d8b35092e 0x20d44168ab3157a)) (q (w 0x216402c866b105e 0x226404a808700ae 0x23c426388d90a4e 0x15bc262890d0986) (w 0x11b404b80930ace 0x23d42ac84af11f2 0x6138f76 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,18790686725),(1,2292179711393104325161788477931526),(3,15089733908562725355524),(4,68010305569549354142023824),(5,50581494734884),(6,3136315827835799674905),(7,927837191354343568),(8,927837191689978000),(9,927848737300267152),(13,1080970574069645424),(14,3210116314929519992857),(15,120960776314901),(19,32156604559790017778194216271677556652329331327005),(20,1153058409308496073),(21,1153058409979584713),(22,13577312605487772540976),(23,106663500726279),(28,106663500726409),(29,106663500767378),(30,106663836401810),(31,109414427410578),(33,145138219417609),(34,213310087823369),(35,14563811365),(36,92369178460297),(40,10330568524683647590420),(41,15089778950057228369924),(45,12617996332616766644249),(46,115708633899865784369771796588578694283268),(47,7140240110045289810226628444880928),(51,112161730035856),(56,14942214005766452543494),(60,106663500832914),(61,106664373272722),(62,113812473921682),(66,22817710100),(76,1603400774087286897),(84,126033542186047456325828627),(96,10182836931263069331474),(97,10182981046451145187346),(98,10182981059645553156114),(102,810733705035423890),(103,11437274092114985500694),(113,1582161660512826952449269436645382),(114,10256777031044749778962),(115,10256777044239291965458),(122,819742003801809042),(123,963857191877664914),(124,8121049148),(125,25502064700),(129,13577312604388260913200),(137,31133308234820810900430901),(138,9445746397715736690781),(140,959370086870974617),(147,382838407476690969),(155,873787397950070835),(157,130869614444426742494085140),(160,118761551593629),(161,1067474620406661264),(173,130869688253935879077486614),(176,1878054926387961875),(179,2809977),(189,1541621599501957116888347532460036),(190,10625756950164884652056),(191,10625756967207516225564),(195,864779649745649816),(196,1008928922883293336),(197,12629004705464568999712994250933190660),(204,1400667318371532822),(206,130869835760325128897200163),(213,1441187618913378343),(220,10773132750418941878306),(223,98967590576290),(232,10846928735012546469922),(233,10847144907794660253730),(234,10847144912193109426215),(235,732949363068065809792615391240),(242,819750800968704162),(243,1035923583082487970),(244,1035927981128999074),(245,11437373169107428753433),(273,15680214383551335211049),(301,13577312604387119833129),(304,11215908654132681343016),(305,11216124826914795126824),(306,11216124835161333678124),(307,9445818460806795616425),(312,864788446912544936),(313,1080969475564880040),(327,14647174186978827886626),(336,108202919603114775992000535),(354,29622150960302523693850649),(368,9150544432845898973333),(373,60154584790417697594166013329811152955),(383,1387141124380270633),(384,1387141124380139545),(388,1387144422915153940),(393,25501802541),(395,1541621604640814286542195166150660),(398,12886450356),(399,3187019),(400,25503178860),(401,176477790806069),(420,255041945254959781412753186841),(426,66527634800690),(431,1950088878576943126),(436,93694961046369001565208601),(440,128451984265228652957433923),(447,31057935743269785079670584613980085083178251894788),(454,11953868503369007013954),(457,112163609419970),(458,116561924366530),(459,116561924391109),(461,1085498367583527078),(468,12027664488512367419458),(469,12027736546106405347394),(470,12027736550504854511682),(480,963883583378350274),(481,1035941177416278210),(482,103366957998188231062380569),(484,106389051217826614434390085),(491,180333329285137),(510,12544222866019956727833),(514,12629004730224578821920678820347691012),(518,128452353245149422426865732),(521,1067476271016558792),(534,124825649582289029129912390),(541,1697904893777985558),(550,12396644407632502292552),(551,12396716465226540220488),(552,12396716473473078771788),(559,1008921229322191048),(560,1080978823360118984),(561,1080987069898670284),(564,14499523693536048365572),(565,3121473),(572,107605761522903003248869412),(575,968391031027605652),(578,13577312605488510935113),(580,21542830140),(584,486424498045157424),(586,8458651263486426389876372696088614),(591,12617996332615760011289),(622,195720653922372),(629,272379453587957892235827576882),(648,31058259120409881109449557028998537559944504328196),(654,208912914022429),(658,5192853998655858968560248871420056),(663,12618009843415447429145),(676,3121509),(683,11437260579116744433689),(684,140752589619345),(690,10404224882845128286229),(691,1810577),(707,1878051627853299762),(708,1387168615258095669),(714,136903761469460),(720,62128984391716),(732,1085495069048881318),(763,111225344864161877822070821),(768,1657386792662081613),(774,1966317),(775,3121521),(776,1396198901773951026),(777,140753663434897),(806,188421),(819,237501088940082),(828,25502244924),(837,1711427238203236405),(845,1540278907021344790),(857,1396149973305188374),(858,11806208973589176557600),(859,14499438098204019703812),(860,11806353092076122800153),(861,14647012050793696116740),(862,153826075057111709574152350216366183202820),(863,14794586003383372529668),(864,10330469444392132485142),(865,10883921301251450601476),(866,14794631044877875544068),(867,15089787958356128956422),(868,14056914439506498437162),(869,1603400774087221346),(870,1661881595122647120),(871,13023910282176974364720),(872,3547457),(873,208914793455708),(874,169328347734036),(875,1441187617906663456),(876,3252489),(877,1531277205459083332),(878,486442641329111076),(879,1531277205459083337),(880,14610163604140780027908),(881,129660319644891343849947155),(882,14942204997467551956996),(883,130869245464505973024653331),(884,14351918195407746891782),(885,132506722295953),(886,14610172612439680614406),(887,3187055),(888,129660688624812113319378964),(889,96716463893624286620155927),(890,126940679326662691903455254),(891,233103042428978),(892,231453774987314),(894,3219733),(895,3252501),(897,3350805),(899,3252503),(900,25503178941),(903,3449113),(904,10367430497531695800345),(905,3984938119419493163028),(906,3547417),(907,3186971),(909,235302065684530),(910,3514711),(911,195720251195460),(912,3514715),(913,3547451),(915,508960090381541449),(917,3383643),(919,3219749),(920,3252517),(921,12617964804669589348377),(922,3186983),(924,16624574865259053319356424),(928,3449129),(929,3969995447470061030228553962211645076958920708),(931,3547433),(932,3186987),(933,3219755),(934,3416379),(938,132506654679185),(939,3449141),(942,3547445),(943,3514721),(945,3449143),(948,3547447),(949,3383611),(950,3416411),(952,229254751731762),(953,12617996332616565317663),(955,1603418372716699653),(957,106663500726277),(958,2629943),(962,1187949),(963,3285329),(964,106663500726289),(966,3969679663273400637005134467466585885858988036),(967,3252549),(968,1400637077976170504),(971,132506722296006),(975,3449161),(976,23958741052),(977,3514697),(979,3984938108422833217577),(981,106663500726417),(982,106663500726330),(986,873790697559441448),(989,15100682325),(990,3449173),(992,27808503967444253712728089),(994,3481969),(996,3449175),(998,1035934577795940454),(1000,927837191354384408),(1001,188022998622230),(1003,900826588974825544),(1004,106663500726378),(1005,2892123),(1009,13135122231305423863953),(1010,1116999371088609400),(1013,544997684500250660),(1014,3449189),(1015,3615976216347537866788),(1018,3023207),(1020,3449191),(1021,194069976850485),(1023,9445602263833278406807),(1024,3416427),(1026,3481963),(1028,3615985224646304251954),(1030,8265069193209423577184),(1033,62129789435952),(1036,1540340480276619346),(1037,873798394140835894),(1038,94903075195733588503314458),(1039,227055728476210),(1040,873803891698974784),(1041,954869784503271508),(1042,963876983758012502),(1043,881501563540767069599198150660),(1044,484580037162635844347011856612615077806084),(1045,1400655222401368112),(1048,4464548966684787482649),(1049,31132238202054700417024041),(1053,96718234826097957422948393),(1054,1387144423317872681),(1056,8121057340),(1057,169328750534697),(1062,1121495266886058008),(1063,3088713),(1064,1071983717927633042),(1065,99135717566478937183559705),(1066,486421748662026260),(1067,195719982514212),(1069,111225344855135438992965641),(1070,62126366826537),(1072,195717969240100),(1074,508960640137076777),(1076,1540278906820091926),(1078,1541626550355567458638367574507524),(1080,103373488145590321424834580),(1082,13134464626585258762260),(1084,1387137824704405529),(1086,873787397950054451),(1088,968378385771577503),(1090,11363577191111095255065),(1092,1008912980031717469),(1094,3984960626420970070057),(1096,11364014103497271590953),(1098,108209781791925588034134052),(1099,17613853160288775911932482322849480708),(1101,1035951067181736032),(1102,65289853509026811628535944),(1104,544971293200973856),(1106,1966189),(1108,195720318378052),(1110,195728505659460),(1112,109411956125732189210689610),(1114,15033253981),(1116,106389051217826614904102937),(1118,972895730032459922),(1120,1333101226849804326),(1122,1071983718196175011),(1124,10920801280799883427865),(1126,12214706230),(1128,18777313034753681551403172248500092932),(1130,1441187618846335024),(1250,972895730301067417),(1251,66527030820914),(1252,195720318378020),(1253,22885007452),(1254,14462598659850004201478),(1255,1582191371073917402547305542893572),(1256,2089281327771555914135819929124868),(1257,1008922878186094661),(1258,1040455223880638665),(1259,208914457567285),(1260,208914793111605),(1261,1540278907021025305),(1262,3383607),(1263,9731235891),(1264,1724175668055445663579429754945540),(1265,1541626551262151142884897198227460),(1266,14351864145614343290884),(1267,1612350796187099174),(1268,1541621601013594069809542570573828),(1269,14499483139698522718212),(1270,1582216129875072045039775274549252),(1271,232760535889618948029510230041),(1272,1878051627853299732),(1273,1400652473018236948),(1274,11437445230550093021225),(1275,11437373172956055093273),(1276,3481957),(1277,486442641530626098),(1278,207265190395972),(1279,3481959),(1280,2941239),(1281,33249408106538926319484966),(1282,8264952076524132671509),(1283,2089303614319446410256819423412228),(1284,544968543817842708),(1285,66528037658692),(1286,8560293671679284551816),(1287,1076469725167599760),(1288,3383659),(1289,3121515),(1290,1121523314097201315),(1291,1630365194897940522),(1292,1076487317890515088),(1293,1342104578082299938),(1294,1121518367436087446),(1295,1769969080590188548),(1296,1121517267924459668),(1297,195720318345252),(1298,186922681180179),(1299,3383655),(1300,2941237),(1301,255045269358160792482652389396),(1302,169328750534692),(1303,1121523314298765478),(1304,2892117),(1305,495455339551440964),(1306,13577312603838907949129),(1307,1121528813937500376),(1308,1121528813870391512),(1309,1121528813870391511),(1310,8302003221451882635424),(1311,968391031363518614),(1312,77379554490082916455153817),(1313,1044962120432017571),(1314,103371717906723775365963858),(1315,188023401275471),(1316,999917328803635350),(1317,3252551),(1318,12064521930267762491398),(1319,108211478892380371997573199),(1320,3473529),(1321,2433145),(1322,2695289),(1323,1558298803558866970),(1324,2695465),(1325,12214247475),(1326,1040449725718405270),(1327,1085495069049020623),(1328,169328347856901),(1329,12618036865013211799574),(1330,1085494517279801510),(1331,3375225),(1332,3252519),(1333,10330505466592283009044),(1334,25502163004),(1335,1477228511432826888),(1336,2924665),(1337,66527030706212),(1338,1603343596931948585),(1339,136904768757976),(1340,136904768757975),(1341,2924853),(1342,169881123717156),(1343,3416405),(1344,27808430166964307958988808),(1345,1540287703718486089),(1346,3136315820139218354196),(1347,2924885),(1348,267919925828286292564210884132610034374600720658776068),(1349,3514709),(1350,208914793111611),(1351,3407993),(1352,1071983718196240547),(1353,544986138151632964),(1354,127558852329583),(1355,23892639749),(1356,123709488275606),(1357,544958097450631176),(1358,3481929),(1359,13208364209366475923529),(1360,136904298913942),(1361,33249260510082084213694514),(1362,186923486978053),(1363,1400655222199984169),(1364,1153058409375523017),(1365,1400642026651025416),(1366,544982289659494420),(1367,1121523865665339585),(1368,27985190972),(1369,3416445),(1370,3121529),(1371,8120926268),(1372,140753663492241),(1373,169881123831858),(1374,3481897),(1375,208913383825467),(1376,186922815889413),(1377,13208364211565834723401),(1378,69521425950597087592202390),(1379,195720653889572),(1380,968391031161823382),(1381,544997684701659216),(1382,2629753),(1383,990910679573176521),(1384,1540284404713799750),(1385,3449209),(1386,1153058409979510985),(1387,25503178865),(1388,3514649),(1389,3088665),(1390,3416421),(1391,3416373),(1392,188022998622278),(1393,2302073),(1394,11584834533905645584410),(1395,2629941),(1396,1153058409979633880),(1397,18776927656597554358921924727409786884),(1398,927846537807249552),(1399,3383639),(1400,1071984270166909129),(1401,77380144830929271837483184),(1402,2924841),(1403,1085498367583789222),(1404,1071984270166646953),(1405,75264524651098472638218392),(1406,196819494158374),(1407,196819964190790),(1408,3121493),(1409,3121461),(1410,892933),(1411,77380144830941916288123055),(1412,1540287703919812681),(1413,66527366266918),(1414,1387138925356941332),(1415,1612349146651091017),(1416,1040449724912951449),(1417,1035941177416278213),(1418,1121515617716535382),(1419,596757225156486620375187521680),(1420,15906611372),(1421,57491281268285737936859409972021215236),(1422,3984960641266122113097),(1423,3121273),(1424,8121057372),(1425,66528037658716),(1426,23958749276),(1427,62128984391748),(1428,486442642000486473),(1429,11363577188362316300313),(1430,208913383825461),(1431,544986138151632916),(1432,25502244956),(1433,8121049180),(1434,12618036868861838114889),(1435,14563844241),(1436,1603340847549161545),(1437,12544200348022960726041),(1438,12544200349122673680409),(1439,13134982580128516423765),(1440,25300926556),(1441,195719647043657),(1442,14315015698961427202052),(1443,13134590746069543067721),(1444,1387144423317872676),(1445,25502253153),(1446,195720251088973),(1447,927840490963058740),(1448,118478235568433871456436230),(1449,25502244961),(1450,1396149973036736534),(1451,11806353092075787255839),(1452,11437373174605322559519),(1453,208914390679612),(1454,28186607713),(1455,13208332681418425950249),(1456,23958749281),(1457,117107921231941),(1458,1531274456680013844),(1459,819734852613120023),(1460,119989023854011543407607812),(1461,1612420071593664610),(1462,1585320401323090000),(1463,12987016787981905879113),(1464,1531274456680013892),(1465,1531274456680013897),(1466,186923486978121),(1467,13577312605488510672937),(1468,12617996332616565317657),(1469,544986138285875220),(1470,3088727),(1471,12986944728738600329241),(1472,1544788004811014176),(1473,240188780772717484930513690649),(1474,10920981434130827100168),(1475,3800452668132514504777),(1476,1884259),(1477,1544788553761251383),(1478,2810167),(1479,1612349146650828835),(1480,4464526443738177118233),(1481,29621818855846707108134953),(1482,33249260510079333622497321),(1483,12987016787982040137801),(1484,13208364209366475661353),(1485,1612349146650828841),(1486,11363577184513824161817),(1487,9187518998432739565704),(1488,1121523315238314129),(1489,1153058409979633809),(1490,7969930299079226622021),(1491,1603340847884443689),(1492,126038486647585534246273065),(1493,1531270608053706825),(1494,9731711085),(1495,1387141674270367780),(1496,1612350796187099206),(1497,1121524415823224872),(1498,1004420927491260560),(1499,3121505),(1500,436900847075950624),(1501,3579091739246523228192),(1502,14832050289),(1503,1085498367583641769),(1504,16107315309),(1505,1715904446934171684),(1506,414364154624098340),(1507,414364154624098345),(1508,136901345550360),(1509,100065692786833),(1511,8121098332),(1512,3023169),(1513,508967238280904784),(1514,1071984270166532259),(1515,31133455808773400576704534),(1516,12986944727638283395097),(1517,16644186204),(1518,208913383776309),(1519,1540282755446136857),(1520,7600842276523591581840),(1521,106389641527147772022104089),(1522,571993285255278369058466283664),(1523,1531274456545697812),(1524,1603343596663775305),(1525,7600842271575050961040),(1526,230903952162845),(1527,196828621234246),(1528,1040453574143418569),(1529,1121528813870317761),(1530,4169446096401727111236),(1531,508957341132669001),(1532,13577312604387119996969),(1533,127242910916704578211946521),(1534,1540282755446251587),(1535,3984960623671788322857),(1536,1607807609510068232),(1537,77380144857966263704068272),(1538,1153058409979502793),(1539,186923151433801),(1540,12544740843207546077248),(1542,1396151622572630054),(1543,12885770301),(1544,136905372795096),(1545,12617996332616565530703),(1546,881511234947454604767563907076),(1547,13134568223120315195431),(1548,508967238280642608),(1549,196819964190758),(1550,72846562326919315621159088),(1551,108211478923908318168162326),(1552,7969898772228406386757),(1553,1630397080936497259),(1554,116555816738900),(1555,972895730502492310),(1556,93700311349824331536810006),(1557,7822104082230603603991),(1558,130857454854215),(1559,1396146124410462255),(1560,208914793455713),(1561,3121495),(1562,208914793455676),(1563,1387137825643929625),(1564,1396176911071592495),(1565,66528037658684),(1566,1071983719337287846),(1567,1071984270166859983),(1568,11806353092076257116185),(1569,136354475212893),(1570,13208377722364716834889),(1571,486447589332951090),(1572,1396149973305188390),(1573,188022797295638),(1574,963869282814124084),(1575,126458199302230),(1576,126458065084500),(1577,4058747612061388652585),(1578,1531274456545771597),(1579,1531277205324841037),(1580,252562438029986288850331385860),(1581,118478825837213285475287046),(1582,29923681371371338769514500),(1583,4605253625684767295239665572331629133172883460),(1584,34155954726159423440871465),(1585,193520556818449),(1586,1153058409308422345),(1587,1153058409308397769),(1588,1477290636524396551),(1589,12629004745080765877029493596563226628),(1590,1703885825068828578298268649308164),(1591,1062279796728462454832086294553),(1592,229255355711538),(1593,13577312605486631477289),(1594,111225344855148633401073705),(1595,11806425149670295044137),(1596,1531277205324603417),(1597,4683302148164768156582067628768293366152609796),(1598,1697910392141611088),(1599,1080973868846030929),(1600,1683633133582570257418299537145860),(1601,96718234970215894344867865),(1602,1585320401457225801),(1603,93700237486225270851952681),(1604,229254751608882),(1605,229255355588658),(1606,999917878961954969),(1607,999917329071923353),(1608,10330613566177009647624),(1609,84628386370172851560062998),(1610,4665206772184756009858194104090628),(1611,1153058409375523029),(1612,6653437517734143567478510691098649),(1613,1787974684080390148),(1614,93698466391615416930992150),(1615,6198790602642570936341),(1616,14351949740946371952644),(1618,1603340845535633449),(1619,12101424440460393652249),(1620,10920801280799883444249),(1621,594280739175979851533095764020),(1622,767592345487454656394602889257),(1623,1387155418434150429),(1624,11806353092076055732255),(1625,1540282755446382614),(1626,810710062783586356),(1627,1896074272699867186),(1628,1153058409308299417),(1629,12986944728738130567197),(1630,136902150111256),(1631,14362107990),(1632,1153058409308414153),(1633,1396149973036736550),(1634,16643981411),(1635,162730472669201),(1636,23891640325),(1637,1085498367583903945),(1638,6641512467009475346465),(1639,10330559504839807803400),(1640,12080406580),(1641,1540292101295194191),(1642,72846082657525255842046112),(1643,197368914526258),(1644,1531274456545533971),(1645,77380144857966264442282183),(1646,1540282755445907475),(1647,927841590474686518),(1648,1715924790651093024),(1649,25234964487),(1650,614080526323379183558149144696),(1651,510089935508051612032952303656),(1652,3925063200120050109948091217345804145348624388),(1653,10920756244253853925384),(1654,1085498367583576233),(1655,11806353092076257107993),(1656,486442641329258546),(1657,195719982325801),(1658,1333094629511577608),(1659,162731278016519),(1660,1071983718196240559),(1661,1585320401457225760),(1662,12765583799853414572061),(1663,96717644530288698228908057),(1664,14352044296198253010978),(1665,128106796474565),(1666,231454110531634),(1667,96718234826099056934559785),(1668,1121523315708190921),(1669,14462634706242028232770),(1670,1121527164602867913),(1671,1540282755446382662),(1672,1544844630934953991),(1673,2292152470062705267505270049783812),(1674,208913719320629),(1675,436900846270636085),(1676,77380144799411771899814089),(1677,1715904446934171668),(1678,13135468926553853173796),(1679,3121463),(1680,990910129817329860),(1681,120960574849045),(1682,1540282755446284355),(1683,119989835645858775448993796),(1684,186923151433796),(1685,13577312605487772573765),(1686,1589806406750928928),(1687,3579091739246120575008),(1688,1612349146650714147),(1689,1121517267924459716),(1690,11806353092076257017881),(1691,752757008528521617876206272520),(1692,1333126515751460872),(1693,23690313820),(1694,208914793062445),(1695,208913719320605),(1696,1013431976378949785),(1697,2271830445472209030954462866440196),(1698,7707583073453328797850732555534340),(1699,1878059875398467634),(1700,188022327492615),(1701,162731278016529),(1702,1603343596932210761),(1704,1715933587817988176),(1705,4169446090902021226537),(1706,136901345542281),(1707,13540261456164526620678),(1708,1896077572711030825),(1709,1391674414445535273),(1710,77379554490089514531823769),(1711,187473309876274),(1712,3121467),(1713,1715923141249351754),(1714,10330559516384411435016),(1715,131952670515240),(1716,1950094376940568624),(1717,810733705035440277),(1718,1558297154291408922),(1719,120960776314949),(1720,1035950523265114309),(1721,69521462848593782441025686),(1722,13355951676603929215050),(1723,100059920703542),(1724,12629146746706792224430061777502388228),(1725,1387141674135920659),(1726,1540278906216013846),(1727,1396146124410445846),(1728,13135468926553383272468),(1729,1927017100693637863179502787624964),(1730,1013430876867567812),(1731,1121518367436087494),(1732,229253677752355),(1733,1004408280825692312),(1734,990910679572979865),(1735,1896074820777844772),(1736,7890624882221308537626238128357382),(1737,1441187618107924505),(1738,3023205),(1739,13171484235866900537385),(1740,13135072691160773132386),(1741,1896074821113389097),(1742,4169428067158065602601),(1743,170980635459634),(1744,209464213651524),(1745,72846340934460285912662152),(1747,29621708139352918210265110),(1748,17115575191167699038926681480905146372),(1749,540419908344620273069980401755046931382276),(1750,1603340848152879149),(1751,1013430876867567764),(1752,28413151353713248679927833),(1753,209463542431794),(1754,1080970574069645421),(1755,1724175665335251888982071854546948),(1756,4169450602750737612873),(1757,32644576212320437915787289),(1758,9731317821),(1759,1535780805556273184),(1760,34156139193601260115107881),(1761,1657456064243572784),(1762,29621892683356498238521369),(1765,10920981434130827100196),(1766,1751954682080706564),(1767,486442642336030793),(1768,12986944727638283100185),(1769,66527030861874),(1770,1711429987989200981),(1771,1715907196317302816),(1772,66527701721141),(1773,999917328266371222),(1774,25502253141),(1775,25502253133),(1776,1441187619047604253),(1777,34156102471260893316792361),(1778,544994385696800818),(1779,195720251195428),(1780,11806407135271785562157),(1781,12986944728738600050713),(1782,11806425149670160670752),(1783,1657386792527847503),(1784,1441187619047604269),(1785,208914457567291),(1786,22817710148),(1787,8120868937),(1789,66528037314605),(1791,141302344851520),(1792,59377990410281)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2475980,get4 s2475980 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2475980 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x77446e80411709 0x2b743f14bcd8382 0x23c459a8901105e 0x2bbc24b83990986) (w 0x1314486866b105a 0x15bc47c846d0a4e 0x12bc04b80930ace 0x1f8e3dd88f50ab2)) (q (w 0x27345a781a70d6d 0x7e44768255056e 0x237402081f7179a 0xe7c3f181c103ba) (w 0x239406c80d51202 0x126c59a84971a4a 0x20b455e8aef16f2 0x184c484866b106a))) (q (q (w 0x1cc42c807708da 0x149c44c808700ea 0x25c04985670ade 0x130c47884c711b2) (w 0x12bc47c84c5121a 0x24e3dd88f50ab2 0x1a84049439f9bfe 0x24c3528bc08ab3)) (q (w 0x4ce099834e8127 0x156448680931081 0x24e1cf88e905fa 0xe4c1b98bcb0951) (w 0x16469984b31442 0xb4c0df439f8ace 0x254048805703fe 0x86c110835280af)))) (q (q (q (w 0x329c2c681028437 0x1d043cf87c503f6 0x112c2a987df0fc2 0x1566020817904be) (w 0xe52309c5bd0b61 0x3323ddc3ed06e6 0x9d44fb47e3802e 0x2aae55582a89783)) (q (w 0x20bc2ba8add0b1d 0x2cde59b848e9797 0x34406d8a5d11f1 0x2bde3158af6979b) (w 0x24143f5c5770fd5 0x16ca605caf71212 0x13242e1867d0d1a 0x370a346cc0b121a))) (q (q (w 0x17fc2bb858f1b2a 0x2374476890504be 0x16cc0ff86a306ee 0x13242e1867d07de) (w 0x242404b80950122 0x35bc5054ca395ee 0x2b742b389050132 0x328c4868675105e)) (q (w 0x2bdc484868d034a 0x328e3b887c68d1b 0xe64482849d0aee 0x170c47c85b708ca) (w 0x74a6a7c8f51742 0x1bb42888a690366 0x119465988690a62 0x23f444c808710b2))))) (q (q (q (q (w 0x190a288c18f0126 0x24140f78d958bda 0x16ec2e3861511ba 0x144447c83b70b6e) (w 0x20b453f87c515de 0x302c33a882f106a 0x1a3447a8d4f121a 0x2bdc48485991afe)) (q (w 0xddc1f745118382 0x2b74365858f0d1b 0x241424e85ed0f8e 0x170c47c85b70732) (w 0x242404b80911742 0x127447c4c0b95ee 0x282a6a7c399076e 0x2e964828099174a))) (q (q (w 0x20b456e8aef1a9e 0x302c4868675105e 0x24428886630cca 0x70457b8909012e) (w 0x1fac3e285f68a23 0x237448288350bda 0x24342e386150cea 0xedc5d085b70b76)) (q (w 0x2bdc48480db11f2 0x1f4c47c45f78382 0x19bc4868ba11b4b 0x1d9c3b4871d1072) (w 0x24c47e85f70a22 0xaf453a8b4e8a23 0x17b432188170fda 0x16cc12f8615120a)))) (q (q (q (w 0xb1c2e188ed11ba 0x1d403980770586 0x36922fbcaf71212 0x369604988fd076e) (w 0x242404b80911749 0xae446e4ba595ee 0x5e41a888e104be 0xcec47488ed19fe)) (q (w 0x369406882b5064a 0x2b7457786d1174a 0x19bc417882d1072 0x2bdc48485f7121a) (w 0x23942fbc09311fa 0x23a2288c1c10a22 0x23f41928ba599fe 0x2e9447e4da58126))) (q (q (w 0x6dc2c94ba58126 0x154c67d83cf0dc2 0x24c47e808710b2 0x98c69589ea99f7) (w 0x107c1a986d707a2 0xbe45a4842b084e 0x33ec0ac833700e2 0x29a450f874f0eea)) (q (w 0x75439b873b0e6a 0x1b040588ba5047a 0xad406881070216 0x2b643af86d11b4a) (w 0x2b7456f87c5153a 0x20bc41a88371072 0x21c42c81790cea 0x23f40e085991132)))))) (q (q (q (q (q (w 0x1444478829d0126 0x1cc46e82b9169e 0x23b20acc07700ea 0x56646e8159057e) (w 0xad41928dbd069d 0x2b64368810b01a2 0x5e433a88371072 0x10404988fd0382)) (q (w 0x75628888f102b2 0x8f656f884311d1 0x75447682b7169e 0x56403b807500e6) (w 0x17fc5fc4159951e 0x112c1ea879f102e 0x16cc1cc85bd1212 0x24c47e81c10b76))) (q (q (w 0x237402082c311da 0x23c40ac890d058e 0x11c24541d58a22 0x4340fd88f5015e) (w 0x1fb43878741168e 0x97c2bb8647102e 0x18ac48489050896 0x5e402081d50c2a)) (q (w 0xb0c16388ed11ba 0x23c42b38159121a 0x56604988fd0a22 0x23e406d8d230211) (w 0x23d41bb890d1a66 0x2b4c5a38ca70cde 0x112c3f6870f0f3e 0x1042bb809311fa)))) (q (q (q (w 0x15c00c83c083ab 0x24342e2839f0b6e 0x2d1c33788dd11ea 0x205c3f68ad303aa) (w 0x112c2bb85ed0c82 0x18543158909120a 0x159c04988fd00ee 0x239428888f10382)) (q (w 0x2ecc486405782b2 0x2b4c1ea866f0082 0x16ec1cc85b30f3e 0x23c422581c100ae) (w 0x75604988fd0a22 0x15dc2f68c170c91 0xf543ce8add120a 0x23f4484844b0082))) (q (q (w 0x16cc2e288dd0126 0x70402b85bb0732 0x75440b851111e2 0x355c31443379212) (w 0x15ec0c78590883f 0x5d40138260884f 0x27ac3a788270372 0x74c39b87350e5e)) (q (w 0x19242138217047e 0x24142f687eb1596 0x2b7c54e83d1070e 0x7b4417883515ba) (w 0xcdc48685d50cde 0x7543c087df102e 0x21c42c89090896 0x23f428888f10b32))))) (q (q (q (q (w 0x16cc0ac88e50126 0x70402b85bb0732 0x2741798334804f 0x42415382190426) (w 0x6cc06982811192 0x1c44f586b70ef2 0x5e40b78175139a 0x10444c808710b2)) (q (w 0x20d455e882f0e9a 0x20dc56c882d13ba 0x74e04988fd0ce2 0x216406b80d3139d) (w 0x42a0eac899010e 0x11141be81d503a6 0x2b641ea83d3087e 0x19c441a8837153a))) (q (q (w 0x24340e181c70082 0x9c2e085bd11ba 0x15c2dd85b30732 0x23f428888f10382) (w 0x9e0ac88e50126 0x121a02bc69f1745 0x2412023c567008e 0x11c47a41598aee)) (q (w 0x16442c78b3906ee 0x18ac32d85eb02b2 0x24345388095012e 0x1d0c340404780ae) (w 0x21c42c80bb0a26 0x56604988fd1132 0x146436287010189 0x23f404388590a2e)))) (q (q (q (w 0x2cc448241d38126 0x26c0da815903a6 0x2304085810d03ee 0x23f40bc80270082) (w 0x2acc53f8add0126 0x2b6441a8abd105e 0x1a9c4768675106e 0x11e0238057121a)) (q (w 0x11e023875511b9 0x2b742b38099090d 0xe2447a8377105e 0x18542d8839907a2) (w 0x2a742ff87c50c82 0x242433a844b106a 0x56604988fd008e 0x2cc410b851913d1))) (q (q (w 0x23f404388590fd6 0x2acc3e286490126 0x20bc41a83870c36 0x112c3378a0b1596) (w 0x24242ff809311fa 0x11c0ac85d503da 0x24141a38669078e 0x1d7c281855482b3)) (q (w 0x23b40bc8675106e 0x11c484844b02b2 0x29d20acc09311fa 0xb3c5a781b51802) (w 0x1d40398077120a 0x237402082d911ba 0x11c484802705b2 0x360a0e9c159121a))))))) (q (q (q (q (q (q (w 0x4d41c382210482 0x1ae469a86490c8e 0x205c0868ca707aa 0x1d0456c87a30f06) (w 0x15640fc8745157a 0x21c42c804104be 0x24c47e81790896 0xe242898b2683ab)) (q (w 0x98659b84868433 0xcd603b83c106e6 0x1c3c365801f020d 0x185432088170fda) (w 0x23e406d83350b62 0x15dc10c88f5073e 0xb1c4728bad120a 0x5e40ea88dd0b8a))) (q (q (w 0x56448681d311da 0xf1c02389090896 0x9c2b3809311fa 0x11e2818b26803f) (w 0x24c47e89050aee 0xfbc1bb80571212 0x170c26480970122 0xaa2083c01f11e2)) (q (w 0x277c154415984ea 0x2f34337882d13ba 0x7c478802711ca 0x9820e9c107121a) (w 0x49405641d5871e 0x7543d580c70562 0x196202ac07300aa 0x24242f5862b0b7e)))) (q (q (q (w 0x25c04a8a750b22 0x25653881b50aee 0x77446e8055169e 0x24140e985f703c2) (w 0x1cc03b8107121a 0x7c478856700ea 0x7c04a88f080ab 0x16543dd83ee812b)) (q (w 0x25c04880590b86 0x163c04c868c820f 0x19bc2f6882f15ba 0x23742e386eb1212) (w 0x15dc083890d012a 0x23c404b8091120a 0x15447a80bd003e 0x13641ca83ee812b))) (q (q (w 0x1642d88af10762 0x41e04980970122 0x1d9c15489df11c9 0x239406d8d4f0e3a) (w 0x238401385b1057a 0x23e423285c3012a 0x23d400f88f11742 0xb4c470412580aa)) (q (w 0xaf40f241d3812a 0x16dc1f483950032 0x25c048807500b2 0x2d9c60540598b86) (w 0x74c02c85af0bee 0x23e4232809511c2 0x24142bb88f51742 0x7c4788055024a))))) (q (q (q (q (w 0x26434684dc80b3 0x2414337882f15ba 0x244083862b1212 0x7c47880fd012e) (w 0x15602c890d00aa 0x24241bb84dd1209 0x24404c83e6812b 0x2392048c90d012e)) (q (w 0x16b447c85f703d6 0x20b44ee8027076e 0x7c47880550cde 0x242013c059121a) (w 0x353a048c909012a 0x17dc33288e501b6 0xedc2d6802711f2 0x20b456e8aef0122))) (q (q (w 0x1542df866f105e 0x7c4788059121a 0x85c10288d0803f 0x190c3208a170176) (w 0x1f14402852d010a 0x211c41f8c5f0f7a 0x23d43408467108a 0x159c30b84870a06)) (q (w 0x216447489050d96 0x24c47e8899010e 0x17fc2c78377158e 0x9e00f89010aea) (w 0x24c47e851317b5 0x172459f405591ea 0x15434f87851572 0x242400f89010aea)))) (q (q (q (w 0x982013c8f5004e 0x24042ba858f06ee 0x24142fa8027003e 0x8d4131401f8ace) (w 0x23a2013c34f06a6 0x17fc00140559be6 0x23f45b0801e8007 0x1aca00fc7850126)) (q (w 0x8f45474059864e 0x7c46c82d711ba 0x1dc03a8073169e 0x23b41868840810f) (w 0x1cc03b8b4f010e 0x152043c78500ea 0x19d43c2882f1566 0x236404382cd11da))) (q (q (w 0x242202ac90d003e 0x20ea043c69f13b2 0x1f145fc409188d6 0x15400f8bc8812b) (w 0x2662328bf6812f 0x23d447c88f10a26 0x23f426684c109aa 0x15400f88d90126)) (q (w 0x6d46c78844820f 0x2374186868b024b 0x144c16d82dd11da 0x236404988fd11ea) (w 0x25c5a78785003e 0x15403b807500e6 0x2bc186885483a7 0x239424588ed04ea)))))) (q (q (q (q (q (w 0x41c0e982c905b6 0x159c00f88d91212 0x25c5a7878500aa 0x41e03b807500e6) (w 0x122c47280af1619 0x159c00f88d90592 0x2e9c3f9875d036a 0x172c46e80571202)) (q (w 0x2d3c0838ab900aa 0x1dc03a8073012e 0x373c47a41d38f0a 0x1e1404988fd03a6) (w 0x15d455c85c911e2 0x15408380571202 0x23d436f88f883a7 0x2a2c0e984cd0982))) (q (q (w 0x23744788ba70fe2 0x2ae42e585c91202 0x25c5a7810700ae 0x23f403a807300ee) (w 0x15400f88d90126 0x366c46e40578f0a 0x25e2ba8dce8127 0x15c351808711d9)) (q (w 0x236402a82d5169e 0x1dc03a8073003e 0x41e2ba8d98810f 0x15400f82dd11b1) (w 0x2d3c04388450126 0x15c35188ed05aa 0x7c46c80550f0a 0x7e03a807300ee)))) (q (q (q (w 0x1ff202ac6a30cf9 0xc0c341405786be 0x1d617e883a80e7 0x212203bc30310a9) (w 0x332043c84518de 0xc345d74093802a 0x75613e8d4683a7 0x1f0a0f5c27d0551)) (q (w 0x445f0423d8e2a 0x98e00f8aec84c3 0x3c009801110a1 0x4c4104335803e) (w 0xcde00f8011001e 0x1f321cfcbf712b5 0x7c008800f0026 0xe361b3838c8763))) (q (q (w 0x33b2222c08f16a1 0xdbc62e44d98c5e 0xdae1b58c5886df 0x3252288c5771ae9) (w 0x9dc0934517910e 0x146613b8a84824f 0x27822b3c0371b51 0x8c43645958046)) (q (w 0x17562ba8b288b5b 0x36b22fbc08f0f19 0x119c28c46298bf2 0xf401d82b48a33) (w 0x2ed4008800f19be 0x982323c01f0a86 0x3cc2534261803e 0x92e12582608cb3))))) (q (q (q (q (w 0xfac1f6840f0729 0x1a3655d883c872b 0x2cea359c9f313ed 0x2ec2360c1791b7e) (w 0x3ac25346cb99ae 0x1b7e284899c8daf 0x32d44a746eb8a06 0x15d42c7472f92a6)) (q (w 0x7c0078bea8e6b 0x1cee1938cee8e6f 0x25144a089111286 0x1d562ff89788e87) (w 0x32aa3bac5ff12a5 0x1de64a2894305fa 0x24b23c2c8911255 0x22bc001478d836a))) (q (q (w 0x24b44ba88e712ae 0x36cc340400392f2 0x17fc3ddc4650f57 0x25023e6c5750a26) (w 0x1eaa428c94304fa 0x133c1f2485984fa 0x119458e486d8b92 0xe241d18a329123)) (q (w 0x1c7a464c9471133 0x152c378471f8aee 0x48405a8cfd060e 0x1d2c23486b71436) (w 0x110c1188d13139a 0x190c1c18191042a 0x15dc59385910c82 0x21143f688490bea)))) (q (q (q (w 0x285c41f872b0f8a 0x144c5988847100a 0x11a61bb8b268463 0x1292378c1e30b65) (w 0x1ef4694474b8972 0x2366230856891a3 0x2c9c46ec66117ed 0x10f432a48e18712)) (q (w 0x1ef45b848e58bd6 0x3bc03c48e9908a 0x23b613e89c681df 0x23c619f833d169d) (w 0x159247ac5cd0cbd 0x54e27c84f302a6 0x2d140d581951a01 0xbb4205812d0bde))) (q (q (w 0x37cc69e8c4905de 0x2acc17e827d157e 0x20b44ee882f0e9a 0x2d12096c8390da2) (w 0x6142b841ab8e92 0x111c1c383d08acb 0xc3c12e834c91f3 0x72c0e681b891fb)) (q (w 0xd0c1a08b4e9203 0x242658f8df2920b 0x31c2486c27d06a9 0xecc25249df84fa) (w 0x27ce09e818693c3 0x20c1e0801701ed 0x3c415a4a0b80fe 0x2d408d86e69467)))))))) (q (q (q (q (q (q (q (w 0x1c1205ac9eb0d6e 0x4c3d6411b8dfa 0x1b9e00f8011001e 0x7c28f852100cd) (w 0xe8421f83d48dfb 0x29c605580f48e0b 0x339a542c66b12d1 0x3d255cc01f0026)) (q (w 0x2bb625284ad097e 0xfa41f284d50091 0x2cc2586c01f0b86 0x11ac6f94b298a26) (w 0x2cfe3558c04966f 0x2d1e5d88a01054d 0x1182096c12d0cd9 0x2d462b685710822))) (q (q (w 0x2d9e4b081cb1361 0x27745af86630551 0x17d42ea4ba1944e 0x7c0098ce48bab) (w 0x2e96114829a9747 0x98a5d6c5771bcd 0x18ac57b85b1076a 0x4401f85b4876b)) (q (w 0x7c130800f0026 0x2ece110831695ef 0x283a033c01f00cd 0x7c0244a0f803e) (w 0x286600f8a188093 0x4a58bc01f162d 0x7c0074013803e 0x4600f8010801f)))) (q (q (q (w 0x225dac01f17c9 0x7c6aa4009803e 0x7e00f81429793 0x20220a1c2211bd1) (w 0x17d43644bcd8746 0xa6a364c5770cf2 0xfd44f642e185c2 0x4b6193812c97b7)) (q (w 0x2f8641e85751575 0x344a5f2c25f1a69 0xc144f14beb96ae 0xbc41418285060e) (w 0x29ec4214c0185ea 0x17246084c0b94ea 0x362c2b44c178992 0x1ab46024c598ae6))) (q (q (w 0xc6c18c806698bb 0x119421d866a8637 0x18d431b87368877 0x325621783c098df) (w 0x212a655c0411535 0x2b6c0844cb58e2a 0x2d2a56dc0410cea 0x20bc2fa8ce59566)) (q (w 0x33bc558877e99cf 0x140c5dc4ab185fa 0x39e04d80e699db 0x2ed60f18bb50959) (w 0x33ee25683bf0669 0x4c00780111049 0x4431a8c3c904b 0x3c01f4c3d83c2))))) (q (q (q (q (w 0x3062680c3bd077e 0x1a9c34e4c1984be 0x16bc2564d238c56 0x1b822d7c54301e6) (w 0x89c1384d2b8e62 0x42a6a7c65d0caa 0x5cc6674d5582d2 0x916122865a999f)) (q (w 0xad26abc3bd0b75 0x220219cc0f30672 0x355c01d4d758686 0x35d415a8a3318de) (w 0x360e0798c6e9467 0x362e05e851912d5 0x16ea1cdc62b0735 0x28cc1a086971a02))) (q (q (w 0x13f42434d999aea 0x12340a080cc9b37 0x369625889e0819b 0xbba6d4c7170245) (w 0xc0c0398dad9ac2 0x28cc25188c49b7b 0xcd4462c1e3056a 0x150c2a086990d2a)) (q (w 0xad42d78bb49467 0x341a5dac69d1b06 0x17b46cb4dc388d6 0x15041304dc794ea) (w 0x150c2a087369b93 0x37226f3cbf114ba 0x9240f24dc98a86 0x31ae08e8c6a9bd3)))) (q (q (q (w 0x1cda6fcc0c908fd 0x129425383bf01d6 0x37fe25a8d8c9bfb 0x29026cdc3771b35) (w 0x15f43654a4188ba 0x724311859e8d97 0x179440087f69c07 0xcc419989cc9c0b)) (q (w 0x159635885649c0f 0x11941e887a30e35 0x16f43cb4e098746 0x26b426e89aa9c17) (w 0x26ec1d1899689bb 0xf8c1ed84a49c1b 0x25c4232896e87c7 0x2d9e5b389369c1f))) (q (q (w 0x251a708c57d0b3d 0x253c4a58951188a 0x2b9613b8ae49c27 0x38561a183410021) (w 0x97c30b82fd1025 0x25644ab89651256 0x386645286829c2f 0x370270dc1cb13cd)) (q (w 0x1dc4a94dc1861a 0x15dc4bb4e1d92f2 0x3c41dc803e9c3f 0x388625384a50e6e) (w 0x388e009800f1179 0x250a710c4af1c41 0x20c1a2478d8f1a 0x207613b881c9c4b)))))) (q (q (q (q (q (w 0x25f44c28c451311 0x442f4e279302 0x38a618d829a8003 0x321e4af8c871269) (w 0xbb26dec2771b79 0x9f46784e2b8bb2 0x91612682449c5b 0x38be18182fd1289)) (q (w 0x38c65ee8d6105d9 0x15c2719c27d1bc5 0x2d1a1adc35906b6 0x36c48a4e3581b6) (w 0x38e61538e3792e2 0x38ee4a986d312a1 0x1d543404e3d97ba 0x38c271ece3d1c7f))) (q (q (w 0x17bc4b34e319c5e 0x27f43364e4192ca 0x390e3a1894c93fb 0x39163428b31181d) (w 0x22a2723c2690cb5 0x2142724c965119a 0x2ac45e485194b6 0xc0c1794e4b8952)) (q (w 0x68c112829a9c9b 0x1cc4a641bd837a 0x83610681a2844b 0x393e31b81db0b75) (w 0xea728c32712fd 0x9f43b84e538156 0x395e13e89689cab 0x259a728ce5112b9)))) (q (q (q (w 0x6e272cc989064e 0x318c47d41b99a56 0x256c59a89629a57 0x26041938c869cb7) (w 0x273a643c97112be 0xccc10388731166 0xbbc17983270662 0x397e186896a9cbb)) (q (w 0xbcc17782390415 0x26146f689388473 0x24cc641897e85e7 0x38343994ded9236) (w 0x2482706c92512ce 0xd82730c9a916f2 0x144c4b74e638ac6 0xd7414d4e6592e6))) (q (q (w 0x399e21a83c286bb 0x2622734c4c71b19 0x303c2f78979157e 0x250a735c6850d02) (w 0x25aa72fce2f1cbe 0x1a147178943165a 0x39be0e58c0c9cdb 0x204a738c5131369)) (q (w 0x29f441e4e7384be 0x258a53ec575036a 0x2afa73ac985064e 0x20f44a74e779a3e) (w 0x250a73cc939130a 0x318449d40038006 0x31864c389651372 0x38623d0c7a11159))))) (q (q (q (q (w 0x17d44c34e7b9566 0x39fe1868c349cfb 0x1bb2738ce711345 0x9d46f14d279a4e) (w 0x10406d8aaa9d03 0x18cc3538e469d07 0x259c6d889249c8f 0x254c4d689a31ce2)) (q (w 0x3a1602d89169ce3 0x3a1e4a481b51265 0xd82744c5f512ed 0x744914e8b84d2) (w 0x24ec4d589511342 0x329449d401d932a 0x22a44a84ca59152 0x144c4ae4ca5994a))) (q (q (w 0x389c4c34e8d92c2 0x256c737897c9c4f 0x3a3e4b689311326 0x25e44a981b50015) (w 0x2c8c3ec4e91927a 0x24cc0e5895c9d27 0x2674225898c9d2b 0x3a660e58e109d2f)) (q (w 0x99274dc15d16a1 0x2b1274ec6e90e9e 0x2e8a562c0130e6e 0x18c434e4ba3801e) (w 0x3a86318865a9d3f 0x27b2619cc331659 0x100c2284ea382e6 0x33aa228c3d307aa)))) (q (q (q (w 0x9dc1764ceb8392 0x1edc2284ea58606 0xa8460f44518d8e 0x15fc2ce42a18746) (w 0x306617e8c188f6f 0x33c0a780a113a1 0x42a050c27d103a 0x6d45d6414f81a2)) (q (w 0x3aa613a87709d4f 0x290635881851481 0x3aae1c586090b1d 0x37c228ec3150a39) (w 0xd42d1425984b2 0x4cc3424df1806e 0x1b444178ab30622 0x102c2c741339072))) (q (q (w 0x1c26384856e9d5b 0x1672757c1a903f5 0x3c55c441d883a 0x22c04683509573) (w 0x113c0b885509d63 0x25da3d8c7b1139a 0xc4a759c9510606 0xf522a4c6290a92)) (q (w 0x23c04488f70746 0x23c04585549d6b 0x25cc13b894c9d6f 0xa361468aac9d73) (w 0x2b7456f84790ee1 0x2036009880c88f3 0x2eba75dc277103d 0x36322c9c59314f6))))))) (q (q (q (q (q (q (w 0x2afc48b4ebd8996 0x13f475e4ebf922a 0x5240be4ebd8d02 0x165605b859482fb) (w 0x187c60d82330c85 0x25ca119c9ff0f8a 0xea760c983157e 0x2afc41040e981d2)) (q (w 0x153c76048218f5a 0x3c00988209d87 0x3b1e58f8e449d8b 0x20c31883450d39) (w 0x20f44994ec98102 0x168c14f881e9d97 0x23fc75a88ee853f 0x72c13e849491ff))) (q (q (w 0x277441a89ff105e 0x39bc4b44495905a 0x9f41818bfe9d9b 0x2d3c18186e697ff) (w 0x3a54624895c9d9f 0x28045af4ed192de 0xcf434e4ed39cde 0x26f276bc6331dab)) (q (w 0x37cc4c44ecd9d9a 0x446da4ed992f2 0x2acc7354db5801e 0x3b766f989589db7) (w 0x22c276fc8a51641 0x1fc31c48b18afa 0x303c63046398102 0x3de15d80f69dc3)))) (q (q (q (w 0x3b8e19b832719bd 0x3ab2772c575129d 0x2cec4894ead880e 0x1b9a773c95d1282) (w 0x2d265a783371692 0x26b2712c0811c49 0x2622774c9a90c2e 0x27dc4914eeb8fd6)) (q (w 0x39bc49d4eed9356 0x3bbe4dc898712ca 0x26244b38e6f1279 0x25aa779c9bb1de3) (w 0x3bd64bc892d16ee 0x3bde12b861f1025 0xbf46f983271b59 0x144c3dd4dad84fa))) (q (q (w 0xcf419f8ba28f77 0x165605f85949df3 0x1b2a77dc57f0d75 0x183c3434efd84ee) (w 0x3c0617e8eff96ee 0x73c50380b51399 0x16742cf8b8f074e 0x33c44ff838b0706)) (q (w 0x15d423286f70cce 0x5c07a40b584fa 0xf0c781c163140f 0x9dc17c8b929e0b) (w 0x3a1c741891a9727 0x3a0e499895d1d2a 0x256a74ac77d1cdd 0x30644bf4f0784fa))))) (q (q (q (q (w 0x1fd45cc4f099266 0xe2471647f596ee 0x3b8677089769c5b 0x1a22785c83f0d11) (w 0xc9c0504f0d9566 0x20ae4158cc28143 0x38d2612cc251e11 0x357c23d4e358746)) (q (w 0x24d46e389aa9e13 0x25da787c94b1302 0x24b44a1896b1b8e 0x26245538ef09b8f) (w 0x24f44bc89bb12a6 0x15d41c48f08954f 0x3c4658083fc9de3 0x18544724f139cda))) (q (q (w 0xe245878e090b1e 0x11942ba86f713f2 0x38263d9844e91cb 0x2d6a46ec8dd0431) (w 0x2d6e4b589871c5e 0x25244d1885d1265 0x210c5148b989e2b 0x254c4b3893d0aea)) (q (w 0x335c4724a299376 0x335e25c867c91cb 0x24b448a800d12d9 0xe6421e83e49e2f) (w 0xda613e836887cb 0x36b4176809d0315 0x20fc3b582fd064e 0x15d4472418b9be6)))) (q (q (q (w 0x1df41b448e588ca 0x245c19389128efb 0x3c6e75d883e9e33 0x2cf2359c0bd0d65) (w 0x169278ecbdd1602 0x30ac4cd4f1f9402 0x246c1b4895c9857 0x258a790c99b12fe)) (q (w 0x2e243b84e619cc2 0x3c9617c8bae9e47 0x3842793cdb31cd9 0x2732794c623039e) (w 0x5c42a74f2b8c3a 0x22c04683529e5b 0x144c6d98bdc9e5f 0x8ac00f4f3184ee))) (q (q (w 0x8ae3538ed6803f 0x3502436c45d10d9 0x9dc7264d418a72 0x33e13a80ce9c9b) (w 0xed203bc27700ed 0x13fc5b643b58b7e 0x380e2be8e0296db 0x2e826dac0131b69)) (q (w 0x15043234ba18396 0x231631b88c48c8f 0x209a74ec08d1d39 0x9dc71848279992) (w 0x30566648c149c63 0x39726a2c08f1a89 0x33242fb4e5d84fa 0x20a666488288bef)))))) (q (q (q (q (q (w 0x62a674cc6319d1 0x18dc378418b84fa 0x23161a088c49daf 0x38c2359c2750d65) (w 0x16046d54e31850e 0x62e011818a9b57 0x180e30181b71445 0x3cce05f851508f9)) (q (w 0x3cd623783a51011 0x3cde2e484d51821 0x9dc595883d121d 0x185c4d04f3985f2) (w 0xa4c0d78c6c9e77 0x443eb4c6d975e 0x195a3ebc00f0026 0x3cf632e84138826))) (q (q (w 0x338279fcb8d1781 0x1bec0604ce182f2 0x32ec2a789e502f2 0x35245fe82850506) (w 0x1d7c56086db16ca 0x21243de87c90df2 0x144c2328abf108a 0x2de45c683688df7)) (q (w 0x3d0e3fb8b5e9e83 0x1eaa7a2c7610551 0x9d46d94f4784ea 0x3d2e12b86429e93) (w 0x1be26cbcd97174d 0xcb42b34f4d84ea 0x1ede1d287b69e9f 0x12727a8c30d1905)))) (q (q (q (w 0x144c5c14f5381be 0xa0435d4f5588ca 0x3d6623586b89eaf 0x11ec140827f16d1) (w 0x135a5b4c7bd0df2 0x2cea7adc67d05b6 0x346c3424d5f9abe 0x3d7e05e87389ebb)) (q (w 0x25220a7c14f0959 0x35344d94b5596aa 0x25e27b0c9b51322 0x103c2314ef39de6) (w 0x2cb21f5c3ed07d6 0x3d461343ed9e22 0x17d44a84c27917a 0xfb628983ec9e23))) (q (q (w 0x24da761c1791d85 0x3afa7b1c9611cde 0x260a75fc5131d86 0x12b2761c9731ec6) (w 0x27b201dc03f0076 0x27b644588cb1206 0x3bfa20bc4171805 0x25644b3892b1d1a)) (q (w 0x3a3613a8f5c9807 0x2eba595c2751655 0x174433e4baf8ea6 0x6fa77fc4d305ba) (w 0x22644be41bf8452 0x8a64bf89851302 0x10413a81cb0e71 0x337c55c80db017a))))) (q (q (q (q (w 0x20943eb83b1169e 0x3a144ac47398fa2 0x15f42f24e859302 0x3d961d181129ec7) (w 0x24ea7b3c42f0ae1 0x205c4228b770da6 0xf0401e85b69ed3 0xf62e283c1142a)) (q (w 0x92e2db824b0b61 0x3dae00980110075 0x92c1318a0f0b65 0x3db61df874a941f) (w 0x3dbe2ae85610cf9 0x91e12382430b65 0x3dc621a84390b61 0x16c27b9c7c7092d))) (q (q (w 0x2fe27bac6350776 0x18ac57b4f778c1e 0x3a16742897e95ef 0x2d7a57bc5bd15ed) (w 0xe8c0e580db00ae 0xe8c33087329ef3 0x173c33e4f7b9ef2 0xc341484f7d8992)) (q (w 0x39e673c89749eff 0x25f44978f7912b1 0x3e064c289171302 0xd267bc86650691) (w 0x1d5c3688f7f1c85 0x390e42888451096 0x25e43bec77d0e75 0x24944b389b5135a)))) (q (q (q (w 0x3e0e68f83689eff 0xd22373cee30dcd 0x159c5eb4ee38aea 0x1fb45634f85865e) (w 0x1a2c13a8d1a9f0f 0xc34746468b861a 0x3a3642e892e9a37 0x2622432c57710c9)) (q (w 0x5dc1a74f7f9efe 0x2584345894c9f13 0x76e0ed85b49f17 0x27026adcd5b1079) (w 0x40c4a34f8d8bea 0x25ca7c7c94d12a6 0xc0c4a74225844a 0x3e4e27e8e449f23))) (q (q (w 0x53e1cc83cd029d 0x168c4fb832f13a1 0x198433284710c3a 0x36c3998d7d183e) (w 0x131c6ae4c1f8746 0x34f423588fc9abb 0xad40e08afc91fb 0x3cd62bf8f349afb)) (q (w 0x3e564b68b0f12e1 0x3e5e4a88c3512a5 0x3e6620384030a99 0x3d8a1eec3dd03fd) (w 0x5bc6894f9b9002 0x3e467c889749f3b 0x3e7e4a9830312f1 0x284e2f18a131c31))))))))) (q (q (q (q (q (q (q (q (w 0x25aa5d2c01f1749 0x3e864b989150d72 0x236a5e5cbcb0cd9 0x235a7d1c8df1a96) (w 0x2d944d34fa58216 0x3d844ce4fa7933a 0x253453a89369ec3 0x171c0ed4fa99366)) (q (w 0x3eae2bb82c483b7 0x2eb27d6c2c5124d 0x202a7d7c3830b5a 0xcc071480b8d76) (w 0x24617e809081c7 0x3a4e00780111d25 0x2bac4f582fb0699 0x3dc15a42fb9d62))) (q (q (w 0x3ec613e8f2281ef 0x2562298c5310ee5 0x2acc55f898703aa 0x2bb61d78aec8ee7) (w 0x2bb27d9cd4d12d9 0xe244cc4aed802e 0x82610485e89f6b 0x22fa7dbcfb312ed)) (q (w 0x10ee01b80330876 0x3ee64bb832712c9 0x1ba44f280df10d1 0xcc34d88be9f77) (w 0x186c639469b806e 0xbee6f082fa98e7 0x378612e85f30c85 0x35fa7dec7b713a1)))) (q (q (q (w 0x2d1435d8fbb01be 0x4c7494fbb8dc2 0x1eee2bb87ba9d27 0x26c27b5c00f1ed5) (w 0x3ac6ed4ec39d86 0xbee17d89cc9bb7 0x253a7dfc1d90735 0xddc2414fc197ba)) (q (w 0x2d565aa895c8907 0x3c827e1c71d0939 0x25bc4ae8c2b0332 0x2ddc49641999336) (w 0x27dc2bb8d9e9857 0x3f1e4c089871f8b 0xbf403a846b0d0d 0x3c5678a896e9f93))) (q (q (w 0x20ba717ce2f1285 0x2fe273dc66d1cf6 0x186c6ca4d459a8a 0x19026cacaeb0dd2) (w 0x1ba27e5cdef1826 0x443ec425584aa 0x250a3ecc013001e 0x22a27e6c9151656)) (q (w 0x3f3e2f78b4d1f5e 0x3532612cc251345 0x211449d89310fda 0x3f1a7e8cdf31832) (w 0x3f1e4ac891704fa 0xa9a7dacfb51349 0x25520a5c14b0292 0x14ba7e9c97b00ee))))) (q (q (q (q (w 0x1cc4a0452f88da 0x14243e04fd592ae 0xc8c1a64fd7861a 0x278a7ecc30d04be) (w 0x15c27edc09f026a 0x1b827eec4330872 0xa2418a87711936 0x15dc59886791d5a)) (q (w 0x2eb40d786291566 0xca469a428995ba 0x1bac342431584a6 0x3f862ff8b4a9fbf) (w 0x1f9400d8889179d 0x3f8e2c287708fcb 0xa527f2c6ad15a9 0x1d740ac81f70202))) (q (q (w 0x1fa43f989dd0e8e 0xe844e74fe784ea 0x17fc6c74fe9873a 0x1d8c60f4feb836a) (w 0xe4a60fc7f90f92 0x399c2544fed877a 0x2ac00b8e67943a 0x361a055c48d019a)) (q (w 0x33604081651626 0x35ce2598d731439 0x29c27f7c4fd1a65 0x3345384ff182ca) (w 0x2c4c0408a70819b 0x14e42b44ff39ae6 0x335e3558cd69feb 0x2c1a7fbc2fd0d0d)))) (q (q (q (w 0x14244bf4b07848e 0x269c5bf89809ff3 0x18b46a74ffb923a 0x312471b82aa9ffb) (w 0x11b4233899a9fff 0x32540418ffca003 0xb3c7058ffd8782 0x19f426782d319ae)) (q (w 0x2562801c5bd0d56 0x347c33c4d779aee 0x2c1c7b7869ca00b 0x18ac2d981e50492) (w 0x400c00c86ab0b7a 0x2672801c2bd05a6 0x2a02803c9a708ca 0x400c3754a818712))) (q (q (w 0x402e1b48972a013 0xe64705500d93ba 0x1da4805500f8e66 0x269c236900f0f9e) (w 0x140c4c18961123e 0x402434f82d5192e 0x402680185bd059e 0x4022807c503134d)) (q (w 0x402c48f5009857a 0xbb2805c98312c2 0x1842915011840a 0x1f7c3e4852e80c3) (w 0x2acc55f89572027 0x40240bc854f0fba 0x17ac5a55015857a 0x1f1c21e8ab30caa)))))) (q (q (q (q (q (w 0x36c80987d30a9a 0x40544ac869f0c56 0xaf480485bd059e 0x40245988922a02b) (w 0x90c32e501785aa 0xe6421e85b51a9e 0x1f243af84970a9a 0x11b480b88451092)) (q (w 0xb3c80a869f0c56 0x405616990090b7a 0x1ef448c8c071235 0x1a7c4228c05192e) (w 0x40242de891d202e 0x325c604501785aa 0x153c7fd8179180a 0x211442487bd0ebe))) (q (q (w 0x405480b8e450d3e 0xb3c801900905aa 0x1941384c098b7a 0xf7c79e827188be) (w 0x3894507807f1a9e 0x3044315869d1c16 0x400c2de82cf0d3e 0x149c22fc2d3057a)) (q (w 0x274c38f4c099812 0x3fec58a8c971366 0x149c3f6875f201a 0x117c422883f1092) (w 0x247c760869f1822 0xb3c604898312c2 0xaf480490030b7a 0x17fc6e0445f85aa)))) (q (q (q (w 0xf542cd802c8e3f 0x1d043cf87c5170a 0x5e42aa87df0fc2 0xb612f844b0082) (w 0x4ae0bb812b06a5 0x1dc22c3c09f0b0d 0x161c060828b1b9a 0x10245a286c50e02)) (q (w 0x1a0423d8221026a 0x2acc53f846701f6 0xfdc31085e2826b 0x161e09f81868517) (w 0x23522cdc5690ae2 0x2ec23e4b15966e 0x96e2f9825a966f 0x128e25181650495))) (q (q (w 0x2c1c123862f0825 0x3cf41388d4e8827 0x123420a8a2084e3 0x30260208cf48be7) (w 0x368a22cc4591139 0x11b46a9489d8b92 0x1eb26d1c2751aa7 0x4c008800f024e)) (q (w 0xaf45a782c90fa2 0x2276267889c9b83 0x4c0078dc11045 0x12cc45e4dc18022) (w 0x11b42948bcc917b 0x1f641d887d70afa 0x203457b887d182e 0x22f441282bd169e))))) (q (q (q (q (w 0x3c00880131b82 0x1eb4236868c9d83 0x4c008800f10fa 0x2ba455c83b10aea) (w 0x3b0435584c5058e 0xcdc6e088bd104a 0x2d3c0088013001e 0x3f92346c2c3057a)) (q (w 0x2e340ac4dc18992 0x72c13a80db1ef6 0x3dee2bb87d89d83 0x14241c481371e11) (w 0x337c45e882308ce 0x15d42e487d70d1a 0xec40098011001e 0xb6c3e8500995ee))) (q (q (w 0x11b45eb80db201b 0x15d480488250746 0xec40e585c90fae 0x2ae43468cdf15ee) (w 0x3b04806500985b2 0x2bdc1d882d91572 0xb3c5a7868d19be 0x13fc2948db0a01b)) (q (w 0xb6c40688230fa2 0x40343eb889d182e 0x4c007803f0072 0x2d3c3468cdf0022) (w 0x12f41ca500d859e 0x405e3568c97202b 0x142480b8ef10fad 0x209464b882308ce)))) (q (q (q (w 0xb3c5a78275201a 0x1ab457b83b12012 0x4c007803f0072 0x40263468cdf0022) (w 0x329c30a843d1a9d 0xec43e881cb1836 0x1a3466f900305aa 0x2ae441183892012)) (q (w 0x289c0098011001e 0x40363df8a9d0f72 0x2d3c0da830d1a39 0x1f0c4fc875d201a) (w 0xe24284847b0f7e 0x119c55c9009066e 0x44009800f1046 0x2bdc5cd83b09a3b))) (q (q (w 0x185423d87b9144e 0x3474406827109fe 0x40243468cdf08ce 0x2ae44118389078e) (w 0x2e6e0098011001e 0x3c01f82610b6d 0x20322dbc0110026 0x239427f882519ae)) (q (w 0x337c23382751e12 0x16dc1d885750d1a 0x4400788230712 0xb4c5a748e58026) (w 0x1a7c5cd88e519af 0x2e6e2fa87d891cb 0xec42338509163a 0x3c41188e50b7a))))))) (q (q (q (q (q (q (w 0x2d3a472c0130022 0x1fdc16a877110fa 0x337c1a48b5f0fa2 0x11b43469009066e) (w 0x239445e88250746 0xec400780110026 0x9d4651434995ee 0xb4c3e88b4f0e66)) (q (w 0x15d41a487b505ba 0xe8c236868d19be 0x4c47288bd104a 0x2bdc1d8800f0022) (w 0xfc01c90148693 0x17240088013001e 0xe52472c3490fae 0xe41a487d70b92))) (q (q (w 0x44009800f007e 0x2bde2948b82872b 0xe5426a87d109fe 0xcdc406882308ca) (w 0xd243eb889d2012 0x4c007803f0072 0x1a3466f88250022 0xd261a487d7182e)) (q (w 0x3c1a488bd11c9 0x388a1a4c0130022 0x2fdc00d43958022 0x119c25e87d70692) (w 0x3c45e882309fe 0x12e440680110026 0x354c3ec4395872a 0x4400783490036)))) (q (q (q (w 0x9d41ca88250026 0xcdc6ad87ac88cb 0xd2400d82db0fb2 0x4c00782d5169e) (w 0x206a346c7d10022 0x29d42978b4f056e 0xd2400d87ed0f92 0x2094008800f0026)) (q (w 0x5bc35e489d872a 0x3214320825b18e6 0x1f7c40b8cfd0aa6 0xcdc3d6889d0faa) (w 0x11b429485ed0ab2 0x1dec017868d0fb2 0x112c1ca88250f12 0x3c00983490036))) (q (q (w 0xf43da425b8022 0x4c1e3839504b6 0x1f6201ec011001e 0x2c243e589ff188a) (w 0xf41d88395104a 0x3c00983490036 0xaf45a7403d8022 0x1f6212dc6c11036)) (q (w 0x4c1a4801b0c2e 0x2c9a2acc011001e 0x22246da8bd31842 0x3c00d803f0072) (w 0x151c1a480130022 0xf43eb85750ab2 0x11b45c1825a8ab3 0x1f441ca88250a52))))) (q (q (q (q (w 0x132441184ff09aa 0x4c007803d0fae 0xb1466f425b8022 0x96c19b87ad0586) (w 0x15d42ac84d50fa2 0x1f5c0098011001e 0x2094294846d007a 0x28bc1d8425b872a)) (q (w 0x98401e87d704b6 0x44009800f007e 0x16dc16c8738807b 0x134c1618395059e) (w 0x20342628823099e 0x44009800f007a 0xb642e8425b8cf6 0x3f9c53a87d88ab3))) (q (q (w 0x337c16d81cb0fa2 0xb6455c82c3036a 0x3c00983490036 0xec41678b4f0022) (w 0x1194161881a8b6f 0x2abc2db85c51572 0x3c12d82cf169e 0xf440680130022)) (q (w 0x1eb46ad8b4e84b7 0xd2400d881b057a 0x4c008800f0fb2 0x2b646aa8b508b6f) (w 0xda47a087670a4e 0x149c5a8468d81b6 0x1c74085849b02d2 0x1a343d646bd95b2)))) (q (q (q (w 0x31943e887d70082 0x16dc2328b4f05aa 0x11b401e880d0d42 0x4c1a48395104a) (w 0x96c19b8011001e 0xa041968f8488cb 0xaa415581930cc6 0x72c3a2876703ea)) (q (w 0xa0413f8f4e8b6f 0x1f62346c2a90556 0x1a343b289ff13ce 0x1c7424e849b0a6a) (w 0x11b43c4877b0b6e 0x6c1ca882504be 0x4400780130692 0xec40e5825b066e))) (q (q (w 0x6d40fa45b788ca 0x1a360e58765157a 0x2d3c3468e6f0f59 0x16dc06d87d105aa) (w 0x209412d833704be 0x6c23283b1072a 0x4400780130692 0x1a3613b8be08b6f)) (q (w 0x2c46bd86e30eb5 0x9dc236812101aa 0x1eb43468b4e8dc7 0xec42db881b057a) (w 0x44007801308ca 0x2094236825b066e 0x38d43ec4465872a 0x337c3eb83b10dce)))))) (q (q (q (q (q (w 0x19f416385cf0b8a 0xe5441283490036 0x4c008800f10fa 0x16dc16e87d08b6f) (w 0x3c23287b519ae 0x1a8412d80130022 0x311a232c03d101a 0x337c3ec85ed026e)) (q (w 0xd2400d8b4f057a 0x4c00784c51046 0x119426787d70022 0x3f5a1a4c03d101a) (w 0x208c3e8834910fa 0x3c23284c509a6 0xe5441280130022 0x96c19b803d101a))) (q (q (w 0x9bc2e68c1c807b 0x59e0b38a6284b7 0x6fe22e81bf0cbd 0x1f5c0b385b90761) (w 0xb5c3e880db037e 0xfc01c81ff0596 0x2e8c0088013001e 0xafc66f86a9007a)) (q (w 0xe6137846d04c2 0x2e8c236887d138d 0x440078575007a 0xe42e083b10026) (w 0x59e1658b4e8073 0x8740dc40398072 0x4e428687eb04fe 0x1f647498e1906aa)))) (q (q (q (w 0x2acc0f687890ef6 0x4c00d866b105e 0xf45d18011001e 0x11b415f8cdf050e) (w 0x20bc7bd8770837f 0x6fc5a7887d0ce2 0x44007846d0072 0xe601e8ba30026)) (q (w 0xe441285390075 0xe60098011001e 0x153c110816f19d1 0x3ca42818b4b0d0a) (w 0x3c3bd802f0fb2 0xafc66f80130022 0x20d44ff882f1566 0x3dac29388370ebe))) (q (q (w 0xe44068b09104a 0x208a01dc82d15de 0xec3e88ac916ea 0xfc39b8b09104a) (w 0x20340088013001e 0x2bbc4178a7f0072 0x31e40b3403b905a 0x14bc4128a3f1046)) (q (w 0x3c01f82d70fa2 0xe440680110026 0x29fc39b82bf19be 0x1f5c4168aef105e) (w 0x3c09b403b8076 0x3cf209bc0130022 0x299435385c10c56 0x140c749416784de))))) (q (q (q (q (w 0x59c00d803d1746 0x3c01f803b0762 0xe440680110026 0xf45d1866b04c2) (w 0xa4410f8b448073 0xc344eb850f0a1a 0x1e243bd8b2d10fa 0x2e6c6f987ac8077)) (q (w 0x2e8c335882f1566 0x3c01c8337007a 0x33aa01cc0110026 0x37c2b389e5008a) (w 0x2bbc55e82a101b6 0x5542bf85a51a62 0x167c33182a9054a 0x27740e5883513fe))) (q (q (w 0x36ac3764045905a 0x9f45778a47092a 0x72c62483310666 0x33a20b3c82d13ba) (w 0x1f5c2938a6d060a 0x28fc562880d1112 0xcc40b388251532 0x1cdc0e58c490666)) (q (w 0xfc3c4877b005e 0x2acc2cc80391572 0x1d7c41689dd105e 0xf45d1866b106e) (w 0x4c00780110f5a 0x208415b8ece807f 0x3c406888914da 0x20bc55980130022)))) (q (q (q (w 0x59e01e8ba30cd6 0x2f7441082b7169d 0x2e8c335882f1566 0x3c00887ad007a) (w 0x2c477d41bf8026 0x1f443b886e1034e 0x21f417f8a2d1412 0xadc5a78ecf0582)) (q (w 0x2ae43c4877b005e 0x19ac4178adf0072 0x443d6803d1746 0x143c2868013001e) (w 0x31ac11c41ff837e 0x351c3b887490afe 0x21f401d82ff034e 0x1dec0178b4f1692))) (q (q (w 0x1d3456f8ab30f12 0xcdc17e80391572 0x4c00780110f5a 0x1f440b686e88077) (w 0x96415d8253168a 0x3dc192834d069e 0x7fc19b82fd0076 0x291c0df850d0a1e)) (q (w 0x59c54c882508da 0x9843d6803f1036 0x1e243bd802f0e6e 0x2ae40098011001e) (w 0x20b4577882f0072 0x2e8c33588390da2 0x3f6c344403b807a 0x3aac23d83830b1a)))))))) (q (q (q (q (q (q (q (w 0x208a01fc509010a 0xbc0d4803f0076 0x2acc53f87890ef6 0x2b7401c8ab919e6) (w 0x4400785750ee2 0x202c312403f8026 0x225457e842906ca 0x72c5cc828104fe)) (q (w 0x142476240f78aea 0x206c01d82b71046 0x2eb442b8ac701ee 0xbc55e89ff007e) (w 0x2b7401c8ab90ef6 0x1dc443e8b4f1566 0x4c008800f0aea 0xee01e8ba314a2))) (q (q (w 0x2a644068b530fb1 0x11b423388251046 0x19c44178ab30076 0x1cdc0098011001e) (w 0x114201dc03d1746 0x18ac19a403f8082 0x365207bc03b0762 0x4e42f68b770c32)) (q (w 0x337a0b3c6791662 0x59c19b82b7026e 0x2bc06487d110e2 0x2a643b888250536) (w 0x2d1437088231936 0x4e4756850905ee 0x6a43f28b310cf2 0x16445a781a50366)))) (q (q (q (w 0x1f145778ad914ea 0x20b441b8add1566 0x17b4338882f106a 0x1dec01787370aee) (w 0x2ae401e8ba30f12 0x3dc00d87d90072 0x3e008800f0026 0x2452008cd4d12c9)) (q (w 0x4e48d89131c5a 0x2fc400dca0d07d5 0xbe25983b70b86 0x248c4b2846d1705) (w 0xf6518847c8073 0x268a07bc3891231 0x3ce474341379e76 0x59e14382f90522))) (q (q (w 0x25920dfc343001d 0x2a8a0ffc93b058e 0xd6434e421f88da 0x2d442d485c505be) (w 0x12e47b6874b0cfa 0x8e629c82870d42 0x986225850317a5 0xcc01a81591155)) (q (w 0xa862ed84f28523 0x3d1219ac4670f55 0x574007433781a2 0x3b241a4c4a70ae2) (w 0xe5622e84b70a72 0x3fd42b8807f0b0d 0x15a21cac539072a 0x11741ca43b18b0e))))) (q (q (q (q (w 0x25ac4ef8986872b 0xfae547895908da 0x1a72232cce70cd9 0x12bc29c84a516d6) (w 0x14e434e44958d4a 0x18ac66545878d4a 0x15dc2fa89fc8b53 0x260c257848706ee)) (q (w 0x260427e8ff90a06 0xfae4c38b3307d6 0x30bc70385571399 0x9f432086430882) (w 0x13f42438ff88883 0xe4406580668aaf 0x14921c8c4870916 0x2a6429c852101e6))) (q (q (w 0x9f44af45259fea 0x76c00745b792e2 0x16e62a08543076e 0x14a40bc85031775) (w 0x26b44a98925136a 0x2cb42358f508cbf 0x24744a5893508d7 0x344cd46e7a01e)) (q (w 0x1cde48e8935131e 0x26144b183691241 0x15dc491473992ea 0x38f428182248ef7) (w 0x393c6f34225914a 0x117426d4789876e 0x3a26dc56f0ada 0x28e23d6c62f0c5a)))) (q (q (q (w 0x29ec43a47b589a6 0x2f40da8275173a 0xc8658f83208fa3 0x3a3ebcb1f1695) (w 0x1e603c807d00f6 0x12b425383b709bd 0x1f67b8824a80f7 0x92e06585210915)) (q (w 0x129226fc15d0ad5 0x14dc2b5c4a90946 0xea3ecc3bd094a 0x322201dc33f067a) (w 0x358c5a5457f8afe 0x2cc02e47e58a06 0x21423d8bab0176 0x2c04042405d88ce))) (q (q (w 0x202e13a8b9c8fd7 0x247a406c543001d 0x206e4a689a713de 0x25144ac8db1122d) (w 0x301c4cb48219302 0x20960bc8dbe9047 0x372a43ac5750589 0x312243ecac715ea)) (q (w 0x27aa444c27d1b3e 0x19021c0c6b70702 0x1a0220ec61d083a 0x57415a461d9ac6) (w 0x12dc800489d82be 0xc2c6db48bd8986 0xa5436a829704f6 0x26c06242978612)))))) (q (q (q (q (q (w 0x2dba184c10b021a 0x131451b46d5976e 0x27be7e1871a91cb 0x27f61e08c9515e5) (w 0x2f8a504c53f001d 0x14f45044a0d9a5a 0x28be27e84f49413 0x25b2518cc6112ed)) (q (w 0x25ac48a892d005a 0x6c252402d92e6 0xfa624183e8946f 0x1532241c11d05dd) (w 0xbea528c54f1f3a 0x1e040818b570be2 0xc9c3b287630f8a 0x17c60bc8a0c85f7))) (q (q (w 0x246a367c6cf17c5 0x65c2d140f781ee 0x24ea2c0c5810ee2 0x4fc46c4a0d8bea) (w 0x252209fcb5100c6 0x3e3a46cc9471a9a 0xb7a532c25f0c76 0x12ac6c18c6f01d6)) (q (w 0x12f466083b70d26 0x342421c856a8957 0x10e625e85c3076e 0x21443ab8d051cf1) (w 0x29ee19f83608ad7 0x252c49a888d1301 0x2b167e3896a9573 0x2b264ab8fcd12dd)))) (q (q (q (w 0x31344a28f411221 0x3d92579c94b129a 0x25d44b9896d0a52 0x1e257ac94312e2) (w 0x9dc49440ad815a 0x3b8c4ba4b01925a 0x1cde39b894a9667 0x3eaa5a4c4671291)) (q (w 0x11b457a4b4f88da 0x1a344c94af592e2 0x251c4b6893112fa 0x24d434689a896a7) (w 0x2dae4b8894b1302 0x215a5bac46d0d19 0x2d7c0da8cf50796 0x1d8456e85750396))) (q (q (w 0x215e3b289ff157a 0x24ca5c1c46d12bd 0x344904b9b88ce 0xa5a5cec94f1272) (w 0x2f43f787c30eba 0x1fbe1938888852f 0x261449c8b9312e9 0x31e44a34b93929e)) (q (w 0x11ec23b838901ee 0x2e765ce89929747 0x252a5ddcef1128d 0x20f44884be19ef2) (w 0x1c6a60ec90f122e 0x1c3c0854c2184ee 0x2f6e1fb8bda985f 0x25bc48a8c791285))))) (q (q (q (q (w 0x2444792891498c3 0x5946134c739226 0xebc16384a50952 0x5e00c8017097a) (w 0x2a421d7c8d912a5 0x26d246cce15077e 0x258449b89b31d02 0x245c6c58944984f)) (q (w 0x2f407b4c8992fe 0x19f264ac47d08f6 0x2e4c4c94afb95f6 0x341c4874b93933e) (w 0x2042cd4cd799fe 0x61a66fc3c3085e 0x2a674cb51027e 0x33ae48889150a12))) (q (q (w 0x333c28589f10e19 0x38bc739892893e3 0x57c5a84ccf92a6 0x10cc1d84ce999d2) (w 0x49c4bc43b19fba 0x2d42219c92512a6 0x20604081830a76 0x25ba5cecb9d133d)) (q (w 0x2f43f54cff9e2e 0x1fac5964d07965a 0x211268ec6eb0fd7 0x34b64ec830d1fd6) (w 0x25426aac11116a1 0x16c26adc9291bc6 0x15dc2d04d63877a 0x39947078d5e9b17)))) (q (q (q (w 0x2f0a6cac9151286 0x2bc25e1c9d7061a 0x14a44af44398872 0xe646c34db192c2) (w 0xb7416980aa9b6b 0x11d467e4dbf8966 0x27940298a1b0a5a 0x1e2c3c987490dd2)) (q (w 0x1e2e7a6896680a7 0x2bc221cc5c30871 0x24f2255c5c30956 0x140c1868bc5036a) (w 0x1a8c4c486a1136a 0x254c164896704ea 0x130433e82dd05aa 0x1d7451689789437))) (q (q (w 0x26fc0da8ea70fe6 0x171449e82d512a6 0x9d45e34a1b9436 0xb243c54dcb861a) (w 0xb6c4c489d7108a 0x26fc45289530aee 0x286c4d6846d05aa 0x9d40da86dc8f17)) (q (w 0x6d440f8bae9437 0xb545534baf84ea 0x278a3c5c2c90f16 0x13d4279812906ce) (w 0xb6c16e878a954f 0x33d60e58cf48f17 0x2ea613a85751751 0x378e2be8d471e85))))))) (q (q (q (q (q (w 0x26b270ac0d102b1 0x56458480d11ae6 0x26ec4cb87630f92 0x38b615e89529c47) (w 0x32142a7830502f5 0x1d7c5f686850a62 0x20dc5698ab315de 0x14a4236882f105a)) (q (w 0x4e42a7417b8a06 0x30e437641318262 0x19843318dab19a6 0x2bbc5d08b5f01c2) (w 0x20b402289ff13ba 0x11b41aa4045906a 0x12b425b83c29b57 0x14244cf4e2f894e))) (q (q (w 0x25fc558899c9c6b 0x2602727c96f1236 0x26a44b889351b3a 0x247c7a089a69b3b) (w 0x39964b989611306 0x257a739c25f1629 0x39645584d9d9b3a 0x26d44bc89251312)) (q (w 0x3a4e1938ab09d03 0x2462762cd9d1359 0x396c24d8b3501b6 0x140c57b4e5b9cc2) (w 0x264448c895b12fa 0x197e32f89889d9f 0x3bee2428b7712f9 0x256a78bc60f0205)))) (q (q (q (w 0x249263ac92b18ea 0x11b457b4f258f16 0x2dba79dc5031e73 0x1e2c32f4f438a06) (w 0x14d40708cb29e8b 0x3cb627f8f2c9967 0x246a7a6c0bd0d15 0x17bc60c4f4f81f6)) (q (w 0x25bc09b8c249ea3 0x5407a4f65933e 0x3c60788078802b 0xa2a03cc0c700f1) (w 0x16643d040c78afa 0xa2e2ba87f481eb 0x10723fac0211fb5 0x124c72d441d8aea))) (q (q (w 0x27c605d89f09cb7 0x2a9a762c3471d89 0x11b41624aa78042 0x10bc29b84a49ed7) (w 0x282c15a442f88c2 0x1bb470390109417 0x3dee13e86bb0d6e 0x17a430d86191a4d)) (q (w 0x35847524d278bce 0x6bc1c04d6180e6 0x3e1650f85910b1e 0x3e3e4a188511fad) (w 0xb4c8018b331259 0x25b44b789151f1e 0x304401584c509a6 0x2cce53c8971053a))))) (q (q (q (q (w 0x11e6330866508f1 0x3e3e13d80b70529 0x4d653f81350109 0x15b27cecfe112f1) (w 0x1a7c6024fab895e 0x30427e1c52912e2 0x17247e18973099e 0x21b440c89709f87)) (q (w 0x1e1c38c4819967e 0x1534091841b089e 0x4a440c89731e5a 0x3f0c27a84f3013a) (w 0xddc1c4838b12da 0x1cac3af808508f6 0x20fc42487bd0f92 0x1424233863b108a))) (q (q (w 0x15843a5441b92de 0x2e7c2e183b7146e 0x12f416980491982 0x15c40ae8a708ac3) (w 0x1d2c1f183e1091a 0x29e455085390d42 0x364c5f543e3897a 0x212c3e286d117f2)) (q (w 0xf8c4b98fe1108e 0x97c43788af122a 0x185c4bb478792ae 0x1d546cb481992f2) (w 0xaf44bd486d92f2 0x30ac40b8ad30cda 0x206443689430eaa 0x129240cc97903da)))) (q (q (w 0x2a2c5b8486d8a72 0x25b47d983890fe2 0x2cfe2e682668fe3 0x11e60d784791b11) (w 0x25c45f5c69f192d 0x24540bc854f0a52 0x140c603896f05ba 0x1714424875f0f7a)) (w 0x2114569866b12f6 0xc2b92da 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,18791727109),(1,8855473083362519089210),(3,15089733908562725355524),(4,8302039254095380144290),(5,50581494734884),(6,3136315827835799674905),(7,13825851550),(8,13134901497741494001718),(9,524941588390090343233710792728),(10,819744752983539863),(11,9187446933141247565976),(13,594281344819665946943241633928),(14,64685353669688806492799082),(15,15906611389),(19,792373507637297527227737767968),(20,1153058409308496073),(21,1153058409979584713),(22,4543754985268326459194383413248058),(23,616566683636700941232385892488),(28,450656117392170420445421166657),(29,113262651236455),(30,1589821251701587988),(31,3657474675011720933771968328471108334286667782),(33,145138219417609),(34,7646723462521491906673767409041412),(35,62128984432708),(36,11275534473),(40,10330568524683647590420),(41,258937625890144720587364463321172351332023497765470212),(42,136904768684225),(43,1616822506151526422),(44,1396151622572630038),(45,12617996332616766644249),(46,56494056013014331750280031543062740996),(47,7140240110045289810226628444880928),(48,123160135041197),(51,13691617436),(56,14942214005766452543494),(57,208914457518133),(58,11806425149670093676585),(59,59377587757076),(60,959373385405841557),(61,614088083216772623535688581270),(62,1044962122109862046),(64,633897843965299307398567567519),(66,22817710100),(67,115153763410032676890648601),(72,14056927926662658973737),(73,810737553594581141),(74,15680241428790008881193),(75,486445391115100233),(76,508957341266911305),(80,3501638963419682434023411454451053763412230148),(84,126033542186047456325828627),(85,5050889509017264529007674656194712),(86,873787398487720084),(90,1226688005017269344034630605483455217248813060),(96,10182836931263069331474),(97,10182981046451145187346),(98,10182981059645553156114),(99,1630362445917511759),(102,41376886855392946000521438505370574997),(103,11437274092114985525270),(113,193134968324319696343904960528),(114,10256777031044749778962),(115,10256777044239291965461),(116,968380583385440407),(119,968380583385489559),(120,968380584794800279),(122,58830784856124),(123,954873082366435352),(124,8121049148),(125,25502064700),(129,13577312604388260913200),(131,13135072691160773132391),(137,31133308234820810900430901),(138,9445746397715736690781),(140,959370086870974617),(141,2285845),(146,1715930835683024937),(147,46733204037657),(149,11806353092075317338139),(150,36574175300269605956747268),(152,1585320401457094685),(153,207262304419869),(154,126033911278553817560432644),(155,1080980466251391060),(157,130869614444426742494085140),(159,633897843965326329546490314909),(160,118761551593629),(161,1441211808504856621),(165,1396146124410331167),(167,693313525315266349264569368601),(169,856739739850336227004835397653),(172,1396146124611698710),(173,130869688253935879077486614),(176,1878054926387961875),(179,762635143467024416331977367602),(189,62641836910519346815936149464989958148),(190,10625756950164750401559),(191,10625756967207516225564),(195,864779649745649816),(196,1008928922883293336),(197,1204343697527647082879163693544408423164149766),(204,529902416966951796008255373382),(206,130869835760325128897200163),(213,11031495253841127014404),(220,1541591888941272553707278082113540),(222,815246651451269268),(223,113262516953262),(232,10846928735012546469922),(233,1387144423049437220),(234,15385066499264246931511),(235,732949363068065809792615391240),(237,8781690621113876734121),(242,819750800968704162),(243,1035923583082487970),(244,1035927981128999074),(245,1396148323769171990),(255,136896311640104),(260,60153611234756722313895573175625154594),(262,788225053687054499),(268,508960640472883273),(269,1441211808504717344),(271,4058747620859629346866),(273,15680214383551335211049),(274,208923317239988),(276,569517103424944621853267034176),(277,132506050896047),(280,2292184664363626267430609353752580),(281,1914091971288031279),(284,5050914272351891004056704549847093),(286,2793753),(290,9445818463005819003055),(291,127558852419759),(293,1013428677709832349),(298,963151505596342741568137068550),(300,1441187619047579689),(301,8892402623947866644649),(304,508967238280945737),(305,113262516822174),(306,11216124835161333678124),(307,9445818460806795616425),(312,42540184515161372647941853069813596328),(313,1080969475564880040),(324,15385066471772026617860),(325,34156213174254879254175785),(326,36573142359167619555549221),(327,14647174186978827886626),(328,170436516552711),(331,3802410462325150412894173981600593551804121092),(335,1022646675111050293410137563159),(336,104576105268813084557541458),(354,29622150960302523693850649),(368,614082641869839596455638401188),(373,60154584790417697594166013329811152955),(377,792351145461577608284103737376),(381,232728151764009893614476354757230078518915321638731780),(383,1387141124380270633),(384,1387141124380139545),(388,693329840980653572514457526280),(393,25501802541),(394,96717644530287048156061721),(395,1541621604640814286542195166150660),(397,112163139592373),(398,12886450356),(399,3187019),(400,14832050284),(401,176477790806069),(410,486442642000486450),(411,1873580461805420582),(412,968380035039019167),(420,633893310382795288097442087086),(426,66527634800690),(429,8302034751047790502079),(430,869294245764432020),(431,1950088878576943126),(436,11437373174605591011353),(437,30830375736082308503060484),(439,3652793136153727483908),(440,128451984265228652957433923),(447,31057935743269785079670584613980085083178251894788),(448,7971157823259966379557825250639876),(454,1459212463790161989),(456,8117540287063193460908),(457,112163609419970),(458,5192893613643810496970165000257688),(459,116561924391109),(461,132506654679206),(463,60453006104531630144766006),(468,12027664488512367419458),(469,12027736546106405347394),(470,12027736550504854511682),(471,107603253337730461379420212),(472,5192888661883874720884848080437400),(474,1085494517279744158),(480,963883583378350274),(481,1035941177416278210),(482,103366957998188231062380569),(484,106389051217826614434390085),(491,180333329285137),(494,574464934093543529900582158500),(497,75263934274234866787074200),(498,8560262138234816569415),(500,6896593732291355463455466140114964),(501,105565331071040),(502,436895897461628953),(510,12544222866019956727833),(514,12629004730224578821920678820347691012),(518,128452353245149422426865732),(521,633898146455076187030410559663),(523,9445818464106203160752),(525,14057540512979272343610),(526,13578415989046484197455),(527,274854729019061305799199555590),(531,195720317820963),(534,124825649582289029129912390),(535,72543851184606650820034760),(537,1080962876816883797),(540,136904701567177),(541,117655865040903),(544,4371447006065986778489373916045280886619504646),(546,14462675240287337824262),(550,12396644407632502292552),(551,12396716465226540220488),(552,446469076539516715548335977590522587971590),(556,68010047306142167665787016),(559,136905372786869),(560,1080978823360118984),(561,1080987069898670284),(562,8121049185),(564,108309479440476),(565,34155733486830477241557017),(572,229253879078947),(575,968391031027605652),(577,11584834534455804051485),(578,13577312605488510935113),(580,21542830140),(584,486424498045157424),(586,886437914210967282435471761506),(591,12617996332615760011289),(593,8560329704325131124887),(597,75264155635157153627930792),(620,132506654728361),(621,42540326499454122751438858546780045464),(622,1603413423101231172),(623,68010268698602297355395223),(629,272379453587957892235827576882),(648,1630365194897940554),(651,569483248557709473859642834972),(652,46733204037652),(654,208912913965085),(658,5192853996842433368176954202054808),(663,1540284404713578521),(664,12618009843415447429151),(676,7181082669),(683,972885284537212992),(684,9187559540726466937025),(688,75264487748615771623170200),(690,72846082666532455566549145),(691,2089303612203088261587729672962052),(693,127247928881504823125803090),(703,229255087153202),(704,15386196902770717016099),(707,1085498367181250750),(708,1387168615258095669),(713,3615868116210773565476),(714,25692219556204164505796614),(717,633893310382795284248077254808),(720,62128984391716),(724,132506655056073),(726,188186834760201105790816354310),(727,8818584116956870533279),(731,117659958689843),(732,8781690633209645703337),(746,481941791152185417),(760,279803768724151304958333386777),(761,9187451444438664585364),(763,59152836550375828698353982977071194140),(768,1657386792662081613),(769,1603343596663513133),(774,1966317),(775,3121521),(776,1396198901773951026),(777,1121528814340202694),(782,486440442977206346),(788,195720250826797),(796,131957436235935),(803,1004420927155716150),(806,188421),(812,999917878961954975),(815,72543814282098657815887984),(819,237501088940082),(828,25502244924),(837,3984911086824800559124),(838,3800398610091699773481),(845,188030850342919),(857,26297272802366881110859801),(858,11806208973589176557600),(859,14499438098204019703812),(860,11806353092076122800153),(861,14647012050793696116740),(862,4783858334109949655406659908124603505606574088),(863,14794586003383372529668),(864,240188780772708477731258933273),(865,10883921301251450601476),(866,14794631044877875544068),(867,15089787958356128956422),(868,60480320667690),(869,4169446102448839639090),(870,1661881595122647120),(871,279807093454708258716827123737),(872,3547457),(873,208914793455708),(874,14056927944257059872841),(875,999917878961758361),(876,3252489),(877,1531277205459083332),(878,486442641329111076),(879,123159530176605),(880,14610163604140780027908),(881,3210003717242254204947),(882,14942204997467551956996),(883,4543789643962648990998192661905473),(884,14351918195407746891782),(885,15034122333),(886,14610172612439680614406),(887,3187055),(888,1071984270166646959),(889,96716463893624286620155927),(890,126940679326662691903455254),(891,233103042428978),(892,231453774987314),(893,242665567619439934396298649652),(894,123709890928812),(895,3252501),(897,3350805),(898,12101528036446701166600),(899,3252503),(900,114857398609787486796751008),(903,3449113),(904,10367430497531695800345),(905,3984938119419493163028),(906,3547417),(907,3186971),(909,235302065684530),(910,3514711),(911,508942496181952553),(912,3514715),(913,3547451),(915,508960090381541449),(917,3383643),(919,1080990366486618164),(920,3252517),(921,12617964804669589348377),(922,195720318345284),(923,529902417262090702789009915986),(924,93700237387198861648117847),(925,11806353092076055748633),(928,3449129),(929,96721149938648736873586740),(931,3547433),(932,3186987),(933,1121520017173307590),(934,3416379),(938,16107020346),(939,3449141),(942,3547445),(943,3514721),(945,3449143),(948,3547447),(949,3383611),(950,3416411),(952,229254751731762),(953,126037601064261159135887419),(954,131953475821620),(955,1603418372716699653),(956,72544035543942852970348596),(957,10201358360),(958,3579060199205322022937),(962,11364014103504586498102),(963,22747016851024995868341142973649304237542622986281),(964,1040449725718405289),(965,136905305038960),(966,98967321264165),(967,3252549),(968,1400637077976170504),(971,132506722296006),(975,3449161),(976,126451018399804),(977,3514697),(979,3984938108422833217577),(981,486442642000461874),(982,132507192058014),(984,35810715198224682062466819711858944584239661842438),(986,1121528813870391449),(987,1612349146651091011),(989,3984978658413544906802),(990,3449173),(992,27808503967444253712728089),(994,3481969),(996,3449175),(998,4169428084752130940978),(1000,3136275285543548690457),(1001,188022998622230),(1003,8121057377),(1004,8560329705424709935299),(1005,2892123),(1009,878300893853974677),(1010,486442092378865738),(1013,414377899324776468),(1014,3449189),(1015,3615931169354604273702),(1016,60450460426827860596662330),(1018,1541626556400713137611967782060038),(1020,3449191),(1021,194069976850485),(1023,9445602263833278406807),(1024,3416427),(1026,3481963),(1028,3615985224646304251954),(1029,11363577185613537116185),(1030,122609976590510),(1033,62129789435952),(1036,8855261370741604958249),(1037,37222724763337182764857828372394950711),(1038,11584848046354197815322),(1039,227055728476210),(1040,4340911079169309361681262508154944),(1041,12544866943991743742037),(1042,12581116359116990193689),(1043,107605171330660042675683368),(1044,59152836567704570843141095777907113990),(1045,19647332235249081842532390),(1048,4464548966684787482649),(1049,31132238202054700417024041),(1053,96718234826097957422948393),(1054,1387144423317872681),(1056,8121057340),(1057,169328750534697),(1062,1121495266886058008),(1063,3088713),(1064,12215287859),(1065,99135717566478937183559705),(1066,486421748662026260),(1067,11474338724744826101801),(1068,3984938123267783745591),(1069,111225344855135438992965641),(1070,62126366826537),(1072,195717969240100),(1074,508965587939401769),(1076,1540278906820091926),(1078,123709555400902),(1080,103373488145590321424834580),(1082,31133308234820810162233369),(1084,1387137824704405529),(1086,4169428067156857503780),(1088,968378385771577503),(1090,11363577191111095255065),(1092,3615931167705336832038),(1094,3984960626420970070057),(1096,3984960641266256355401),(1098,108209781791925588034134052),(1099,17613853160288775911932482322849480708),(1100,4058770141606545367113),(1101,1035951067181736032),(1102,100616455331999),(1104,544971293200973856),(1106,1966189),(1108,195720318378052),(1110,195728505659460),(1112,13355951675504417628234),(1114,15033253981),(1116,106389051217826614904102937),(1118,123709622394963),(1120,1333101226849804326),(1122,1040454123898986671),(1124,495230421434804909879056834612),(1126,12214706230),(1128,231453372358724),(1130,1441187618846335024),(1132,8781690628809988432035),(1134,508960090381525065),(1136,62128581681225),(1138,1121528813937500373),(1140,1715922041402204228),(1142,544989436485001271),(1144,927847638929670196),(1146,77380144848943669944123561),(1148,1477242805352472646),(1150,508942496182001709),(1151,1477307135977652241),(1152,88255385108873683681992741),(1154,927846538881171508),(1156,66527701770299),(1158,544994384287326263),(1250,972895730301067417),(1251,66527030820914),(1252,195720318378020),(1253,22885007452),(1254,14462598659850004201478),(1255,1582191371073917402547305542893572),(1256,2089281327771555914135819929124868),(1257,1008922878186094661),(1258,1040455223880638665),(1259,208914457567285),(1260,208914793111605),(1261,1540278907021025305),(1262,3383607),(1263,1878059873988993079),(1264,999917878962151625),(1265,1541626551262151142884897198227460),(1266,14351864145614343290884),(1267,1612350796187099174),(1268,1541621601013594069809542570573828),(1269,14499483139698522718212),(1270,32039412254162035220398108),(1271,3615953696699328118806),(1272,3136315823436142419976),(1273,864779649745617045),(1274,11437445230550093021225),(1275,11437373172956055093273),(1276,3481957),(1277,486442641530626098),(1278,633898146454999612642135916720),(1279,3481959),(1280,2941239),(1281,33249408106538926319484966),(1282,8264952076524132671509),(1283,878301993499820183),(1284,15101321390),(1285,529898790447783414998221766808),(1286,11275182120),(1287,1044962120968954014),(1288,3383659),(1289,72539607947021556789100604),(1290,1121523314097201315),(1291,1630365194897940522),(1292,131407143297182),(1293,3984938117768413618217),(1294,1121518367436087446),(1295,1769969080590188548),(1296,1121517267924459668),(1297,195720318345252),(1298,186922681180179),(1299,3383655),(1300,594280738807035956258822537275),(1301,255045269358160792482652389396),(1302,169328750534692),(1303,1558366973413965850),(1304,69520318997312980755759164),(1305,127008560046263),(1306,13577312603838907949129),(1307,594281344819634421196094226568),(1308,1121528813870391512),(1309,1121528813870391511),(1310,8302003221451882635424),(1311,968391031363518614),(1312,8892344075503443386521),(1313,1044962120432017571),(1314,103371717906723775365963858),(1315,188023401275471),(1316,999917328803635350),(1317,3252551),(1318,12064521930267762491398),(1319,108211478892380371997573199),(1320,479136349937748310581725045918251253547012),(1321,2433145),(1322,2695289),(1323,1558298803558866970),(1324,2695465),(1325,12214247475),(1326,1040449725718405270),(1327,1085495069049020623),(1328,169328347856901),(1329,12618036865013211799574),(1330,7464481391734346883939873338064937),(1331,3375225),(1332,3252519),(1333,10330505466592283009044),(1334,25502163004),(1335,1477228511432826888),(1336,819742003801809045),(1337,66527030706212),(1338,1603343596931948585),(1339,136904768757976),(1340,136904768757975),(1341,9445602263833278415007),(1342,3800335559696916586537),(1343,3416405),(1344,3394583760615760248840),(1345,1540287703718486089),(1346,206724830511158),(1347,2924885),(1348,267919925828286292564210884132610034374600720658776068),(1349,3514709),(1350,208914793111611),(1351,3407993),(1352,1071983718196240547),(1353,544986138151632964),(1354,127558852329583),(1355,23892639749),(1356,123709488275606),(1357,544958097450631176),(1358,3481929),(1359,13208364209366475923529),(1360,136904298913942),(1361,33249260510082084213694514),(1362,186923486978053),(1363,3858156880803545373649715030621872310993420294),(1364,1153058409375523017),(1365,16624574878776999966588936),(1366,544982289659494420),(1367,1121523865665339585),(1368,436884902144073753),(1369,3416445),(1370,3121529),(1371,8120926268),(1372,529896371895068790510588706875),(1373,169881123831858),(1374,3481897),(1375,208913383825467),(1376,186922815889413),(1377,13208364211565834723401),(1378,64684615718845665883193406),(1379,195720653889572),(1380,93095110349567797731229754),(1381,544997684701659216),(1382,2629753),(1383,990910679573176521),(1384,1540284404713799750),(1385,3449209),(1386,1153058409979510985),(1387,25503178865),(1388,3514649),(1389,4464440851152175808532),(1390,3416421),(1391,3416373),(1392,188022998622278),(1393,2302073),(1394,1414164371814653978),(1395,2629941),(1396,1153058409979633880),(1397,18776927656597554358921924727409786884),(1398,8191322753160931885214),(1399,3383639),(1400,1071984270166909129),(1401,4543789647589869171682804234641460),(1402,69521499733066482924863543),(1403,29319845718422571964620825),(1404,1071984270166646953),(1405,633900564638689238027324522648),(1406,196819494158374),(1407,196819964190790),(1408,98967321206824),(1409,3121461),(1410,892933),(1411,9445818460808339390639),(1412,1540287703919812681),(1413,66527366266918),(1414,75264155603631956639121576),(1415,1612349146651091017),(1416,1040449724912951449),(1417,1035941177416278213),(1418,486424497843789872),(1419,72846340961485183151268008),(1420,15906611372),(1421,57491281268285737936859409972021215236),(1422,3984960641266122113097),(1423,3121273),(1424,8121057372),(1425,66528037658716),(1426,23958749276),(1427,62128984391748),(1428,208914390720597),(1429,11363577188362450542617),(1430,208913383825461),(1431,544986138151632916),(1432,25502244956),(1433,633900564638761313755451572279),(1434,12618036868861838114889),(1435,12544200348022960529433),(1436,1603340847549161545),(1437,12544200348022960726041),(1438,12544200349122673680409),(1439,9445818447612186321065),(1440,25300926556),(1441,195719647043657),(1442,14315015698961427202052),(1443,279806791444515198704260890646),(1444,116560312819764),(1445,25502253153),(1446,195720251088973),(1447,3948026617971532554265),(1448,633897843965326329546490314912),(1449,69520614190260757142847560),(1450,93699573259375107755196438),(1451,11806353092075787255839),(1452,11437373174605322559519),(1453,1711473423597404224),(1454,28186607713),(1455,13208332681418425950249),(1456,23958749281),(1457,117107921231941),(1458,1531274456680013844),(1459,8486511180289757937703),(1460,8539877397150623004739092028112900),(1461,69521130699094821010325586),(1462,1585320400987529296),(1463,12987016787981905879113),(1464,1531274456680013892),(1465,1531274456680013897),(1466,3800421128089836625961),(1467,13577312605488510672937),(1468,12617996332616565317657),(1469,544986138285875220),(1470,3088727),(1471,12986944728738600329241),(1472,1544788004811014176),(1473,117659958665270),(1474,10920981434130827100168),(1475,3800452668132514504777),(1476,1884259),(1477,1544788553761251383),(1478,2810167),(1479,1612349146650828835),(1480,4464526443738177118233),(1481,569516498519276921379453976674),(1482,33249260510079333622497321),(1483,12987016787982040137801),(1484,13208364209366475661353),(1485,116559507513384),(1486,569516498519222871585782022226),(1487,9187518998432739565704),(1488,15237474514132307091478),(1489,841859679646551785401427337298),(1490,1067474619869798548),(1491,1603340847884443689),(1492,126038486647588283159584809),(1493,1531270608053706825),(1494,23891632164),(1495,3615931166605556752425),(1496,1612350796187099206),(1497,2210970833029067331860461986643972),(1498,9445773419313433657527),(1499,3121505),(1500,436900847075950624),(1501,495230421176478425357144719410),(1502,14832050289),(1503,1085498367583641769),(1504,11437373172956055117849),(1505,486424497441095716),(1506,414364154624098340),(1507,414364154624098345),(1508,16711590025),(1509,66527702081604),(1510,31133455840301347552960562),(1511,8121098332),(1512,3023169),(1513,508967238280904784),(1514,1071984270166532259),(1515,31133455808773400576704534),(1516,12986944727638283395097),(1517,2170403532500891916573695763595268),(1518,208913383776309),(1519,1540282755446136857),(1520,35560499976020426369694405743488606233),(1521,106389641527147772022104089),(1522,96718234970215894479085593),(1523,1531274456545697812),(1524,1603343596663775305),(1525,1121528813937418453),(1526,230903952162845),(1527,196828621234246),(1528,1040453574143418569),(1529,1121528813870317761),(1530,4169446096401727111236),(1531,508957341132669001),(1532,13577312604387119996969),(1533,127242910916704578211946521),(1534,1540282755446251587),(1535,3984960623122166751273),(1536,52173740461114651251205836322795208708),(1537,39881383658243305973003422798375780406),(1538,1153058409979502793),(1539,186923151433801),(1540,10920801283548662513689),(1541,508965585724809257),(1542,1396151622572630054),(1543,12885770301),(1544,136905372795096),(1545,12617996332616565530703),(1546,107606351922296704683540516),(1547,136905372639433),(1548,4169459615995359879209),(1549,196819964190758),(1550,93094372470791053024649240),(1551,69952915445508355373203106376039137284),(1552,1927594522087743541),(1553,1630397080936497259),(1554,72543371461148498146787387),(1555,594278925418252455384330158133),(1556,93700311349824331536810006),(1557,943383156239388125775438291002),(1558,130857454854215),(1559,1896033036986925064),(1560,208914793455713),(1561,188572418711605),(1562,208914793455676),(1563,1387137825643929625),(1564,1396176911071592495),(1565,66528037658684),(1566,8523364136590689722526),(1567,1071984270166859983),(1568,11806353092076257116185),(1569,136354475212893),(1570,13208377722364716834889),(1571,486447589332951090),(1572,1396149973305188390),(1573,188022797295638),(1574,963869282814124084),(1575,126458199302230),(1576,126458065084500),(1577,4058747612061388652585),(1578,1531274456545771597),(1579,1531277205324841037),(1580,633893310309008307953239031960),(1581,118478825837213285475287046),(1582,1121528812796453057),(1583,4605253625684767295239665572331629133172883460),(1584,12544740832209745485882),(1585,193520556818449),(1586,1153058409308422345),(1587,1153058409308397769),(1588,1477290636524396551),(1589,1541626555795991928347776360955908),(1590,3434429106416349445111423792840035259767635972),(1591,131407142961303),(1592,229255355711538),(1593,93094003535900776901935128),(1594,7464421965171852275563080012275766),(1595,11806425149670295044137),(1596,1531277205324603417),(1597,4683302148164768156582067628768293366152609796),(1598,1697910392141611088),(1599,1080973868846030929),(1600,1683633133582570257418299537145860),(1601,96718234970215894344867865),(1602,1585320401457225801),(1603,93700237486283553022214230),(1604,954868686199652416),(1605,229255355588658),(1606,999917878961954969),(1607,999917329071923353),(1608,10330613566177009647624),(1609,84628386370172851560062998),(1610,841863307161880389488084664373),(1611,1153058409375523029),(1612,6653437517734143567478510691098649),(1613,1787974684080390148),(1614,93698466391615416930992150),(1615,6198790602642570936341),(1616,14351949740946371952644),(1617,188572821504050),(1618,1603380434665570372),(1619,12101424440460393652249),(1620,10920801280799883444249),(1621,4464440851153048338457),(1622,767592345487454656394602889257),(1623,1387155418434150429),(1624,11806353092076055732255),(1625,1540278907021221919),(1626,3121433),(1627,1896074272699867186),(1628,1153058409308299417),(1629,12986944728738130567197),(1630,136902150111256),(1631,14362107990),(1632,1153058409308414153),(1633,1396149973036736550),(1634,16643981411),(1635,162730472669201),(1636,23891640325),(1637,1085498367583903945),(1638,6641512467009475346465),(1639,72542633537342354236121140),(1640,12080406580),(1641,1540292101295194191),(1642,72846082657525255842046112),(1643,6490787066965084969836955658838069),(1644,1531274456545533971),(1645,77380144857966264442282183),(1646,1540282755445907475),(1647,42539961376466268848423338602996957336),(1648,14056855885013754322969),(1649,25234964487),(1650,27985281121),(1651,25300918369),(1652,42540164200562305365154600222895628440),(1653,810731501514948632),(1654,53332622671904),(1655,11806353092076257107993),(1656,486442641329258546),(1657,195719982325801),(1658,10920936392637800587272),(1659,162731278016519),(1660,1071983718196240559),(1661,71939609662749816162336918),(1662,12765583799853414572061),(1663,64080447893893135865430069),(1664,8523364145386782736542),(1665,128106796474565),(1666,231454110531634),(1667,414377899324776473),(1668,1121523315708190921),(1669,14462634706242028232770),(1670,1121527164602867913),(1671,1540282755446382662),(1672,1544844630934953991),(1673,2292152470062705267505270049783812),(1674,208913719320629),(1675,436900846270636085),(1676,77380144799411771899814089),(1677,414366903537410068),(1678,8265096154876488359956),(1679,3121463),(1680,990910129817329860),(1681,1085494518689046718),(1682,1540282755446284355),(1683,4036588706510639396955226255464619450640154628),(1684,186923151433796),(1685,193529079644177),(1686,62126769479721),(1687,3579091739246120575008),(1688,1612349146650714147),(1689,1121517267924459716),(1690,11806353092076257017881),(1691,752757008528521617876206272520),(1692,1333126515751460872),(1693,23690313820),(1694,208914793062445),(1695,208913719320605),(1696,123709488029849),(1697,2271830445472209030954462866440196),(1698,63145794006324741195398567576658583556),(1699,1878059875398467634),(1700,188022327492615),(1701,162731278016529),(1702,1603343596932210761),(1703,633898146676441610717519790248),(1704,1715933587817988176),(1705,4169446093650800295977),(1706,5192891137763953291644848659701911),(1707,1071983719337189542),(1708,1896077572711030825),(1709,445709193196588789892668358706),(1710,77379554490089514330497177),(1711,29622077164319029198209049),(1712,486422848576331818),(1713,1071984270166909123),(1714,10330559516384411435016),(1715,131952670515240),(1716,1950094376940568624),(1717,810733705035440277),(1718,1558297154291408922),(1719,120960776314949),(1720,1035950523265114309),(1721,75264118741675603815604374),(1722,118209782268063),(1723,105565330579510),(1724,12629146746706792224430061777502388228),(1725,1387141674135920659),(1726,13208724541320620466246),(1727,1396146124410445846),(1728,13135468926553383272468),(1729,1076487318964461719),(1730,1013430876867567812),(1731,1121518367436087494),(1733,62129588371492),(1734,990910679572979865),(1735,1896074820777844772),(1736,7890624882221308537626238128357382),(1737,1441187618107924505),(1738,4543789653634498269764747946049586),(1740,1040449723704852642),(1741,118761550749765),(1742,69521130699095920522174550),(1743,170980635459634),(1744,209464213651524),(1745,4169446093650934538281),(1746,999917329072120009),(1747,29621708139352918210265110),(1748,14351828114618972332050),(1749,66527634841650),(1750,486424497843789850),(1751,1013430876867567764),(1752,1008923976489754678),(1753,209463542431794),(1754,1121518367436087367),(1755,1724175665335251888982071854546948),(1756,4169450602750737612873),(1757,32644576212320437915787289),(1758,486422848576331802),(1759,75264118741675603815596201),(1760,1121528812662235329),(1761,115154353575222151848828969),(1762,29621892683356498238521369),(1763,7084360464603955445818),(1764,122609976328359),(1765,414366903537410089),(1766,1751954682080706564),(1767,486442642336030793),(1768,12986944727638283100185),(1769,66527030861874),(1770,1711429987989200981),(1771,1715907196317302816),(1772,66527701721141),(1773,999917328266420377),(1774,25502253141),(1775,25502253133),(1776,13577312605488443564077),(1777,32342566073304170633773097),(1778,544994385696800818),(1779,1040449725718405294),(1780,860287595661549730),(1781,12986944728738600050713),(1782,6490896017779829669019916712968252),(1783,1657386792527847503),(1784,196819494387719),(1785,208914457567291),(1786,22817710148),(1787,8120868937),(1788,968391031027835033),(1789,66528037314605),(1790,8523395679932774727833),(1791,990910129817165977),(1792,59377990410281),(1793,1612347497383321641),(1794,13245257700263278166058),(1795,118477608298068373619736582),(1796,14610325754071686414408),(1797,136905372786886),(1798,6937178365188342412731275467743314),(1799,117661971931194),(1800,1612349146919657510),(1801,108207347321663501030531124),(1802,1396198901304172582),(1803,7084369471803210129462),(1804,25503334460),(1805,13208377722364716572713),(1806,8855247864893410787348),(1807,811066),(1808,557140120994469054656531415198),(1809,4694645825409654781182104583887551909950038054),(1810,113812339941558),(1811,108207716328610267183710272),(1812,918840439003709588),(1813,777459896384585245913946480690),(1814,1121528260892426292),(1815,69521536662591675446083734),(1816,7083964089559006224426),(1817,34156102471260893585268777),(1818,126458065109085),(1819,963853887033761815),(1820,93699646911178540841361458),(1821,1711499811876470836),(1822,208923316879452),(1823,208923316158522),(1824,131953610039350),(1825,943378016865727667109813035044),(1826,25502941276),(1827,1085497266528592047),(1828,195725284114486),(1829,7969961822627082551445),(1830,1414162722144469018),(1831,8265096213706199171134),(1832,7822284278442500808763),(1833,106663500767381),(1834,1878054926186668087),(1835,1116992771199557683),(1836,8855301946572114747451),(1837,846820507485345317393741307986),(1838,427426556495008514277295351661830611288080),(1839,12886376509),(1840,846820508001854151458145681490),(1841,633893310419657238951633584304),(1842,554661822215569208821630615634),(1843,616563660768709048951132143766),(1844,1013430876733087897),(1845,208923316977756),(1846,208920095653980),(1847,11437445232199628939305),(1848,4868332966699354340734507242356830),(1849,4169450585156202455081),(1850,8486367065097252626491),(1851,170980232667195),(1852,11364230282884576247910),(1853,16107118652),(1854,12885794880),(1855,1711429987988938805),(1856,8855446067262447091824),(1857,35228233732557329871402875889901969458),(1858,846815672224833769138912215104),(1859,954862088324022309),(1860,892986),(1861,77380144655278989490118816),(1862,7084306391168568483893),(1863,93700237423233158239027272),(1864,1080962877890625628),(1865,436884901942714393),(1866,11843273601821239074857),(1867,8265096218101628436561),(1868,13208364211565834461225),(1869,5192891137763953291644848659751063),(1870,277322145214811609954594832390),(1871,1153054010657857726),(1872,9445818463005819134128),(1873,106180727463763285321739932219165940695044),(1874,1414164371814653994),(1875,195720250826793),(1876,1878054926186635317),(1877,195719647109197),(1878,195719647174733),(1879,1333091880732483592),(1880,175926223028241),(1881,12080463933),(1882,1477298332434505745),(1883,193520556802065),(1884,123157382692915),(1885,1860040527677186101),(1886,14020484873252955693164),(1887,7708187226882221801557498706698305),(1888,31133049917338539635580953),(1889,93700237531319549295919200),(1890,72544035643022043966521409),(1891,12885893212),(1892,9445818455309170507958),(1893,93095110286464620551430197),(1894,767597786244073872459924201513),(1895,554657590975200557618915065928),(1896,93699573259368511960678462),(1897,31133455732202860324511785),(1898,1153052361390301359),(1899,127558852468911),(1900,1711499812681941100),(1901,229264282091612),(1902,14020390287210520731702),(1903,16107118684),(1904,8486367065101682221162),(1905,31133049917344037327937561),(1906,126455917600820),(1907,841863306497923736609925775414),(1908,8855473100950074122326),(1909,8855301913036674564132),(1910,93699646911202730365607986),(1911,93700237387198862721892411),(1912,3800443657084633423922),(1913,93700606493222621251174512),(1914,111230030706484759472472122),(1915,508963387104264239),(1916,1117005970239119480),(1917,911184322289079305327239503913),(1918,34156102471260894323499061),(1919,77380440014875344045146265),(1920,34156213174248831940255785),(1921,878306942912757911),(1922,569514685130579030681337397399),(1923,900819985864548403),(1924,3615976216347537866802),(1925,226506643832892),(1926,229255422902332),(1927,64684615709847264802226262),(1928,12080488500),(1929,475423380326551412073103269913),(1930,1080980470882435156),(1931,14056927950304709255216),(1932,7084369463003761303576),(1933,1715925339601330229),(1934,3394592769463342768153),(1935,1400679964164538406),(1936,767587509710569431545368182843),(1937,229263610101810),(1938,136905304703000),(1939,7084360426119638958130),(1940,1612347497383387183),(1941,970579147049783329211019296774),(1942,12986944728738130567199),(1943,175926223011857),(1944,3615998734345674645557),(1945,12544222866021097578525),(1946,463922444504686642),(1947,136905372541081),(1948,3579082729298489434137),(1949,436896996973273113),(1950,633898146676441619514552549552),(1951,12654858281820885524505),(1952,28412966863743518599733273),(1953,1585329197751656521),(1954,75264487717090023871774832),(1955,3984938123267783712821),(1956,1715925339601297461),(1957,13577312605488510672943),(1958,32644391713346256420380697),(1959,1711484416834371608),(1960,4169459615445604065321),(1961,12617964804669589348371),(1962,29319919505400516070268953),(1963,119988322814695694584037380),(1964,14056855869068688097305),(1965,633900564306683885594212892865),(1966,414364154624098324),(1967,210466431364114420570983153672),(1968,13135162767551300698208),(1969,13355938164705535516714),(1970,8855473099855998812244),(1971,77379554490087314904637600),(1972,126943409674512068034396225),(1973,3615985224644760625177),(1974,9187519003931237343439),(1975,1121523865665396945),(1976,127558852796623),(1977,1873549127871774790),(1978,127558852665539),(1979,14056927950303568338985),(1980,255045269985431156882185461785),(1981,28683162828666156985474082927229408600369316020228),(1982,1153058408100339881),(1983,72543814282098657950105712),(1984,38219645809705563672320320992006635570),(1985,14056810833072347340825),(1986,65305546098163960627262069445190795268),(1987,231454781792292),(1988,11806353092076257116189),(1989,554652150365957136860184059924),(1990,16643981421),(1991,1387155418031357971),(1992,126455917625405),(1993,25503178944),(1994,13208832637054841839674),(1995,1711499811876208692),(1996,1585320401457225797),(1997,15385080012813586194474),(1998,208923316199482),(1999,131953475846205),(2000,96722330575290051221471280),(2001,162739801882641),(2002,10330861246014371799048),(2003,102766959772475376662183956),(2004,13135090685765053456480),(2005,77379554490089514464878752),(2006,5030413951748947594406009198043191),(2007,59152816240729125887877446376544665606),(2008,1878127493954101303),(2010,1117009269243183173),(2011,1603391426090672186),(2012,100062672199743),(2013,2096685877392242706142127185866464887001560304371078578180),(2014,487302628405029536591845375014026571022340),(2015,132506654679203),(2016,14020561422896446799931),(2017,1121528811856060474),(2018,32341975777489413881610265),(2020,34156139315200099254460457),(2021,911227236241076549117029269583),(2023,7220817625690774972714188800131078),(2024,495226794768035540381689454651),(2025,1116991671688331284),(2026,1711467926039396406),(2027,3210116310531473555481),(2028,4169378527562365837353),(2031,208922243399740),(2032,25502294113),(2033,1878059873988919331),(2034,1121528812863561921),(2035,107898658781167084682641433),(2036,17115291237433247915540746219387142148),(2037,1896077569556914217),(2038,8523364148137306939589),(2039,1121514519011033181),(2040,1004402782663532693),(2041,41376886855392946000530453952975798421),(2042,9445746396616225120464),(2043,1711427238203236411),(2044,116561118208064),(2045,871577495398877371008102924374),(2046,42540184500305789576100482492153725096),(2047,11437945179587224199206),(2048,14363033683),(2049,1121528813870391477),(2050,20871733308),(2051,1008923978503028819),(2053,93700016026269977133449303),(2055,123159664369750),(2057,1589824000614653977)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2475980 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb7448a850317b1 0x1d7c61589790896 0x2b4c335897b1092 0x25b44a189d7108a) (w 0x28d651a89769b13 0x2ac4ab8c1f12e1 0x131477f82c7122a 0x25bc51a89730d42)) (q (w 0x21bc473896d17d2 0xddc42387c5050e 0x276442287ed0e6a 0x28d64ba875512f2) (w 0x3df4564c2c71591 0x27325f4c6a105ba 0xcbc61b841d1f0a 0x35ec163895710a2))) (q (q (w 0x239c45789151882 0x180c186828710de 0x28d45f4897305ba 0x1d5c3fc87c50da2) (w 0x211c425892d0fda 0x27646968ef7108a 0x25d44bc8755061a 0x3a2458e4603850e)) (q (w 0x14244b6846712ea 0x1a8477f4a3592de 0x230405d86e0983f 0x1d045b48c5708fa) (w 0xaf44ab48c18f7a 0x17b44968dc70516 0xa2e4b589770c2e 0x211475f8fc31cd5)))) (q (q (q (w 0x255c0e588c10fbe 0x22bc16a82bd122a 0x119c2ba886f11ce 0x23064b585470a12) (w 0x250c736841b0c05 0x106e4b5896f0a12 0x106c16988c11259 0x106e51a896f12ea)) (q (w 0xac2e7828b12f1 0x25cc26786a10cfa 0x106e51a89750836 0xb0c16c8fe50005) (w 0x21c7f048c1859e 0x3652043c5290a12 0x151c16182cf10a2 0x133c4b94c5792de))) (q (q (w 0x230426a84bd18ae 0x28d44ba85750836 0x23063c6880a8837 0x278a51ac5271439) (w 0x2b7c67988791af6 0x364228487995ba 0x1e743e3849d148e 0x21e24f1c3a308da)) (q (w 0x15d456e8b4310c2 0x72c7f38ba690c3 0x255c4a1878d0bea 0x21e616182cf12ee) (w 0x25d416d8915125a 0x14bc3c3897098af 0x211c0d987c90466 0x1d540e5887d108a))))) (q (q (q (q (w 0x3f440c89571fc2 0x25ac4ba892d0836 0xa3c3c97918ae 0x25d4496881905aa) (w 0x1e1c48a8c5712d6 0x140c16a802c8f0f 0x25e43c388190006 0x25ac2a3892d12ea)) (q (w 0x2e04584400398ae 0x30bc422402d8a52 0x1e1e50e8e4501a2 0x3440578d730919) (w 0x1f7c387810b021a 0x12cc3c385270a9e 0x5e4020802d12e2 0x25ac4968975122a))) (q (q (w 0x106c60b896d18ae 0x250a001c0030a06 0xb2416a89571b96 0x315c4b585030006) (w 0x366c2c94003925a 0x1e344ab8e5f1b96 0xb54164896b1286 0x25d4496857505b6)) (q (w 0x106c0018973098a 0x34cc41f8f928f0f 0x3441cc8b131742 0x14e454c8d871d92) (w 0xaf44ab8ee312e2 0x380460b894312da 0x25dc14585f512f2 0x1a844ba892d068e)))) (q (q (q (w 0xc4b98787122a 0x21e44b540038836 0x24b43c389150006 0xa2e16c800392ea) (w 0xc30182d31285 0x2bd2301c28b12d6 0x305c2e58b33192e 0x25ac301869f05a6)) (q (w 0xc20d89570516 0x106e5db8be28517 0xb1c14546039fc2 0x140c01640038006) (w 0x1e1e70189e28517 0x25ca40cc78d1109 0x354c4bb48798a06 0x24b451c897912e2))) (q (q (w 0x21e4262867d0b8a 0x250c001850912de 0x29d44bb487d90a2 0x2bc14a875913f2) (w 0x21443c6887d1b5e 0x28e44bc84fd1286 0x131433e85c5125a 0xc284896f10f2)) (q (w 0x10be207842e90fb 0xb3c699824b18b2 0x1c440844885898a 0x122c62c80af087a) (w 0x121c1bb80410496 0xb3c48a88851c6e 0x1714496887d05aa 0x13f4014867d12da)))))) (q (q (q (q (q (w 0x25bc43c84c51472 0x1a844ab80030a12 0x34b44a1471190f2 0xb0c4b58a3912f2) (w 0x131438882c7125a 0xc284896f10f2 0x36e2388c711057a 0x2acc7f048798bde)) (q (w 0x42c3798b8490fb 0x1f9c38787410da2 0x25b40208be30fbe 0x97c79c8971005e) (w 0x24b438880030c76 0x1bce48a897302f2 0xc379845f12f1 0xb4c5e482bd12ae))) (q (q (w 0xd42379c2cf12d6 0x1af23efc32f02da 0x25c471b83cf08da 0x14e429e88a912da) (w 0x1a8434e841f0052 0x239c4578325065a 0x24544ab80030b32 0xf3e210861512d6)) (q (w 0x2c9c5cf86631c71 0xc223840312da 0x2e1220fc43d0e22 0x27ac02089cd038e) (w 0xf3c12c841f0bee 0x2fe46c984210fbe 0x1d8c3e286d11dea 0x212442587ed0e82)))) (q (q (q (w 0x1d547358845108e 0x1c4443788e7115e 0x151c48a895708ee 0x25ac4bc825f098a) (w 0xb4c5e482bd125a 0xc3799003059e 0x372c4b5425985aa 0x9644a189570e22)) (q (w 0xb2416d82dd125a 0x17d45928ea6879f 0x1c4416c892d12ee 0x2aba20fc2591286) (w 0x4943444421898a 0x1c4472f89770bea 0x24b412c8943083e 0x36246158754824b))) (q (q (w 0x22e42938bf08bef 0x25e479c8d1312e2 0xcbc61b81b7182e 0xb1c4ab88511c86) (w 0x3e8462082350bee 0x212c3ab875f0da2 0x25cc59688451092 0x1c44001886f115e)) (q (w 0x250c1e7891512d6 0x107c12c8e5f024a 0x9642628a7684b3 0x49600181250b8a) (w 0x250a12cc4c51471 0xc1a3845f1e26 0x25cc092896f0e22 0x1c443de8be6879f))))) (q (q (q (q (w 0x25bc1678943017a 0x2ca44bb441f824a 0x2114092896f12e6 0x25b41e7896b083e) (w 0x397c564441f922a 0x1f0c3ae8cff05b2 0x250c4b88e0f167a 0x245420f90030972)) (q (w 0x4944b787110006 0x17de22f8e6c883f 0x211416d87110006 0x25bc1c486db0f7a) (w 0x13044b88973024a 0x107e4b6841f09a6 0xb0c16c88c112ad 0x250c59d87c30eba))) (q (q (w 0x25bc1e7896b059e 0x1c4426a8915099e 0x49420f84bd1c1e 0x330459e8970883f) (w 0x1f443ad896d1516 0xb0c48a89571016 0x250c496878d05b6 0x1c4416786ad05b2)) (q (w 0x1bce001812512de 0x107c0018a39079d 0x255a1e7c6f312d6 0xb74496441f8592) (w 0x107c4b587111b96 0xf3e37983cf122a 0xc1e7845f1285 0xc21c8fb6879f)))) (q (q (q (w 0xf3c4bc812512de 0x25cc5f4896c883f 0x107c4b886db0132 0x16543f687bd0eae) (w 0x1a2c5e28845125a 0x25ac72f89d91a5a 0x239c457875505b6 0x25e4092896f0e22)) (q (w 0x26613a8287079e 0x26604c82d51285 0x21143f680291f6d 0x3ce44b986a11cd6) (w 0x25bc388800312e2 0x26448a8979024a 0x25b220fc3cf12d6 0x3d344a1856111c2))) (q (q (w 0x25bc38880030eaa 0x24541e78979024a 0x107e04c896b083e 0x2f9c3de88451c7d) (w 0x25b41678943017a 0xf3c092896f0e22 0x1a2e20f8099122a 0x1abc51b82d90091)) (q (w 0x1bce25e8cc1076e 0x2641e780030d16 0x7c4147468b883e 0x21c4405818f0dda) (w 0x5646bf88690212 0x277457787150eba 0x2f459e87b90f86 0x239c457894310a2))))))) (q (q (q (q (q (q (w 0x383c38880030b32 0x1a2c4b88e37053a 0x4944b78099122a 0x3eda04cc41f059e) (w 0x1c4423d87bf13f2 0x25b41c483cf12f2 0x25bc00180990b86 0x1984593418f824a)) (q (w 0xe241e789790e22 0x25bc00185c312da 0x26604c818f024a 0x63e6e785ed12ed) (w 0x25ca0f8c7f112e1 0x25e4092896f031e 0x63e4b68e1f079e 0x14e45da82af1541))) (q (q (w 0x25dc0f8828f8d42 0x25bc3888003031e 0x255c1e78979024a 0x2f468e418f8132) (w 0x318414b896a83e3 0xb0c16389430f1a 0x21bc47388af057a 0x24542338e1f0e22)) (q (w 0x25bc04c89570592 0x20644a14297824a 0x1abc16382bd12d6 0xb2448a896f0052) (w 0xc04c8957031e 0x1d5434088450eae 0xe0928711079e 0xe001829712e5)))) (q (q (q (w 0x271204cc30d01f5 0x2ad428e41258976 0x10541c9418f8cd6 0x9ae13588f4852f) (w 0x159420fce471411 0x1a2e0c18a7a8a3b 0x1abe25783bf0949 0x1a9c3158c3f0ca9)) (q (w 0x1f0e504869c8f1b 0x26523efc5f51245 0x17d44d047f18bea 0x20662fa89aa9017) (w 0x26ca437c4d119a9 0x182c4f648718bea 0x3ac03e48858bea 0x3f8a03ec4a9094a))) (q (q (w 0x9a432b40eb84fe 0x3c245cc7ad001e 0x348a3d6c7ad1ac6 0x142409a48c1867e) (w 0x23861618270826b 0x1f7c0938beb1015 0x278e45285cb05ba 0x9444668fb91055)) (q (w 0xe6c32b8bbf0382 0x13cc5c485db0c56 0x17ac23685290df2 0x1cac4228503114a) (w 0x278c40c8a6d107e 0x1a7c2e5830304ee 0xb6473e439b914a 0x17d44dc439b8736))))) (q (q (q (q (w 0x9dc2818bc68bb7 0xe6e1cd8a0d0606 0x2292415c6a71d41 0x2efc45249e38c62) (w 0xfa253dc8a50c56 0x1534788843d017a 0x39f453f875f056e 0x19bc418882f106e)) (q (w 0x12f44388f8d0a26 0x12a44058527096e 0x1243ef8a5d095a 0x29ec2df83b71622) (w 0x3cc3d643e9914a 0x16fc1db8a4307d2 0x16fc3cb43e9914a 0x18ac4524797914a))) (q (q (w 0x1eb435286548f5b 0x229422e85bf0bd6 0x2abe1cd800294f7 0x11b42818c33092d) (w 0xaf45578f10956b 0x2b8257ac8711593 0x3e3433a882d15de 0x206453d887115ea)) (q (w 0xfa61cc87f107d2 0x29ee1a682531109 0xfa63f883e90f2d 0x3e343ef81b51955) (w 0x283416182c10382 0x3c441f482bf056a 0x16ea3cbc33b056e 0x1e5e3d687970562)))) (q (q (q (w 0x3440768c930fbd 0x17040ee85b481db 0x12b467c864683bb 0x19b441b8ad901da) (w 0x77450683e9053a 0x1e5c73e88a50f5a 0x3b43098f8c81db 0x202a076c8a50f5a)) (q (w 0x7e4710834b01f6 0x16ec67c81c10012 0x10406880f30216 0x4943ef87971cfa) (w 0x2af44178ab31522 0x19b441b8ad9106a 0x3b44388a3b1f1a 0x1eb40ee8a0d07d2))) (q (q (w 0x14e42564009914a 0x2607688710012 0x3722076c2b30b75 0x3b425685bb19f2) (w 0x6fa004c7ad0012 0x241df80ed8682 0x19fc2058a7a8013 0x2acc73e8e450266)) (q (w 0x49641c86d1105e 0x6fe34f8a330d39 0x77614e88c50c8d 0x3e340ee8d231d8d) (w 0x161c4388503037e 0x263d688a50012 0x3e340dfc5031d8d 0x348c352869f10e2)))))) (q (q (q (q (q (w 0x7763d688a50d3a 0xf3478884051535 0x13d42a682b719ba 0x140c5f68c851c8a) (w 0x70450488711a56 0xe6432685bb19f2 0x349424b8d490936 0x2acc3b68aef0ebe)) (q (w 0x20bc416883715a6 0x22945df8a0d0ce2 0x774293846d0f5a 0xfa400488191f1a) (w 0x91c5df88e08697 0x195432b84351ede 0xd2c2de869f1c16 0xf1c45285eb03ba))) (q (q (w 0x382a0eec7ad07d2 0x91e2de869f19b6 0x19fc24d81491141 0x2bbc0928e450a6a) (w 0x20bc4168a0d1566 0xc94236866b177e 0x3e3400488190832 0xd041a1800f048e)) (q (w 0x39f42f588a50f5a 0x19b2004c1dd0676 0x21c4281812598fa 0x1dc456f858883bb) (w 0x19c47888851105e 0xd8423682f70636 0x161c2b1845b1032 0x391c293843d03ba)))) (q (q (q (w 0x242f586a71a46 0xcf445282690c5e 0x13d41b6889683bb 0x65406e815709ee) (w 0x3124153867f060e 0x1db44ee82ef05ea 0x9f4417882d0e9a 0x1824336811f00de)) (q (w 0x222c7448325119a 0xc1c241406f8c16 0xcfc007841913da 0x71c30583250c12) (w 0x9f42fa806f1892 0x1d3400488cd1d12 0x19b441689dd105e 0x22942e08a0d03ba))) (q (q (w 0x1ac43e1406f864a 0x2294316806f03ba 0x2f7c582817a81bb 0x1504744881902f7) (w 0xd1c00488cd1a46 0x3adc037882d15de 0x19b441b875f0a06 0x21c445285bf0fe2)) (q (w 0x149c69140dd81ba 0x1bc45280dd032b 0x1bc0ca88a481bb 0x2064631817a848f) (w 0x1f0c2a18e8910e2 0x91c31586a71a46 0x2446680dd001e 0x1d7c4168aef068e))))) (q (q (q (q (w 0x1fc40ee866d106e 0x1be03788a50b7e 0x17ac353878d1171 0x49206ec06f114a) (w 0x19542938503087a 0x22942f586a71182 0x2302037c0dd00de 0x1bc438817b8a7e)) (q (w 0x229431580dd114a 0x19ca06ec1bf00df 0x2a6440c41338266 0x202c068817d01b6) (w 0x19fc2848059069e 0x20b455989dd1c8a 0x27ac392866d105e 0x2c143048eb10286))) (q (q (w 0x39f443881331d12 0x37400488cd159a 0x39f4744832700de 0x1be00488cd00de) (w 0xc0c3da87c10fbd 0x214440c83cf0a12 0x400c53c880b1e22 0x3e342de800904b2)) (q (w 0x39f206ec8a500de 0xe6c78882cf1d26 0x1bc7c68009119a 0xe6c78882d50fbe) (w 0x3e3406e8871079e 0x2ba2037c8a500de 0x2aec59540dd899a 0x115c415413384ea)))) (q (q (q (w 0x11742e986568287 0x35720bece470c66 0x37dc3f841dd8dfa 0x1174268851c848f) (w 0x91e45285eb048e 0x282413482d702f9 0x1ac4334806f0bd6 0xbdc55b417d914a)) (q (w 0x8ac007868b0697 0x115c27e81dd04da 0x5f46ae84c70aca 0x91c40588a50d62) (w 0x77603785da82fb 0x3462123c45d11e9 0x2ec042436d8dfa 0xe6e452836d1016))) (q (q (w 0x91e358826f048d 0x3c0c187090d15 0xf3611586b10286 0x9f40fc80891765) (w 0x3c4415b88cd0396 0x119c1cd8b910ee2 0xdb440580fb0a12 0x2af41e6825104da)) (q (w 0x20bc41a8a7f1566 0x11741238a0d0cda 0x2e2458286090bd6 0x1ac41a381dd00de) (w 0xe6e0be87df114a 0x3c0798a9f1031 0x1a744f182b50c2a 0x7040e588cd0676)))))))) (q (q (q (q (q (q (q (w 0x9bc506804103f2 0x1ac40378b8904a2 0x27fc55e88a50456 0x1f7c3f8866b106a) (w 0x5f60ee839b02fa 0x13f44058fab1031 0x185434280fb153e 0x60c345869d05ee)) (q (w 0x5f40a1800f0076 0x20bc41a8ab313fe 0x8ac1cd87f10cd6 0x7740378b890bd6) (w 0x20620bec8a50d62 0x149c0ee85391506 0x19ac4168aef0737 0x107a1e6c17d0fe2))) (q (q (w 0x17ac0be83cd08ba 0xba46d4417d914a 0x13d40a480a3168a 0x4c42a78eb70ee2) (w 0x4c63b6846d0936 0x4c21e6c5411019 0x2bbc3af86850442 0x20bc41688371566)) (q (w 0xf3440c866b0263 0x2c1430485eb1c8e 0x140c452806f1712 0xfa6293817d10e2) (w 0xfa421e85270249 0x4960be88710a06 0x194c524834b0ffd 0x115401d800f0d3a)))) (q (q (q (w 0x21c428186a703ba 0x2294092822b02fa 0x2e641658a0c8697 0x167c0e08339119a) (w 0xec007869d0c2a 0x1a9c0ee806f1712 0x1a7219cc8a50456 0xce4318882b06ae)) (q (w 0x2acc4ff8bdd1e22 0x21c4281882f106a 0xd2c0928e8902fa 0x19ac2f588a50d4e) (w 0x14a42818130824b 0x49440c866b0263 0x1bc5c48b050c12 0x1532092c17d10e2))) (q (q (w 0x10fc2ce842b116a 0x7740378b890742 0x174c32a434b90e2 0x3acc19c82cb0c62) (w 0x17ac2a6843d07d2 0x1d7c41a89ff0cd2 0x1a1445286a7106e 0x20644178ab3116a)) (q (w 0x21c4092866b0262 0x2c140378b8902fa 0x73c62443e98c12 0x1a74192833b119a) (w 0x34fc19c89ed0c62 0x149c2968e891d66 0x4c4342881907d2 0x182445286a7116a))))) (q (q (q (q (w 0x2acc0378b89160a 0x182c41689dd105e 0x20dc3af85f50696 0x21c4335883513fe) (w 0x5f409287f103ba 0x5f616780aa824b 0x3c441e78f1b17b9 0x119c2848b89114a)) (q (w 0x202c0928f8d00de 0xce60928f8d059e 0xd2e09282cf1f19 0x3e3419c8dc11149) (w 0xb6c3ef43e9824a 0xd2c78881dd1d82 0xb6450683e90fe2 0x4947c682c3119a))) (q (q (w 0x10660da8aaa8817 0x2ac0208d7301a2 0x102c40c82db0fbe 0x283446681cb04ea) (w 0x77403782d90586 0x3c440928f8d0672 0xfa61f487f10696 0xfa42628aaf10e1)) (q (w 0x3e3419c834b1e22 0x1d1c6044339824a 0xe8c5c485a30ffa 0xd2e0378a0d03ba) (w 0xd2e1a582c90fbd 0x10f430a869f0cb5 0x7ec1ea8a9f04a2 0x218439f879d0fee)))) (q (q (q (w 0x17ac2fa81b51206 0x1bc5c48b05114a 0x39f418681dd0746 0xb243ef80410672) (w 0x28341a58035038a 0x3c420fdc2c703ba 0x7ee0fd834b857a 0x1f1c1698ea91e21)) (q (w 0x2e2416e87df0e66 0x23340ee83a300de 0x3c421f4c46d03f6 0x1dc413a840b85aa) (w 0x2d7c77187f70fbe 0x2e2423683e9141a 0xe8c19c8e7d00de 0x7ee0fd88cd03ba))) (q (q (w 0xb241f4c2bd0155 0x14243f5441f8966 0x1f7c055880b017a 0xf1c19c8e7d00de) (w 0xaf478881fb1032 0x7c41a544358592 0x130425c880b0fbe 0x206419c8e7d0966)) (q (w 0xdcc66f41f183f6 0x105462c434b9b0e 0xd2a031c06308b6 0x1aac03183970a72) (w 0x1bc4528ac910e2 0x7ec40c83c7086a 0x2712031c33903e2 0x10d40318c8d1ae2)))))) (q (q (q (q (q (w 0x20641e3806f03e2 0xb74506406383f6 0x23345c48593036a 0x39f4186806f00c6) (w 0xf2c67a41f18672 0x28340578abd1456 0x74c6df848d0eb2 0xddc1c4858d1016)) (q (w 0xce473e8b8903e2 0x130403188cd078e 0x77403781fb1032 0x2a7442941f18816) (w 0x9fc14087bf13ca 0x232c4818b4508f6 0x17d430583891de2 0x202c233850913e2))) (q (q (w 0x39f40ee8b050c12 0x10403188cd0672 0xe5e0f887df141a 0x21c21e5c5ad03ed) (w 0x3b4c558839910da 0x2e2445283cf064e 0x39f40fd881903ba 0x1bc03188cd0672)) (q (w 0x102e0f887df141a 0x3fcc6b98ff10e95 0x140c5108d3310e2 0x1a1221ac06f09fa) (w 0xb4c20544559bae 0x12cc16983968817 0xe5e0fd88190816 0x202c42284351659)))) (q (q (q (w 0x1bc5c481330df2 0xce473e830d0fbe 0x4ce4668f1104ea 0x202c259869f15f5) (w 0x7c41cb813308ce 0x22940fd881900c6 0x3b1a031c3c70672 0x18c7c681338672)) (q (w 0x10f430a842c83e3 0x15a42c388850732 0xc94194832b094a 0x21c417785390d4a) (w 0x138428184e509ce 0x20b43a68e890a1e 0x1824452866d105e 0x18c7c683391cfa))) (q (q (w 0x7c433f84fd0cca 0x7ee236881883e3 0xe5e2d1823f0b39 0x14b4188814f110a) (w 0x14ac0bc86850a4e 0x1f7c2818bd91062 0x202c25784b510e2 0x27fc56c875f08ce)) (q (w 0x20bc41a88371566 0x18240fd81f10cd6 0xce473e81dd1712 0x53e03780631f1a) (w 0x3e340f8c339037d 0x3ec474441fb80c6 0x35044668673105e 0x1bc0318f8d0fbe))))) (q (q (q (q (w 0x102e0fd8871029e 0x122c2b680f313e5 0x233440584af1532 0x391413e84fd0a12) (w 0x229435283391d12 0x271c4178ab30a72 0x2e2420580fd0cea 0x53c03780631f1a)) (q (w 0x2282205c1fb10e2 0x38c192831102e6 0x28c29a869d110a 0x2cd41cd8615053e) (w 0x2a7c527839714c6 0x2a744ff8aef1d6a 0xe8c41a882d138e 0x1a9420588190cd6))) (q (q (w 0x182445281fb10e2 0xce473e81dd1712 0x53c03780631f1a 0x7ee29d8658829f) (w 0x2ada1cdc5371b49 0xce473e83110a1e 0x202c2848ec68817 0x99c1358a0906da)) (q (w 0xce42f5845d0d4a 0x22940a787f10b9a 0x155410d8d4284d7 0x22143af86d100d6) (w 0x19bc29588371072 0x229431d81791062 0x39f40a78b050c12 0x14b4281840b0672)))) (q (q (q (w 0x140c19c8e7d1062 0x9ac0df88708437 0x376c00741bf8672 0x196a135c3cd1b4a) (w 0x18540fa842d84a2 0x6944668b990396 0x2adc17b829b0576 0x28340ee8b890bd6)) (q (w 0x19b441a89ff157a 0x1fc422e806f037e 0x7c443886a5029e 0x36320fac0c9114a) (w 0xd4a0fac1f509fa 0x28240b48633085a 0x2cb427e85690ae6 0x1a940fa8f11061a))) (q (q (w 0x17ac0f8887108ba 0x2acc0a787f1114a 0x19b441c86d1105e 0x22120b4c3391cfa) (w 0x1824034806b00da 0x202c265816883e3 0x1fc458287df026a 0x27fc6f8882f029e)) (q (w 0x2e240ee866d106a 0x5a620581f100de 0x11b429a80d90935 0x8bc523888503eb) (w 0x15a47fa8a091032 0x1a94261813309fa 0x229410d887108ba 0x53c3f881dd0c12))))))) (q (q (q (q (q (q (w 0x19b44168aef0816 0x1094312413382d2 0x64c69885f5112a 0x1bbc0a983670fea) (w 0x1dc41108b450e2e 0x3ec55f8a93165e 0x4cc405850908ce 0x2af44ff8df103e2)) (q (w 0x20bc41a8ab30eda 0x102c0df8a0d0cda 0x2c1430488a50c76 0x39f40ee806f1712) (w 0x2bdc43841338672 0x301401588cd1032 0xce473e8f11057a 0x119c284814f0fe2))) (q (q (w 0x4cc7c688a50d3e 0x142419c8e7d1a0e 0x1fc42648ad482d3 0x4cc7c688a5029e) (w 0x5a460b880a837f 0x1fc445281331f1a 0x3cdc4524169829e 0x53c3f881690fbe)) (q (w 0x5a6099814f9f1a 0x24c44be8e01128d 0x24ac700894083e3 0x25640b482dd05aa) (w 0xa2a10dc2c905b6 0xc04104422182f2 0x1d244f28f8506ce 0xd4c3a78751046a)))) (q (q (q (w 0x35ec0d78c41004e 0x363c40286d10b1e 0x211c42587ed0eae 0x5e42a489d7108a) (w 0x2582013c30d0aee 0xb4c4a0802711ca 0x18ec0b481ed0b96 0x22ac43588e312ca)) (q (w 0x9e4ac821b1226 0x2acc2c78d9b0d01 0x1fdc3c3420995ba 0x18ec4af8209046b) (w 0x151c2bb88ab11c6 0x1cfa205c04112c6 0x72412981f90412 0xddc7f7420992b2))) (q (q (w 0x2b74559858f0d02 0x4140638ea284a7 0x2bc4028223028a 0x12344238a07070e) (w 0xd2c6f983c30f42 0x3b246bb80d11b0e 0x1c3454c8539079e 0x104205820904a6)) (q (w 0x238c47285c912b6 0x15dc48988ab10d6 0x258c26286ab12b2 0x10411a410584b2) (w 0x416082892a8413 0x257a11acce512c1 0x140c145854f146a 0x1c343ee810b01a2))))) (q (q (q (q (w 0x8d64b08041046a 0x258c11a8c1712b5 0x4144b0817908be 0x256401382df1256) (w 0x259410d891302d2 0x41656e8ea6804f 0x1fcc3ae88430005 0x24ac4a08ea7046b)) (q (w 0x259401382d9059e 0x1eaa129c2c3004f 0x140c23687e50bba 0xd2e2e28af88517) (w 0xf0e26785cf14ed 0xd044a28e731281 0x33e21e7c953067a 0x78e16481e31416))) (q (q (w 0x6a42438c6b145d 0xdf45d683af0366 0x1f543f48377070e 0x214437c881f19e2) (w 0x18dc23683cf03c6 0x149c29c8a091296 0x254446f88a710ce 0x1dd40018029128e)) (q (w 0x29dc2e2892919a2 0xb640c341e38d42 0x174477f813f16a2 0xf8a205c6a114ee) (w 0x25144a583e385b6 0x356c60c8b4908da 0x29dc20585cf1252 0x1fc04180030c2a)))) (q (q (q (w 0x254c4a088510eea 0x1a7431b894f0c66 0x23244a444258d42 0x12e426284cf1296) (w 0x18dc4a78615084a 0x1a8434e86330eea 0x14240318b1c884b 0xc0c801894a885b)) (q (w 0x21146a68689135a 0x34a43df87bd13f2 0x263c28480630712 0x26ac262899b099e) (w 0x1fba21ac0030972 0x10b44d444838396 0x133c4c7899b086a 0x12b625c84c52002))) (q (q (w 0x14241048a7f180d 0x244c47188ab12ba 0x185470844cb92b6 0x27fc72d85270d3a) (w 0x9f438d86f70e3a 0xc80084cb0396 0x24aa265c57d0b32 0xc428827d05a6)) (q (w 0x158e16989408a87 0x244c4ae892b024e 0x291c10a837e8acb 0x37c7528caf0a12) (w 0x73448888d718e6 0xc9c1b48059039e 0xb4c7908c890fde 0x8566a4800305b2)))))) (q (q (q (q (q (w 0x85448783c51261 0x18c400781450aca 0x4293869d0c66 0x1c743b487231cb6) (w 0x199c3dc87530e16 0x132c2a1881f0e36 0x15f42cc80032002 0x24cc7eb890e842b)) (q (w 0xb1c64489291602 0x13141bfc2bd0586 0x2242265c4ad09a6 0x251c2a1c1690a12) (w 0x17f402e45899292 0x2acc6a386890506 0x142472f820914fe 0x237c4a48911128e))) (q (q (w 0x38a2c6c8a710ce 0x8244f785350136 0x35243b883a3166a 0x380c38d871d149e) (w 0x38e2be86f713fe 0x38c4c68fd71231 0x1e6c149859911fe 0x9dc75d82f90ea6)) (q (w 0xaf41618c890b1a 0x15f410a829d0996 0x133c26986a10a8e 0x12b425c84c52002) (w 0x157458340e38006 0x18ac3e1869d0b7a 0x49c4cf42158d42 0x7744fd44cb9242)))) (q (q (q (w 0x267c26789931712 0x23a4344455d898a 0x15722c6c1dd0712 0xaf44b1455d842a) (w 0x132c4a7855d04fa 0xc26984c501c6 0x150c4d040e3842a 0x85407189b9132a)) (q (w 0x38e25684cf098a 0x17418285fd0d11 0x29fc5598d470506 0x2a1c45442158a12) (w 0x15761c485f51a52 0x164e2848997137e 0x133c071859f9346 0xe6461440e3898a))) (q (q (w 0x16d633389ef0ed2 0x17418286070d11 0x248c28483a30b02 0x240c44589951342) (w 0x1f1c5598a7f1196 0x351a2c0c7cb13fe 0x27fc2c08c451e0e 0x1722c0c7c70f96)) (q (w 0x238c435895d0a12 0xa0c101895b1226 0x17bc6a385e504fa 0x1764008a7f0afa) (w 0x265449183c512c9 0x13ac18280b48ba7 0x256c28481f504fa 0x21dc477898d1232))))) (q (q (q (q (w 0x17bc02e87f7188a 0x1a7430a85d30afa 0x16046a48e5b0a4e 0x134c3508599057a) (w 0x12e42629001099e 0x1760718003095a 0xeac2bb838319e1 0x21a46bf86c70f32)) (q (w 0x352413e80db093a 0xaf44ad40b591de 0x24642f781f5016a 0x133c2698995131a) (w 0x12b425c84c52002 0x17602e80e30006 0x257405ac5090ab9 0xb3c05a8f208757))) (q (q (w 0x134c25c82bd0006 0x16063b0805d098a 0x25941b482cf130d 0x12b415e80030b02) (w 0x2d448d45818ec2 0x1d8402e85811246 0xa02ec4c509a6 0x12e4800805d13be)) (q (w 0x35344ae4581898a 0x133c2c0895b0bb7 0x2b7426282bd01c6 0x14245b9458180ba) (w 0x1604303c9951342 0x1314267805d14fe 0x29fc303405d895a 0xb3c4bf45818f8e)))) (q (q (q (w 0x17bc6f98add1a9a 0xb3c4be46079566 0x16042f78df30c0e 0x1f1c55984cf095a) (w 0x131400180e300ba 0x248c093895080bb 0x1bc43e145819342 0x263409389188c0f)) (q (w 0x3d442c04609928e 0x32241bf86070c2a 0x134c350867b0586 0x38c00184ad098a) (w 0x302c4a4437f80ba 0x181e2c08609016a 0x24a44998127121d 0x66c1c2818a8c27))) (q (q (w 0x1eac5fa80bf196e 0x142428c88451ac2 0x227c7a78ceb0bde 0xc9c359892311ae) (w 0x3c8468f8c348337 0x3e0c7cb43859342 0x32241c2819b1222 0x159430982d91cbe)) (q (w 0xc80086090c0e 0xdfc0cdc8510c76 0x131426784d30972 0xdfe02e80e3095a) (w 0x1fda1c2c4cb129d 0x3bf44a444cb842a 0x14661d185431342 0x17bc284881f1e15))))))))) (q (q (q (q (q (q (q (q (w 0x14644ca898d0afa 0x251a28cc2770606 0x237c4a489110996 0x229c4a88e1310ce) (w 0x3e442c644cb8a32 0x132c4c9899f1c6a 0xc071805d06fe 0x131480084cf09a6)) (q (w 0x26b202ec4ad0972 0x38d436940e39c1a 0x15d45c5437f9372 0x38e4dd896701c6) (w 0x12e426290011ca9 0x163a256c7c70006 0xe8c58783d10c7a 0x12b44ae895b0712))) (q (q (w 0x1f2c56e8a9d13fe 0x15d426284cf0f8e 0x4656e8010895b 0x2c3c080863d0e25) (w 0x1e743fb83d107a6 0xe241d1849d0022 0x15d44ae895b1226 0x40662285d28023)) (q (w 0x2a2c1d28a2513a1 0x36c38d89ef055a 0x21dc4c689190a6a 0x1fdc47f8a4f0202) (w 0x17419287610f3a 0x4413e8e5b0aea 0x133c80080e3095a 0xc25c84c509a6)))) (q (q (q (w 0x12b4008827d0ee2 0x400400180e30aea 0x12e426984cf098a 0x2e244528cf08023) (w 0x267c4b1838904fa 0x400426780111326 0x4625c8003098a 0xe2413e8b891e11)) (q (w 0x264c4cf89631c6a 0x10a080c0032002 0xe8c13e8de30e66 0x1bb422886d90756) (w 0xe5c47f8a4f02ae 0x396c2ba83a3093a 0x9f44fb40439a92 0x10c48c895b02af))) (q (q (w 0x1e743e387f70ba6 0x10e31d90010ec2 0x3ec2156ce5512b5 0x4408080432002) (w 0x133c02e83250006 0x151c25c84c509a6 0x25741c48df4874b 0x10c53f82ad074a)) (q (w 0x151c00881010aea 0x131480084cf09a6 0x12e4001805d064a 0x10e2848abe8023) (w 0x24f2080c37f1375 0x233c4cb89bf0412 0x132a156c9bb124a 0x31dc49c437f857a))))) (q (q (q (q (w 0x389c17e82ad06fe 0x1dfc3ce87f711fe 0x261c4758214855b 0x10c4be89171166) (w 0x29fc5598ac10202 0xc8008f65055a 0x18c433d8d4e8203 0x151c163810108ae)) (q (w 0x12e426284cf09a6 0x3c350833b064a 0x17400883410686 0x252413b821e8023) (w 0x4064cf898d18a2 0x251c13b82f90f81 0x10b210ac91912fa 0x266c267898f2002))) (q (q (w 0x12e400889a9098a 0x36c2bb85b48023 0x26b44928967137e 0x248c2f68012843f) (w 0x133c26989190ef6 0x4e25c84c52002 0x214433d819b043d 0x17b4389419ba002)) (q (w 0x26ac4a58cbf017a 0x4c0cd898f1336 0x133c269867b043e 0x4425c84c52002) (w 0x3f1400e401390a2 0x36c2da419b8e6e 0x10d210fc94b19a2 0x66410f82f90d66)))) (q (q (q (w 0x134c0cd82d91912 0x12e42629001099e 0xe644288003064a 0x4c2de862b0b62) (w 0x15920cdc05d0022 0x25744ad8941001a 0x400426784d30336 0x3600184b9098a)) (q (w 0x34489877b1111 0x18ac2de85b30382 0x131480084d30026 0xc02e83250972) (w 0x2d44a4400d8022 0x184c30485770f4e 0xd2c644801d0012 0xd041a1800f0c6a))) (q (q (w 0x131425c800d0676 0xc02e84cf09a6 0x2a547e840098022 0x66400c859303ca) (w 0x229400183990782 0x3434b85b0801b 0x2b147128a0f00fe 0xb4c33d83252002)) (q (w 0x17400880092006 0x12e426284d3099e 0x22006c009057a 0x6aa004c00d059e) (w 0xa4c097820b0c0a 0x1d4c35a82ed13ae 0x7343bf876f108a 0x1dc437c881f039e)))))) (q (q (q (q (q (w 0x39fa006c8fd1112 0x115c1ad40119b86 0xcfc0078a090012 0x10435e4013867a) (w 0x15dc42189950eb6 0x7606d88a51436 0x261a02ec00903c5 0x15dc16d80b59a5a)) (q (w 0x7450d8f250ef6 0x229400486a108da 0x302c4d5401d8006 0x17400e812f935a) (w 0x20c29c8a390052 0x2435087c30d3a 0xb6c776401d8006 0x1d4c38f89dd130e))) (q (q (w 0x286c2bb8843137e 0x2451c88a508da 0x7419284930006 0x1d42ab8b5a8333) (w 0x1dfc41f837705b6 0x1dc440f8cf11222 0x11b43ba89531b8a 0x240cc8cd11472)) (q (w 0x66600e83250006 0x58c7b683cf001d 0x28e455085390eea 0x66e00180091296) (w 0x14e47b68d550471 0xa40048a391542 0x28e409781ab8d42 0x6640cd80030012)))) (q (q (q (w 0x24ba00ec29d003a 0x371440e890f05b6 0x121a0ccc6670e46 0xc9434e8527145e) (w 0x18a40d78c6b0332 0xddc1be83870b22 0x33c449987e90e42 0x11b4623881f0e36)) (q (w 0xa7400181ab126a 0x218c35080291262 0x24f42f688a311b6 0x171449d85771472) (w 0x1714494800914ee 0x76004801d14ee 0x32945a181af1af1 0x15243f68d8f0172))) (q (q (w 0x1b8c6f9884510aa 0x15dc45188db10c6 0x24a417c890f0bda 0xa3c49a41998006) (w 0xb0c164892f0332 0x7fc49e89311256 0x29dc51c80290b8a 0x259a014c0090d42)) (q (w 0xc4a089651816 0x7451c80290333 0xc946b4419b8012 0x397c6f9869d1096) (w 0x1a844a9805d04be 0xc3d3805d8006 0x302c4c441ab8aee 0xc45281ab128a))))) (q (q (q (q (w 0x66c1618a390052 0x26fa0d5c01d0012 0xb0c0d58951016a 0x740148a390336) (w 0x229402e401d8012 0xb1c51c89451252 0x7413b88510586 0x333a00ec0090006)) (q (w 0x61a014c9450e5e 0x15a42b885890a42 0x241425384571572 0x28243e18343055e) (w 0x1a2202ec9510bea 0x2b7455988ad1b36 0x161c55c85890412 0xac5a9805d0682))) (q (q (w 0x213449480290c76 0xb242fa8e5f058e 0x254445388df0586 0xa740018277129e) (w 0x7400486a10a8e 0x174202ec8510cca 0x3c2cd845708a6 0x2d650487c30686)) (q (w 0x251c23687710411 0x237c42689291296 0x61e4a78951114e 0x1c6c5a9871d1669) (w 0x6fc3d3419b8586 0x66c5ce89851272 0x11b41618b890006 0x26ac2fa8ab88337)))) (q (q (q (w 0x66c0c341ab9352 0x2e2414e85d10c76 0xc16182c70356 0x24f434689ba830f) (w 0x2764497419b9312 0x207c3f4883f174e 0x26e4605893883c7 0xa4236819b03c6)) (q (w 0x61c2e488a50337 0x1a7429385390356 0xb2416380b50682 0x151c5c48a770586) (w 0x7435080030012 0x2e240cd40b580ba 0x11b46ad4187914a 0x66e4a7894112a6))) (q (q (w 0x31c37183331f79 0xc0c6e2861713ce 0x243c495893d1276 0x16447d181b51272) (w 0x1cf440189ff004a 0x1be437b8cf10fd2 0x22945c4846d103e 0xc0c382db0336)) (q (w 0xf0c0048a770b92 0x1fcc3ae8a2c8337 0x2d1a0f1c1b50b22 0x34419284a50732) (w 0x24d429c84a70d3a 0x24e4495893d1276 0xa41f18b488417 0x25044a9894b1ab6))))))) (q (q (q (q (q (q (w 0x66c10581e3129e 0x740018b89114a 0x172435080b500ba 0x78e1e1800914ee) (w 0x27ac1be8c5b06e1 0x2d6440e811d18d6 0x6bc0db892f064e 0x28b44218785072e)) (q (w 0x1ddc5a18fa31be2 0x1d843a983a31546 0x1dbc4fc8abd13fe 0x1bdc3b8881f16a6) (w 0x17440018b6b0df2 0x215c49a420b8aea 0x87e4c78c8712be 0x2e6c4ae88571319))) (q (q (w 0x43c589848d1da2 0x2a842528ec9064a 0x11b410f85390b0e 0x87e350800908ce) (w 0x1d840b4888d1939 0x378c4ac42399e46 0xe6411c892f130e 0x2a84252832501a2)) (q (w 0x87c10585390b0e 0x7400185d105be 0x2453b80b500ba 0x3894674420b83c6) (w 0xf144c0421f8d3a 0x256448b871b0e3a 0x1b2c006423992fa 0x15d440488f710fe)))) (q (q (q (w 0x282006c32705f2 0x1dc43f7876f0ec2 0xe7447b887f0df2 0x15d400683a10746) (w 0x263c6e28918801b 0x15d411c8327001a 0x256c5e6895e801b 0x15d400180e3001a)) (q (w 0x6bc5a1818a801b 0x21545e187ed0172 0xbe42ff89d9108a 0x263c47b88bf08e6) (w 0x11b44d6891d1302 0x149c29c800d1706 0x82c2e582dd043e 0x2d402e801d0006))) (q (q (w 0x78c350800914ee 0x11b47a0400d8aea 0x87c29385391296 0xc0048eff1222) (w 0x2d44a0801d0d42 0x252a050c94503c6 0x3b4c1cc83a310da 0x251405085cb1252)) (q (w 0xc0068941128e 0x78c0048a77016a 0x2f84494400d8aea 0x2864a089471222) (w 0xe8c3998b5f121d 0x2e442189308173 0x207c38e89ff0ea6 0x15d42368c210dee))))) (q (q (q (q (w 0x24d419c8bfe8173 0x311c74140b98172 0x257c4b288cd04a6 0x161c05080b912b6) (w 0xb6c16c85d10026 0x740018575001a 0x2453b80b500ba 0x11b450d400d83c6)) (q (w 0x161c0df8b891352 0x24e43e88013133e 0xb6c16c89210ba2 0x253c0048a770d42) (w 0x78c4c980b512c6 0x2eba009c01d001a 0x261417c89391712 0x258c001894f0026))) (q (q (w 0x74006846d016a 0x24842938f4080bb 0x1742e582dd043e 0x29dc350800308da) (w 0x78c05a89630012 0x740068013130a 0x172c3d3893880bb 0x389420581dd1712)) (q (w 0x14e4550869d02c6 0x4c4c2805d1352 0x29dc0f1800d129e 0x7435080030012) (w 0x55c487400d816a 0x3bcc1a6825f1256 0x211442587630da2 0x15d4241401385fa)))) (q (q (q (w 0x259c49e89bb08da 0x4e7628013151a 0x72c23685751111 0x24bc4c289591302) (w 0x11b471940138026 0x24bc4ac8981130e 0x741938e16803b 0xc0098e751cb2)) (q (w 0xf840b1859a8027 0x14e434e874b094e 0x371200ec6a10012 0x243c49a805d88da) (w 0xb5400e80128143 0x29dc169802b0b86 0x2400682cf057a 0x4741e5401d8d42))) (q (q (w 0xbbc23984750082 0x23dc45f891d1686 0x2b743a68abd131e 0x120c3b0876508da) (w 0x166413e81cb195a 0x28417e83270aea 0x16642ba8f81064e 0x1d82050c00304fa)) (q (w 0x248423683691e46 0xc13e89a9130a 0x1dc43bf8074816b 0x3d043bd890f1e4a) (w 0x39cc4d640e384fa 0x11b40714157926a 0x149c001806f02ae 0x28405a9003043e)))))) (q (q (q (q (q (w 0x7416782d505a6 0x1a84004800d057a 0x38e5a7898680df 0x149c03789171302) (w 0x28405a9003043e 0xaf416a82cf0006 0x34350800905a6 0x15744b2406f803a)) (q (w 0x1b0a0abc95b0a12 0x1b445a181d71b26 0x212c3f687410446 0x2a341178845108e) (w 0x259c2cc8a0904be 0x9c2bb85d1043e 0x1040ab895d12ca 0x21ac49589591226))) (q (q (w 0xc037895b11c6 0x29dc15e82d5059e 0x34350800905a6 0x400c782406f803a) (w 0x1d2c10f8ec9094e 0x7403785390d3a 0x3416782d5057a 0xd22006c0090d42)) (q (w 0x14e431986310c9e 0x10dc31c840a803b 0x29e400e85390e96 0x1be3508009001a) (w 0x18d45508e9b001d 0x7429c806f0c6e 0x1a84004800d14f2 0x3fac57f893880df)))) (q (q (q (w 0x28a434488450ff2 0xb3c16184250606 0x15c427e81110b36 0xc1cc83e10ad2) (w 0x3c12688a50e96 0x7429c86150c72 0x170c3508009001a 0x129c03783c314f2)) (q (w 0x1bc4f085390012 0xa200ec0090a72 0xa60d5818704ee 0xa416a82bd0025) (w 0xac63283c30006 0x4e00e80090d42 0xa64a5812f1269 0x319416188510336))) (q (q (w 0xb3c16c80030056 0x7400486a10026 0x6040c182de8027 0x17145a8800f113a) (w 0x18ac31b86350b56 0x29dc00686950026 0x102a037c6a10012 0x174431c82d90762)) (q (w 0x3434a8013183e 0x1bc350800914ee 0x5a444c82148223 0x8b437e8b930202) (w 0x22740f381a1033e 0x13f457d831d0356 0x15a42b881810306 0x192c3278651001e))))) (q (q (q (q (w 0x44431986310b96 0x29dc001806f1712 0x185400486a10d2a 0x1be009801d001a) (w 0x163c74783891e41 0x1a2442287ed0ec6 0x2d2080c22905fa 0x5a408080270142)) (q (w 0x2e242b484fd0006 0x1744319864f1412 0x4c00e800d0c2a 0x29dc15e82d5059e) (w 0x1bc350800905a6 0x261c7dc8eec8143 0xa6411682010bca 0x163c0d28377091a))) (q (q (w 0x1fb43b188050b22 0x1c6a05ac845108e 0x36c4be80410d7a 0x260448b892f08da) (w 0x9f405a868905fa 0x259c780892a816b 0x103c243410192b2 0x44603386fd0ad2)) (q (w 0x45205ac0b50201 0x44403280b508c2 0x142461240b5827e 0xc7e8859e822b) (w 0x261c623897c825f 0x404001827d025e 0x22940018c25022a 0x24ec60c89868203)))) (q (q (q (w 0x40405a8577137e 0x9cc50488a50c1a 0x400c31b86350006 0xb5415e82d30142) (w 0x74009806f059e 0x24350800d0c2a 0x3630f8f2a8013 0x14e42528f6716a1)) (q (w 0x762848b268027 0x29c450383930919 0x1f8c0498e4a80df 0x3c9463c89528127) (w 0x2d650089f48143 0x19b2080c5030d9d 0x9c208ac7691072 0x14d4376412f8826))) (q (q (w 0x8dc4f4413f8a66 0x55e3208649042e 0x26544a887fb17c5 0x3a420c0c9231366) (w 0x1e2c7408503058e 0x61e00489b5050e 0x22a20c5c87d0fb9 0xc44179419b8712)) (q (w 0x2fe45ab8d1302ee 0x231c443898504be 0x21c490419f9272 0x258c167819e8343) (w 0x2eb439781b3057a 0x1fb43e286d11d4e 0x3f8442288471096 0x186c49c80091136)))))))) (q (q (w 0x22942e185cf0c2e 0xb3c7778002833f 0x1fb45d389510ec6 0x173c49d8fe1108a) (w 0x254415e85c31372 0x3f8442287ed174e 0x26e449d80091136 0x22942e185cf033e)) (w 0x33f 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,18791727109),(1,2039866),(3,15089733908562725355524),(4,2040033),(5,50581494734884),(6,118478899786350502980222982),(7,13825851550),(8,34156102300113112628895785),(9,77380107905920325610176672),(10,819744752983539863),(11,9187446933141247565976),(13,594281344819665946943241633928),(14,62128984334404),(15,15906611389),(19,1121528812662079542),(20,8855401024668163555387),(21,1153058409979584713),(22,3800466178931396517920),(23,616566683636700941232385892488),(28,450656117392170420445421166657),(29,113262651236455),(30,1589821251701587988),(31,3657474675011720933771968328471108334286667782),(33,208912914063419),(34,7646723462521491906673767409041412),(35,62128984432708),(36,11275534473),(40,10330568524683647590420),(41,258937625890144720587364463321172351332023497765470212),(42,136904768684225),(43,1616822506151526422),(44,1396151622572630038),(45,12617996332616766644249),(46,3615953685703205208089),(47,7140240110045289810226628444880928),(48,123160135041197),(49,16711000137),(51,13691617436),(55,534854479798351159825108500631),(56,14942214005766452543494),(57,208914457518133),(58,11806425149670093676585),(59,59377587757076),(60,959373385405841557),(61,614088083216772623535688581270),(62,8560329700476840362137),(64,633897843965299307398567567519),(66,22817710100),(67,508960090045980697),(72,14056927926662658973737),(73,65289927250953363277414549),(74,15680241428790008881193),(75,486445391115100233),(76,208912914063413),(80,102767882226755061339136085),(84,126033542186047456325828627),(85,5050889509017264529007674656194712),(86,873787398487720084),(90,13245226149773629079593),(92,35560905847062865591116330457763323954),(96,10182836931263069331474),(97,10182981046451145187346),(98,10182981059645553156114),(99,1630362445917511759),(102,41376886855392946000521438505370574997),(103,11437274092114985525270),(110,9445854494553160720537),(113,58031907721236413694795801),(114,10256777031044749778962),(115,10256777044239291965461),(116,968380583385440407),(117,1878059873988960291),(118,13825990839),(119,968380583385489559),(120,968380584794800279),(122,58830784856124),(123,954873082366435352),(124,8121049148),(125,25502064700),(128,34156139337722495840419865),(129,13577312604388260913200),(130,229255355473961),(131,13135072691160773132391),(136,77379554490087315307069596),(137,31133308234820810900430901),(138,2547833),(140,959370086870974617),(141,2285845),(146,12953002093),(147,46733204037657),(149,11806353092075317338139),(150,36574175300269605956747268),(151,42540184515161372906277338194111889576),(152,113945280330292964033658884),(153,991341),(154,15384967376637305864196),(155,1080980466251391060),(157,130869614444426742494085140),(159,14610249196174408024070),(160,118761551593629),(161,8892393616749014556848),(165,1396146124410331167),(167,983149),(169,856739739850336227004835397653),(171,500914421643760210727410191128293347033092),(172,1396146124611698710),(173,130869688253935879077486614),(176,1878054926387961875),(179,762635143467024416331977367602),(180,109),(189,1085494518890373279),(190,5050889509017264529007674656301208),(191,10625756967207516225564),(192,554657590532343570421863120961),(195,1121528261496406069),(196,1008928922883293336),(197,23690354785),(199,66526158168093),(202,1085494516742864991),(204,9187559512685563789353),(205,1603340848153141321),(206,130869835760325128897200163),(207,9187559540724520067183),(208,69518842947002424745451605),(213,69521130699094821010325563),(220,1541591888941272553707278082113540),(222,815246651451269268),(232,10846928735012546469922),(233,1387144423049437220),(234,15385066499264246931511),(237,8781690621113876734121),(242,819750800968704162),(243,1035923583082487970),(244,1035927981128999074),(245,1396148323769171990),(248,7379562419579597455432),(250,188022327074841),(253,1013428677844066463),(255,136896311640104),(260,566248469918855464281527256769531455078406),(262,788225053687054499),(268,508960640472883273),(269,16711360566),(272,3800466176181677858841),(273,15680214383551335211049),(274,208923317239988),(277,132506050896047),(280,2292184664363626267430609353752580),(281,1914091971288031279),(282,196279536099369),(286,2793753),(290,9445818463005819003055),(291,8892393616748611903657),(293,1013428677709832349),(297,1121528812662169654),(298,963151505596342741568137068550),(300,1121528813870391509),(301,8892402623947866644649),(304,508967238280945737),(305,113262516822174),(306,11216124835161333678124),(307,9445818460806795616425),(309,968391031363322009),(312,42540184515161372647941853069813596328),(324,15385066471772026617860),(325,33551676472964373612781618),(326,36573142359167619555549221),(328,170436516552711),(331,121509458256066),(335,1022646675111050293410137563159),(336,104576105268813084557541458),(354,29622150960302523693850649),(368,614082641869839596455638401188),(373,60154584790417697594166013329811152955),(377,792351145461577608284103737376),(381,232728151764009893614476354757230078518915321638731780),(383,1387141124380270633),(384,1387141124380139545),(388,693329840980653572514457526280),(393,25501802541),(394,96717644530287048156061721),(395,1541621604640814286542195166150660),(397,112163139592373),(399,3187019),(400,14832050284),(401,176477790806069),(410,486442642000486450),(411,1873580461805420582),(421,1121527164602605737),(426,66527634800690),(429,8302034751047790502079),(430,869294245764432020),(431,1950088878576943126),(436,11437373174605591011353),(437,30830375736082308503060484),(438,77380144799411771429953708),(439,3652793136153727483908),(448,7971157823259966379557825250639876),(450,8486457135993644171323),(454,1459212463790161989),(456,8117540287063193460908),(457,112163609419970),(458,5192893613643810496970165000257688),(461,1013428127954231497),(463,60453006104531630144766006),(468,12027664488512367419458),(470,12027736550504854511682),(471,107603253337730461379420212),(474,1085494517279744158),(484,106389051217826614434390085),(486,14967038126),(491,180333329285137),(494,574464934093543529900582158500),(498,8560262138234816569415),(500,5050889509017264529007674656219288),(501,105565331071040),(502,436895897461628953),(510,12544222866019956727833),(514,12629004730224578821920678820347691012),(518,128452353245149422426865732),(521,633898146455076187030410559663),(523,9445818464106203160752),(524,16624685599775488271892488),(525,115154353719353833538723865),(526,13578415989046484197455),(527,75264118741675603815596215),(528,1121523865665315009),(531,195720317820963),(535,72543851184606650820001989),(537,1080962876816883797),(540,136904701567177),(541,117655865040903),(544,4371447006065986778489373916045280886619504646),(546,14462675240287337824262),(550,12396644407632502292552),(551,12396716465226540220488),(554,414366904007229472),(556,68010047306142167665787016),(559,136905372786869),(561,1080987069898670284),(562,8121049185),(564,108309479440476),(565,34155733486830477241557017),(572,229253879078947),(575,968391031027605652),(578,13577312605488510935113),(580,21542830140),(584,486424498045157424),(586,886437914210967282435471761506),(591,12617996332615760011289),(593,8560329704325131124887),(597,75264155635157153627930792),(620,132506654728361),(621,42540326499454122751438858546780045464),(622,1603413423101231172),(623,68010268698602297355395223),(629,272379453587957892235827576882),(648,1630365194897940554),(651,569483248557709473859642834972),(654,72846488508412876058796185),(658,5192853996842433368176954202054808),(663,1540284404713578521),(664,12618009843415447429151),(676,7181082669),(684,9187559540726466937025),(686,58830046797897),(688,75264487748615771623170200),(689,1121496374115221556),(691,2089303612203088261587729672962052),(693,127247928881504823125803090),(703,229255087153202),(704,954862087250460731),(707,1085498367181250750),(714,25692219556204164505796614),(717,633893310382795284248077254808),(720,62128984391716),(724,132506655056073),(726,188186834760201105790816354310),(727,8818584116956870533279),(731,117659958689843),(732,8781690633209645703337),(746,481941791152185417),(749,107602220184906511168380982),(760,279803768724151304958333386777),(761,9187451444438664585364),(763,14020647024833129349212),(768,1657386792662081613),(769,4169401060404647960601),(772,7822320306144571621435),(775,3121521),(776,1396198901773951026),(777,7822230227554954338344),(782,486440442977206346),(815,72543814282098657815887984),(819,237501088940082),(828,25502244924),(837,9445746381770938777759),(845,188030850342919),(855,8523409194030192042191),(858,11806208973589176557600),(859,14499438098204019703812),(860,11806353092076122800153),(861,14647012050793696116740),(863,14794586003383372529668),(864,240188780772708477731258933273),(866,14794631044877875544068),(867,15089787958356128956422),(868,60480320667690),(869,4169446102448839639090),(870,1661881595122647120),(871,279807093454708258716827123737),(872,3547457),(873,208914793455708),(874,14056927944257059872841),(875,999917878961758361),(877,1531277205459083332),(878,486442641329111076),(879,123159530176605),(880,14610163604140780027908),(882,14942204997467551956996),(883,4543789643962648990998192661905473),(884,14351918195407746891782),(885,15034122333),(886,14610172612439680614406),(888,1071984270166646959),(889,616566683673625954576391217304),(890,126940679326662691903455254),(891,233103042428978),(892,231453774987314),(893,242665567619439934396298649652),(894,123709890928812),(895,3252501),(897,3350805),(898,12101528036446701166600),(899,3252503),(903,3449113),(904,16710869050),(906,3547417),(907,3186971),(909,235302065684530),(910,3514711),(912,3514715),(915,508960090381541449),(917,3383643),(919,1080990366486618164),(920,3252517),(921,12617964804669589348377),(922,195720318345284),(923,529902417262090702789009915986),(924,93700237387198861648117847),(925,11806353092076055748633),(928,3449129),(929,96721149938648736873586740),(931,3547433),(934,3416379),(938,16107020346),(939,3449141),(942,3547445),(943,3514721),(945,3449143),(948,3547447),(949,3383611),(950,3416411),(952,229254751731762),(953,126037601064261159135887419),(954,131953475821620),(956,72544035543942852970348596),(957,10201358360),(958,3579060199205322022937),(964,1040449725718405289),(965,136905305038960),(967,3252549),(968,1400637077976170504),(975,3449161),(976,126451018399804),(977,3514697),(981,486442642000461874),(984,35810715198224682062466819711858944584239661842438),(987,1612349146651091011),(989,3984978658413544906802),(990,3449173),(993,1153052361591603374),(994,3481969),(996,3449175),(998,4169428084752130940978),(1001,188022998622230),(1003,8121057377),(1004,8560329705424709935299),(1005,2892123),(1010,486442092378865738),(1014,3449189),(1020,3449191),(1024,3416427),(1026,3481963),(1028,3615985224646304251954),(1033,62129789435952),(1037,37222724763337182764857828372394950711),(1039,227055728476210),(1040,4340911079169309361681262508154944),(1041,12544866943991743742037),(1042,12581116359116990193689),(1043,107605171330660042675683368),(1044,59152836567704570843141095777907113990),(1049,31132238202054700417024041),(1053,96718234826097957422948393),(1054,1387144423317872681),(1056,8121057340),(1057,169328750534697),(1063,3088713),(1064,12215287859),(1068,3984938123267783745591),(1069,111225344855135438992965641),(1070,62126366826537),(1074,508965587939401769),(1079,72846082657517008967696537),(1082,31133308234820810162233369),(1084,4169446099151110242377),(1086,27985322081),(1088,968378385771577503),(1092,3615931167705336832038),(1096,3984960641266256355401),(1101,1035951067181736032),(1106,1966189),(1108,195720318378052),(1110,195728505659460),(1112,13355951675504417628234),(1114,15033253981),(1118,123709622394963),(1122,1040454123898986671),(1126,12214706230),(1128,231453372358724),(1130,1441187618846335024),(1132,8781690628809988432035),(1134,508960090381525065),(1142,544989436485001271),(1144,927847638929670196),(1148,1477242805352472646),(1151,1477307135977652241),(1152,88255385108873683681992741),(1156,66527701770299),(1158,544994384287326263),(1251,66527030820914),(1252,195720318378020),(1253,22885007452),(1254,14462598659850004201478),(1255,1582191371073917402547305542893572),(1256,2089281327771555914135819929124868),(1257,1008922878186094661),(1258,1040455223880638665),(1261,1540278907021025305),(1262,3383607),(1266,14351864145614343290884),(1268,1541621601013594069809542570573828),(1269,14499483139698522718212),(1270,32039412254162035220398108),(1271,3615953696699328118806),(1274,11437445230550093021225),(1275,11437373172956055093273),(1276,3481957),(1278,633898146454999612642135916720),(1279,3481959),(1280,2941239),(1281,33249408106538926319484966),(1282,8264952076524132671509),(1283,878301993499820183),(1284,15101321390),(1288,3383659),(1289,72539607947021556789100604),(1290,1121523314097201315),(1291,1630365194897940522),(1292,131407143297182),(1293,3984938117768413618217),(1294,1121518367436087446),(1295,1769969080590188548),(1296,1121517267924459668),(1297,195720318345252),(1299,3383655),(1302,169328750534692),(1304,69520318997312980755759164),(1305,127008560046263),(1307,594281344819634421196094226568),(1309,1121528813870391511),(1310,8302003221451882635424),(1311,968391031363518614),(1312,8892344075503443386521),(1313,1044962120432017571),(1314,103371717906723775365963858),(1315,188023401275471),(1317,3252551),(1318,12064521930267762491398),(1320,479136349937748310581725045918251253547012),(1321,2433145),(1322,2695289),(1323,1558298803558866970),(1324,2695465),(1325,12214247475),(1326,1040449725718405270),(1327,1085495069049020623),(1328,169328347856901),(1330,7464481391734346883939873338064937),(1331,3375225),(1332,3252519),(1333,10330505466592283009044),(1334,25502163004),(1335,1477228511432826888),(1336,819742003801809045),(1337,66527030706212),(1338,1603343596931948585),(1342,3800335559696916586537),(1343,3416405),(1344,3394583760615760248840),(1346,206724830511158),(1348,267919925828286292564210884132610034374600720658776068),(1350,208914793111611),(1351,3407993),(1355,23892639749),(1356,123709488275606),(1358,3481929),(1362,186923486978053),(1363,3858156880803545373649715030621872310993420294),(1364,1153058409375523017),(1366,544982289659494420),(1368,436884902144073753),(1369,3416445),(1370,3579091736498079801397),(1374,3481897),(1375,208913383825467),(1376,186922815889413),(1377,13208364211565834723401),(1379,195720653889572),(1381,544997684701659216),(1382,2629753),(1383,990910679573176521),(1384,1540284404713799750),(1387,25503178865),(1388,3514649),(1389,4464440851152175808532),(1390,3416421),(1391,3416373),(1393,2302073),(1394,1414164371814653978),(1395,2629941),(1396,1153058409979633880),(1397,18776927656597554358921924727409786884),(1398,8191322753160931885214),(1399,3383639),(1400,1071984270166909129),(1401,4543789647589869171682804234641460),(1406,196819494158374),(1407,196819964190790),(1409,3121461),(1411,9445818460808339390639),(1412,1540287703919812681),(1413,66527366266918),(1414,75264155603631956639121576),(1416,1040449724912951449),(1417,1035941177416278213),(1418,486424497843789872),(1419,72846340961485183151268008),(1420,15906611372),(1421,57491281268285737936859409972021215236),(1422,3984960641266122113097),(1423,3121273),(1424,8121057372),(1425,66528037658716),(1426,23958749276),(1427,62128984391748),(1429,11363577188362450542617),(1430,208913383825461),(1432,25502244956),(1435,12544200348022960529433),(1436,1603340847549161545),(1439,9445818447612186321065),(1440,25300926556),(1441,195719647043657),(1442,14315015698961427202052),(1445,25502253153),(1446,195720251088973),(1450,93699573259375107755196438),(1452,11437373174605322559519),(1454,28186607713),(1455,13208332681418425950249),(1456,23958749281),(1457,117107921231941),(1458,1531274456680013844),(1459,8486511180289757937703),(1460,8539877397150623004739092028112900),(1462,1585320400987529296),(1463,12987016787981905879113),(1464,1531274456680013892),(1466,3800421128089836625961),(1467,13577312605488510672937),(1468,12617996332616565317657),(1469,544986138285875220),(1470,3088727),(1471,12986944728738600329241),(1473,117659958665270),(1474,10920981434130827100168),(1475,3800452668132514504777),(1476,1884259),(1478,2810167),(1479,1612349146650828835),(1480,4464526443738177118233),(1482,33249260510079333622497321),(1483,12987016787982040137801),(1484,13208364209366475661353),(1489,841859679646551785401427337298),(1490,1067474619869798548),(1491,1603340847884443689),(1492,126038486647588283159584809),(1493,1531270608053706825),(1494,23891632164),(1496,1612350796187099206),(1498,9445773419313433657527),(1499,3121505),(1500,436900847075950624),(1501,495230421176478425357144719410),(1502,14832050289),(1503,1085498367583641769),(1504,11437373172956055117849),(1506,414364154624098340),(1509,66527702081604),(1511,8121098332),(1512,3023169),(1513,508967238280904784),(1514,1071984270166532259),(1515,31133455808773400576704534),(1517,2170403532500891916573695763595268),(1518,208913383776309),(1519,1540282755446136857),(1521,106389641527147772022104089),(1522,96718234970215894479085593),(1527,196828621234246),(1528,1040453574143418569),(1529,1121528813870317761),(1530,4169446096401727111236),(1531,508957341132669001),(1532,13577312604387119996969),(1533,127242910916704578211946521),(1534,1540282755446251587),(1535,3984960623122166751273),(1536,52173740461114651251205836322795208708),(1537,39881383658243305973003422798375780406),(1538,1153058409979502793),(1541,508965585724809257),(1542,1396151622572630054),(1543,12885770301),(1544,136905372795096),(1545,12617996332616565530703),(1546,107606351922296704683540516),(1547,136905372639433),(1548,4169459615995359879209),(1549,196819964190758),(1550,93094372470791053024649240),(1553,1630397080936497259),(1555,594278925418252455384330158133),(1558,130857454854215),(1560,208914793455713),(1562,208914793455676),(1563,1387137825643929625),(1564,1396176911071592495),(1565,66528037658684),(1566,8523364136590689722526),(1568,11806353092076257116185),(1569,136354475212893),(1571,486447589332951090),(1572,1396149973305188390),(1573,188022797295638),(1574,963869282814124084),(1575,126458199302230),(1577,4058747612061388652585),(1578,1531274456545771597),(1580,633893310309008307953239031960),(1582,1121528812796453057),(1583,4605253625684767295239665572331629133172883460),(1587,1153058409308397769),(1588,1477290636524396551),(1589,1541626555795991928347776360955908),(1590,3434429106416349445111423792840035259767635972),(1591,131407142961303),(1592,229255355711538),(1594,7464421965171852275563080012275766),(1596,1531277205324603417),(1597,4683302148164768156582067628768293366152609796),(1599,1080973868846030929),(1600,1683633133582570257418299537145860),(1601,96718234970215894344867865),(1603,93700237486283553022214230),(1604,954868686199652416),(1605,229255355588658),(1606,999917878961954969),(1607,999917329071923353),(1608,10330613566177009647624),(1609,84628386370172851560062998),(1610,841863307161880389488084664373),(1611,1153058409375523029),(1612,6653437517734143567478510691098649),(1613,1787974684080390148),(1615,6198790602642570936341),(1616,14351949740946371952644),(1617,188572821504050),(1619,12101424440460393652249),(1620,10920801280799883444249),(1624,11806353092076055732255),(1625,1540278907021221919),(1626,3121433),(1628,1153058409308299417),(1629,12986944728738130567197),(1630,136902150111256),(1631,14362107990),(1632,1153058409308414153),(1633,1396149973036736550),(1634,16643981411),(1635,162730472669201),(1636,23891640325),(1637,1085498367583903945),(1638,6641512467009475346465),(1640,12080406580),(1641,1540292101295194191),(1643,6490787066965084969836955658838069),(1644,1531274456545533971),(1646,1540282755445907475),(1647,42539961376466268848423338602996957336),(1648,14056855885013754322969),(1649,25234964487),(1650,27985281121),(1651,25300918369),(1654,53332622671904),(1655,11806353092076257107993),(1656,486442641329258546),(1657,195719982325801),(1659,162731278016519),(1660,1071983718196240559),(1661,71939609662749816162336918),(1662,12765583799853414572061),(1664,8523364145386782736542),(1665,128106796474565),(1666,231454110531634),(1668,1121523315708190921),(1669,14462634706242028232770),(1670,1121527164602867913),(1671,1540282755446382662),(1672,1544844630934953991),(1673,2292152470062705267505270049783812),(1674,208913719320629),(1675,436900846270636085),(1676,77380144799411771899814089),(1677,414366903537410068),(1678,8265096154876488359956),(1680,990910129817329860),(1681,1085494518689046718),(1683,4036588706510639396955226255464619450640154628),(1686,62126769479721),(1687,3579091739246120575008),(1688,1612349146650714147),(1689,1121517267924459716),(1690,11806353092076257017881),(1691,752757008528521617876206272520),(1692,1333126515751460872),(1693,23690313820),(1694,208914793062445),(1696,123709488029849),(1698,63145794006324741195398567576658583556),(1699,1878059875398467634),(1700,188022327492615),(1701,162731278016529),(1702,1603343596932210761),(1703,633898146676441610717519790248),(1704,1715933587817988176),(1707,1071983719337189542),(1708,1896077572711030825),(1711,29622077164319029198209049),(1713,1071984270166909123),(1714,10330559516384411435016),(1715,131952670515240),(1717,810733705035440277),(1718,1558297154291408922),(1719,120960776314949),(1721,75264118741675603815604374),(1722,118209782268063),(1723,105565330579510),(1726,13208724541320620466246),(1727,1396146124410445846),(1728,13135468926553383272468),(1729,1076487318964461719),(1730,1013430876867567812),(1731,1121518367436087494),(1733,62129588371492),(1734,990910679572979865),(1736,7890624882221308537626238128357382),(1737,1441187618107924505),(1740,1040449723704852642),(1742,69521130699095920522174550),(1743,170980635459634),(1744,209464213651524),(1745,4169446093650934538281),(1746,999917329072120009),(1747,29621708139352918210265110),(1749,66527634841650),(1750,486424497843789850),(1751,1013430876867567764),(1752,1008923976489754678),(1753,209463542431794),(1754,1121518367436087367),(1755,1724175665335251888982071854546948),(1757,32644576212320437915787289),(1758,486422848576331802),(1760,1121528812662235329),(1765,414366903537410089),(1766,1751954682080706564),(1767,486442642336030793),(1768,12986944727638283100185),(1769,66527030861874),(1770,1711429987989200981),(1772,66527701721141),(1773,999917328266420377),(1774,25502253141),(1775,25502253133),(1776,13577312605488443564077),(1778,544994385696800818),(1779,1040449725718405294),(1780,860287595661549730),(1781,12986944728738600050713),(1782,6490896017779829669019916712968252),(1783,1657386792527847503),(1784,196819494387719),(1785,208914457567291),(1787,8120868937),(1788,968391031027835033),(1789,66528037314605),(1790,8523395679932774727833),(1791,990910129817165977),(1792,59377990410281),(1793,1612347497383321641),(1794,13245257700263278166058),(1795,118477608298068373619736582),(1796,14610325754071686414408),(1797,136905372786886),(1800,1612349146919657510),(1802,1396198901304172582),(1804,25503334460),(1805,13208377722364716572713),(1806,8855247864893410787348),(1809,4694645825409654781182104583887551909950038054),(1810,113812339941558),(1812,918840439003709588),(1813,777459896384585245913946480690),(1814,1121528260892426292),(1815,69521536662591675446083734),(1816,7083964089559006224426),(1817,34156102471260893585268777),(1821,1711499811876470836),(1822,208923316879452),(1824,131953610039350),(1827,1085497266528592047),(1828,195725284114486),(1830,1414162722144469018),(1831,8265096213706199171134),(1832,7822284278442500808763),(1833,106663500767381),(1835,1116992771199557683),(1836,8855301946572114747451),(1837,846820507485345317393741307986),(1838,427426556495008514277295351661830611288080),(1839,12886376509),(1840,846820508001854151458145681490),(1841,633893310419657238951633584304),(1842,554661822215569208821630615634),(1843,616563660768709048951132143766),(1844,1013430876733087897),(1845,208923316977756),(1846,208920095653980),(1847,11437445232199628939305),(1848,4868332966699354340734507242356830),(1850,8486367065097252626491),(1851,170980232667195),(1852,11364230282884576247910),(1853,16107118652),(1855,1711429987988938805),(1856,8855446067262447091824),(1858,846815672224833769138912215104),(1859,954862088324022309),(1861,77380144655278989490118816),(1862,7084306391168568483893),(1864,1080962877890625628),(1865,436884901942714393),(1866,11843273601821239074857),(1867,8265096218101628436561),(1868,13208364211565834461225),(1870,277322145214811609954594832390),(1871,1153054010657857726),(1874,1414164371814653994),(1875,195720250826793),(1877,195719647109197),(1878,195719647174733),(1879,1333091880732483592),(1880,175926223028241),(1881,12080463933),(1883,193520556802065),(1884,123157382692915),(1886,14020484873252955693164),(1889,93700237531319549295919200),(1892,9445818455309170507958),(1893,93095110286464620551430197),(1894,767597786244073872459924201513),(1895,554657590975200557618915065928),(1896,93699573259368511960678462),(1897,31133455732202860324511785),(1898,1153052361390301359),(1899,127558852468911),(1900,1711499812681941100),(1901,229264282091612),(1902,14020390287210520731702),(1903,16107118684),(1904,8486367065101682221162),(1906,126455917600820),(1907,841863306497923736609925775414),(1908,8855473100950074122326),(1909,8855301913036674564132),(1911,93700237387198862721892411),(1915,508963387104264239),(1916,1117005970239119480),(1917,911184322289079305327239503913),(1921,878306942912757911),(1924,3615976216347537866802),(1926,229255422902332),(1927,64684615709847264802226262),(1930,1080980470882435156),(1931,14056927950304709255216),(1932,7084369463003761303576),(1934,3394592769463342768153),(1935,1400679964164538406),(1938,136905304703000),(1939,7084360426119638958130),(1940,1612347497383387183),(1942,12986944728738130567199),(1943,175926223011857),(1944,3615998734345674645557),(1945,12544222866021097578525),(1946,463922444504686642),(1947,136905372541081),(1948,3579082729298489434137),(1949,436896996973273113),(1950,633898146676441619514552549552),(1951,12654858281820885524505),(1952,28412966863743518599733273),(1953,1585329197751656521),(1954,75264487717090023871774832),(1955,3984938123267783712821),(1956,1715925339601297461),(1957,13577312605488510672943),(1960,4169459615445604065321),(1961,12617964804669589348371),(1962,29319919505400516070268953),(1963,119988322814695694584037380),(1964,14056855869068688097305),(1965,633900564306683885594212892865),(1966,414364154624098324),(1967,210466431364114420570983153672),(1968,13135162767551300698208),(1969,13355938164705535516714),(1972,126943409674512068034396225),(1973,3615985224644760625177),(1976,127558852796623),(1977,1873549127871774790),(1978,127558852665539),(1979,14056927950303568338985),(1980,255045269985431156882185461785),(1981,28683162828666156985474082927229408600369316020228),(1983,72543814282098657950105712),(1987,231454781792292),(1988,11806353092076257116189),(1989,554652150365957136860184059924),(1991,1387155418031357971),(1992,126455917625405),(1994,13208832637054841839674),(1996,1585320401457225797),(1997,15385080012813586194474),(1998,208923316199482),(1999,131953475846205),(2001,162739801882641),(2002,10330861246014371799048),(2003,102766959772475376662183956),(2004,13135090685765053456480),(2006,5030413951748947594406009198043191),(2007,59152816240729125887877446376544665606),(2010,1117009269243183173),(2012,100062672199743),(2013,2096685877392242706142127185866464887001560304371078578180),(2015,132506654679203),(2016,14020561422896446799931),(2020,34156139315200099254460457),(2021,911227236241076549117029269583),(2023,7220817625690774972714188800131078),(2025,1116991671688331284),(2026,1711467926039396406),(2027,3210116310531473555481),(2028,4169378527562365837353),(2031,208922243399740),(2032,25502294113),(2036,17115291237433247915540746219387142148),(2037,1896077569556914217),(2038,8523364148137306939589),(2042,9445746396616225120464),(2043,1711427238203236411),(2044,116561118208064),(2045,871577495398877371008102924374),(2046,42540184500305789576100482492153725096),(2047,11437945179587224199206),(2048,14363033683),(2050,20871733308),(2051,1008923978503028819),(2053,93700016026269977133449303),(2055,123159664369750),(2057,1589824000614653977)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2475980 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb0c4c48e011c59 0x67c2e7893d114a 0x1b1c2968550837f 0x12f41f38799087a) (w 0x26b41cc83650752 0x163c2978afd06ee 0x1fb43e487f90ebe 0x1a040bc88451092)) (q (w 0x241c46783c71312 0x75e4da85031e4a 0x2ffc0eec2cf12a5 0x259c0e581d70006) (w 0x188c3108009037e 0x26fc49e89bb0092 0x2e24452819f0f16 0x9920cfc5c30b9e))) (q (q (w 0x1a240fc874f060a 0xccc422873d0dd2 0x9f444486f9103e 0x1a247118844837f) (w 0xb3c3978f9f0156 0x6fc23389a30966 0x188c3c58907119e 0x244da85030c42)) (q (w 0x26b40e58041068e 0x26ec2be8f251ef2 0x265c001827d137e 0x381c08e89ea837f) (w 0x388c3b78ea51c9a 0x1cbc21989a30156 0x241c44788cf059e 0x26ec4df86210f16)))) (q (q (q (w 0x75e0018009136a 0xccc39e8e9d03f1 0x4dc2338889103e 0x17f42ec81d70966) (w 0x3de44d681bf0bf6 0x3c9446780410396 0x15f43108623132e 0x9f41a389bb137e)) (q (w 0xb6449e41bf8006 0x3a020dfc19f037e 0x259c0df80090f16 0x61e0c38e2c837f) (w 0x26b41bb84b307d1 0xbf44d1802d0f42 0xb0c4c485d502f2 0x26d428181bf0006))) (q (q (w 0x26fc4cb89bb0012 0xb60cf878b1e4a 0x6fe45a8603130d 0x75e4c986171329) (w 0x185c00481bf1135 0x2d2c281841a83c7 0x78c4c280091136 0x78c16e892083c7)) (q (w 0x248a100c1d7114a 0x78c100861705ba 0x174416c88a503ae 0x3dda016c19f005a) (w 0x78e7f081d78896 0xcbc63a42019232 0x364c0d98d13057a 0x1b445d68bf917ca))))) (q (q (q (q (w 0x211c42587ed0f8a 0x22dc43b8fe1108a 0x97c16a82010d9e 0x82e2968a4c8403) (w 0x245c5b78b971932 0x212416a879f0ebe 0x22cc7f0844b108a 0x1664100897d11d6)) (q (w 0x85645282018a06 0xb543af8be3121d 0x24bc2818fe11092 0xc2210ac2151262) (w 0x27ac38089cd02da 0x364c10fc1b30d8a 0x1fb438786d1175a 0xe1c1c488451096))) (q (q (w 0x97c2bb8b271662 0x87c5d642298082 0x10442287ed0e1e 0x87c5468710843f) (w 0x8a4284850f0a1a 0x230c44188fb050e 0x247a116c5c5126e 0x26444c1822d05aa)) (q (w 0x171430c861b042a 0x26b2116c02d033e 0x3442938529143a 0x1c3c3af810b0a9e) (w 0x140c4d188451092 0x1042bb8dcf1696 0x24f44c489b502f2 0x1b4a11ccf25132e)))) (q (q (q (w 0x97c0f8824d9e2e 0x7c4432894483e3 0x2bc68d41f18a06 0x24d4164847f18ea) (w 0x1d7c5f18b6f121e 0x212449983770f8a 0x15dc10c8b27108e 0x24bc49485031696)) (q (w 0x253210cc1f11262 0x24dc4c182659a5a 0x67c11c822d0432 0x8b601688a50b8a) (w 0x24ec4c381e31365 0x67c11689bf132a 0x2401688a50b8a 0x178472681dc83c7))) (q (q (w 0x140c3b5872b09ee 0x47c00489b50a5a 0xc1c37241dd8006 0x2eb45a186890366) (w 0x1c40ee87e9107e 0x233c0018627101e 0x26d42818907111e 0xbac34441dd8012)) (q (w 0x1e74559876d1002 0x14ac1fb842907aa 0x1fa2116c503087e 0x254c7538ea50ed6) (w 0x7741028241059e 0x242cc89b5045a 0xeb20eec0410006 0x2e5c75b83650416)))))) (q (q (q (q (q (w 0xf546538c6916de 0x2114424879f0ebe 0x10422585030da6 0x302c167894c8417) (w 0xc00485990416 0x8e6605894c845b 0x77430c861b0459 0xb6c167891083bb)) (q (w 0x8b628185a1036a 0x3c9411682db123d 0xb4452819f03ba 0x251a0eec1e30012) (w 0x21143f68a75059e 0x7744cb89911fc2 0x15dc0f18009033e 0x243c6e8815683bb))) (q (q (w 0x1f143af82db070e 0x211c42485a1164e 0x15dc7f0844b0a06 0x236c49e8931126e) (w 0x67c00481dd10c6 0xd1c01688a50b8a 0x2174001415783c6 0x67e4df82cf12a2)) (q (w 0x17140f181571276 0x3640ad402d805a 0x14bc5c689f681b3 0x25320abc9111282) (w 0x24dc4d989611b46 0x259c79f852e82b7 0x78e27f882283bb 0x2612139c137133d)))) (q (q (q (w 0xa3e4c489870c2e 0x3c944da81dd1359 0x1d34715868683bb 0xbf439d877f1566) (w 0x259c4c4827d1cb2 0xabe5bf8988855b 0x140c79282ad12f1 0xb3c4df8009136a)) (q (w 0x175c78642ad857a 0x259c29782c50f8e 0x11b40018f9f0586 0x1e2c4d6865f0a52) (w 0x244da85031e4a 0x325c09389a285d7 0x3a0479286a30006 0xbac4a980090f16))) (q (q (w 0xab601689bf055a 0xab615682c3030d 0x22d2175c5b917e1 0x226a18ecb2d1cfe) (w 0x39d455843398a06 0x2444d8003058e 0xb74490828f055a 0x25d21a4c2ad0c2e)) (q (w 0xab442586d100ea 0x1cbc15e8fe112c6 0x24841a4893908d6 0x185c004889b0672) (w 0xa3a1a4c28f055a 0xdc649c82ad1a5a 0xdc21bfc2d50e5d 0x26e41a4837f05ba))))) (q (q (q (q (w 0x14bc64b89aa8693 0x211405e87c904e6 0x25944288bdd1eba 0xb0c0018eb30e5e) (w 0xce401686a3059e 0x9ce15680091136 0x2ac449d82c71f71 0xce444d828f08d6)) (q (w 0x248c13980030012 0x28c2147c2ad0c2e 0xa3c39782d3057a 0x185c4918273181e) (w 0xb247704273855a 0x185c13982db05ba 0xb6c1a44273855a 0x325c774428f84e6))) (q (q (w 0x2484595852f133e 0x21143ab87c9051e 0x1cbc7c889631f82 0x1a8c16782c30006) (w 0xce413989b90692 0xab4004889b005a 0x15840df899484e7 0xab400489b304e6)) (q (w 0x2bc40c041bf9246 0x6fc4c38615116a 0xab40048273005a 0x22d47dc8fd88303) (w 0xb7416a893b12a2 0x261c00481810592 0x75c4ad4181855a 0xc193892b1faa)))) (q (q (q (w 0xd345e88a64837f 0x462f7825f0022 0x1dac7bd83790819 0x51c090811d15d6) (w 0x211c41f85e1040e 0x38c46de8455162a 0x24a4281844b1cfe 0x236c45189311256)) (q (w 0x397c0df801110c6 0x343416486190006 0xb5416e861504e6 0x60415685ef0012) (w 0x253469689368023 0xb5416e82ad0022 0x17bc0f840118012 0x240088983125e))) (q (q (w 0xb7416a8181055a 0x4630a82731a1a 0x51e1ea8a591709 0x28840dfc2970919) (w 0xb430a8d631a1a 0xa8a0ebc4b304e6 0x3c6413e825f05f6 0x227c48c8913121e)) (q (w 0x247c46b891710be 0x1d8c3c088d483e3 0x97c193827d0546 0x2584080895a851f) (w 0x40612f828f1c82 0xbf428183270be1 0x40449889371256 0x24bc2f782008203))))))) (q (q (q (q (q (q (w 0xb7c0f881011306 0xac40eb8e5303b2 0x60430c861b01a2 0x34340048011055a) (w 0x358c00185b30382 0x406139802d0c2a 0x325c080868f1439 0x8547b04101805a)) (q (w 0x186430d82730ac2 0x2400882ad0302 0x229459282d30202 0x75e00481010dd6) (w 0x34220f8c6eb1649 0x8641db84bd0036 0xab401680491f52 0x22940f8818104e6))) (q (q (w 0x44004810103ae 0x8062dc8d088037 0x246c4bf8e971b75 0xa3c2338c94851f) (w 0x8041d789cb1ec2 0x185445281f10036 0x440c08273055a 0x75c00481010dd6)) (q (w 0x26cc5f189228023 0x8e200dc987132a 0x217448841018416 0x160430d86190202) (w 0xab400186130c12 0x1bcc16c82cf0b32 0x9cc00882db005a 0x1a8c64b41018012)))) (q (q (q (w 0x4601680110202 0xab42818d8b033d 0x56c4d34101836a 0xa1c00882ad0202) (w 0x31347b541018586 0x252c668894d1282 0x40416782c30006 0x14a414541018022)) (q (w 0x17b416782c310a2 0x40449d8937126a 0x8b2080c011055a 0x247c491890f0aee) (w 0xb6416d82ad0202 0x6063518f5a8203 0x16cc1cc81c1028d 0x2bc5b141478b62))) (q (q (w 0x1d7c0868ca717c6 0x5e42258ad90f46 0x1040a3419f8082 0x9cc0168615028f) (w 0x30c20ebc2ad0896 0x14a42a987dd1566 0x5e40eb893b126a 0x1854139834b0022)) (q (w 0x8620ebc2ad0896 0x186c1398215114a 0xab408089870c32 0x17bc04a87e083e3) (w 0x248c487891d1e86 0xab422581f103ae 0x9cc164834b0022 0x51c49b40958c2a))))) (q (q (q (q (w 0xa0a3c2c9123e 0x8a4287821f151a 0x220c47d84771a5a 0x111c49b891f1186) (w 0x260c30d8619028e 0xd2c15680951366 0x185401682730592 0x5445ed40958202)) (q (w 0x13cc69a8d93061e 0x1db4368868709ea 0x153c3ee87e71566 0x14a423685ef0a06) (w 0x24c430d817904be 0x21dc4778919131e 0x26444ca897d116e 0x1854164834b012a))) (q (q (w 0x4040088273055a 0x32ec04e8fce812b 0x1cac3af8b6509ea 0x20fc42487ed0f7a) (w 0x24c42948dd5108a 0x22dc477898d131e 0x17bc1264147932a 0x1b546ea415184be)) (q (w 0x1bac0a88933126a 0x5445fb89a082a3 0x21e20a3c6eb028e 0x26044be81518a52) (w 0x51e3758147130e 0x26cc4ce89d317e9 0x400415686eb028e 0x4408080950696)))) (q (q (q (w 0x247204ac61504e6 0x2fe45f1893505ba 0x211c42487c50ebe 0x260422585ef0da6) (w 0x26ac4c789a7201e 0xab4008846d03af 0x3d0c80541f18202 0x211442487630ebe)) (q (w 0xc3c2868b44842b 0x1ba433c8b310622 0x230c44188fb03ea 0xa0406280508433) (w 0x1bfc3748d9102da 0xc3c06d86e1168a 0x30b447c86790622 0x1f3c54e87150ed2))) (q (q (w 0x186c30c82190f96 0x230c4d98961123e 0x85418e88fb1106 0x185401682731d9e) (w 0x25415681f10202 0x140c369803880a3 0x3b3c10a80510a52 0xab4080809503e2)) (q (w 0x51c4d9405188ee 0xc7471d86d305a6 0x3b3c02882150dd6 0x7c408080950022) (w 0x404c7a14051855a 0x1444c18959122e 0x40415680951d9e 0x140c0a8405183e2)))))) (q (q (q (q (q (w 0x3164c3898312fa 0x51e15685030e4d 0x9fc3e4836b092d 0xa2c3f288450502) (w 0x17bc0a8c5291696 0x51c4ca887712b6 0xab413980950b32 0xe647a9414783e2)) (q (w 0x177c5ac85b11a4e 0x1f2440285850bba 0x211442386f90ec6 0x17bc30a831d04ea) (w 0x86616a894c842b 0x230c4d98961042a 0x1440a388fb1106 0x25401681f1018a))) (q (q (w 0x14615682730202 0x75a04acbf71335 0x404156801100a2 0x25604a898e80a3) (w 0x1b447d48c831839 0x211442587ed0eae 0xc17e82bd044a 0x31616482ad068e)) (q (w 0x402c64188d51225 0x211442587630da2 0xd1c0018e6b05fa 0x3384369410184be) (w 0x51e4b28db11226 0xa080c1010559 0xab412f8961162a 0x4020ebc8a5018a)))) (q (q (q (w 0x31606281d70a06 0x1be4052812b0b59 0x2fe427a8bad0892 0x1fb43e2872b0da2) (w 0x2114423883f1096 0x1f941fc825f0d02 0x2544668846d0a06 0x34b462688df114e)) (q (w 0xab400882d5114a 0x31416a8265018a 0x9d414540a5855a 0x243c16a8929018b) (w 0x140c29485ef1e72 0x5e40c5854e8203 0x40449582c9121e 0x24ec49b85290a06))) (q (q (w 0x542052c2ad014a 0x17bc161892b08da 0x1664431893b125e 0x21cc0a84101878e) (w 0x9f4001412b88da 0x62e294828b02a3 0x25044ae8f1d1979 0x1a8c167800318ce)) (q (w 0x32e42c041d792b2 0x1a8c167800318ce 0x140c0eb818b130e 0x62e052805104e6) (w 0xaf44a28b6114e9 0xb0c4c341d78586 0x294080818b03ae 0x406156827300a2))))) (q (q (q (q (w 0x25344ce8127123d 0xb3c0018c671972 0x229408089830d46 0x2960288273014a) (w 0x26cc18e85771e91 0xb4c4a6410188da 0xb644c189610202 0x40605282ad058e)) (q (w 0x24442f785290189 0x261a062cf3b1246 0x166406288a50256 0xb641568101078e) (w 0x14405282d305ba 0x140c0a340c584e6 0xb1c16e80c512b2 0x29400882ad05b2))) (q (q (w 0xc9c00140a58202 0x252c1868455018b 0xb4c4d381790a06 0x29416e8981123a) (w 0x3f2400141018022 0x17bc4c08101126a 0x269c28182ad1356 0x2472080c011014a)) (q (w 0x252c4cd82db024e 0x1a8c167800318ce 0xb1c15e86e6824f 0x2604080895f0592) (w 0x14413982ad024e 0x240528011134e 0x2965d487f680a3 0xaa080cc271361)))) (q (q (q (w 0x594037402b8d56 0x1be2598d870952 0x49e2598bf302f9 0x1d12087c10f1ae5) (w 0x3e1c422412b833e 0x206c4ce41479fc2 0x15341f28d0e82fb 0x26b20c5cb7106ee)) (q (w 0x24944c4896706d2 0x5cc1888454833f 0x287c1f989cc83af 0x7c62bc812118d6) (w 0x1c6435d836702a5 0x207a0a9c6c50dc2 0x3cb210ac57b0506 0x59400a421f8a5a))) (q (q (w 0x1532112cbf114ba 0x16c2114c4430a56 0x1e440ac422d86e6 0x102420386888473) (w 0x2acc0998072849b 0x2468a88fa84cb 0x99655982651216 0xa1c4218c9f1d0d)) (q (w 0xc0c13b8293145a 0x27d40e58f1e84e7 0x2acc0b480728517 0xa5e10385e8851f) (w 0x236467d82b31b31 0x161c151c3410686 0x224c4e742ad8a72 0x12ec36b42b191a6)))))))) (q (q (q (q (q (q (q (w 0x2b607880ac8567 0x2b3a07ac37701e9 0x2a3a033c0670dfa 0x17c2a742fb851e) (w 0x2bf421483a880bf 0x9520e2cd31038a 0x352a12ac6431f96 0x210219cc90b14a6)) (q (w 0xd0614d82f702d2 0x235c064808511e5 0x2bc044808b021a 0x20bc41b8a7f15b2) (w 0x242a1a0c3410cd6 0x19121a1c34105aa 0xd26046808f0bda 0x22c40b870f0219))) (q (q (w 0xd0c46b80af0112 0x18ec02883488687 0x1ac025806913da 0xd26026806d009e) (w 0xd261a4845f120d 0xd0e1a0890b0686 0x3cbc3c187c50691 0xa6c16782f711d6)) (q (w 0xd061a0890b0686 0xd0e18684891e5d 0x1c34132c26511cd 0x235c47980bd021a) (w 0x22404582db04b2 0x144c69d8eb68693 0x19146ac88168697 0xd241b4c90700a2)))) (q (q (q (w 0xd0c475808d011e 0x12c03489ed0bea 0x134036804f00d6 0xdae02882608693) (w 0x36c08581050e19 0x27b4044808b04a6 0x1a4035806d0096 0x235c1b4804d009e)) (q (w 0x23cc046808f05b6 0xd2447d88f70696 0x27b42fa834311d6 0x13c035804b00d2) (w 0x41646f804d00da 0x27b4046808f06d1 0x13c035804b00d2 0x1a021a5c04d00da))) (q (q (w 0x2f4289810d196a 0xb6c64b88d711e6 0x4141a585bd0d5a 0xd0c475834911f6) (w 0x27b4044808b0bea 0x13c035804b00d2 0xd0446f804d00da 0x4161a088df0672)) (q (w 0x331c39f8add1759 0x1ac025806913da 0x694026806d009e 0xe3c2434105820a) (w 0x1e043a08fa28683 0x7b4143830d1e5e 0x72c15e88e28687 0x145c046808903f2))))) (q (q (q (q (w 0x1b4025804f020a 0x237c034806b009a 0xd0e1a187810e82 0xd0c79782fd11cd) (w 0xd0c16788ea8687 0x36c0e582388693 0xb0c46b88f711c6 0x22404582db18ba)) (q (w 0x12c02781050a2e 0x1a4035804d00da 0x237c132879c8473 0x8f404242658692) (w 0x235c47980bd14d6 0x23fc1bb82db024e 0x8e4477826507ae 0x414045834911be))) (q (q (w 0x3cba05ec34311d6 0x21f440a4239861a 0x23404785ff0c92 0x2405e890711f6) (w 0x3e9205ec339011f 0xc9415a82bb01a2 0x238c15b88eb06a2 0x22c0fc81c10396)) (q (w 0x41428b808d0112 0x134036804b009e 0x20d455e806900d6 0x20e4368883715b2) (w 0x242c33580bd11be 0x2b8c085404b811e 0x12c15c88da809b 0x237c17d88e6809f)))) (q (q (q (w 0x2b34758404f809e 0xa3c16588de80d3 0x19bc02588db105e 0xc9c473406b91ce) (w 0x23ac02788e300d2 0x7c2b7404f80d6 0x18c400781830d16 0x282412d824704de)) (q (w 0x1a62e6845d04ce 0x3a009c6a90025 0x185c565406b88ae 0x12c16c88da80db) (w 0x8e2044c04f1216 0x236c16988df0646 0x140c027890b0096 0x13c485800911f6))) (q (q (w 0x3152025c08911d6 0xb644c1404f8a36 0x22e1e68dfc8113 0x2532046cc4d1299) (w 0x16fc583408f8202 0x40613f8f56817b 0x4163388b7d1a91 0x1a6a11cccf71145)) (q (w 0xdc585423d8926 0x230a123c8d3006a 0x168a12dc5290012 0x213c634405780ae) (w 0x3a7a132c3c70cd6 0x5e402642678a82 0xaa2026c0310066 0x1da401a803302a2)))))) (q (q (q (q (q (w 0xaf44554151848e 0x229c6f887fd02a2 0xb1c1484151848e 0x37c43fe8769048e) (w 0x1d1c0a8823902a2 0x5462ba8df10ffa 0x40c30a8d0d116d 0x2d2c42387c516ee)) (q (w 0x230c0a888c704be 0x22ca11cc5ff0012 0x98211cc2390d46 0x230c2ff863b0022) (w 0x31bc10042478012 0x12a450a801701de 0x91c45b83b700fa 0x231c11c88a30b8a))) (q (q (w 0x1a7c467401782a2 0xfb44534017802e 0x233c356845f1166 0x144c0a888c711ba) (w 0x12f444f88b71176 0x230c00b84b30982 0x106445140178012 0x22ac453827505ba)) (q (w 0xc401982c905aa 0xcc0ac40ef806a 0x33dc39e89dd006a 0x80416188aa8403) (w 0xb6445182cf114e 0x22ec13a8f5e8403 0xb1c4538c971156 0xc401982d30b8a)))) (q (q (q (w 0x5444638017006a 0x230a11cc0ef113e 0x233c0048b850256 0xd401884b315d2) (w 0x231c00b8cc1116e 0x227c11c88a302a2 0x4ae10088b301de 0x2e144618a3b119d)) (q (w 0x1e9438a87471922 0x4ac45d838907a6 0x80445982391146 0x330445b80ef113e) (w 0xc40198037002e 0x5e0a888c7006a 0xf4c3cd8aef0479 0x22ec01880370712))) (q (q (w 0x22ba077c017117e 0x22cc16788a7051e 0x1f3c38a810b02f2 0x96c44f84990f8e) (w 0x230c34f80dd08da 0xcc01b88cf04b2 0x22fc0a888c70062 0x1262077c0ef002e)) (q (w 0x230c236825b1a22 0x22fc01980370012 0x3be07783c7002e 0x228c0158d2d119d) (w 0x230a015c0ef116e 0x227c453802b1922 0xcc16382c9057a 0x3242015c70b0062))))) (q (q (q (q (w 0x1f4a095c0310066 0x1d9c38e82018066 0xb5445382750552 0x24461812b113e) (w 0xd4019802b1156 0xae3858017117e 0x22ec63c82db113d 0xb3c35188a718ce)) (q (w 0x231c07788b71186 0xac45987b902a2 0x22ec6b2889e8257 0xb3c21082db114e) (w 0x1c2c01588b30256 0x22dc2e180310066 0xae0a888c701de 0x2bbc00b8201117d))) (q (q (w 0x5e00488c30056 0x22ec00b843b11a5 0x2a0445b402b8926 0x14242338031006e) (w 0x12fc03e40ef9176 0x232a03ec5c7076e 0x4ae00b88d308ca 0x230c100c53913a9)) (q (w 0x54446380ef0256 0x234a015c02b117e 0x22ba077c01704ca 0x8e600b88d305f6) (w 0xab417e8c3b119d 0x2a644578d831196 0x231c015801711a6 0x2314045423d82a2)))) (q (q (q (w 0x231c01584b5191e 0x13444f424782a2 0x234c11e88c3048e 0x414469404d802e) (w 0x22fc082c46d002e 0x454469404d809a 0x1644574115802e 0x1344558033022a)) (q (w 0x45600b8ce2809b 0x20bc55981331695 0x8ac00741338cd6 0x231c0bd85390d5e) (w 0xac02688b302a2 0x1aba095c12b1186 0x11b424e423d8a6e 0x22fc335882d15de))) (q (q (w 0xcc01b812b048f 0x4ae467801711a6 0xdc243837707a5 0x234a12dc02b0062) (w 0x9960958017177a 0x12bc1328a5504b5 0x4ac07788c30056 0x91c00b88d3116e)) (q (w 0x5c4698033006e 0x8e416588a68067 0xa6a01bc04d1166 0x14ec18d82b714e2) (w 0xedc52e8bf108b2 0x3f40248105117e 0x1344598151118e 0x33dc45380330986))))))) (q (q (q (q (q (q (w 0xd40fb81a50056 0x45441a8abd0062 0x227a018c0371146 0xcc01580311d7a) (w 0x33dc453882f1566 0x20d455e80371146 0x494469402b822a 0x5e02688b3002e)) (q (w 0x3394417402b8056 0x5c01588c3022a 0xae0c2886e802f 0xc635485390ad9) (w 0x1292019c509179d 0x37a42dd4035897e 0x1365d68986806f 0x256a077ce5712f5))) (q (q (w 0x36ba082c9611b9e 0x11433841158dfa 0x11602580170746 0x49637e84c30721) (w 0x2602095c6330b0d 0x27420a8c9830a52 0x12c58d42398096 0x12c5a24247802e)) (q (w 0x99602589ea84b7 0x1b12148c04b0dc1 0x12c03842b58096 0x12c3634071802e) (w 0x5c37442fb802e 0x12c37643238096 0x12c4e64339802e 0x5c4f24343802e)))) (q (q (q (w 0xd2e00b86ba8693 0xda600b804b1901 0xdc6025801718f5 0x1afa1bcc0170d6d) (w 0x5c003437f802e 0xe2600b8ca0800f 0x20a21c7c04b0acd 0x11121c8c04b002e)) (q (w 0x5c5444397802e 0x12c2d643a58096 0x5c64d43ab802e 0x5c0258c5e875b) (w 0x12c00b8230875f 0x4b6025812c8463 0x31aa1d8c0171b99 0x381a1e0c0170096))) (q (q (w 0x30021e1c04b002e 0x39721e2c04b002e 0x12c3d843cb8096 0x5c74e43cf802e) (w 0xc5e025831687a3 0xf4e02580170b29 0xf5600b804b15d5 0x27a21ebc01716d1)) (q (w 0x5c63643e18096 0x12c00b8fae87c7 0x5c0258fba87cb 0x6e602581b887d3) (w 0xfe00b804b007d 0xa2602580170511 0xfb600b804b1b6d 0xfce02580170881))))) (q (q (q (q (w 0x101e00b804b1fd1 0x101602580170809 0xe02204c01714a1 0x2a9a1c0c04b002e) (w 0x2f6a205c0170096 0x14a206c04b002e 0x32029c0170096 0x822006c0170096)) (q (w 0x4d2104c0170096 0x4fa09ac0170096 0x7c209fc0170096 0x54a0f8c0170096) (w 0xac20a9c0170096 0x12c12a42b18096 0x5c080404b802e 0x40606d82aa802f))) (q (q (w 0x95614880b10695 0x2f5c3e7866306bd 0xe8c0e580db0e66 0x103e1a4825a86bf) (w 0x252c4a3835f1221 0x106e3e4805a8833 0x3e22210c46d1295 0xdfc38c430b8616)) (q (w 0x10962ba89b086ff 0xce2214c7391351 0x1d7c0c5442d8696 0xa7e14f849c8317) (w 0x20b4577883513fe 0x10de07484a6886b 0x13dc1d685050521 0x14a44d7443b89f6)))) (q (q (q (w 0x17ec12d443f936e 0x3bc40f44418bfa 0x1a9c19d869c8887 0x114630f8f4a888b) (w 0x1492229c1690d01 0x3cec4b14459895e 0x39640ee44619242 0x2bcc4a041dd92a6)) (q (w 0x11ae1e082ee88cb 0x120e22586cd0909 0x122a244c5291359 0x194030449980f2) (w 0x1962a08da480c3 0x386a24ec1f50645 0x340c03740b5816a 0x3346b94415882a))) (q (q (w 0x26443be897c819b 0x12b64ad8919131e 0x247a241c5ef0905 0x80c20644b58a52) (w 0x47408f84b9840a 0x3244073810c897f 0x18b425140e782f2 0x332c5f88a5d0b7e)) (q (w 0x289c577829e8947 0x29a40e8429f8cca 0x14d416241d18672 0x20c03f8544898b) (w 0x133e1a484408997 0x134e4228bdd0005 0x12cc69981410a45 0x34cc0668a208a2f)))))) (q (q (q (q (q (w 0x1ef43e4818a819b 0x12420c5c8451092 0x1cea248c5ff04be 0x3d6434145199d2a) (w 0x99412083968a37 0x146c6c98d35061e 0x2f46a7439796fe 0xe3228dc5bf0c56)) (q (w 0x3d8c300864300a6 0x1dc2029c6171162 0xce2290c291075a 0x3f844d645238e0e) (w 0x3bec24289308a4b 0x1516794838e8a87 0xed47ba835713f9 0xcfc00785bd1c16))) (q (q (w 0x12d21abcd23067a 0x3b4c55982090436 0x264449b86790746 0x18ec2e485cb1366) (w 0x24da25ac2fd134e 0x17bc30b8c1905a6 0x12d44da81511366 0x144409455182a2)) (q (w 0x17144da893704be 0x20fc18e45538b7a 0x253475c8f45103e 0x26c42128551096a) (w 0xbf44d3846d0aa6 0x306218ec1510006 0x173c49a85ff005a 0x35447fb402d8006)))) (q (q (q (w 0x112c02885ff084b 0x14a4244802d131e 0x54418e80030a06 0xc5429180e6805b) (w 0x39bc48e84b58082 0x1c3c3b186d105aa 0x114c0d588451096 0x172c4d4898f126a)) (q (w 0xc01685bd0b92 0x14a4281852d0a56 0x1222016c31d02a2 0x17fc4da41ab8bfe) (w 0x14a44d541ab8356 0x13bc509431d9366 0x148e17e85771b5a 0x1fb47d485291e1d))) (q (q (w 0x211416382bd030e 0x5442918df31b62 0xc7402880030356 0x24dc29489348357) (w 0x26c429489a88a47 0x211427686f88aa3 0x2472276cdf31b5a 0x1d822a9c5291562)) (q (w 0x25348058557851e 0xc9c16e8553134e 0xb1c6d882d302a2 0x13f422945538006) (w 0x2340b48e008acb 0x154c2918151057a 0x15448028e6e8acf 0x54417e85230c56))))) (q (q (q (q (w 0x3ec727456d9b62 0x3cf45598c171e6e 0x20cc73782510ec2 0x9c207dc00305fa) (w 0x16cc16f82491972 0x1a7407d855108be 0x3140018ec90ada 0x154c29185671b62)) (q (w 0x6ac01681510a4e 0x2fc207402d863a 0x12244da40bf816e 0xb434f81aa818b) (w 0x5460288b7681f7 0xd5c16c80b90aa1 0x9dc16d8dc104a6 0x3ec29386a30006))) (q (q (w 0x138c27540b9811a 0x15dc05c80511426 0x9dc181831d02d2 0x3ec167808d0006) (w 0x3a9c167808c8173 0x1bac22988450fda 0x3ec18e82d90a46 0xa3c3e3408d8172)) (q (w 0x325a07dc52f0173 0x128470541ab8ab2 0x1a7c3158ae90d3a 0x3cf40fe82708493) (w 0x18ac52f85b30826 0x7f634f80090b7a 0x1bc413883bb1ff9 0x1a7c004862b1c16)))) (q (q (q (w 0x76c02442538586 0x361c6f3802f0d26 0xbe1db869f0012 0x2e3c20e8de100a5) (w 0x201411983650e42 0x1c6c67887f7102a 0x15d43b886f70d96 0x10741bc8d0a83b7)) (q (w 0x1fdc40a8aff171e 0x15d40528b98863b 0x49c20a867c814b 0x2dc2093c4b30d5a) (w 0x2d21abc38b0a0e 0x25644c2892f04fa 0x33c205ac9871312 0xd96243846d06ee))) (q (q (w 0xfe41fa8203081d 0x178c2f282830777 0x2582209ca11103e 0x11dc68e417d82fa) (w 0x11dc375855c8913 0x2582250c9b31322 0xb6c48f8b790586 0x281404287b915de)) (q (w 0x2344d382db059e 0x5f2271c477200e 0xf7c28d82c705a6 0x1a7c5748cb91c16) (w 0x401c04684a109c6 0x5f21efc4770dd6 0x5f680382cf0586 0xd9c13f837f0245))))))))) (q (q (q (q (q (q (q (q (w 0xaa419780b30176 0x3e9c5b884f309ea 0x29fc3b687690202 0xb4c3e387cf16ce) (w 0x206c06d805b1e82 0x11dc803888312c2 0x3f5a080c91f134e 0x40415e894d1d72)) (q (w 0x3cdc48f817d1306 0x1bac04689a70942 0x3042080c47707be 0x12842e48101097a) (w 0xb4c5028f8a8203 0x2ddc49b82c700fa 0x260c02888470f8a 0x128466086a30d02))) (q (q (w 0x5f608089b50bfe 0xf7e1698f471299 0x260c48f841b1ed1 0xf7c0ad82cf05aa) (w 0x25844d980510aee 0x119c08089b50bfe 0x1bac0be808d134e 0xb0c4c1415b88ee)) (q (w 0xb1c4a689371a5a 0x4044da815b057a 0x2e9c163893682b7 0xa0bec94d0fda) (w 0x5f442286890606 0x4044da85ff129a 0x5f623b86eb057a 0x2fe4324825d104d)))) (q (q (q (w 0x1ecc20e872d089a 0x1fb43fc87c50692 0xe2c13f8281002e 0x1eac42288470706) (w 0x220c4c18681164e 0x15d42ff84a1078e 0x24da1efc101136a 0xb3c4a68a1b05b2)) (q (w 0x119c0be896107be 0x56c4d886eb0aea 0x4044da85ff08ee 0x250459689588203) (w 0x5f646e891882b7 0x48e04e81290245 0x1d7c5bf82c91221 0x27406041299092))) (q (q (w 0x11f427a8b7f1976 0x21243de872b0ebe 0x3062338845107e 0x69c5d5840b08f5) (w 0x2dc3de872b0362 0x20fc5e2890f1232 0xc343608d1d108a 0x119c28984770132)) (q (w 0x33345dc409984ee 0x101204cc5130132 0x24440058cd91e66 0x87c295837b096a) (w 0x264552847b1756 0x1ef4387875f0da2 0x39b442288491096 0x322472f84670a26))))) (q (q (q (q (w 0x26623b86130c12 0x40416382c3057a 0x12f41648493053a 0x2cb43ba40b78006) (w 0xe5c32141a79696 0x97c2ff804f0aaa 0x2444494886702f2 0x3fac48741b18a26)) (q (w 0x6c418683fd06f7 0x1f143af86d10142 0x211c424884b0f7a 0x40428981a7108a) (w 0x6d40a340a188ce 0x26244c28945125e 0x2612050c1010142 0x2820d3c989028e))) (q (q (w 0xb0c16482c7057a 0xaf404c80028143 0x2841638c110b92 0x124c16480b70586) (w 0xdba050c29d0202 0x313c6878ac119ba 0x6c61578f24816f 0x2afc2ba8f310251)) (q (w 0x144c0018c89070a 0xb0c04684670202 0xaf405082c908ee 0x4a62898e6a8143) (w 0x24641cc82c71619 0xddc3e48bfb1a1e 0x112c23387bd08f6 0x10f42a788450142)))) (q (q (q (w 0x1d7c0468ffb0a9a 0xabe08085131092 0x3044163851b09ad 0xabc0d8869f0b7a) (w 0x1d7c2a6843d0142 0x144c23b808d1092 0x39aa0d8c2c30202 0x144c16181b10bee)) (q (w 0x35d20d8c0a10202 0x18d431b800f0b5e 0xc6868098855f 0x124c14e8101055e) (w 0x2840d882bd058e 0xa8c351869c8133 0x6c451982af0132 0x5a42a140998142))) (q (q (w 0x26616480988143 0x16f416d8e25025d 0x32e4050412f8c56 0x39ac42387c505ba) (w 0x4bc3c580510a26 0x40404c8cb905ba 0x183c050412f85b6 0x2862e2805108a6)) (q (w 0x31fa097c691025d 0xe7c5e9827d0f76 0x119c2898169012a 0x18ec02881010132) (w 0x77c21b409588ee 0x19f42d98d630d1e 0xb6c04580a10c6e 0xc04a863b0982)))))) (q (q (q (q (q (w 0x9c2045c1010a26 0x60434e8f710996 0x18ac2de824905ba 0x11dc045878b0d3e) (w 0x62c229408b825e 0x14416a85131e1e 0x170c26a8c110f16 0xb7404681010116)) (q (w 0x1f4255409585b6 0x22c16a82db012a 0xedc34f8a3680fb 0x22e2e18cc1097a) (w 0x211c0f187c50a85 0x144c0b484531396 0x22c0fe810100a2 0x182204ac07d0092))) (q (q (w 0x11dc028843304c2 0x2860b480030202 0x382c680801519f5 0x92419f833d0d32) (w 0xb3c050412f8c56 0x25409780490116 0x16e2045c09900fa 0x12f41db84a50d26)) (q (w 0xb4c04540959982 0x144c4e58ba28143 0x1f423381010142 0x22e045809502d2) (w 0x2dfc48883d303a5 0x1d7c23e847b1dce 0x211442487bd0eae 0x144c16c882108a6)))) (q (q (q (w 0x23404c84670202 0xb4c03e84770116 0xe41f2890e8143 0x2dfc65d809d1f32) (w 0x11ec74284f51ff6 0x1f24395875f08fa 0x20fc42487ed0f7a 0x4042898453108a)) (q (w 0x22c046809908ce 0xb3c050807d08ee 0x21c289817c8073 0x16f42e18e710e6e) (w 0x23404c84670202 0x28403e84770116 0x135c33e409d8072 0x274045807d08ee))) (q (q (w 0x247463c894a813b 0x10f4586839915a2 0x1d7c23d854d06ee 0x211442487bd0f92) (w 0x119c08085131696 0x28403e808b011a 0x1a8c04e81690072 0x1f4050803905be)) (q (w 0x3ccc1d240398132 0x1ee41c585311f1e 0x1f1c3fb89f90eba 0x207c78483a70e7e) (w 0x6d43b886f70cce 0x9d479a85750226 0x404289890f00fb 0x264489808d08ce))))) (q (q (q (q (w 0x217c48e80391242 0xb64742408b9222 0x1be43e38845165a 0x9d404585750ee2) (w 0x11dc48989211222 0x23423381010a26 0x357a045c0990072 0xe4730857514b6)) (q (w 0x23404c851308ce 0x40463c87b915de 0x33cc494409d8116 0xb1413f815305b2) (w 0xe44a78ee50ee2 0x2b747aa882110ce 0x100423e80bb0166 0x1db42798a7f08f6))) (q (q (w 0x25044a5805b0f8e 0x119c0458099013a 0x22e0808513011a 0x27658481350f8d) (w 0x313c13a8db31659 0x48a050c95f1296 0x113c79887af0e2e 0xf247cc8423016e)) (q (w 0x1b6c27984f516da 0x1f24395875f02e2 0x20fc4248bb90f7a 0xc342448ab5108a) (w 0x2342338513165a 0x251a05bc1010072 0x253c4338f37013a 0x40428980a1016e)))) (q (q (q (w 0x3f404c803908ce 0x251a04ec08b0f16 0x2864a78f37170e 0x24bc4ac887300f9) (w 0x1f623382dd05b6 0x28403e82db1309 0xe404681010a26 0x274045878b0132)) (q (w 0x1f416d898080fb 0x3d2203ec08b013a 0x257c4a58525189e 0x343c66c836e8117) (w 0x48c13c837e813b 0x2740a486f91e62 0x13d45cb854f17fa 0x1b6c66c87d309e6))) (q (q (w 0x1cac3af8aa508fa 0x20fc42487bd0f92 0x119c2898fe1108a 0x108c2988338813b) (w 0x1f241eb8233053e 0x2114423883f0fca 0x3b947f085ff0f9a 0x2744a0894f10ce)) (q (w 0x23403e863b0116 0x26423381010a26 0xfec3f2407d8072 0x1ea41a186170a5a) (w 0x1c1bc841d063a 0x8cc14083830716 0x2c9c0c987f90f8a 0x21144238ab30f56))))))) (q (q (q (q (q (q (w 0x3f8446e85ff028e 0x2eea045c4670a26 0x254c34f8c0510a2 0x253c4338ee50116) (w 0x119c08085131282 0x1f424980390132 0x144c37c84d280fb 0x2e2452d84670202)) (q (w 0x1f603e80390132 0x1cf46a389dd1ddd 0x24ba04ec27d0e7e 0x412050c90f1d26) (w 0x144c5c4816910b2 0xe404c84670202 0x15f437d40b78006 0x3bbc2148c871d0a))) (q (q (w 0x41623b87630f92 0x261c162857d1309 0x2afc4c08959122e 0xc2898105108a) (w 0xe404c84670202 0xb3c79b82d3050e 0x1a7c05b8c05011a 0x21d449240b780fa)) (q (w 0x26ec4d689670f16 0x1f32082c00308ce 0x21c489411384fa 0x21c08981a0810f) (w 0x44e167807c810f 0xa091c2d500f9 0x2dc0468105010e 0x48c08080990072)))) (q (q (q (w 0x3fec5db8042810f 0x44c09180871302 0x40404680030a26 0x21e76d87dc8087) (w 0x41608080b70251 0x1c06081ad034d 0x11ec1b38aa50e06 0x1cac27988450f7a)) (q (w 0x3062898467107e 0x1ea41fd82470d91 0xd9c55283050182 0x13cc42287bd08f6) (w 0x20fc39584f50242 0xfea060c4670a26 0x96c2bd831f075e 0x33f455280c107da))) (q (q (w 0x21143de847b06ce 0x1cac27a812109e6 0x442338513107e 0x8a422481050bfe) (w 0xe428980870a9a 0x10c05b807d050e 0x1f416780030202 0x21e2ba808a8023)) (q (w 0x22e4c2895910e6 0x30649580871271 0x190c2a5824106a1 0x96c1ea83230c92) (w 0x1b4466485ff009e 0x212c3f687bd0f8a 0x3f842ff8845108e 0x14ac2338311061e))))) (q (q (q (q (w 0x41600881010a5a 0x3062ff8bf90181 0x44e01280210901 0xbcc31f80871805) (w 0x212c368847706a6 0x1ef408980c10bfe 0x211c3e28467108a 0x3042a585130d0a)) (q (w 0x1ef408988470f8a 0x144c2338685108a 0x124c05b80390132 0x10c167801105a6) (w 0x22c080810500fa 0x1f401c8099059e 0x4608080430926 0x443c582cf1d01))) (q (q (w 0x2404c807d016e 0xe61bd8f248023 0x252c49a8d2d1301 0x3c29b859a8087) (w 0x21e04d82a680fb 0xeb428b83ff0521 0x30dc29787ab1302 0xb744ac891704ea)) (q (w 0x444bf8873058e 0x1d5c3e489830a06 0x6d44228377125e 0x17fc59381b7035e) (w 0x140c0d38fe10aea 0x261400489831312 0x2662e58c108117 0x9dc001409b8116)))) (q (q (q (w 0x260423683a31012 0x13205bc9850aea 0x26c49781b5046a 0x23405b897c8137) (w 0x25fc04d84b30012 0x22c60b809b8022 0x13ca05bc01112fe 0x3a060c3f50a0e)) (q (w 0x15c413681830286 0x130c7238a0906da 0x372c4a7410188ba 0xb7410d82d51272) (w 0x1f6407884a8820b 0x44e1db85bf1486 0xc625d81850061 0x2d7a089c4b70225))) (q (q (w 0x1be41b84123880e 0x17fc0a889588253 0x259c7f088470f8a 0x2584008895d182e) (w 0xfe4029412f8012 0x6bc4b288b1018e 0x24ac1698941036e 0x11440a38735025e)) (q (w 0xf1c4ac886b12c6 0x1f1442287ed0bfe 0x20fc3958847100a 0x257460b89671fc2) (w 0x14e00489610022 0x319c0178db10a9d 0x3f84424875f00a6 0x444ae8c1712ce)))))) (q (q (q (q (q (w 0x244b081790a06 0xdaa017c9591226 0x14e4ad863b0bfe 0x2582097c01112b9) (w 0x172c4b3800900a6 0xc342b141358b9e 0x244c4ac81791772 0x86c01741478436)) (q (w 0x1d7c5f189668293 0x56c09a88491822 0xb4c4ac821b1226 0x234259814912b6) (w 0xb640978547028e 0x244b0412f8a06 0x9c4ae412f825e 0xbc02940278022))) (q (q (w 0x9c4b089670436 0x24aa017c2cf0012 0x9c017812f0332 0xbe3518c66804f) (w 0x2a12029c1270199 0xa84098412f804e 0x1db455985031696 0x339c0974131905e)) (q (w 0xd0a09ac96512c2 0x24aa0a3ccd30c36 0x96c0a3804b0596 0x35dc7ea8d3d04ca) (w 0x2bbc61a81f512ae 0x20d44168ab30f8a 0x19ac286850f105e 0x21ac4b38b230bde)))) (q (q (q (w 0x244c4b2802712d2 0x12bc5c1895f098e 0xa142094149826a 0x15dc46681518ee2) (w 0x2594435866b105e 0x2e0c4ab802712d2 0x4ba0a9c135095e 0x54c533412f905a)) (q (w 0x10b20a9c02712d2 0x48410382050b06 0x13e42f385e30a66 0x255c28685fb09e6) (w 0xfd44358a110e56 0x56e5c1895f025e 0xa1414182050859 0x1a7419282ef078a))) (q (q (w 0x13d41fc83f70a4e 0x474287830709f2 0x2b0c4b1862b12ae 0x4bc513876b0e56) (w 0x21ac0fa815b02a6 0x131c489895b12ca 0x1a942578b8312be 0x4ba0a9c1350292)) (q (w 0xfa0a9c15315de 0x65c0e88675109e 0x189c1d185a3103e 0x334c5138071101e) (w 0x32a4495407195de 0x21142d887410b82 0xba424b86890732 0xfd41e284e909de))))) (q (q (q (q (w 0x23342f4895707f2 0x8dc120823b12c6 0x207c0388623047e 0x1dac57781f50aee) (w 0x54c30a812f1422 0x257c5c181490c76 0x151c26384af1226 0x25a4435895b026a)) (q (w 0x19aa09ac965004e 0x140c27983f50262 0x1cac6d88b8310d6 0x25844af802712d2) (w 0x12c4097814992ca 0x137a097c1350986 0x304c565413582ca 0x20d43e28cd31bde))) (q (q (w 0x207a0a9c82d15de 0x5e1c1858b002e 0x56e213827f0549 0x398a0b2c14b02fd) (w 0xc6c115833d04d2 0x1ac422b845b001e 0x5f621a867082e3 0x12620bfc1691be5)) (q (w 0x1a9428d41818682 0x104184418b88ba 0x117425b859a832f 0x17f418288408333) (w 0x3a657680e88343 0x2ab20d3c0d100b1 0x21a0d6c6610b16 0xfd42074087813e)))) (q (q (q (w 0xc4bd41b187f2 0x2444649894683a3 0x17ca0e9c9451252 0x328c24d41df8966) (w 0xcbc22a41e388da 0x46c072414b8296 0xc2c0438c410186 0x21e4bf894916aa)) (q (w 0x11b4297877b0df1 0xdcc03740c38f92 0x12cc0ef848d0726 0x260c130898880df) (w 0x2f7c4d340e592fa 0x243c29789348237 0x8d60b48ce48453 0x26cc4a68ea7126d))) (q (q (w 0x78e06d81e2846f 0x14a11dc4b31ccd 0x11844d4423f85b6 0x1d3c0208d368483) (w 0xb6c1d08323123a 0x2d7c7948e1b02aa 0x5644fa8c0d190e 0xa3c39f87610fee)) (q (w 0x7b4001827d053a 0xeb20aac57d0396 0x351c0accbad0352 0x9f469b873f15ba) (w 0x91e43f81cb0006 0x201a124c6170905 0x9a606387050f46 0xc8c19c874f048d)))))))) (q (q (q (q (q (w 0xaa43b186f4848f 0x5bc06b8333023e 0x3814701416f84fa 0x5bc12382050c46) (w 0x104124816904d2 0x252c16a891d0a32 0x26ac4c7857d02aa 0x55628181cb0006)) (q (w 0xcc41e68db50515 0xc13e822f0c46 0x9260b480e4848f 0x83c167824f0c66) (w 0xf3400c80ab03d2 0xc9450e823b1ae6 0xaa44fa825101a2 0x1ff43a3876903f2))) (q (q (w 0x7b4001827d1c22 0x33403084b30396 0x132030c009053a 0x27456e83ad0352) (w 0x1d3c4398d370e7e 0x18841918339024e 0xc03080510c2e 0xa7406681cb03da)) (q (w 0xa3c19b404d848e 0xb3c05589471ae6 0x12cc001827d12fa 0x35cc3b08e14813b) (w 0xb3c4a880ab051e 0x274020804d130e 0xc07e851902de 0x1d82026c4b30396)))) (q (q (q (w 0x2760018e6f046a 0x1442e8805501c9 0x251202ac1690012 0x8fc05b891705aa) (w 0x7b414e809d00aa 0x1360aa804d0966 0x260c030805300a1 0x10407e89b3053a)) (q (w 0x39ba029c0091322 0x33427e80531cee 0x14e001829d01fa 0xb5476185571299) (w 0x14c48f82db00ab 0xa74001804d134e 0x15a026c1ed0012 0x72c001827d1712))) (q (q (w 0x28746c380d10732 0x1342938009011a 0x2604749891c809b 0x269c49a82d905ba) (w 0x14e02680090006 0x29c494875707c5 0x4a4422817706fa 0x13b43d08dad05aa)) (q (w 0x2842818abf08aa 0x24c419382fd1d26 0x24bc49d893710c6 0x2e2411f81690b96) (w 0x9f414e84771822 0x15e25980030012 0x1b44242873b1e49 0x3fdc423884b0f8a))))) (q (q (q (q (w 0x18602888a50006 0x92204ec5ef01c9 0x182053c0510012 0xe741e040618a06) (w 0x2e3c5d88de105de 0x20fc3fc87c50ed6 0x3fdc2238845108e 0xbf4193827d084a)) (q (w 0x3d469940e58bde 0x220c4da80e509fa 0x29c17e80611366 0x15c02880090006) (w 0x34cc08780cc80c3 0x6aa066c4b30916 0x18602b80610d46 0x2ae06684150155))) (q (q (w 0x12cc64b82dd05a6 0x3d8c25f82ee81cb 0x20fc402876b1162 0xc9c17e8ff7108e) (w 0x17bc07286a312fa 0x21dc4c889970a06 0x1440308931132a 0x9f414e805300ae)) (q (w 0x13602680030012 0x14e4d88a7d126d 0xc3d08a7d03fd 0x264a02bc29d1cbe) (w 0x15c49c89211926 0xddc6b980d100a6 0x26c00482c9083e 0x14e001828f0e1a)))) (q (q (q (w 0x33427e804d0209 0x124c029802705be 0x3440e940538136 0xb2420f870f1ae6) (w 0x1345368027108a 0x397c029894d129e 0x9a029c4930012 0x14c24982bd009a)) (q (w 0x18615e802680af 0x39649080cd9d26 0xb5402b89851362 0x14e004800300a6) (w 0x20f473780611291 0x2afc42287570ec6 0x2674499899f0a06 0x24001805312fe))) (w 0x538022 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,18791727109),(1,2039866),(3,1842008533760098308),(4,2040033),(5,50581494734884),(6,1765473183786131486),(7,13825851550),(8,2039893),(9,72543851184606650215964832),(10,819744752983539863),(11,1022658461473636684649176801284),(13,871577494882368536945510662236),(14,62128984334404),(15,15906611389),(19,16711598134),(20,8855401024668163555387),(21,8892344074403931758745),(22,9445854485206170861663),(23,1121523315104096449),(24,1013430876867403929),(25,8121098325),(26,999917328266739865),(27,71939609554650231502864546),(28,1042420777565755045816081752088),(29,113262651236455),(30,1589821251701587988),(31,54500619694765224065958981640206401561),(33,7896071253643464941654),(34,36573806464475020149465092),(35,62128984432708),(36,11275534473),(37,64641176068560821219037985009907867678),(38,75264118732661251224813623),(39,186922681647181),(40,16712073327),(41,9187514494832575250600),(42,5050889511434267478380358845333563),(44,1396151622572630038),(45,12617996332616766644249),(46,3615953685703205208089),(47,871611341558262914637089013792),(49,16711000137),(50,118211795869897),(51,8302007727800288903324),(52,9445818456958035304617),(53,1085491219281592478),(54,4464621031976413749328),(55,75263565330339045240406164),(56,37726360361153388085768476937341581121480292548633),(57,208914457518133),(58,11806425149670093676585),(59,59377587757076),(60,959373385405841557),(61,614088083216772623535688581270),(62,5192853996842433345650158764015768),(64,633897843965299307398567567519),(66,22817710100),(67,239480747218658778508161231150451731578837272591843349),(68,1121519463859748928),(69,9187559539074648244277),(70,136904231796831),(71,594280740356571472250507362386),(72,14056927926662658973737),(73,65289927250953363277414549),(74,1121523315238314153),(75,486445391115100233),(76,136905372663977),(77,9187514486585700122677),(78,594278926082443333927428776000),(80,58034638132111440429375528),(82,65289853067617963254128681),(83,1121528262033932352),(84,126033542186047456325828627),(85,41376947739760865381933219268921819288),(86,7932973750639003910292),(90,594280739175979844929046691899),(91,1121522763937873973),(92,23018823733),(94,9445818460257040015535),(95,210472778704296257388619669508),(96,12765628835849889792077),(97,15532843110538955644978),(98,1080987070233444447),(99,1630362445917511759),(102,9187293753570587271193),(103,11437274092114985525270),(108,1072084486987926497087228993561),(110,9445854494553160720537),(113,58031907721236413694795801),(114,616563659477153175985130577979),(115,5679763013003934648537174409158664),(116,549710364621923990207819096215),(117,1878059873988960291),(118,13825990839),(119,136351656640563),(120,968380584794800279),(123,954873082366435352),(124,8121049148),(125,3579060195906518687769),(128,77380144848953016598470849),(129,13577312604388260913200),(131,13135072691160773132391),(136,77379554490087315307069596),(137,8892371098751414640823),(138,1013428127953944724),(140,959370086870974617),(141,103371422682218919440605209),(145,487301465229086507499442746247369950642180),(146,1013427027637084332),(149,1085491219684376751),(150,4464621008333692133380),(151,119311307292726),(152,933439131965943155103248252932),(153,991329),(154,8302025743848535482519),(155,1080980466251391060),(157,130869614444426742494085140),(159,217709678354478),(160,118761551593629),(161,8892393616749014556848),(163,970648358126779305362058788894),(164,1860109805769113654),(165,93695145513810288416538655),(167,983149),(168,69294386187834501602953918318681227268),(169,113945723119710774787457103),(171,450664581570008173780618608690),(172,14648318134822170337284),(173,13135477955743474704419),(176,1878054926387961875),(178,767609870558011146506346962972),(179,762635143467024416331977367602),(180,109),(183,29319919379283232017342489),(184,8892344068356080836766),(189,1085494518890373279),(190,36573806514022314444111927),(191,25501900859),(192,8117540287063193460898),(195,1121528261496987760),(196,1008928922883293336),(197,8892371098750475042984),(199,66526158168093),(202,1085494516742864991),(203,5679758057314288919368671699370009),(204,5192893613644031857899049514680472),(205,1603340848153141321),(206,130869835760325128897200163),(207,767595367802183902929842208827),(208,66527634612269),(211,1396198901975310391),(214,544989986441961492),(216,32341532884479464037302276),(220,188182603630526434778720468996),(222,815246651451269268),(223,8154433775210545561748),(226,886463599383047497444481114147),(232,983098),(234,15385066499264246931511),(235,414366904006975513),(237,10323082001655184067703722995752882986267307294724),(238,5050914270235864887768794715258939),(239,1121514519011106964),(241,3615985224644492148761),(242,819750800968704162),(243,1035923583082487970),(245,1396148323769171990),(248,2008144259600761316959651667075076),(250,188022327074841),(253,1013428677844066463),(254,9187564043225576046784),(256,127008694264009),(260,8437759726030460957907546412490777),(261,33232992071858109055844305624621195289),(262,788225053687054499),(266,227054654545955),(268,1121519462786007092),(269,16711360566),(271,1585320400853147679),(272,3800466176181677858841),(273,15680214383551335211049),(274,69823399142073763710132376),(276,103371053540202648917434408),(277,132506050896047),(278,1071984270166761667),(280,34156213169747982433894404),(281,1914091971288031279),(283,1603404624727179360),(284,255039224581488759049782706180),(286,1040455223410860239),(288,69521130654043427144736833),(290,9445818463005819003055),(293,1013428677709832349),(294,208912377225276),(297,616566985905080857683861889192),(298,1541626553982603198926382958813188),(300,1121528813870391509),(301,1747438439814627332),(304,508967238280945737),(305,113262516822174),(306,1769956437951479812),(307,1153054010188095678),(309,968391031363322009),(313,11364149204895264104501),(324,229255355473924),(326,36573142359167619555549221),(327,27984879669),(328,1783467236833591300),(331,109411771653782902739001379),(335,124825391345890243392233523),(337,8781690632659889807543),(342,8892402627248012320951),(343,131407143428279),(344,614054530138126393590352691218),(345,1013431976378753177),(346,1805985234970443780),(354,29622150960302523693850649),(368,614082641869839596455638401188),(373,8781690628811464974505),(377,792351145461577608284103737376),(381,224855362748446),(383,1387141124380270633),(384,1387141124380139545),(388,693329840980653572514457526280),(389,11806353092076257058845),(393,25501802541),(394,96717644530287048156061721),(395,188186231035255650212670308356),(398,566248636133214547722942521167604653113348),(400,14832050284),(401,213860246470686),(410,486442642000486450),(412,217708537167902),(417,215509513912350),(420,1751936541212688388),(421,1787965338231652356),(426,66527634800690),(427,186922815889485),(429,8302034751047790502079),(430,869294245764432020),(431,31133049957880832020783129),(434,66498890031570547970334770),(436,25088088714816723129425924),(438,77380144799411771429953708),(444,1769950939722170372),(448,118779507625996565514174468),(450,8486457135993644171323),(452,1751946989861617668),(454,1459212463790161989),(455,255041944849009797557095907332),(456,881445952768691939758376714258),(457,112163609419970),(458,5192893613643810496970165000257688),(461,1013428127954231497),(468,12027664488512367419458),(469,2804202359321729925138),(470,218258628427780),(471,68623626614880074489707731788331704324),(472,213861655527428),(474,1085494517279744158),(477,264941837943098627300719214596),(480,22972025808632253532823556),(481,1765453939111059511),(485,52176093322144594027990155232157057042),(486,14967038126),(487,533621239635716111398738916394992837074990),(488,33852800929542432855785502),(491,1042465502581863159758189944836),(494,574464934093543529900582158500),(496,188186230592479744849797677060),(497,419241834279339531873953099711918366670852),(500,31243054231885711940260636595881952151679401164804),(501,105565331071040),(502,25692219515670119061798916),(505,65139636487752002157112567365844262937),(515,255037713608641146354984435716),(516,58488323967010291819058233144317779972),(518,32341532893492160984481796),(519,22972025741072761161400324),(521,68623626614880074489653670447237185540),(523,9445818464106203160752),(524,4340930885604441779607237277679657),(526,13578415989046484197455),(528,117659824447540),(532,93700237486283553022083174),(535,72543851184606650820001989),(540,136904701567177),(541,7017953911643660329792632795643908),(543,1117015867252473951),(544,1747456585984344068),(545,15238127597655289512018),(546,1085498366979743927),(552,13577312604388663500847),(553,3113052),(556,633893310124527356417261625496),(559,136905372786869),(561,1080987069898670284),(562,4543789647589943084798373089730612),(564,108309479440476),(565,52173740461114651288175898859898421252),(572,229253879078947),(575,968391031027605652),(584,508942496182009897),(586,886437914210967282435471761506),(588,8117540287062723698850),(590,14353107168252582543385),(591,12617996332615760011289),(593,1085494518219448521),(598,554661822510762166493689479227),(602,3568500364134485082983524328868943007387467801),(604,32341532952038406384484356),(610,29621892683354848970924057),(615,32947176484986687838109700),(620,132506654728361),(621,42540326499454122751438858546780045464),(622,1603413423101231172),(648,1630365194897940554),(654,72846488508412876058796185),(656,1032471614250718011057408016388),(657,1008923975550230568),(663,1540284404713578521),(674,59485123284244520890231058257175265284),(676,7181082669),(680,1035951073959657567),(688,75264487748615771623170200),(690,3113181),(693,127247928881504823125803090),(703,229255087153202),(704,954862087250460731),(707,1085498367181250750),(724,132506655056073),(731,117659958689843),(749,107602220184906511168380982),(776,1396198901773951026),(782,486440442977206346),(828,25502244924),(837,9445746381770938777759),(858,11806208973589176557600),(860,11806353092076122800153),(869,4169446102448839639090),(872,3547457),(878,486442641329111076),(879,123159530176605),(883,4543789643962648990998192661905473),(885,15034122333),(892,231453774987314),(894,123709890928812),(895,3252501),(898,12101528036446701166600),(899,3252503),(903,3449113),(917,3383643),(919,1080990366486618164),(920,3252517),(922,195720318345284),(925,11806353092076055748633),(928,3449129),(929,96721149938648736873586740),(931,3547433),(934,3416379),(938,16107020346),(939,3449141),(942,3547445),(943,3514721),(945,3449143),(948,3547447),(949,3383611),(950,3416411),(952,229254751731762),(953,126037601064261159135887419),(954,131953475821620),(956,72544035543942852970348596),(958,3579060199205322022937),(964,1040449725718405289),(965,136905305038960),(967,3252549),(975,3449161),(981,486442642000461874),(987,1612349146651091011),(990,3449173),(993,1153052361591603374),(994,3481969),(996,3449175),(1001,188022998622230),(1003,8121057377),(1005,2892123),(1010,486442092378865738),(1014,3449189),(1020,3449191),(1024,3416427),(1026,3481963),(1039,227055728476210),(1042,12581116359116990193689),(1053,96718234826097957422948393),(1064,12215287859),(1069,111225344855135438992965641),(1070,62126366826537),(1088,968378385771577503),(1092,3615931167705336832038),(1096,3984960641266256355401),(1106,1966189),(1108,195720318378052),(1110,195728505659460),(1118,123709622394963),(1128,231453372358724),(1130,1441187618846335024),(1142,544989436485001271),(1144,927847638929670196),(1152,88255385108873683681992741),(1156,66527701770299),(1158,544994384287326263),(1251,66527030820914),(1252,195720318378020),(1261,1540278907021025305),(1262,3383607),(1271,3615953696699328118806),(1274,11437445230550093021225),(1275,11437373172956055093273),(1276,3481957),(1279,3481959),(1280,2941239),(1281,33249408106538926319484966),(1283,878301993499820183),(1284,15101321390),(1288,3383659),(1291,1630365194897940522),(1292,131407143297182),(1294,1121518367436087446),(1297,195720318345252),(1299,3383655),(1302,169328750534692),(1305,127008560046263),(1310,8302003221451882635424),(1311,968391031363518614),(1312,8892344075503443386521),(1313,1044962120432017571),(1314,103371717906723775365963858),(1315,188023401275471),(1317,3252551),(1323,1558298803558866970),(1328,169328347856901),(1333,10330505466592283009044),(1334,25502163004),(1335,1477228511432826888),(1336,819742003801809045),(1337,66527030706212),(1338,1603343596931948585),(1343,3416405),(1350,208914793111611),(1351,3407993),(1355,23892639749),(1356,123709488275606),(1358,3481929),(1364,1153058409375523017),(1369,3416445),(1370,3579091736498079801397),(1374,3481897),(1375,208913383825467),(1377,13208364211565834723401),(1379,195720653889572),(1381,544997684701659216),(1387,25503178865),(1388,3514649),(1389,4464440851152175808532),(1390,3416421),(1391,3416373),(1394,1414164371814653978),(1395,2629941),(1396,1153058409979633880),(1399,3383639),(1407,196819964190790),(1409,3121461),(1416,1040449724912951449),(1417,1035941177416278213),(1419,72846340961485183151268008),(1420,15906611372),(1422,3984960641266122113097),(1423,3121273),(1424,8121057372),(1427,62128984391748),(1432,25502244956),(1435,12544200348022960529433),(1436,1603340847549161545),(1439,9445818447612186321065),(1440,25300926556),(1441,195719647043657),(1445,25502253153),(1446,195720251088973),(1454,28186607713),(1456,23958749281),(1462,1585320400987529296),(1463,12987016787981905879113),(1466,3800421128089836625961),(1467,13577312605488510672937),(1468,12617996332616565317657),(1469,544986138285875220),(1471,12986944728738600329241),(1476,1884259),(1479,1612349146650828835),(1480,4464526443738177118233),(1482,33249260510079333622497321),(1484,13208364209366475661353),(1490,1067474619869798548),(1491,1603340847884443689),(1494,23891632164),(1498,9445773419313433657527),(1500,436900847075950624),(1503,1085498367583641769),(1504,11437373172956055117849),(1506,414364154624098340),(1509,66527702081604),(1511,8121098332),(1514,1071984270166532259),(1519,1540282755446136857),(1521,106389641527147772022104089),(1527,196828621234246),(1528,1040453574143418569),(1529,1121528813870317761),(1532,13577312604387119996969),(1541,508965585724809257),(1542,1396151622572630054),(1543,12885770301),(1544,136905372795096),(1546,107606351922296704683540516),(1547,136905372639433),(1548,4169459615995359879209),(1549,196819964190758),(1553,1630397080936497259),(1560,208914793455713),(1563,1387137825643929625),(1564,1396176911071592495),(1566,8523364136590689722526),(1568,11806353092076257116185),(1569,136354475212893),(1571,486447589332951090),(1572,1396149973305188390),(1573,188022797295638),(1577,4058747612061388652585),(1580,633893310309008307953239031960),(1587,1153058409308397769),(1592,229255355711538),(1601,96718234970215894344867865),(1603,93700237486283553022214230),(1605,229255355588658),(1606,999917878961954969),(1611,1153058409375523029),(1624,11806353092076055732255),(1625,1540278907021221919),(1631,14362107990),(1633,1396149973036736550),(1634,16643981411),(1636,23891640325),(1640,12080406580),(1643,6490787066965084969836955658838069),(1647,42539961376466268848423338602996957336),(1650,27985281121),(1654,53332622671904),(1655,11806353092076257107993),(1656,486442641329258546),(1657,195719982325801),(1660,1071983718196240559),(1661,71939609662749816162336918),(1662,12765583799853414572061),(1666,231454110531634),(1675,436900846270636085),(1676,77380144799411771899814089),(1677,414366903537410068),(1680,990910129817329860),(1681,1085494518689046718),(1687,3579091739246120575008),(1688,1612349146650714147),(1692,1333126515751460872),(1694,208914793062445),(1696,123709488029849),(1698,63145794006324741195398567576658583556),(1699,1878059875398467634),(1702,1603343596932210761),(1707,1071983719337189542),(1715,131952670515240),(1717,810733705035440277),(1718,1558297154291408922),(1719,120960776314949),(1723,105565330579510),(1726,13208724541320620466246),(1727,1396146124410445846),(1728,13135468926553383272468),(1730,1013430876867567812),(1731,1121518367436087494),(1734,990910679572979865),(1737,1441187618107924505),(1742,69521130699095920522174550),(1743,170980635459634),(1744,209464213651524),(1747,29621708139352918210265110),(1749,66527634841650),(1750,486424497843789850),(1751,1013430876867567764),(1753,209463542431794),(1760,1121528812662235329),(1768,12986944727638283100185),(1769,66527030861874),(1772,66527701721141),(1773,999917328266420377),(1774,25502253141),(1775,25502253133),(1778,544994385696800818),(1779,1040449725718405294),(1780,860287595661549730),(1781,12986944728738600050713),(1782,6490896017779829669019916712968252),(1785,208914457567291),(1787,8120868937),(1788,968391031027835033),(1789,66528037314605),(1791,990910129817165977),(1793,1612347497383321641),(1796,14610325754071686414408),(1800,1612349146919657510),(1804,25503334460),(1806,8855247864893410787348),(1812,918840439003709588),(1815,69521536662591675446083734),(1817,34156102471260893585268777),(1821,1711499811876470836),(1822,208923316879452),(1828,195725284114486),(1831,8265096213706199171134),(1832,7822284278442500808763),(1836,8855301946572114747451),(1837,846820507485345317393741307986),(1839,12886376509),(1842,554661822215569208821630615634),(1844,1013430876733087897),(1845,208923316977756),(1847,11437445232199628939305),(1851,170980232667195),(1852,11364230282884576247910),(1853,16107118652),(1856,8855446067262447091824),(1859,954862088324022309),(1861,77380144655278989490118816),(1862,7084306391168568483893),(1864,1080962877890625628),(1865,436884901942714393),(1868,13208364211565834461225),(1877,195719647109197),(1878,195719647174733),(1879,1333091880732483592),(1884,123157382692915),(1892,9445818455309170507958),(1893,93095110286464620551430197),(1894,767597786244073872459924201513),(1896,93699573259368511960678462),(1898,1153052361390301359),(1899,127558852468911),(1900,1711499812681941100),(1902,14020390287210520731702),(1903,16107118684),(1909,8855301913036674564132),(1915,508963387104264239),(1916,1117005970239119480),(1921,878306942912757911),(1930,1080980470882435156),(1938,136905304703000),(1939,7084360426119638958130),(1940,1612347497383387183),(1952,28412966863743518599733273),(1954,75264487717090023871774832),(1960,4169459615445604065321),(1966,414364154624098324),(1977,1873549127871774790),(1983,72543814282098657950105712),(1994,13208832637054841839674),(1997,15385080012813586194474),(1998,208923316199482),(2006,5030413951748947594406009198043191),(2010,1117009269243183173),(2015,132506654679203),(2016,14020561422896446799931),(2025,1116991671688331284),(2028,4169378527562365837353),(2031,208922243399740),(2032,25502294113),(2038,8523364148137306939589),(2042,9445746396616225120464),(2044,116561118208064),(2047,11437945179587224199206),(2048,14363033683),(2055,123159664369750)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2475980 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x33b202bc09b1289 0x2464030c2f902f2 0x26e2948003128e 0xe8c1108ab51221) (w 0x34ba04dc5290136 0xc34f900f005a 0x1b9c4d640f58012 0x252c48e817901ea)) (q (w 0x248204dc0090136 0x26c2a8894f00c2 0x3dca030c0090006 0xc34f802d051e) (w 0x2532016c46d0012 0x269c4d8893716ea 0x26e001800900c2 0x3d62ba8db31519))) (q (q (w 0x2400182c900a9 0xc147821880ab 0x152082c009123e 0x156004891f0b32) (w 0x43e00482dd123d 0x1d44da85bd1821 0x444ce84cd0006 0x1dfc4d8821b126e)) (q (w 0x260c087810500aa 0x399202ac009123e 0x11b402a80fd058e 0x1d6004808d134e) (w 0x1ad403b80ff019d 0x1544c189b50bfe 0x1dfc3b082c7004e 0xc169894d051e)))) (q (q (q (w 0x267425980990012 0x1d600480750022 0xc4d980511ea1 0x94a04cc983136a) (w 0xb7c04d80ff8b7a 0x1d402a80fd1306 0x24008899d182e 0x11b415e8e648137)) (q (w 0x3f44d3808d0136 0x14a02ac00900aa 0x15404dcc1703fa 0x2403a8011133a) (w 0x1d404c893680ab 0x205a02ac00900aa 0x17b40288b770186 0x243c001827d0c76))) (q (q (w 0x11b47a080e280eb 0x248c03a8f248133 0xc22f8099122e 0xb4c02a8529004e) (w 0x247203ac2d5057a 0x1540018981019a 0x158203ac2d500ea 0x1d616a807508be)) (q (w 0x240018e511c9d 0x24455f40998022 0x240018e810142 0x24602a8503004e) (w 0xb5422f8075014e 0x178a03ac2bd05a6 0x13da050c5e50972 0x245a053c43b0a02))))) (q (q (q (q (w 0x10a4114852f1cde 0x15400187630f92 0x211473540cd804e 0x140c7bf8d9d019a) (w 0x33602a8009182e 0x246c0bc808d0a9d 0x2afc424875f00aa 0x24008800312fe)) (q (w 0x3f6629892e81c7 0x140c04d8abf0169 0x1d845598099019a 0x9f403a805513ea) (w 0xf2a04dc003004e 0x285c06384f105ce 0x11d43a688010a22 0x3f42f687f708e6))) (q (q (w 0x305c0288e591836 0x26c1938e51130e 0x9c0e5800304fa 0x163c1c685108137) (w 0xc743c98add1002 0x76c2398475000e 0x17b450181cd00ba 0xc9c60b8051127a)) (q (w 0x218c499890f1276 0xf1c02a809b125e 0x9c13e80751712 0x4415e82d30006) (w 0x1c0728984800f 0x1e03a80550006 0x11b472d87730f8d 0x140c071808d009a)))) (q (q (q (w 0x14c15e8003004e 0x2402a8075000e 0x26c12089848137 0x1d402a8053057a) (w 0x1df44d44007800e 0x1a03ac9851242 0x3b2a003c2d505a6 0x26e008800305ba)) (q (w 0x26c04c82c702cd 0x2afc13b88450eae 0xc4a486eb12fe 0x26e00880070012) (w 0x15402b82c900c1 0x11b46434057800e 0x1a2442287630ad6 0x172c029805702d2))) (q (q (w 0x305c0038e5f1822 0x18602a85030136 0x15e003805705bd 0x11b41d1802d08c9) (w 0x9c2568075009a 0x12cc2668057058e 0x240018c1700c2 0xb604d800700aa)) (q (w 0x1b4448e873b1301 0x1a24422884b0186 0x9c42884ad00c6 0x140c0038e5f0006) (w 0x325c06e8c1700aa 0x2401685bd0d3e 0x15c16380fe80af 0x1a7c2de8c17192e)))))) (q (q (q (q (q (w 0x10e40fe4057805a 0x15428182c901c6 0x7bc499402d805a 0x26460688d505ba) (w 0x1d843bf802d004e 0x25244bf828f0016 0x44003800300ae 0x1022005c0550a06)) (q (w 0x298466b81b70652 0x15413b8bc50072 0x21243af88450eae 0xc71e884b0da2) (w 0xb60038e5f0016 0xb44948c831221 0x212c3688e5f00aa 0xb600580071c7a))) (q (q (w 0xb401cce8d1289 0x20fc236872b19fa 0x2342818e3d0086 0x2400182c91e8a) (w 0xb6005800700aa 0x10e00380b71289 0x15e2258d170005 0x59a016c2c70059)) (q (w 0x2c78a40618eae 0xb2031c2c7000e 0xe646be405380a6 0x50424680931ad6) (w 0x3a442ba8b2706ee 0x14c03280ed0592 0x140c53688450ff2 0x2c01684b300aa)))) (q (q (q (w 0xb1c00385991cbe 0x2c0c3405380c6 0xbcc5738e7880c7 0xb244908179058e) (w 0xc4a7898505f2 0x18c029800700aa 0x30f433b8ed680a7 0x1a741de80f301e2)) (q (w 0xabc6c38a1d0546 0xb601680531466 0xb1c6f680610f01 0x25fc13b82f90592) (w 0xc031802d1292 0xb6008800700aa 0x94424683dd147d 0x235405781c101a2))) (q (q (w 0x6941938cc3019e 0x1d0c516808b0526 0x2144013800305ba 0x173c04a84bd005a) (w 0x1b4442287630eae 0x1c72f8a6d1096 0x21a029c0550016 0x25244bf82930296)) (q (w 0x1d8c36880531ca2 0x29b4422884b0eae 0x1540088e5f0a06 0x1c0168851004e) (w 0x24ca029c0030926 0x140c4d189491fb2 0x2c00380550022 0xb40138003064e))))) (q (q (q (q (w 0x444bf406180a6 0x15d4234406180c2 0x3f640578939091a 0x397c2818f5d0f16) (w 0x2c02a80910ef2 0xc19384bd10a2 0x9c03084390086 0x10e0038053005a)) (q (w 0xe4c090836307c5 0x1dac0ef848d15ca 0x20fc01080af0eae 0x140c5368d1b108a) (w 0xa3c3bf8cef0616 0x11dc021800710a2 0xc17c83270966 0x14e02a802d004e))) (q (q (w 0xc9c0038e5f0921 0x24a401680270006 0x1c005895300c3 0xb74749891080c7) (w 0x154001805300c6 0x14e0168027000e 0x1c4a28e8d0005 0x18e029800b1312)) (q (w 0x140c028809d0035 0x18c16e828f0fba 0xc02989451312 0x1c00580550012) (w 0x32c4043401b8086 0x212c68d87630da2 0x39444a4897f108a 0x1bac0088e5f1fbe)))) (q (q (q (w 0x124c00380550012 0xc00d802d004e 0x10e147877e8037 0x15ec0f840538006) (w 0x140c7938dad0c3a 0x97412b846d1ace 0xd3449a852310c6 0xbe40298cb11076)) (q (w 0x154013832710a2 0xc016800903ba 0x18400580070036 0xc016800903ba) (w 0xe400580070036 0x6c016800903ba 0x2e001800b000e 0x214402a82dd02ad))) (q (q (w 0x9c00183270016 0x1c00d894b005a 0xbe44228a6c8073 0x14e02a80030072) (w 0x1f2400585c51489 0x70423680550a52 0xc9c02987631892 0x186001802d004e)) (q (w 0x2482031c2dd0015 0x11b403080631a0a 0x1c19388511782 0xe400180530ec6) (w 0x3102029c02d004e 0x9c193891d0086 0xc016803905f2 0xe602980550036))))))) (q (q (q (q (q (q (w 0xe2021c04d1351 0x245a005c00b05ba 0x25144c0806301f6 0xb4013801b0016) (w 0x1e0018055000e 0x17f4206400b85b2 0x265428184f319ca 0x33f44fb8d7f0666)) (q (w 0x1f1c3e7876d0ed2 0x21dc06d846d0fa6 0xc13e85291232 0xbc003401b804e) (w 0x14bc2ba8920805b 0x38f442287c90df2 0xb4167846d0a06 0x3704013800304fa))) (q (q (w 0x1c16d801b000e 0xb616d80068037 0x6e00382c30035 0x23a01cc2c3000d) (w 0xb64167800908da 0xbc0038dc10586 0x244c8402f800e 0xa00dc01b005e)) (q (w 0xb3c4cb89471816 0x1c16c8931132a 0x2ba40268992805f 0xb0c3518027005e) (w 0x6c003898f0966 0xfd41038254805f 0xbfc14a830107f2 0x28443ae8511142e)))) (q (q (q (w 0x6d453a87e90fe6 0x24844a789391372 0x14400188871376 0xf6c56b8d2080a7) (w 0x1da415480d1147e 0x72c3fb87fd1566 0x2e24028867d1732 0x1a8c16c8c6700a6)) (q (w 0x370416d82cf10a2 0x132400382c3004e 0x2bfc14787f680ab 0x50424680930732) (w 0x319c02980510006 0xb0c6e082db10a2 0x1a8c16c82cf1252 0x8e2030c4c9000e))) (q (q (w 0xa9c70880c70666 0x3445138a1113ba 0x12a43f4847508e6 0xddc1ed873519e2) (w 0x218c49d85ed00c2 0x14433e800300aa 0xb6463380531712 0xb6c16788510d46)) (q (w 0x1c16180271b82 0x2944a940558992 0x1440298055127a 0x214401382db1b82) (w 0x319c16c82cf0586 0xa426480070d46 0x370400182cf05b2 0x6e00d802f000e))))) (q (q (q (q (w 0x246c4a480b916f1 0xc008808d1336 0x400400382cf0012 0xbe0088f148053) (w 0x1a8c0168aa90051 0x173c0174029800e 0xa42e48007059e 0xe401340298036)) (q (w 0x444c640298052 0x82200dc01b0052 0xc0448937051e 0x1b2c00d8007068e) (w 0xb6c23683a3123e 0x26c475c89a71366 0x2400d8007129a 0x13416180268053))) (q (q (w 0x124c004899d1362 0x6c1e380070052 0x2ac64b40298022 0x1c35182db0586) (w 0xb6259801b078e 0x24a2017c7dd16dd 0xa3c7e0841905b2 0x11b472d87c71566)) (q (w 0xb6c00d83c70006 0x140c2a3808d000e 0x10c01680270052 0xb400d83c7004e) (w 0xb64499402d8072 0x1a2442287ed174e 0xc375830302d2 0xb44a4899f000e)))) (q (q (q (w 0xa600880290a8e 0x1dc70e82611299 0x2144057801b0006 0xb0c037816900a2) (w 0x12cc5f9800905b6 0x6c1e380070052 0x3394281802e805b 0x17fc4a58009129a)) (q (w 0xb400d800310ba 0x24dc2918056805f 0x2401689290036 0x140c748401b805e) (w 0x2600d8009136a 0x8dc51681b50451 0x1f1c42287ed0eae 0xb4001828f00e6))) (q (q (w 0x9c35680dd04b2 0xa400382c302d2 0x3344162401b8012 0x6c4a584211222) (w 0x9c35680dd0006 0x96404680070586 0xb6401680290012 0x2eb44d04009800e)) (q (w 0x3a1c139875913f2 0xb6c00589490006 0xb3c0048011000e 0x9f46d34003800e) (w 0x29c42178134800f 0x12bc54c8daf090e 0x48408e81b08013 0xc449897b1382)))))) (q (q (q (q (q (w 0x11f405d83ec8017 0x18ac5df401188f6 0x9e0fa80708037 0x161c1338633001d) (w 0xb6352856e8053 0xbe31282fb1021 0xe613b8de50709 0xe448a8b9112dd)) (q (w 0x104c3db84ce8073 0x20d441680bb13fe 0x19c45bd82850506 0x252c4a4857d1bca) (w 0x219c4a789431222 0x16044bb40398072 0x13f426188bd0072 0xb622e802d0ae2))) (q (q (w 0x11b421f8c4309e5 0x269201cc003135e 0xc4d789991122 0x26bc7d6897a8087) (w 0x5f2026c00312d2 0x15d46e940518746 0x15e42bd83e880a7 0x37cc5a5897280ab)) (q (w 0x18623687aa80af 0x126201ac3b30069 0xaaa031c079037e 0x2532037c239065a) (w 0xc4de40718a06 0x1de001892680eb 0x2692043c00312a9 0xc4d740898006)))) (q (q (q (w 0x23600189988117 0x25a2047c0031385 0xc4e040918006 0x256001898a8127) (w 0x26da04cc0031125 0xc49f409b8006 0x29600182e2813b 0x3be2055c00305c1)) (q (w 0xc76640b58006 0x2e60018fb4816f 0x136a05dc0031fa5 0xc66240c38006) (w 0x33e00182b0819b 0x3ba03dc00300f5 0xc22140dd8006 0xe001843e81c7))) (q (q (w 0xaca072c3eb0129 0x1aa434540ef8a76 0x1a6353806881f7 0x6e201ac5410069) (w 0x941f640fd8046 0x416012838081ff 0x30205fc021017d 0x130c03340c188ce)) (q (w 0x43e5198bb480cf 0x362093c3cd19f5 0x1a941ca40d98a6a 0x1600281c48253) (w 0x36202ac66300a9 0x350422c40d982da 0x52e331829e8283 0x152094c4b70251))))) (q (q (q (q (w 0x11b444440558cc2 0x22c04881d1019a 0x55e318844482ab 0x20bc09885fb19c9) (w 0x252c4a6866b08da 0x55c13387c30a4e 0x21c43380830c62 0x20e19d86a712a2)) (q (w 0x207a098c675010d 0x11b4416885119a2 0x29c41ec813482af 0x2425784a51a42) (w 0xc44a48daf1532 0x14e471d84fd0a12 0x2acc31d81571296 0x51c0254009905e))) (q (q (w 0x21446688dd28063 0x3ca4203404b810e 0x27fc23a8b8f0b3a 0x19c441788350ee2) (w 0x51430a894f0afa 0x219c01485871a46 0x1a44a386a9010e 0x2a6209ac53912a2)) (q (w 0x20b44a489dd0c22 0x50c2f58671188e 0x214409a832511e2 0x25444a3804b1296) (w 0x2504043806904de 0x21c004866c8097 0x2a644a5400992a6 0x1dc4233846d1292)))) (q (q (q (w 0x4d615380d119a2 0x348c30a8e99129d 0x50e4a885390b0e 0x252c2368cd10ee1) (w 0x24a409a83250286 0x20b44ff89dd10a2 0x12c098882f106a 0xe3a004c0091282)) (q (w 0x33e44a78d470506 0x126c24b80d50732 0x20bc4168aef03ea 0x149c16089110ce2) (w 0x8bc115863308da 0x219c014800f1296 0x20c4a18951010e 0x12e35480090676))) (q (q (w 0x20d44a389ff1585 0x25444a58671005a 0x5ec4a781830a7e 0x1f0c30a80870582) (w 0x2419d804b00fe 0x640f3402d8d52 0xb407988811c5e 0x12c03f853f02f6)) (q (w 0x2419d8083057e 0x3fd425789488033 0x2b2c27e8509087a 0x1cbc4a980871642) (w 0xb600c87750d52 0x20b40a8850f1dbd 0x252c236866b105e 0x219c4a18775005a)))))))) (q (q (q (q (q (q (q (w 0x15f400c872f010e 0x542016c951129e 0x334413281f5028e 0x143428781a115de) (w 0x2c84236882f105a 0x43c488894b0cda 0x1dd401689430582 0xcec4a8801912a6)) (q (w 0x21c43386a90012 0x2acc03884528013 0x21c3358009105e 0x19ac2848b408013) (w 0x21c72f80f88033 0x6c427d402d92a2 0x1994142816b029a 0xd341a78213040e))) (q (q (w 0xcac08f82f105de 0x14623680508097 0x23a004c0090059 0x1f0a016c0930bde) (w 0x2dfc04d40718d4a 0x11b4045407f812a 0x3ce28a8b368107 0x2dfa07cc19d0ff9)) (q (w 0xf623384ff007a 0x32342538ddb01d1 0x43e412847a81d3 0x4c627987db0a9d) (w 0x4d62be83a313dd 0x4aa0a1c6a50d39 0xef41ba412b81da 0x10442188462828b)))) (q (q (q (w 0xedc5f8804907ce 0x51e2588d211bf2 0x3f2030c0610115 0x163c2cb857b043a) (w 0x5462848334829b 0xa441a5820705e9 0x322c286847509ce 0x2c7404641578e9a)) (q (w 0xeec2f241678112 0x5ae0a780990bc6 0x1fda0bbcd31019d 0x33c0bb82071f36) (w 0x14b41a14177829e 0x61e1bb88a882fb 0x121a0cecb7f00ed 0xeb419c41a1830e))) (q (q (w 0x6d60ad83ac8357 0x6de296852b0969 0x25c20dcc46d1219 0x26ca0dfc9150a5e) (w 0x7164b98961121a 0x31642b9813d0915 0x374209ec4c308ba 0x2e244e341d38a0a)) (q (w 0x259c2ed896483b7 0x15dc4d041dd92b6 0x142c09f8d6c83bf 0xe0c07f834b0782) (w 0x8c6c0886683cf 0x1642010c0250042 0x8e2bb85f90366 0x52c0b080eb0a89))))) (q (q (q (q (w 0x1dc441a89ff105a 0x45c0564025905e 0x16fc1db8d6d1486 0x2e41f8876d028a) (w 0x4c405787dd06ee 0x5e401e807f021e 0x22427f8467012a 0x10ac017403d8136)) (q (w 0x5e00b8338805f 0x25ca012c57d0049 0x26cc4b089b103aa 0x2b6295817c80ff) (w 0x2fe05f81ad0529 0x247a087c27703a1 0xf8208bc9610236 0x2b4053411b842e))) (q (q (w 0x11d41bc83690362 0x3abc1bc40a788e6 0xccc19883c307a2 0x70c06b81aa815b) (w 0x2b415282a7038e 0x2b6239847504fa 0x25ba098c46711d9 0x15a20a2c1691bb2)) (q (w 0x195450482271632 0x134422e80bd0cba 0x52e352862b0b7e 0x9ec07f828d14e5) (w 0x3aac12d8389138e 0x2acc1898add031e 0x20bc23c866b105e 0x5144a440ff8cea)))) (q (q (q (w 0xa4c5818688828b 0x15e402780be82c3 0x2fe33186610af6 0x2fc56e802101fd) (w 0x29fc56f8ab30626 0x54205fc66f105e 0x21c0a780cd021e 0x2fc00440ff8112)) (q (w 0x195205fc0ff028a 0x17a207fc45d0b7e 0x1434590414589ca 0xa244bb417d8c0a) (w 0x5ec1da8070831f 0x14e45f841ab817a 0x84147818e835b 0x19b44178add15be))) (q (q (w 0x136403540098012 0x18ac0bd826f0cba 0x8600d80e50b82 0x182c341821d0b21) (w 0x3b422b814081cb 0x13f4057816081db 0x103a0a0c487091a 0x30dc0588b4306fa)) (q (w 0x11fc2588077011a 0x2ec18180af0282 0x163c1bb809903a2 0x2c60438591035e) (w 0x20a035c06b00f9 0x1fb43ab86f90162 0x53c066810f017e 0x2404980870a92)))))) (q (q (q (q (q (w 0x211403981d080fb 0x240a7808700fa 0x11046ef825a8013 0x14ec25b857080e7) (w 0x1f60c186b108ba 0x1040e48d390b49 0x12bc0fd403f807e 0xe8c01f40838052)) (q (w 0x282401d8e8a807f 0x290428e801f0a7a 0x1a9c22e84d10056 0x114497401f830a) (w 0x26144c0895912fa 0x9e23680268057 0x32022cf9d12e5 0x7345c782a901ae))) (q (q (w 0x14d40708c4a801b 0x2c60ae8014810f 0x2ee5a586df0d01 0x2040078a191da9) (w 0x14e4257823d094a 0x7d403b40bf8d52 0xa1c00440d78116 0x43e15d800881c3)) (q (w 0x2f3c2ff84fd020d 0x5061658008820f 0x21410a80b30021 0x602008c4670a12) (w 0xba042c0090986 0xe3c2ce849f0c42 0x35fc19981cd0472 0x11c423789f703d6)))) (q (q (q (w 0x1dc44ff89dd15de 0x19c44178835105a 0x22017c27d01b6 0x39418b40b3856e) (w 0x6d44b0415d81c2 0x1fe56e8a9700fe 0x13942f483911275 0xb9c3b8857f08ea)) (q (w 0x5864008add05ca 0x4bc0c1c9011ffd 0x288c1bb8487095e 0x58403f82cd0e6a) (w 0x57418282910e62 0x2acc4ee8a970d06 0x140c286850f15ba 0x2c84417882d09fa))) (q (q (w 0x5a405981410cda 0x2407083471712 0x4bc6b78e4880ff 0x25c42938bde825f) (w 0x1a220b0c5870286 0xb340044185860e 0x5c41ad8028831f 0x44418c826d01f6)) (q (w 0x2412586a70a72 0x156c325814281f7 0xd8422e848707de 0xc643538101044e) (w 0x19e004824b00ce 0x19c19e8a0906b5 0x1f5c4d8406788ba 0x3ee25780fa8203))))) (q (q (q (q (w 0x9f407d8dab1351 0x5a408082b712c6 0x2403f89b912ea 0x20bc55980ba8203) (w 0x50e0b480bb8ce2 0xd6401441718202 0x1a9c22e807d147a 0x25bc0cd896c80fb)) (q (w 0x256a0d8c977035f 0x48a0dac95d1672 0x263479481a90666 0x11d44d089331da2) (w 0x6d413e81db08ce 0x288c4ee807d0362 0x20bc56e8a97056e 0x504416883513fe))) (q (q (w 0x9203ec0091712 0x255c4bb896f1966 0x42012c82d15de 0x244c4ae892b19e6) (w 0x207c2db802504fa 0x2a5c0c7807d2002 0x20bc4168add14fe 0x5c40a082b71712)) (q (w 0x19c400481690202 0xadc4768962804b 0x944ba899f08ce 0x9600481011712) (w 0x2acc4c1817f12e5 0x19b4590882f0a06 0x3632080c16900fb 0x48e00484c70642)))) (q (q (q (w 0x5c64c0802f122d 0x2cfc50483211a31 0x1aa0d8c6a508ba 0x58c1dc8a070256) (w 0x2a64252849519be 0x1ae3528539095e 0x25b2095c2b90011 0x1464ab897100a2)) (q (w 0x1446f9817112b1 0x2a5c0d8806b0256 0x20d456e8ab313fe 0x404091863b105e) (w 0x19b40b48b89004a 0x12545d282448247 0x1a946ff826b022a 0x456004845d0192))) (q (q (w 0x19e40d282f70155 0x2b740b489771446 0x3b720b8c0091566 0x11b43b8817104fa) (w 0x2e240b48115190e 0x94080810f0246 0x20d44ff882f1566 0x2c4a08ac82d13ba)) (q (w 0x14e46fc84a51d92 0x2408784c70d4a 0xac6f9805082e3 0x2acc54b811502e2) (w 0x2e240b4882f15ba 0x94080810f0246 0xc8462c402b8cda 0x1a9422e84c30496))))))) (q (q (q (q (q (q (w 0x380c01341158012 0x24544b88f9512da 0x27fc31d8977125a 0x9e4168aef106a) (w 0x25f406381f5007d 0x303c48b892f1302 0x200455986831be6 0x27fc54e8abd105e)) (q (w 0x9c4168aef106a 0x18ec14e811500d6 0x4042a38b8902d2 0x27fc0158123004a) (w 0x48c01580a5106a 0x3fe2013c66d004a 0x25ba015cb211be6 0x7ea00cc02b0032))) (q (q (w 0x62015c199096e 0x9c338882f1566 0x261200cc02502d2 0x5a400c89751212) (w 0x6fc4b94019804a 0xac094402592ae 0x20a013c5390d4a 0x5ba01fc6a501da)) (q (w 0xb4400440838a5a 0x26d45468982814b 0x3b673580450a06 0x19b44178ab3031e) (w 0x341d641158032 0x143c40f82650522 0x34f42ba8bcf04fa 0x26d448f896102fa)))) (q (q (q (w 0x11405981331362 0x2acc4ff89dd152e 0x20bc41a882d15ba 0x45608a80190cda) (w 0x26b44b38bdf1249 0x2c7c07640c5818a 0x1a72076c1150032 0x129401d839917de)) (q (w 0xbc4d685390736 0x25e44b389250aea 0x20d44ff86a91376 0x644178add152e) (w 0x2407684c3059a 0x1a0c287815c805f 0x25d43aa8575179e 0x20bc56e8a971566))) (q (q (w 0xee00c817d0cda 0x20bc08acadd020d 0x20bc26181148247 0x3b4059866d005e) (w 0x34c05780a8822b 0x15e41d8829b0782 0xeb460a89c7034a 0x96c148818d0f1e)) (q (w 0x13f428782f7010a 0x17fc5e7827d0d06 0x34f408a892112c6 0xb34017817d0076) (w 0x2cc1a38477078e 0x2b7454b8ab301da 0xbe004866d105e 0x63c0588a0700c5))))) (q (q (q (q (w 0x12bc54c80130102 0x259c13e8053135a 0x2435489bb12f2 0x257c1e181828027) (w 0xa44191873103ea 0x8cc287825b04ca 0x17fc5e78ac7083a 0x14e07089ff0f8a)) (q (w 0x1040a683e110b5 0x1bfc0b28c390612 0x994148872507e6 0x2f3c13e86830a1e) (w 0x24844b189930bfe 0xec69e818f00fe 0x2a5c017801302fa 0x2acc3e289dd15b2))) (q (q (w 0x20d4416883715ba 0x11dc2a3866d105e 0x6407680b3068e 0x39a4004401381c2) (w 0x25e40bf8988805f 0x3946a280fc80ff 0x1d542ba841d158e 0x38454b897512d6)) (q (w 0x2a654689168103 0x2612058c1230cd9 0x2040588115951a 0x27fc3e2854700fe) (w 0x143c2868add106a 0x2140c684c3078e 0x20bc5598e6b09fa 0x3b400c80130cda)))) (q (q (q (w 0x259c0d38a988103 0x2c64bc8989033e 0x19b44178ab300fd 0x5b4535407f8032) (w 0xa6c191892d015e 0x69417b825b0572 0x2b1c228868301ca 0x25b43aa8575083a)) (q (w 0x2a5c4ba896b122a 0x12bc08341238012 0x8cc24e8980820f 0x2acc2ff8a8d083a) (w 0x20d44ff87c5105e 0x2b74083882d15de 0x4544178ab30152 0x1fc0918d3d04b6))) (q (q (w 0x27fc3e280ed005e 0x2a5c41b8ad9106a 0x143c28684fd15ba 0x19b44178ab31cd6) (w 0x1fe04080190026 0x2f2c02883771b09 0x14607689750aea 0x342ba83ad138d)) (q (w 0x9f41328291130a 0x14469e80a9151a 0x2c42ff86831aee 0x143c040807f005e) (w 0x2a5c73584fd0a1a 0x2b7455989ff13ba 0x19b44178835105a 0x3600c801301da)))))) (q (q (q (q (q (w 0x268c4b385750261 0x6400689bb12f2 0x268421e806c8027 0x13f42848ff5133e) (w 0x1aa425b88a508a6 0x146336882f1566 0x2b7401980531235 0x267a019cab31a7a)) (q (w 0x14401989210022 0x27745778a971a7a 0x20b456e8a7f1566 0xec336882f106a) (w 0x63c059801302fa 0xd1c00c800d01da 0x263409b83f28023 0x77407b8265133e))) (q (q (w 0x114c2c783070a12 0x5f44528b891cf6 0x20b44ee88350f8a 0x2acc69e8add152e) (w 0xec0088671105e 0x340598013068e 0x268a008c18f0032 0x14247fc896f151a)) (q (w 0x19b44178ab31cd6 0x3600680190022 0x4602b8b4b1305 0x4e0b480b300f9) (w 0x26cc08b84e118e1 0x2d2c340802504fa 0x20b45598aef0292 0x128c00cc66f105e)))) (q (q (q (w 0x340b48013059a 0x4e08081430012 0x9629983c313ed 0x34358862b0355) (w 0x30a019c01308ba 0xdb41a2815f1632 0x52c5048071044e 0x80407f865d0572)) (q (w 0x18ac352818b017a 0x16fc009845d0066 0xd52009c009001a 0x1e2400c4033850a) (w 0x60200cc00d02d2 0x2425882250aca 0x99413e80248077 0x258408b891f134e))) (q (q (w 0x17fc5908b4b0a1e 0x3140008d3d02fa 0x27744178ab3008a 0x20dc56c882d15de) (w 0x21c02a40018cda 0xddc1d6877109ba 0x121c148818d04fa 0x143418b8085025e)) (q (w 0x84466484fd0a1e 0x4940b48e7b08a6 0x2bbc01d80010986 0x20b456e8ab313ba) (w 0xb341a3866d105e 0x38400680130166 0x80405d40018012 0x9f44b7402582d2))))) (q (q (q (q (w 0x14244ae81df138e 0x2acc012900108a6 0x2cc000866f105e 0x4b44d14001801a) (w 0x11b40a9402592de 0x25ac4b8892d1a8a 0x8042a382b9078e 0x20d43e2800d0202)) (q (w 0x2acc76c8add1992 0x40b4866d105e 0xc201dc0090026 0x1cc13281f508da) (w 0xc14054892f1302 0x303c15c803b1be6 0x4041008e7b0272 0x1f14590850d001a))) (q (q (w 0x33244168aef106a 0x20bc5598ed915ba 0x4c00081690cda 0xc600482bb0012) (w 0x2f540d186151845 0x303c0c081d90376 0x39ac70c8ed909fa 0x130c4178ab31002)) (q (w 0x171c16880190cda 0x5a400680130002 0x2aa00cc0090062 0x303c56e8bad034a) (w 0x19b473d882f05ee 0xc400980010032 0x21ec01240198012 0x2c846bb85091ff2)))) (q (q (q (w 0x5a400980011cf6 0x25ba000c0190062 0x25da009c96d1bee 0x3ab40ae4019975a) (w 0x1a0c09c89770aee 0x960b48cc908a6 0xbf44be819b12fd 0x2acc3418c0f035e)) (q (w 0xc6547816915ba 0x24dc4d981591219 0x5a466480fb025e 0x25840dc89a68077) (w 0x65c49d40459366 0x14607089951246 0x348c3e1855f1d15 0x32fa029c6a70c56))) (q (q (w 0x3ac3b8834901be 0x14c19282a702ae 0x5940288c8b0342 0x114166812f04fa) (w 0x2cc37f87290076 0xbdc12d8291056a 0x33240128683060a 0x2b7455989dd15b2)) (q (w 0x13f428785030a1a 0x2c84417882d106e 0x11dc1a381690cda 0x24000800d0282) (w 0x11628781848077 0xa5a029c3250329 0xeb40e2405589ca 0x34f44e482910352))))))))) (q (q (q (q (q (q (q (w 0x25cc49b89b30166 0x2b7455989b51106 0x4e441785030a1a 0x5a473d866d1642) (w 0x24d202bc1410076 0x11d41d5406d9b56 0x322c0368bad121a 0x1bfc394816500a2)) (q (w 0x4bc14882b504fa 0x13f428683050166 0x39ec59080250272 0x151c0a08477068e) (w 0x2b6441689dd1566 0x20bc56e8cc9106e 0x15c05f818f0ce2 0x401d8169001a))) (q (q (w 0x9f40d48520804b 0x24cc4ae8bad01ca 0x2acc0ef89a110f6 0x143c284850d15ba) (w 0x19b45908013105e 0xda009c00102d2 0x49c0078015077e 0x14e42c3818f0456)) (q (w 0x240bd82b70c56 0x50415b8012801f 0x56a009c009004a 0xc3c0b080fd064a) (w 0x37cc34189150032 0x2774577812f1cd2 0x143c2868add1566 0x2c84417882d09fa)))) (q (q (q (w 0x1a9400d80210cda 0x18ac00981690202 0x24070800d03da 0x4c0008030801b) (w 0x2452006c00d0043 0x27c051811915b6 0xdf41d6834b06aa 0x22a40d281a90522)) (q (w 0x25b44968019061e 0x2c84286850f12d6 0x303c17b8add1992 0x19b44178ab30d06) (w 0x2400981690002 0xeb4019834a804b 0x2eb445481a906fa 0xc144be892f0522))) (q (q (w 0x1a0c60780251be6 0x143456e8ab31992 0x19b4590882f0a1e 0x6000801302d2) (w 0x2012c62b0559 0x271a006c021001a 0x3f40c98191028a 0x25ac00c8dfb0aee)) (q (w 0x143473d8c0f0272 0x7b44008add1642 0x2acc76c80210002 0x4c006866d105e) (w 0x85200cc0e102d2 0x3bac2bb80fd00aa 0x7b400c8df3060a 0x14340008ab31002))))) (q (q (q (q (w 0x4e4607882f105a 0x39ec3368b210042 0x3840b48013001a 0x3614d80088003) (w 0x22009c2990011 0x32c00440198192 0xc66fc80088043 0x22019c1bd0011)) (q (w 0xd7400440379c52 0x14612580088077 0x2202ac0790011 0x37fc004405780c6) (w 0x260a3800880c7 0x59a036c0010131 0x13f473b40718002 0x2740878063016e))) (q (q (w 0x36846f940798002 0x3617b800c80fb 0x1be41c687d509e5 0x81c07c407f99e2) (w 0x1fc1d681a9000a 0x20c19c878f1496 0x149c0a0809d0396 0x185431086230d3a)) (q (w 0x1d4049857d029e 0x2440e884930d4e 0x1dc23b80b301ba 0xf1c04d8503031e) (w 0x40368065016a 0x20040638176800b 0x20c23a84730662 0x2e645ca8a030fee)))) (q (q (q (w 0x140a0809d0396 0x1d4049857d029e 0x2cc06e809103a2 0x404d818f00ee) (w 0x33cc38280ac800b 0x1fb43a087630f3e 0x140c34087ab108a 0x50404e806d0082)) (q (w 0x18ec04d8005011a 0x1d4049857d029e 0x37404881d1068e 0x40c780770166) (w 0x544044400581f6 0x2cc06e800500cb 0x1d4049857d029e 0xb5c02640058002))) (q (q (w 0x1d4049857d0166 0x14001808b08da 0x2c01c407f8002 0x1f540d981a914ae) (w 0x53c06e86f90dba 0x26c281808b08da 0x1fc04e80b30002 0x1403a80930afa)) (q (w 0x37409a400b8002 0x24c03a8069011a 0x24403b80db08da 0x14045800b0166) (w 0x374678407f8002 0x234261806706ee 0x1fc04e804906be 0x15f40a7818f00ee)))))) (q (q (q (q (q (w 0x22c23680750126 0x2c0598091000a 0x367c0f540498002 0x404881d101ba) (w 0x1dc04e80db0396 0x1424021801f00d2 0x2cc04880490112 0x14045846d0016)) (q (w 0x1d4049857d029e 0x1c1c07340058002 0x1ae4025833903e6 0x1e45d68077062a) (w 0x1fb4249812b013a 0x1cac3b588450e1e 0x31c42586d1107e 0x140c3408847100a))) (q (q (w 0x53c03a80930136 0x2540e882fd053a 0x2e000806d000a 0x47c0908623019d) (w 0x295c1d783f9042a 0x22c001803908da 0x1cac2be81d10016 0x211c40280c7107e)) (q (w 0x24c04d85030d02 0x1b4000814f00ea 0x81c10280a68017 0x36b4176811d0406) (w 0x37407182fd064e 0x1cac3b5857d03a2 0x211c40280c7107e 0x24403a85030d02)))) (q (q (q (w 0x404d800100da 0x2c049814f012a 0xc8a005c001000a 0x17c05087af0c46) (w 0x5e4079804f043e 0x2542be863b00ee 0x21243af88450f7a 0x1a044238805018e)) (q (w 0x25c23380930a06 0x26c002800b0112 0x4036814f00ea 0x7e00081d1021e) (w 0xea431181cf0b4d 0xfe41bc8795079e 0x21143fc87e50182 0x21243af883f0e56))) (q (q (w 0x1a044238805018e 0xa0413f84670a06 0xe6036857d02a2 0x2eb479480171159) (w 0x18ec24980390a5a 0x1fe43f6883f012a 0x211c40280c7108a 0x119c04985030d02)) (q (w 0x140058089012e 0x2440a780750136 0x5e000806d003e 0xd5c5b683d71c11) (w 0x7c04880170116 0x2c0448467012e 0x1ef4402875f018e 0x1a0442288471092))))) (q (q (q (q (w 0x24c2be814f0c76 0x1b404d850300ea 0x67404d400b8002 0xa200bc0010006) (w 0xd4074803304c6 0x1400c80ef02e2 0x14e425780510222 0x16200fc00b0d4a)) (q (w 0xfc048806b1402 0x2a64068801f004e 0x25403a80930afa 0x400581d1000a) (w 0x35040158070803f 0x119c284883f01c6 0x53c00f80890d06 0x14e403a80930afa))) (q (q (w 0x2c35281d105fa 0x7e0008005012a 0xbf434484fd005d 0x43c07181d1107e) (w 0x1d4049857d029e 0x11b40058005012a 0x9e000801f0116 0x2c35280050279)) (q (w 0xa141be83aa8053 0x2b746a38bad1152 0x274014808d0412 0x13f4287850d0256) (w 0x53c04980750c76 0x7c045846d0a8e 0x744005802700ee 0x5cc09d40298002)))) (q (q (q (w 0x123408280af023a 0x2341bb83430986 0x88c10488a91c06 0xa14063812b013a) (w 0x1be4402821501b2 0x212c55987ed0ff2 0x1a244228847107e 0x18ec0e882fd0052)) (q (w 0x1d4049857d029e 0x2c2a38005012a 0x1dc00f808b08da 0x742005c001004e) (w 0x9c03b80db000e 0x22c2368005012a 0x1d4049857d003e 0x1e000800b0122))) (q (q (w 0x2d34701828503cd 0x88c39582151152 0x20fc3f687f90df2 0xbf43448845108e) (w 0x1b4284846d0afa 0x24c0a7809d03a2 0x4044809500ea 0x14045812b0017)) (q (w 0x9e0008007003e 0x222014c00100c9 0x1ba015c0011bba 0x276c523813f0706) (w 0x1f241eb847b00b6 0xac42287bd0ec6 0x24406d80290502 0x2c0528077004e))))))) (q (q (q (q (q (q (w 0x53c00380890a12 0x25403a80930afa 0x7c045846d000a 0xc2002c00100da) (w 0x43c06e8061030e 0x4428188450fda 0x53c049818f0136 0x1232003c001019a)) (q (w 0x17047df8057045a 0x140a5862b0032 0x147c7f6400b898e 0x14e40318031094a) (w 0xdf42354019898e 0x6cc3b78845049a 0x70c36e86f919e2 0x64045815508da))) (q (q (w 0x374193800b013a 0x52c087808d0122 0x140e882fd000e 0x3340a7818f012a) (w 0x6da003c00100da 0x212c5dc870f0da2 0x2342818179108a 0x128c04d8011013a)) (q (w 0x1424980250036 0xbf414e814f00ee 0x74400380b3012a 0x140c00b400b8002) (w 0x13e2008c0010136 0x123c69c84fd081a 0x4240b980af0142 0x4fa00cc06d0216)))) (q (q (q (w 0x143c0eb84f50652 0x6406a834b0756 0x2d0c0d483770782 0x10453785911152) (w 0x2740c58223011a 0x1d7c06c80110036 0x1d043cf88050e56 0x212442587ed0e1e)) (q (w 0x5fc4228847107e 0x53c0498077000a 0x2cc04a81d1019a 0x2c045846d000e) (w 0x78a005c00100da 0x24403b808b0006 0x105c24740038002 0x6941bb80370076))) (q (q (w 0x24c31585911152 0x33400286a7029e 0x1545b080118002 0x66000809b029e) (w 0x840c4801306c1 0x1a240d2800c8027 0x27e43a3884703ee 0x348c00980110fe6)) (q (w 0x7046f481e50486 0x23402080191aae 0x26c28180030b52 0x1a9c066814f0c56) (w 0x140a0809d01ba 0x400380770016 0x174029804c801b 0x3e007808b08da))))) (q (q (q (q (w 0x140a080dd001a 0x244066800700ee 0x742006c0010016 0x1dc009c09b1d26) (w 0x1c00680950122 0x15a00cc0010016 0x12bc54c85871e06 0xc9c02e808b035a)) (q (w 0x25400c81d101ba 0x18ac0038077001a 0x2c04880cd000a 0x5d41d5400d8002) (w 0xdf4084810d01a6 0x16444548b43015e 0x24c3f6870f0022 0x10404d8091029e))) (q (q (w 0x37400185a9011a 0x1c03b80cd0016 0x140068fbf013a 0x53c04d8b5d0002) (w 0x33406e800f0002 0x244002800d1f7e 0x400380770016 0x400980948007)) (q (w 0x161c0b18014801f 0xc9c02e808b1532 0x25400781d101ba 0x2c048800d0006) (w 0x1c03b862b019a 0x5fa001c001000a 0x3340e880dd1b66 0x2c5c07840078002)))) (q (q (q (w 0x290c01e852700f6 0x2c4408983b700ee 0x1409585bf0006 0x5a005c0010166) (w 0x21243af818b021e 0xc04485090d02 0x4002812b012a 0x160b480b30016)) (q (w 0x142434088d11089 0x5a400280b90112 0x542002c0010006 0xc04480cd01ba) (w 0xe000800502d2 0x160018001011d 0x38cc0d4847502d5 0x20040e88bad008a))) (q (q (w 0x2e643fb8add1566 0x15f401680b30122 0x27403a80930c2e 0xc00280010282) (w 0x3630b80928017 0x1404480b90039 0x3460c400f8002 0x2742ff809503a2)) (q (w 0x400580750256 0x6441b4400d800a 0x1dac511841d05da 0x3bdc3f687f90f8a) (w 0x3d44228847107e 0x2a3417e83271b5a 0x25403a81d101ba 0x17fc00680910016)))))) (q (q (q (q (q (w 0x2e000800500da 0x4049400d8b32 0x130c1b2808a8023 0x40b480cd035a) (w 0x11b426240138016 0x24406680bf0116 0x40e880770166 0xc8c009800b0006)) (q (w 0x74406e8d3d00e6 0x13f428780b3031e 0x18647f08b310136 0x1403680110c36) (w 0xbac00440138002 0x260058003035a 0x11b437c80b301b9 0x5600080cd0116))) (q (q (w 0x82c08181d30235 0x2fc5a1809b0896 0xc40048077011a 0x2eb44548377002a) (w 0x186c30c8615019a 0x1f1442287ed068e 0x4c424875f108e 0x34002816900da)) (q (w 0x2c00180010022 0xddc023809a801b 0x140668009035a 0x742004c00b0002) (w 0x40068095151a 0x100c1324013800a 0x97c5fc83431b26 0x1dc04e80d90046)))) (q (q (q (w 0x744003810f0256 0x3404a861b0c32 0x211c3e2808b08da 0x1fb4454884b0da2) (w 0x18540048013108a 0x440b4800500da 0xc403b40158002 0x2c9c3af837717c6)) (q (w 0x33461885031092 0x5e00880050002 0x7ec61e81e10419 0x8441e08dad0122) (w 0x6345d686fd034a 0xdf402b87ed090e 0xef44228377070e 0x7442528a8d00fa))) (q (q (w 0x5c04d84af0a72 0x4005808d019a 0x14008806d02d2 0x43c06b80ce802f) (w 0x18640e88007050a 0x11b400680950c36 0x1400880010116 0x2eb4454819306fa)) (q (w 0x21143f687c90df2 0x5c045846d0026 0x2540668015011a 0x5a40088001001a) (w 0x1dc2968dea801b 0x80458880cf0136 0x14240e880dd050a 0x1864000800b0112))))) (q (q (q (q (w 0x234424875f0c36 0x64c59383831a9a 0x1fb45d680cd02a2 0x2242848453108a) (w 0x40b48005001a 0x6cc04e40138022 0x374142812b03ce 0x1b4000819303a2)) (q (w 0x186c0a880130116 0x2eb45a6883f0e56 0x2c9c22988450fda 0x3404480cd0a12) (w 0x4400281690002 0x379c31b8008801b 0x14b411840098016 0x4e008806d000a))) (q (q (w 0xebc00982010135 0x33441f846703a2 0x2242848453001a 0x2c03680010012) (w 0x252004c1690022 0x3c04d80bf002e 0x334004808d04c2 0x40058003001a)) (q (w 0x272001c169000a 0x2cc04a8c190256 0x5a400081d1001a 0x35c0504005800a) (w 0x200c28787c7031e 0x1be43d58771012a 0x74400280dd000e 0xc045846d001a)))) (w 0x1b40088001019a 0x2d2 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.sepC 7 (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  intro h44 h45 h50 h52 h58 h59 h61 h62 h63 h64 h92 h114 h125 h127
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u28 := (R u92 Z1375 92)
  have u109 := (R u45 Z2276 45)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u126 := (R u127 (R u125 (R u121 Z3132 121) 125) 127)
  have u117 := (R u127 (R u125 (R u121 Z3142 121) 125) 127)
  have u93 := (R u127 (R u125 (R u121 Z3144 121) 125) 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2475980 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3803,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1004,(R u6 Z1912 6),(R u50 Z2765 50)⟩,⟨⟨(R u71 Z312 71),Z3920,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u57 Z1232 57),(R Z2142 u58 58),(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z529,Z4004,Z529,Z529⟩,Z1487,(R u45 Z2331 45),Z3417⟩,⟨⟨Z772,Z4092,Z772,Z772⟩,(R u50 Z1699 50),(R u57 Z2503 57),Z3616⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3835,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u6 Z1077 6),(R u7 Z1968 7),Z2818⟩,⟨⟨(R u1 Z379 1),Z3944,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1339,Z2201,(R u127 Z3296 127)⟩,⟨⟨(R u45 Z599 45),Z4026,(R u45 Z599 45),(R u45 Z599 45)⟩,(R (R Z1531 u93 93) u126 126),Z2368,Z3463⟩,⟨⟨(R u65 Z830 65),(R Z4118 u117 117),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1752,(R Z2617 u52 52),Z3656⟩⟩,⟨⟨⟨Z161,Z3874,Z161,Z161⟩,(R u7 Z1130 7),Z2017,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z442,Z3960,Z442,Z442⟩,(R u92 Z1407 92),Z2259,Z3325⟩,⟨⟨(R u70 Z677 70),Z4048,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u127 Z1578 127),(R u127 Z2425 127),Z3510⟩,⟨⟨Z898,(R Z4159 u117 117),Z898,Z898⟩,Z1794,Z2680,Z3713⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3904,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1184,Z2060,(R u57 Z2926 57)⟩,⟨⟨Z493,Z3984,Z493,Z493⟩,(R u92 Z1423 92),(R u45 Z2277 45),Z3375⟩,⟨⟨(R u71 Z721 71),Z4069,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1637,Z2469,Z3574⟩,⟨Z939,Z1831,Z2716,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3818,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1025 u5 5),(R u6 Z1924 6),(R u62 (R u50 Z2770 50) 62)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3928,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1274,(R Z2165 u105 105),(R u62 (R (R Z3183 u58 58) u61 61) 62)⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z4008,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,Z1492,(R u62 (R u45 Z2335 45) 62),Z3427⟩,⟨⟨Z787,Z4098,Z787,Z787⟩,(R u50 Z1707 50),(R u50 Z2548 50),Z3627⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3841,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u70 Z1102 70),(R u7 Z1977 7),(R Z2832 u63 63)⟩,⟨⟨Z391,Z3948,Z391,Z391⟩,(R (R Z1346 u28 28) u59 59),(R (R Z2220 u105 105) u123 123),(R u127 Z3300 127)⟩,⟨⟨(R u6 Z638 6),Z4032,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1536,(R u45 Z2383 45),Z3472⟩,⟨⟨(R u50 Z849 50),Z4126,(R u50 Z849 50),(R u50 Z849 50)⟩,Z1768,Z2626,Z3670⟩⟩,⟨⟨⟨Z188,Z3878,Z188,Z188⟩,(R u71 Z1153 71),Z2025,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z463,Z3968,Z463,Z463⟩,(R u92 Z1411 92),Z2263,Z3331⟩,⟨⟨(R u7 Z691 7),Z4052,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1595,Z2439,Z3517⟩,⟨Z905,Z1800,Z2690,Z3719⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3908,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1198,(R u57 Z2072 57),Z3052⟩,⟨⟨Z504,(R Z3988 u93 93),Z504,Z504⟩,Z1434,(R u45 Z2285 45),Z3382⟩,⟨⟨Z739,Z4074,Z739,Z739⟩,(R u1 Z1649 1),Z2482,Z3579⟩,⟨Z948,Z1848,(R Z2725 u61 61),Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3825,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1057,(R u70 Z1946 70),(R (R (R Z2804 u114 114) u117 117) u126 126)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3932,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R (R Z1291 u28 28) u58 58),(R Z2169 u122 122),(R u127 (R u125 Z3241 125) 127)⟩,⟨⟨(R u92 Z559 92),Z4016,(R u92 Z559 92),(R u92 Z559 92)⟩,(R u62 Z1497 62),Z2340,Z3436⟩,⟨⟨(R u1 Z798 1),Z4105,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1730,(R (R (R u50 Z2563 50) u52 52) u58 58),Z3639⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3860,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1113 7),(R u71 Z1993 71),(R u127 Z2840 127)⟩,⟨⟨Z424,(R Z3952 u93 93),Z424,Z424⟩,(R u92 Z1356 92),Z2251,Z3310⟩,⟨⟨(R u6 Z647 6),Z4036,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1545,Z2389,Z3491⟩,⟨⟨Z856,Z4141,Z856,Z856⟩,Z1775,(R (R Z2641 u113 113) u123 123),Z3690⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3896,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1163,Z2035,Z2892⟩,⟨⟨Z474,Z3972,Z474,Z474⟩,(R u92 Z1415 92),Z2267,Z3339⟩,⟨⟨(R u7 Z700 7),(R Z4058 u117 117),(R u7 Z700 7),(R u7 Z700 7)⟩,(R (R Z1612 u28 28) u64 64),(R Z2459 u64 64),Z3546⟩,⟨Z919,(R (R Z1820 u44 44) u52 52),(R Z2696 u114 114),Z3733⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z3912 u93 93),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1210,(R u57 Z2080 57),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z516,Z3992,Z516,Z516⟩,(R Z1452 u61 61),(R u45 Z2294 45),Z3388⟩,⟨⟨Z749,(R Z4080 u93 93),Z749,Z749⟩,Z1661,Z2486,Z3596⟩,⟨Z954,Z1852,Z2756,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3829,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u6 Z1071 6),Z1958,Z2809⟩,⟨⟨Z368,Z3940,Z368,Z368⟩,(R u92 Z1307 92),(R Z2192 u44 44),(R u127 (R u125 Z3253 125) 127)⟩,⟨⟨Z581,Z4020,Z581,Z581⟩,Z1518,(R u62 Z2345 62),Z3446⟩,⟨⟨(R u1 Z808 1),Z4110,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1746,Z2594,Z3651⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3864,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1124 7),(R u71 Z2004 71),(R Z2855 u117 117)⟩,⟨⟨Z433,Z3956,Z433,Z433⟩,(R u92 Z1403 92),Z2255,Z3320⟩,⟨⟨(R u6 Z653 6),Z4042,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1566,(R u127 Z2414 127),Z3501⟩,⟨⟨Z866,(R Z4153 u117 117),Z866,Z866⟩,Z1783,(R Z2645 u123 123),Z3707⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3900,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1174,Z2048,Z2908⟩,⟨⟨Z481,Z3980,Z481,Z481⟩,(R u92 Z1419 92),Z2272,Z3353⟩,⟨⟨(R u7 Z706 7),Z4064,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u92 Z1619 92),Z2464,Z3568⟩,⟨Z928,Z1826,Z2704,Z3756⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3916,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u57 Z1225 57),Z2126,(R u92 Z3097 92)⟩,⟨⟨Z524,Z3996,Z524,Z524⟩,Z1482,(R (R u45 Z2301 45) u61 61),Z3410⟩,⟨⟨Z758,(R Z4086 u93 93),Z758,Z758⟩,Z1694,(R u57 (R u50 Z2496 50) 57),Z3611⟩,⟨(R (R Z976 u28 28) u52 52),(R u45 Z1869 45),(R u50 Z2760 50),Z3787⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3805,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1013,(R u6 Z1918 6),(R u50 Z2766 50)⟩,⟨⟨(R u71 Z313 71),Z3923,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u57 Z1234 57),(R (R Z2143 u44 44) u58 58),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z532,(R Z4005 u117 117),Z532,Z532⟩,(R u62 Z1488 62),(R u62 (R u45 Z2332 45) 62),Z3420⟩,⟨⟨Z775,Z4094,Z775,Z775⟩,(R u50 Z1701 50),(R u57 Z2505 57),Z3617⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3837,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1079,(R u7 Z1971 7),Z2819⟩,⟨⟨(R u1 Z382 1),Z3945,(R u1 Z382 1),(R u1 Z382 1)⟩,(R Z1343 u28 28),Z2214,(R u127 Z3297 127)⟩,⟨⟨(R Z601 u5 5),(R Z4027 u117 117),(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1532 u93 93) u126 126),(R (R Z2379 u109 109) u126 126),Z3467⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4119,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1754,(R (R Z2618 u52 52) u59 59),Z3658⟩⟩,⟨⟨⟨Z162,Z3875,Z162,Z162⟩,(R u71 Z1142 71),Z2019,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z443,Z3963,Z443,Z443⟩,(R u92 Z1408 92),Z2260,Z3326⟩,⟨⟨(R u70 Z679 70),(R Z4049 u93 93),(R u70 Z679 70),(R u70 Z679 70)⟩,(R u127 Z1579 127),(R u127 Z2427 127),Z3512⟩,⟨⟨Z900,Z4162,Z900,Z900⟩,Z1795,Z2681,Z3715⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3905,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1186,Z2061,(R u57 Z2927 57)⟩,⟨⟨Z495,Z3985,Z495,Z495⟩,(R u92 Z1426 92),(R u45 Z2278 45),Z3376⟩,⟨⟨(R u71 Z729 71),Z4071,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1640,Z2470,Z3575⟩,⟨Z942,Z1839,(R Z2721 u61 61),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3821,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1027 u5 5),(R u6 Z1925 6),(R u62 (R u50 Z2771 50) 62)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z3929 u117 117),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1275,(R (R Z2166 u105 105) u122 122),(R (R u62 (R Z3184 u58 58) 62) u64 64)⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z4009,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,Z1493,(R u45 Z2336 45),Z3432⟩,⟨⟨Z789,Z4099,Z789,Z789⟩,(R u50 Z1710 50),(R u50 Z2551 50),Z3632⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3854,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u70 Z1103 70),(R u7 Z1978 7),(R u127 Z2837 127)⟩,⟨⟨(R u65 Z396 65),Z3949,(R u65 Z396 65),(R u65 Z396 65)⟩,(R (R Z1347 u28 28) u59 59),(R Z2221 u123 123),Z3307⟩,⟨⟨(R u6 Z641 6),Z4033,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1537,(R u45 Z2384 45),Z3486⟩,⟨⟨Z850,(R Z4127 u117 117),Z850,Z850⟩,Z1769,Z2627,Z3675⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3879,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u71 Z1155 71),Z2028,Z2886⟩,⟨⟨Z466,(R Z3969 u117 117),Z466,Z466⟩,(R u92 Z1412 92),Z2264,Z3333⟩,⟨⟨(R u7 Z694 7),Z4053,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1601,Z2444,Z3519⟩,⟨Z907,Z1803,Z2691,Z3721⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3909,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1202,(R u57 Z2074 57),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z507,Z3989,Z507,Z507⟩,Z1436,(R u45 Z2287 45),Z3384⟩,⟨⟨Z742,(R Z4077 u93 93),Z742,Z742⟩,(R u1 Z1653 1),Z2483,Z3589⟩,⟨Z950,Z1849,Z2753,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3826,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u6 Z1060 6),(R u70 Z1947 70),(R (R Z2805 u114 114) u126 126)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3933,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R (R Z1292 u28 28) u58 58),Z2170,(R u127 Z3245 127)⟩,⟨⟨(R u92 Z563 92),Z4017,(R u92 Z563 92),(R u92 Z563 92)⟩,(R u62 Z1499 62),(R u62 Z2341 62),Z3437⟩,⟨⟨(R u1 Z800 1),Z4107,(R u1 Z800 1),(R u1 Z800 1)⟩,(R Z1742 u114 114),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3641⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3861,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1116 7),(R u71 Z1994 71),(R u127 Z2841 127)⟩,⟨⟨Z425,Z3953,Z425,Z425⟩,Z1365,Z2252,Z3317⟩,⟨⟨(R u6 Z648 6),Z4037,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1546,(R u45 Z2393 45),Z3495⟩,⟨⟨(R u50 Z858 50),(R Z4142 u117 117),(R u50 Z858 50),(R u50 Z858 50)⟩,Z1777,(R (R Z2642 u113 113) u123 123),Z3691⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3897,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1168,Z2042,Z2895⟩,⟨⟨Z477,Z3973,Z477,Z477⟩,(R u92 Z1416 92),Z2268,Z3341⟩,⟨⟨(R u7 Z701 7),Z4059,(R u7 Z701 7),(R u7 Z701 7)⟩,(R (R Z1613 u28 28) u64 64),(R (R Z2460 u44 44) u64 64),Z3563⟩,⟨Z921,(R (R Z1823 u44 44) u52 52),(R Z2697 u114 114),Z3735⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3913,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1214,(R u57 (R u45 Z2081 45) 57),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨Z519,Z3993,Z519,Z519⟩,(R Z1453 u61 61),(R (R u45 Z2297 45) u61 61),Z3390⟩,⟨⟨Z751,(R Z4082 u93 93),Z751,Z751⟩,(R u65 Z1670 65),Z2487,Z3602⟩,⟨Z963,(R u45 Z1854 45),Z2757,Z3783⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3830,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u6 Z1073 6),(R u7 Z1962 7),Z2810⟩,⟨⟨(R u1 Z370 1),Z3941,(R u1 Z370 1),(R u1 Z370 1)⟩,(R (R Z1320 u89 89) u122 122),(R (R Z2193 u44 44) u59 59),(R u127 Z3257 127)⟩,⟨⟨Z586,Z4021,Z586,Z586⟩,Z1519,(R u62 Z2346 62),Z3456⟩,⟨⟨(R u1 Z811 1),Z4113,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1748,Z2613,Z3652⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3866,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1126 7),Z2005,Z2859⟩,⟨⟨Z434,Z3957,Z434,Z434⟩,(R u92 Z1404 92),Z2256,Z3321⟩,⟨⟨Z656,(R Z4043 u117 117),Z656,Z656⟩,(R u127 Z1567 127),Z2415,Z3505⟩,⟨⟨Z873,Z4154,Z873,Z873⟩,Z1784,(R (R Z2646 u113 113) u123 123),Z3708⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3901,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1176,Z2051,Z2909⟩,⟨⟨Z484,Z3981,Z484,Z484⟩,(R u92 Z1420 92),Z2273,Z3355⟩,⟨⟨Z709,Z4065,Z709,Z709⟩,(R u92 Z1620 92),Z2465,Z3569⟩,⟨Z931,Z1828,Z2706,Z3758⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3917,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u57 Z1226 57),(R (R Z2138 u44 44) u58 58),(R u92 Z3098 92)⟩,⟨⟨Z526,Z3999,Z526,Z526⟩,Z1483,(R (R u45 Z2302 45) u61 61),Z3412⟩,⟨⟨Z760,(R Z4087 u93 93),Z760,Z760⟩,Z1695,(R u57 (R u50 Z2497 50) 57),Z3613⟩,⟨(R (R Z977 u28 28) u52 52),(R Z1875 u5 5),(R u62 Z2761 62),Z3789⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3806,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1019,(R u6 Z1920 6),(R u62 Z2767 62)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3924,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u57 Z1235 57),Z2158,(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64)⟩,⟨⟨(R Z548 u28 28),(R Z4006 u117 117),(R Z548 u28 28),(R Z548 u28 28)⟩,(R u62 Z1490 62),(R u45 Z2333 45),Z3424⟩,⟨⟨Z784,Z4096,Z784,Z784⟩,Z1704,(R u57 Z2506 57),Z3619⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3839,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u70 Z1091 70),(R u7 Z1974 7),(R Z2830 u63 63)⟩,⟨⟨(R u1 Z385 1),Z3946,(R u1 Z385 1),(R u1 Z385 1)⟩,(R (R Z1344 u28 28) u59 59),(R (R Z2217 u105 105) u123 123),(R u127 Z3298 127)⟩,⟨⟨(R (R (R Z630 u69 69) u93 93) u109 109),Z4028,(R (R (R Z630 u69 69) u93 93) u109 109),(R (R (R Z630 u69 69) u93 93) u109 109)⟩,Z1534,(R (R Z2380 u109 109) u126 126),Z3470⟩,⟨⟨Z845,Z4120,Z845,Z845⟩,Z1760,(R (R Z2619 u52 52) u59 59),Z3660⟩⟩,⟨⟨⟨Z163,Z3876,Z163,Z163⟩,(R u71 Z1144 71),Z2022,(R Z2883 u64 64)⟩,⟨⟨Z446,Z3964,Z446,Z446⟩,(R u92 Z1409 92),Z2261,Z3327⟩,⟨⟨Z686,Z4050,Z686,Z686⟩,(R Z1581 u93 93),(R Z2430 u109 109),Z3514⟩,⟨Z902,Z1798,Z2682,Z3716⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3906,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1187,(R u57 Z2067 57),(R u57 Z2928 57)⟩,⟨⟨Z496,Z3986,Z496,Z496⟩,Z1429,(R u45 Z2281 45),Z3378⟩,⟨⟨(R u71 Z730 71),(R Z4072 u117 117),(R u71 Z730 71),(R u71 Z730 71)⟩,(R u1 Z1644 1),Z2472,Z3577⟩,⟨Z945,Z1846,(R Z2722 u61 61),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3823,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1031,Z1926,(R (R (R Z2800 u114 114) u117 117) u126 126)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z3930 u117 117),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1277,(R (R Z2167 u105 105) u122 122),(R u127 (R u125 Z3239 125) 127)⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z4010,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,(R u62 Z1494 62),(R u62 (R u45 Z2337 45) 62),Z3433⟩,⟨⟨Z792,Z4102,Z792,Z792⟩,Z1715,(R u50 Z2560 50),Z3633⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3858,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1105,Z1979,Z2838⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3950,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R Z1348 u59 59),(R (R Z2222 u105 105) u123 123),Z3308⟩,⟨⟨(R u6 Z642 6),(R Z4034 u93 93),(R u6 Z642 6),(R u6 Z642 6)⟩,Z1539,(R u45 Z2386 45),Z3488⟩,⟨⟨(R u50 Z852 50),Z4128,(R u50 Z852 50),(R u50 Z852 50)⟩,Z1772,Z2630,Z3680⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3881,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u71 Z1156 71),Z2033,Z2890⟩,⟨⟨Z468,(R Z3970 u117 117),Z468,Z468⟩,(R u92 Z1413 92),Z2265,Z3335⟩,⟨⟨(R u7 Z695 7),Z4055,(R u7 Z695 7),(R u7 Z695 7)⟩,(R (R Z1609 u28 28) u64 64),(R (R Z2456 u44 44) u64 64),Z3531⟩,⟨Z913,Z1806,Z2692,Z3722⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3910,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1204,(R u57 (R u45 Z2076 45) 57),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z510,Z3990,Z510,Z510⟩,(R Z1450 u61 61),(R u45 Z2289 45),Z3385⟩,⟨⟨Z745,(R Z4078 u93 93),Z745,Z745⟩,(R u1 Z1658 1),Z2484,Z3591⟩,⟨Z951,Z1850,(R u50 Z2754 50),Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3827,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u6 Z1063 6),(R u70 Z1949 70),Z2806⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3934,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R (R Z1293 u28 28) u58 58),Z2185,(R u127 (R u125 Z3251 125) 127)⟩,⟨⟨Z575,(R Z4018 u93 93),Z575,Z575⟩,(R u62 Z1500 62),Z2342,Z3439⟩,⟨⟨(R u1 Z804 1),(R Z4108 u117 117),(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1744 u114 114),(R (R u50 Z2566 50) u58 58),Z3644⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3862,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1118 7),(R u71 Z2002 71),(R u127 Z2849 127)⟩,⟨⟨Z428,Z3954,Z428,Z428⟩,(R (R Z1374 u89 89) u123 123),Z2253,Z3318⟩,⟨⟨(R u6 Z650 6),Z4038,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1558 u63 63),(R u45 Z2395 45),Z3498⟩,⟨⟨(R u50 Z860 50),Z4143,(R u50 Z860 50),(R u50 Z860 50)⟩,Z1778,(R Z2643 u113 113),Z3692⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3898,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1170,Z2043,Z2906⟩,⟨⟨Z478,Z3974,Z478,Z478⟩,(R u92 Z1417 92),Z2269,Z3351⟩,⟨⟨(R u7 Z703 7),Z4060,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u92 Z1614 92),(R (R Z2461 u44 44) u64 64),Z3564⟩,⟨Z923,(R (R Z1824 u44 44) u52 52),(R Z2699 u114 114),Z3737⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3914,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u57 Z1220 57),(R u57 (R u45 Z2083 45) 57),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z521,Z3994,Z521,Z521⟩,(R Z1454 u61 61),(R (R u45 Z2299 45) u61 61),Z3403⟩,⟨⟨Z752,(R Z4084 u93 93),Z752,Z752⟩,(R (R Z1687 u105 105) u113 113),(R u57 (R u50 Z2490 50) 57),Z3609⟩,⟨(R (R Z973 u28 28) u52 52),(R u45 Z1860 45),(R u62 (R u50 Z2758 50) 62),Z3784⟩⟩⟩,⟨⟨⟨⟨Z35,Z3831,Z35,Z35⟩,(R u6 Z1074 6),(R u7 Z1965 7),Z2812⟩,⟨⟨(R u1 Z373 1),Z3942,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1322,(R (R Z2194 u44 44) u59 59),(R u127 (R Z3262 u123 123) 127)⟩,⟨⟨(R u45 Z590 45),Z4022,(R u45 Z590 45),(R u45 Z590 45)⟩,(R (R Z1529 u93 93) u126 126),(R u62 Z2348 62),Z3458⟩,⟨⟨Z814,Z4115,Z814,Z814⟩,Z1749,(R (R Z2615 u52 52) u59 59),Z3653⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3868,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1127 7),Z2011,Z2862⟩,⟨⟨Z437,Z3958,Z437,Z437⟩,(R u92 Z1405 92),Z2257,Z3322⟩,⟨⟨(R u70 Z670 70),Z4044,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u127 Z1569 127),(R u127 Z2416 127),Z3508⟩,⟨⟨Z876,Z4155,Z876,Z876⟩,Z1786,Z2678,Z3710⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3902,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1178,Z2054,Z2910⟩,⟨⟨Z486,Z3982,Z486,Z486⟩,(R u92 Z1421 92),Z2274,Z3372⟩,⟨⟨(R u71 Z717 71),Z4066,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u92 Z1624 92),Z2466,Z3570⟩,⟨Z933,Z1829,Z2712,Z3759⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3918,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u57 Z1229 57),(R (R Z2140 u44 44) u58 58),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z527,Z4000,Z527,Z527⟩,(R u62 Z1485 62),Z2329,Z3413⟩,⟨⟨Z761,Z4090,Z761,Z761⟩,(R u50 Z1696 50),(R u57 Z2499 57),Z3614⟩,⟨(R u92 Z982 92),(R (R (R Z1903 u69 69) u109 109) u117 117),(R u62 Z2762 62),Z3792⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3808,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1022,(R u6 Z1923 6),(R u62 Z2768 62)⟩,⟨⟨Z315,Z3927,Z315,Z315⟩,Z1269,(R (R Z2164 u105 105) u122 122),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z4007,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,(R u62 Z1491 62),(R u45 Z2334 45),Z3425⟩,⟨⟨Z786,(R Z4097 u117 117),Z786,Z786⟩,(R u50 Z1705 50),(R u50 Z2547 50),Z3620⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3840,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u70 Z1099 70),(R u7 Z1976 7),(R Z2831 u63 63)⟩,⟨⟨(R u1 Z386 1),Z3947,(R u1 Z386 1),(R u1 Z386 1)⟩,(R (R Z1345 u28 28) u59 59),(R (R Z2219 u105 105) u123 123),(R u127 Z3299 127)⟩,⟨⟨(R (R (R Z631 u69 69) u93 93) u109 109),Z4029,(R (R (R Z631 u69 69) u93 93) u109 109),(R (R (R Z631 u69 69) u93 93) u109 109)⟩,Z1535,Z2382,Z3471⟩,⟨⟨Z847,Z4124,Z847,Z847⟩,Z1763,(R Z2620 u59 59),Z3661⟩⟩,⟨⟨⟨Z164,Z3877,Z164,Z164⟩,(R u71 Z1146 71),Z2023,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z457,Z3967,Z457,Z457⟩,(R u92 Z1410 92),Z2262,Z3328⟩,⟨⟨(R u7 Z688 7),Z4051,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1587,Z2435,Z3515⟩,⟨Z903,Z1799,Z2683,Z3718⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3907,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1196,(R u57 (R u45 Z2070 45) 57),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z500,(R Z3987 u93 93),Z500,Z500⟩,Z1430,(R u45 Z2283 45),Z3380⟩,⟨⟨Z735,Z4073,Z735,Z735⟩,(R u1 Z1647 1),Z2473,Z3578⟩,⟨Z947,Z1847,(R Z2724 u61 61),Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3824,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R (R Z1055 u69 69) u93 93) u117 117),(R u70 Z1944 70),(R (R (R Z2801 u114 114) u117 117) u126 126)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3931,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1286,(R (R Z2168 u105 105) u122 122),(R u127 (R u125 Z3240 125) 127)⟩,⟨⟨(R u92 Z556 92),Z4015,(R u92 Z556 92),(R u92 Z556 92)⟩,(R u62 Z1496 62),(R u62 (R u45 Z2339 45) 62),Z3434⟩,⟨⟨(R u1 Z795 1),Z4103,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1721,(R (R (R u50 Z2562 50) u52 52) u58 58),Z3635⟩⟩,⟨⟨⟨Z88,Z3859,Z88,Z88⟩,Z1110,(R u71 Z1991 71),Z2839⟩,⟨⟨Z421,(R Z3951 u93 93),Z421,Z421⟩,(R u92 Z1354 92),Z2250,Z3309⟩,⟨⟨(R u6 Z644 6),Z4035,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1540,Z2387,Z3489⟩,⟨⟨(R u50 Z854 50),Z4129,(R u50 Z854 50),(R u50 Z854 50)⟩,Z1774,Z2639,Z3689⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3895,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1158,Z2034,Z2891⟩,⟨⟨Z469,Z3971,Z469,Z469⟩,(R u92 Z1414 92),Z2266,Z3337⟩,⟨⟨(R u7 Z697 7),Z4057,(R u7 Z697 7),(R u7 Z697 7)⟩,(R (R Z1610 u28 28) u64 64),(R (R Z2458 u44 44) u64 64),Z3545⟩,⟨Z916,Z1812,Z2693,Z3724⟩⟩,⟨⟨⟨(R u7 Z296 7),(R Z3911 u93 93),(R u7 Z296 7),(R u7 Z296 7)⟩,Z1207,(R u57 Z2078 57),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z513,Z3991,Z513,Z513⟩,(R Z1451 u61 61),(R u45 Z2291 45),Z3386⟩,⟨⟨Z746,(R Z4079 u93 93),Z746,Z746⟩,(R u1 Z1659 1),Z2485,Z3593⟩,⟨Z952,Z1851,(R u62 Z2755 62),Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3828,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u6 Z1069 6),(R u70 Z1951 70),Z2807⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3939,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R (R Z1295 u28 28) u58 58),(R (R Z2191 u44 44) u59 59),(R u127 (R u125 Z3252 125) 127)⟩,⟨⟨Z580,Z4019,Z580,Z580⟩,Z1502,(R u62 Z2343 62),Z3441⟩,⟨⟨(R u1 Z806 1),Z4109,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1745 u114 114),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3645⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3863,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1120 7),(R u71 Z2003 71),(R u127 Z2850 127)⟩,⟨⟨Z431,Z3955,Z431,Z431⟩,(R u92 Z1402 92),Z2254,Z3319⟩,⟨⟨(R u6 Z651 6),Z4040,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1560 u63 63),Z2413,Z3500⟩,⟨⟨(R u50 Z863 50),Z4144,(R u50 Z863 50),(R u50 Z863 50)⟩,Z1780,(R (R Z2644 u113 113) u123 123),Z3696⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3899,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1172,Z2045,Z2907⟩,⟨⟨Z480,Z3979,Z480,Z480⟩,(R u92 Z1418 92),Z2271,Z3352⟩,⟨⟨(R u7 Z704 7),(R Z4063 u93 93),(R u7 Z704 7),(R u7 Z704 7)⟩,(R u92 Z1618 92),Z2462,Z3566⟩,⟨Z924,(R (R Z1825 u44 44) u52 52),Z2701,Z3739⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3915,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u57 Z1223 57),Z2117,(R u92 Z3096 92)⟩,⟨⟨Z522,Z3995,Z522,Z522⟩,Z1481,(R (R u45 Z2300 45) u61 61),Z3408⟩,⟨⟨Z755,(R (R Z4085 u93 93) u117 117),Z755,Z755⟩,Z1693,(R u57 (R u50 Z2493 50) 57),Z3610⟩,⟨(R (R Z975 u28 28) u52 52),(R u45 Z1866 45),(R u50 Z2759 50),Z3786⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3833,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u6 Z1076 6),(R u7 Z1967 7),Z2813⟩,⟨⟨(R u1 Z376 1),Z3943,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1336,(R (R Z2195 u44 44) u59 59),(R u127 Z3295 127)⟩,⟨⟨(R u45 Z596 45),Z4024,(R u45 Z596 45),(R u45 Z596 45)⟩,(R (R Z1530 u93 93) u126 126),Z2366,Z3460⟩,⟨⟨(R u65 Z821 65),Z4117,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1751,(R (R Z2616 u52 52) u59 59),Z3654⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3873,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1129 7),Z2016,Z2869⟩,⟨⟨Z440,Z3959,Z440,Z440⟩,(R u92 Z1406 92),Z2258,Z3323⟩,⟨⟨(R u70 Z674 70),Z4045,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u127 Z1570 127),(R u127 Z2418 127),Z3509⟩,⟨⟨(R Z896 u114 114),(R Z4158 u117 117),(R Z896 u114 114),(R Z896 u114 114)⟩,Z1789,Z2679,Z3712⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3903,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1181,Z2059,Z2911⟩,⟨⟨Z490,Z3983,Z490,Z490⟩,(R u92 Z1422 92),Z2275,Z3373⟩,⟨⟨(R u71 Z720 71),Z4067,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u92 Z1626 92),Z2468,Z3572⟩,⟨Z937,Z1830,Z2713,Z3760⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3919,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u57 Z1231 57),(R (R Z2141 u44 44) u58 58),(R u62 Z3178 62)⟩,⟨⟨Z528,Z4003,Z528,Z528⟩,Z1486,(R u45 Z2330 45),Z3415⟩,⟨⟨Z763,Z4091,Z763,Z763⟩,Z1698,(R u57 Z2502 57),Z3615⟩,⟨Z1000,Z1905,(R u62 (R u50 Z2764 50) 62),Z3801⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
