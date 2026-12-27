import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s2443936 : Store4 := (node (node (node (node (node (lf 286739) (lf 1515577) (lf 1585320401457348640) (lf 3449251)) (node (lf 119307817394327) (lf 516155) (lf 8389501005) (lf 116560715481146)) (node (lf 2751766563) (lf 5167996997) (lf 1153060608667254972) (lf 2751766563)) (node (lf 12685025453) (lf 123709622493385) (lf 3408183) (lf 12685025453))) (node (node (lf 1679533) (lf 8120639529) (lf 7315677253) (lf 100065759117336)) (node (lf 4093878293) (lf 1441185969646010416) (lf 7449927727) (lf 138551887888456)) (node (lf 56628540153895) (lf 6375989323) (lf 3326211) (lf 56628540153895)) (node (lf 11745452199) (lf 12765570287955625001034) (lf 3457353) (lf 11745452199))) (node (node (lf 1220629) (lf 1531963) (lf 130857387475110) (lf 116559507521576)) (node (lf 6375596055) (lf 11953868503918762827842) (lf 9445818464107210014896) (lf 123159932829786)) (node (lf 10920724719606218145800) (lf 53331750395977) (lf 3244303) (lf 10920724719606218145800)) (node (lf 3557187619) (lf 53332555767837) (lf 3473761) (lf 3557187619))) (node (node (lf 954848893111279762) (lf 68723570860061) (lf 59930565173291) (lf 128654940913716)) (node (lf 6509830173) (lf 1477224663142137864) (lf 140754200363192) (lf 138554572243056)) (node (lf 58827831877675) (lf 1744981) (lf 3227941) (lf 58827831877675)) (node (lf 103916265447589) (lf 1826911) (lf 3309935) (lf 103916265447589)))) (node (node (node (lf 1597603) (lf 3825655849) (lf 123709890961617) (lf 3187075)) (node (lf 1269787) (lf 516127) (lf 139104396091597) (lf 126456320278586)) (node (lf 3557105701) (lf 6241755205) (lf 770110) (lf 3557105701)) (node (lf 15906349229) (lf 136903762026649) (lf 3359035) (lf 15906349229))) (node (node (lf 1433759) (lf 101717107974297) (lf 195720318304324) (lf 1245208)) (node (lf 12684861595) (lf 4765294659) (lf 132507192090799) (lf 126458065109076)) (node (lf 127004935774371) (lf 7449862223) (lf 3482023) (lf 127004935774371)) (node (lf 1450033) (lf 14967087323) (lf 3211601) (lf 1450033))) (node (node (lf 29139004497941) (lf 11584834534455803985946) (lf 136904835915977) (lf 126455112319016)) (node (lf 12819112095) (lf 112163609419970) (lf 9445818463007429755056) (lf 126458870415456)) (node (lf 92919941079177) (lf 12396716465226540220488) (lf 3195157) (lf 92919941079177)) (node (lf 3959840803) (lf 68725718556701) (lf 3391845) (lf 3959840803))) (node (node (lf 1252017190694215698) (lf 8389107757) (lf 13355938164705535475754) (lf 102266795671606)) (node (lf 88521290514584) (lf 8560262142083443769480) (lf 2072811) (lf 88521290514584)) (node (lf 837765199746654370) (lf 51132995510293) (lf 3195179) (lf 837765199746654370)) (node (lf 103366442524820) (lf 6376087631) (lf 3441009) (lf 103366442524820)))) (node (node (node (lf 13423018121) (lf 66524279136297) (lf 9445746397716005126304) (lf 3416479)) (node (lf 120407194820755) (lf 4228309039) (lf 7584211051) (lf 116561655005256)) (node (lf 99517413499043) (lf 13758980293) (lf 141304224686305) (lf 99517413499043)) (node (lf 4228243499) (lf 136903761928345) (lf 3350935) (lf 4228243499))) (node (node (lf 1812111379) (lf 136901614297241) (lf 1892455) (lf 128653061865496)) (node (lf 12684861589) (lf 13624729795) (lf 1080995317913600174) (lf 138552693194836)) (node (lf 127005338427555) (lf 13893198023) (lf 3178765) (lf 127005338427555)) (node (lf 62125695672361) (lf 68725987057755) (lf 3490133) (lf 62125695672361))) (node (node (lf 10182836931263069331474) (lf 1548349) (lf 136905372803241) (lf 138549740404776)) (node (lf 14966579351) (lf 127007486189767) (lf 203416228479026) (lf 128658296356966)) (node (lf 101716168335497) (lf 132506252353743) (lf 3408153) (lf 101716168335497)) (node (lf 33538661834773) (lf 121510733455565) (lf 3408231) (lf 33538661834773))) (node (node (lf 86871620378770) (lf 103916399665325) (lf 8389501035) (lf 119858981978166)) (node (lf 2885984291) (lf 58829979607107) (lf 1925307) (lf 2885984291)) (node (lf 3288703013) (lf 12544200348022960848916) (lf 3309873) (lf 3288703013)) (node (lf 11437260579666835947558) (lf 123710025195679) (lf 3391859) (lf 11437260579666835947558)))) (node (node (node (lf 630829) (lf 31339638497305) (lf 811075) (lf 3539325)) (node (lf 6241361947) (lf 105015844126878) (lf 7449960551) (lf 126457259802696)) (node (lf 1368103) (lf 8707854109071898132676) (lf 3187075) (lf 1368103)) (node (lf 7449600047) (lf 52233044189211) (lf 3547567) (lf 7449600047))) (node (node (lf 5570256915) (lf 136901614182553) (lf 130857454854342) (lf 98967321215016)) (node (lf 4228128799) (lf 5704818755) (lf 1657386792662171696) (lf 1917034)) (node (lf 1035923583082487970) (lf 16040845519) (lf 3293453) (lf 1035923583082487970)) (node (lf 97318457409704) (lf 51133398294557) (lf 3318163) (lf 97318457409704))) (node (node (lf 117108525703317) (lf 33539064504365) (lf 1080992019110232232) (lf 116560312827956)) (node (lf 2214846489) (lf 44535120437257) (lf 25233924152) (lf 131957099724906)) (node (lf 8560118005452542083208) (lf 5704933443) (lf 3195163) (lf 8560118005452542083208)) (node (lf 11363464596172608782356) (lf 123709890928797) (lf 3391851) (lf 11363464596172608782356))) (node (node (lf 18143619768329) (lf 139100905971869) (lf 7584194637) (lf 131953610063926)) (node (lf 11208532131) (lf 129206509461699) (lf 208915598770268) (lf 11208532131)) (node (lf 7315234853) (lf 990910679573102740) (lf 3473717) (lf 7315234853)) (node (lf 104465954168998) (lf 122610177917086) (lf 3252619) (lf 104465954168998))))) (node (node (node (node (lf 141841429446674) (lf 3825655861) (lf 1585320401457250336) (lf 3473785)) (node (lf 6789122479188201341064) (lf 4228309023) (lf 8389500973) (lf 1523770)) (node (lf 3557072931) (lf 7315497035) (lf 7449862207) (lf 3557072931)) (node (lf 15906250925) (lf 136904298930389) (lf 3424567) (lf 15906250925))) (node (node (lf 13691617436) (lf 8120639513) (lf 7315677221) (lf 102264782405656)) (node (lf 6241361941) (lf 1441185969646010400) (lf 110620845065368920025317422) (lf 1736788)) (node (lf 10846928735012546469922) (lf 7449731147) (lf 3350935) (lf 10846928735012546469922)) (node (lf 12819226791) (lf 12765570287955625000986) (lf 3195211) (lf 12819226791))) (node (node (lf 29138736029715) (lf 34638710399019) (lf 136905372803303) (lf 1376296)) (node (lf 6375858207) (lf 117111478853827) (lf 8892402629997261095088) (lf 126458467762266)) (node (lf 10920724719606218129416) (lf 62127843418185) (lf 3260687) (lf 10920724719606218129416)) (node (lf 3557187603) (lf 68725987057741) (lf 3490145) (lf 3557187603))) (node (node (lf 1237015) (lf 4094074925) (lf 61030076801099) (lf 131953475846196)) (node (lf 6509830169) (lf 114912455614661) (lf 140754200232120) (lf 138555109113976)) (node (lf 58827831861283) (lf 51132995625029) (lf 3227943) (lf 58827831861283)) (node (lf 103916265447573) (lf 6510338139) (lf 3342703) (lf 103916265447573)))) (node (node (node (lf 13020446866) (lf 3825655833) (lf 141302345474265) (lf 3219847)) (node (lf 50031738724379) (lf 4228341815) (lf 139104396091565) (lf 128655343566906)) (node (lf 3557138469) (lf 7315497029) (lf 7382745150) (lf 3557138469)) (node (lf 1433647) (lf 136904298930377) (lf 3391803) (lf 1433647))) (node (node (lf 1695903) (lf 136901614297269) (lf 195720318304292) (lf 119856968712216)) (node (lf 10805813397) (lf 5033730115) (lf 132507192058063) (lf 128657088397396)) (node (lf 100617059377319) (lf 14027448519) (lf 3514795) (lf 100617059377319)) (node (lf 3288719401) (lf 999920078253801626) (lf 3391829) (lf 3288719401))) (node (node (lf 46731190542357) (lf 11584825526706189451290) (lf 136904835915945) (lf 128654135607336)) (node (lf 10671579287) (lf 1468216364308684866) (lf 811091) (lf 128657893703776)) (node (lf 128104447402149) (lf 12396716473473078771788) (lf 3227925) (lf 128104447402149)) (node (lf 3959840787) (lf 105180088500219139439820828) (lf 3424613) (lf 3959840787))) (node (node (lf 100615582834835) (lf 8389107741) (lf 1071986469458493610) (lf 109963377180726)) (node (lf 123156108132508) (lf 8560262142083443753096) (lf 2072795) (lf 123156108132508)) (node (lf 3288703019) (lf 1531274456545771588) (lf 3309867) (lf 3288703019)) (node (lf 101167217803412) (lf 6376087583) (lf 3457393) (lf 101167217803412)))) (node (node (node (lf 13423149193) (lf 3825639465) (lf 9445746397715736690848) (lf 3441021)) (node (lf 837756402579759250) (lf 4228309023) (lf 7584211047) (lf 1638472)) (node (lf 99517413531813) (lf 14027432133) (lf 141303956250849) (lf 99517413531813)) (node (lf 7449468971) (lf 1008925627771322520) (lf 3408193) (lf 7449468971))) (node (node (lf 3422724115) (lf 101716973658265) (lf 1612349146651181126) (lf 131951596797976)) (node (lf 14832345237) (lf 1613893) (lf 1076488969238724782) (lf 1785946)) (node (lf 127005875298467) (lf 16040714443) (lf 3195149) (lf 127005875298467)) (node (lf 7583703085) (lf 53332555816989) (lf 3359067) (lf 7583703085))) (node (node (lf 10182981046451145187346) (lf 4094124085) (lf 132506789159081) (lf 100067638165556)) (node (lf 14966841503) (lf 127007486173379) (lf 3080313) (lf 131956831289446)) (node (lf 128104984289445) (lf 132506252353741) (lf 3424537) (lf 128104984289445)) (node (lf 29140480991253) (lf 121510733455517) (lf 3424615) (lf 29140480991253))) (node (node (lf 100065759912082) (lf 103916399665309) (lf 7315742797) (lf 123157516910646)) (node (lf 3422855203) (lf 12175256455500821782594) (lf 1794235) (lf 3422855203)) (node (lf 4094042157) (lf 1531274456545656852) (lf 3375413) (lf 4094042157)) (node (lf 11437260579666835947542) (lf 123160269373646) (lf 3424627) (lf 11437260579666835947542)))) (node (node (node (lf 147339658756124) (lf 66524279119913) (lf 811043) (lf 3383707)) (node (lf 2214830101) (lf 4228358193) (lf 7449960527) (lf 128656283091016)) (node (lf 30239321546787) (lf 5436465223) (lf 3195139) (lf 30239321546787)) (node (lf 11879702695) (lf 51133398278171) (lf 3195205) (lf 11879702695))) (node (node (lf 10134659219) (lf 833265998702641304) (lf 130857454854310) (lf 100066832859176)) (node (lf 6375612447) (lf 5167980613) (lf 1657386792527724592) (lf 1966192)) (node (lf 1384489) (lf 8781650092566125297862) (lf 3326221) (lf 1384489)) (node (lf 131953275027628) (lf 68725718605901) (lf 3342687) (lf 131953275027628))) (node (node (lf 117110136316053) (lf 33539064504349) (lf 1117020816129196200) (lf 1474612)) (node (lf 6509830175) (lf 1477224663142154308) (lf 25233924152) (lf 136355146301546)) (node (lf 8560118009301034123400) (lf 5704933395) (lf 3244315) (lf 8560118009301034123400)) (node (lf 11363446580124630417428) (lf 139103322218701) (lf 3457387) (lf 11363446580124630417428))) (node (node (lf 10330428900450345598984) (lf 1135011022429847708) (lf 7584194605) (lf 136351656640566)) (node (lf 11476983971) (lf 981897982156300482) (lf 208915598770236) (lf 11476983971)) (node (lf 7315365933) (lf 120960776315028) (lf 3506485) (lf 7315365933)) (node (lf 104465954168982) (lf 1843297) (lf 3375481) (lf 104465954168982))))) (node (node (node (node (lf 1335443) (lf 31339772813337) (lf 1585320401323032608) (lf 3506553)) (node (lf 7969822186296669536392) (lf 516151) (lf 110016824881924623630434348) (lf 119859250413626)) (node (lf 29140078370853) (lf 6241787981) (lf 901214) (lf 29140078370853)) (node (lf 12684992677) (lf 123709622493337) (lf 3473719) (lf 12684992677))) (node (node (lf 385055) (lf 66524279021593) (lf 6644342821) (lf 109961363914776)) (node (lf 6241624093) (lf 1441185969377509408) (lf 132507192090855) (lf 119860995244116)) (node (lf 10847144907794660253730) (lf 6375989319) (lf 3416479) (lf 10847144907794660253730)) (node (lf 16040452263) (lf 12765561280206010400794) (lf 3293515) (lf 16040452263))) (node (node (lf 46730922074131) (lf 11584834534455804051498) (lf 132506789404873) (lf 119858042454056)) (node (lf 10805829787) (lf 117111747289283) (lf 9445818464107209818288) (lf 131956025983066)) (node (lf 97318121824421) (lf 62128917192777) (lf 3293455) (lf 97318121824421)) (node (lf 3959873587) (lf 68725987057693) (lf 3514795) (lf 3959873587))) (node (node (lf 30238247673875) (lf 4094074909) (lf 61030076801067) (lf 136351522422836)) (node (lf 10625756950164884652056) (lf 128107132035269) (lf 136904768684216) (lf 10625756950164884652056)) (node (lf 10994520702001000833058) (lf 51132995624981) (lf 3424553) (lf 10994520702001000833058)) (node (lf 101716973625493) (lf 6510338127) (lf 3375473) (lf 101716973625493)))) (node (node (node (lf 40134926082057) (lf 8120639543) (lf 123709890961569) (lf 3375485)) (node (lf 10404224882845128286226) (lf 4228341807) (lf 1135037413930401964) (lf 131953878499386)) (node (lf 10773132750418941878306) (lf 7315628109) (lf 141304224751857) (lf 10773132750418941878306)) (node (lf 4228259887) (lf 123709622395033) (lf 3440955) (lf 4228259887))) (node (node (lf 1695919) (lf 101717107875993) (lf 195719646969892) (lf 123155503644696)) (node (lf 12684894365) (lf 13356277955) (lf 132507192058031) (lf 131955623329876)) (node (lf 127005338443943) (lf 14966989007) (lf 3547567) (lf 127005338443943)) (node (lf 7583703087) (lf 1810525) (lf 3424597) (lf 7583703087))) (node (node (lf 46732801155093) (lf 11584834533905444192282) (lf 128108608430249) (lf 131952670539816)) (node (lf 12819095707) (lf 1468229558850871362) (lf 811059) (lf 131956428636256)) (node (lf 101716705222823) (lf 123709085573321) (lf 3277077) (lf 101716705222823)) (node (lf 1482805) (lf 105181121531399715324264476) (lf 3457381) (lf 1482805))) (node (node (lf 100615985504407) (lf 68723570810925) (lf 1941613) (lf 116560447045686)) (node (lf 123156108116120) (lf 58829979623499) (lf 2072763) (lf 123156108116120)) (node (lf 3020251173) (lf 1531274456545771540) (lf 3457325) (lf 3020251173)) (node (lf 103366241058964) (lf 12913153249393756454942) (lf 3482023) (lf 103366241058964)))) (node (node (node (lf 368669) (lf 3825639449) (lf 843875) (lf 3473789)) (node (lf 2214830107) (lf 105015844192430) (lf 7584211023) (lf 119860189937736)) (node (lf 94569275629730) (lf 15906513101) (lf 141304157569248) (lf 94569275629730)) (node (lf 4228243495) (lf 1794139) (lf 3440961) (lf 4228243495))) (node (node (lf 5570207763) (lf 136901614280873) (lf 1612349146651181094) (lf 136349643374616)) (node (lf 14832607389) (lf 4899512387) (lf 1974385) (lf 1835104)) (node (lf 127005875364007) (lf 14966972615) (lf 3244301) (lf 127005875364007)) (node (lf 7583703081) (lf 51133398294605) (lf 3391835) (lf 7583703081))) (node (node (lf 99516071190675) (lf 4094124077) (lf 136904835670185) (lf 102266661453876)) (node (lf 8191210140627843104918) (lf 113263121064130) (lf 25233924152) (lf 136354877866086)) (node (lf 128105521160357) (lf 132506252353737) (lf 3490073) (lf 128105521160357)) (node (lf 31339638464533) (lf 123709890928845) (lf 3457383) (lf 31339638464533))) (node (node (lf 1253401) (lf 139100906021045) (lf 7315742765) (lf 126456051843126)) (node (lf 3422871587) (lf 12175328513094859710530) (lf 138554170359994) (lf 3422871587)) (node (lf 7315267629) (lf 121510599237781) (lf 3391797) (lf 7315267629)) (node (lf 11437233557518980268054) (lf 123160269373598) (lf 3473779) (lf 11437233557518980268054)))) (node (node (node (lf 1417373) (lf 66524279119897) (lf 7181492323) (lf 92369177608216)) (node (lf 4093911069) (lf 4228358177) (lf 7449960495) (lf 131954818023496)) (node (lf 56627600613411) (lf 6376005711) (lf 3219847) (lf 56627600613411)) (node (lf 12819243183) (lf 52232909905995) (lf 3342663) (lf 12819243183))) (node (node (lf 10403094675) (lf 1116994424628641944) (lf 1071984270166769830) (lf 102265856147496)) (node (lf 4228112411) (lf 5704851525) (lf 132507192107217) (lf 2031736)) (node (lf 26940786663461) (lf 1712209) (lf 3162383) (lf 26940786663461)) (node (lf 3691421747) (lf 68725718605853) (lf 3408225) (lf 3691421747))) (node (node (lf 117110136348821) (lf 68723570860085) (lf 1925227) (lf 123157382692916)) (node (lf 2214830105) (lf 1477220814650114056) (lf 136904835801273) (lf 138554169589866)) (node (lf 8560118009301034107016) (lf 6107586627) (lf 3277083) (lf 8560118009301034107016)) (node (lf 11363464594523139899412) (lf 139103322218653) (lf 3342701) (lf 11363464594523139899412))) (node (node (lf 10330428900450345582600) (lf 1564735) (lf 68727060930637) (lf 138550679928886)) (node (lf 1351717) (lf 1053955576194228418) (lf 208915598639164) (lf 1351717)) (node (lf 90673421238059478307651620) (lf 118761551593620) (lf 3522869) (lf 90673421238059478307651620)) (node (lf 101167352037526) (lf 53332690051153) (lf 3408249) (lf 101167352037526))))) (node (node (node (node (lf 1597587) (lf 66524279136309) (lf 141302345490649) (lf 3539321)) (node (lf 7969822190145161560200) (lf 516143) (lf 132507057873101) (lf 123157785346106)) (node (lf 3020234789) (lf 7315529805) (lf 901182) (lf 3020234789)) (node (lf 15906218149) (lf 136903762026697) (lf 3522871) (lf 15906218149))) (node (node (lf 148439304618014) (lf 101717107974313) (lf 7315431461) (lf 116558433779736)) (node (lf 10537361557) (lf 1441184869865881632) (lf 132507192090831) (lf 123159530176596)) (node (lf 100616656707747) (lf 7449731143) (lf 3449251) (lf 100616656707747)) (node (lf 16040583343) (lf 12765570287405265141786) (lf 3178833) (lf 16040583343))) (node (node (lf 46732801122323) (lf 11584834534455804051482) (lf 132506789404841) (lf 123156577386536)) (node (lf 10805829783) (lf 117111747322053) (lf 9445818464106941382832) (lf 138553095848026)) (node (lf 101716168335525) (lf 12396644407632502292552) (lf 3326223) (lf 101716168335525)) (node (lf 3691405347) (lf 68725718556749) (lf 3375461) (lf 3691405347))) (node (node (lf 30238650343447) (lf 8389107765) (lf 13355938164705535475786) (lf 138550545711156)) (node (lf 123705863954589) (lf 128107668906181) (lf 1153058409375531192) (lf 123705863954589)) (node (lf 10994736874783114616866) (lf 46734814781461) (lf 3457321) (lf 10994736874783114616866)) (node (lf 103366442524836) (lf 6510338079) (lf 3408241) (lf 103366442524836)))) (node (node (node (lf 110512261243017) (lf 31339772715033) (lf 9445746397716005191888) (lf 3391869)) (node (lf 10404368998033204142098) (lf 4228341791) (lf 1957999) (lf 138550948364346)) (node (lf 99517145063587) (lf 14027432139) (lf 141304224751841) (lf 99517145063587)) (node (lf 7449485359) (lf 136904298930329) (lf 3522875) (lf 7449485359))) (node (node (lf 13825851550) (lf 136901614297257) (lf 195720318058532) (lf 126454038577176)) (node (lf 14832378013) (lf 13624713411) (lf 131407411994831) (lf 136353669906516)) (node (lf 127005875314855) (lf 16040730831) (lf 3383707) (lf 127005875314855)) (node (lf 3288703017) (lf 53332555817045) (lf 3473749) (lf 3288703017))) (node (node (lf 46732801187861) (lf 855787295844155546) (lf 136905372803273) (lf 136350717116456)) (node (lf 12819095703) (lf 127007083520195) (lf 679987) (lf 138553498501216)) (node (lf 128104984289447) (lf 132505178595529) (lf 3227927) (lf 128104984289447)) (node (lf 33538661834789) (lf 123709890978005) (lf 3359079) (lf 33538661834789))) (node (node (lf 100615985488019) (lf 68723570810909) (lf 7584194667) (lf 1490998)) (node (lf 2617548835) (lf 58829979639883) (lf 1925339) (lf 2617548835)) (node (lf 7315234859) (lf 1531270608053633044) (lf 3178801) (lf 7315234859)) (node (lf 1499191) (lf 123710025195727) (lf 3359091) (lf 1499191)))) (node (node (node (lf 630813) (lf 8120639541) (lf 876643) (lf 3506557)) (node (lf 1946378261) (lf 105015844192414) (lf 7584210991) (lf 123158724870216)) (node (lf 98967590576290) (lf 15906480325) (lf 3162371) (lf 98967590576290)) (node (lf 7449468967) (lf 52233044189259) (lf 3522881) (lf 7449468967))) (node (node (lf 1812127763) (lf 136901614280857) (lf 131407277777063) (lf 138548666662936)) (node (lf 2214846491) (lf 5167947843) (lf 1657386792662171728) (lf 1884262)) (node (lf 819750800968704162) (lf 16040714439) (lf 3260685) (lf 819750800968704162)) (node (lf 11216124826914795126824) (lf 68725718605909) (lf 3277149) (lf 11216124826914795126824))) (node (node (lf 117110136283283) (lf 8389107771) (lf 1117024664621465800) (lf 109963242962996)) (node (lf 1318945) (lf 44535120453701) (lf 25233924152) (lf 138553901154406)) (node (lf 6789194545579406164104) (lf 6107603027) (lf 3162395) (lf 6789194545579406164104)) (node (lf 11363464596172608782372) (lf 139103322218709) (lf 3359083) (lf 11363464596172608782372))) (node (node (lf 18143619768341) (lf 139100905971885) (lf 8389533805) (lf 128655075131446)) (node (lf 6644129827) (lf 120410282221763) (lf 2072701) (lf 6644129827)) (node (lf 4094009381) (lf 120960776315076) (lf 3424565) (lf 4094009381)) (node (lf 11437260579666835849238) (lf 123160269275294) (lf 3539315) (lf 11437260579666835849238)))) (node (node (node (lf 1679517) (lf 3825541145) (lf 7181459523) (lf 98966247473176)) (node (lf 6241394717) (lf 4094042145) (lf 7449927759) (lf 136352864600136)) (node (lf 56628003282983) (lf 7449747535) (lf 3227907) (lf 56628003282983)) (node (lf 16040468655) (lf 52232909905947) (lf 3424585) (lf 16040468655))) (node (node (lf 84672462880915) (lf 1116994424494424216) (lf 127558852591782) (lf 109962437656616)) (node (lf 6375596059) (lf 5704884293) (lf 9445818464107210014928) (lf 2064508)) (node (lf 10920724715757726105608) (lf 53331750412361) (lf 3211535) (lf 10920724715757726105608)) (node (lf 3959857203) (lf 68725987057749) (lf 3440993) (lf 3959857203))) (node (node (lf 810733705035423890) (lf 68723570860077) (lf 61030211084331) (lf 126455917625396)) (node (lf 53328528777241) (lf 1477224663142154248) (lf 140754200363224) (lf 136355548954736)) (node (lf 1400875) (lf 6107586579) (lf 3277089) (lf 1400875)) (node (lf 11363464596172608667668) (lf 139103053717709) (lf 3285391) (lf 11363464596172608667668))) (node (node (lf 119307280507029) (lf 4228341815) (lf 68727060930605) (lf 109963645616186)) (node (lf 29139809902627) (lf 1679437) (lf 16980484285) (lf 29139809902627)) (node (lf 11879686309) (lf 120960574849172) (lf 3359031) (lf 11879686309)) (node (lf 104465886920854) (lf 1585320401457348688) (lf 3424633) (lf 104465886920854))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b9610682170ca5 0x13542f7861b0bf5 0x149c30946e789a2 0x9a375c4f90dd3) (w 0x182c29f46ed8a7e 0x1bbe00180270a36 0x13ea378c2bd0d2d 0x1bd623b86f384ce)) (q (w 0x169a37bc28b0a0d 0x15fa37cc53d0c12 0x1824298457f8c36 0x1bee001801b0a2e) (w 0x14ca28bc5170005 0x14fc299c01b0a3a 0x1bc637886a68dfb 0x10a437fc5290b99))) (q (q (w 0x17562f685d48e03 0x1724381c6110bf9 0x1c1e0d3802e8e0b 0x119a2ebc61b0bad) (w 0x1c1a384c41708e2 0x10640014707866e 0x134228ec51d0a36 0x1054215470b86ae)) (q (w 0x1c3e15e842c8e1b 0x1c460df825d03ad 0x110c389c51309bd 0x1c5e11581fc8e2b) (w 0x1364381c7030ae9 0x1c6e2fd84da8e33 0x14bc2c4471d8a5e 0x158a38fc2450b13)))) (q (q (q (w 0x105421645638bf2 0x1c8e1d884fc8e43 0x15e2392c4930a0d 0x76c21687278dfe) (w 0x8d42724729882a 0x1cb630885aa8e57 0x1cbe2d885c50af5 0x1cc62e685ed0b5d)) (q (w 0x14ac2d8473386de 0x16c611381fc8a57 0x15f239ac5fd09ad 0xf84284457d8a5a) (w 0x1ce61f185088e6f 0x17f439dc6110c1d 0x1cfe26d84fd0e7b 0x13442b9861b0bdd))) (q (q (w 0x159e29485668e83 0x7ea3a1c25709f9 0x175421a47458456 0x182c2ac47478c06) (w 0x9c047853f0ab3 0x142419485068a7f 0x1d2e22a872a8e93 0x1d3629385ff09a9)) (q (w 0x17fa2abc6090aad 0xb1c1bb45278a4e 0x15562e285548e9f 0x17223a8c48b0045) (w 0x18442ba47538c22 0xc7e18f85048aeb 0x138a3aac5750b25 0x110c26f47578456))))) (q (q (q (q (w 0x1d6e2c982a28eb3 0x10023aec1a3005d 0x4bc2d8475f87c6 0x1d86097843a8b63) (w 0x1d8e20a84930869 0x16b23b2c4150865 0x1ba42bb47678dd2 0x1d4624487508ed3)) (q (w 0x13f23b5c7330e1d 0x18042b2476d8ed2 0x1dbe24f85048acb 0x13e23b8c22b09c9) (w 0x18442de477388ee 0x80427147758b56 0x1de612e82468eef 0x148e01385230a8d))) (q (q (w 0xc7418f45478b76 0xc7e23b84fa863b 0xa1428445bb84ae 0x1df608c81fc8ef7) (w 0x16bc29485cd0859 0x173611b84e28a53 0x17f23bfc2850a0d 0x123c28347818e5a)) (q (w 0x16862f685a08f07 0x1e1629285fd09a5 0x134a2d5c36f0b56 0x85c26b47878e0a) (w 0x1e2e265870e8f13 0x1f23c6c2d10871 0x1ad23c7c219001a 0x1e4e34987918716)))) (q (q (q (w 0x4c625681310875 0x142a3cac12f02b5 0x16e42f0450b8502 0x178601384a30a8a) (w 0xaf4214873106d5 0x1e163c2860e8f2f 0x13f23ccc04d03b1 0x14ac1b6479b84ce)) (q (w 0x11c427c452b8c0a 0x145e28c85168f3b 0xdb228cc7330851 0x1bac2ff479f809a) (w 0x1e8610e84d68bff 0x75a298c5310035 0x1e8e10b81bf04a6 0x7ca3d2c4990efd))) (q (q (w 0x5c415047a7837a 0x1bf637e802682e3 0xa140f847a981c2 0x146e305851a8f57) (w 0x1eb620b846f0851 0x7aa3d7c47109f5 0x143427047b18082 0xafc21447b38886)) (q (w 0x7fa239c41708e6 0x144428041ff886e 0x1ed613f81f2886f 0x12ea3dbc2bb0851) (w 0x1ba42e547b9868a 0x1eee13e85068dd3 0x1eba3dec1bd0f55 0x165a3dfc4290dd2)))))) (q (q (q (q (q (w 0x165e151852d8a5a 0x10aa3e0c2810e71 0x172421547c3882e 0x149626b85fd0a4a) (w 0x141a2e4c4910a09 0x1f1e24887c58502 0x13823c3c7870855 0xaf41b547c9846a)) (q (w 0x1f360da84b88f97 0x76a3e7c0e30801 0x6d40a047d18212 0x1f4e08481de8283) (w 0x14be29785ef09a1 0x14222f7c253048d 0x14ac26c47d58502 0x75c393870e8a57))) (q (q (w 0x18042e947278212 0x160e30085828ba7 0x1c323ebc1210869 0xacc1be47d98212) (w 0x4240eb47db8082 0x1f7e39d85bc8fbb 0x1d3430947e189fa 0x1f8e02d80868e9b)) (q (w 0x17fa2f2c61b0bc9 0x13f22ffc4d508ee 0x1db40eb47e584ba 0x170e2e285c28edb) (w 0x9a2e2c4990a09 0x11bc3e145418a82 0x134c3c0836a8fcf 0x17ae2f685ea8f03)))) (q (q (q (w 0x12da38ec71d0b9d 0x16642c347e988ee 0x27604e84008b0f 0x154a2cfc6010b3d) (w 0x18042e545538c02 0xdac37585ac8b97 0x18042d646eb857a 0x1bae23b86ea8b5b)) (q (w 0xdaa3f5c1b50975 0x6fc0eb45298a52 0x1fbe15782fc8fdb 0x14f2380c7010be9) (w 0x105c368453d8c12 0x1c043854609882a 0x6f43344701857a 0xd5c3e5470b837e))) (q (q (w 0x17c62f884d08fe3 0x7c23f9c4510f91 0x8243fac1c504fe 0x1e5e20a87968fef) (w 0x1823fcc2570d15 0x2c60f581e70162 0xf6e1ed83dd0045 0xb5419583370985)) (q (w 0xf1404e84fc8ff7 0xa5204ec6130b7e 0x7e214ac2970052 0x10641604297825e) (w 0x179a160c42b085e 0x12e427d87fd8e76 0x200620a84348fff 0x14122e7c5e50b9d))))) (q (q (q (q (w 0x1be401345e587c6 0x183c27d46f98692 0xec427c460f8c22 0x166e305859a9007) (w 0x131a28dc51b0005 0x1a9218ac4c1062a 0x16e429c48058762 0xf9c28445398036)) (q (w 0x7c2404c293100f 0x13f20cbc199032e 0x20361e2880b84de 0x13f229ec53d004d) (w 0x183c2fe480f8146 0x176630885d88c1f 0x75c2bbc6010aed 0x183e30784d69023))) (q (q (w 0xba22edc5ed0bb5 0xcbc2644813801e 0x854151432f8982 0xc443f7481581c6) (w 0x147e28f80028fdf 0x6a001c5210005 0x14d400d45218a6e 0x6e29d801a8a6b)) (q (w 0x9a29bc543004d 0x15b40be40278a8a 0x14ee2fa84d082fb 0x13422a1c5f309a1) (w 0x17b40be44d18bee 0x15162cc858e82fb 0x162a2b6c61b0b65 0x18442da458b8c22)))) (q (q (q (w 0x166630885f08b1f 0x15222a1c6010a85 0x182c2b445498c16 0x168e30585a28ad3) (w 0x153a2a5c5f90a95 0x17e42b0454f8bf2 0x147e2fc851e8ac3 0x14da290c5df0a41)) (q (w 0x16e42d245378bbe 0x9e2dc80268b4b 0x6a001c5910005 0x41c386401b8b22) (w 0x6fc10987dc8b23 0x16d622484e48b67 0x61408a45b9870e 0x15c2efc1eb03d2))) (q (q (w 0x17c608487108bdb 0x17c42f9c76909f5 0x17b22fac25d08ee 0x2cc1bb45ed800a) (w 0x82431045f786fa 0x82c30e45f9843e 0xfca2fcc5f90c76 0x14221f9c3f50056)) (q (w 0x11c436c43f58516 0x105c214460188ee 0x1f543bd86688c17 0x186e22284388c23) (w 0x7c23eec4710ced 0xf8c3594817838a 0x94c2d948198d6a 0x88410b86388b67))))))) (q (q (q (q (q (q (w 0x1bb42a480509037 0x207640c87d48a93 0xdaa40fc4150d6d 0xc2ce4821857e) (w 0x13442be85b28007 0x153c2a04823837e 0x209623a85908a9f 0x5f2413c23109c1)) (q (w 0x6fc2cc417d88ea 0x161e2c381f09053 0xe9a415c4e90c11 0x8c42714037806e) (w 0x5f2417c389105b 0x41c12a81af02c2 0x5f622184e082c3 0x9562d987030f11))) (q (q (w 0x1bf23c4c21b09a9 0xb52418c28f051a 0x84c1504337866e 0x4140eb4833836a) (w 0x6d4150410584b2 0x193c41986de84b3 0x47c08e86ee9067 0x107c1ae8598906b)) (q (w 0x10b43ed81da883f 0xb3241bc7530aea 0x6c2ee42cd8552 0xd7c28f401b890a) (w 0x1216026861c86bf 0x1f2a2eec7c10c89 0x145a3e5c357075e 0xdaa41cc35906b6)))) (q (q (q (w 0x10b241dc2bd0b5a 0xd9e0ed84cb06ce 0x86c082c1bf0209 0x20fe2528438907b) (w 0x210640e84eb0d7d 0x210e08487190fd9 0x91a422c00d05c1 0x762423c1d9012e)) (q (w 0x21260df825b009e 0x13440a875503b1 0x213620b86b89097 0x1a2427c31d07fd) (w 0x1a60f981970a9e 0x153e15e878b06d5 0x212a3c5c2bd06dd 0x3ec0b4484b84a6))) (q (q (w 0xd641ad851a82d3 0x214624c86ca86b3 0x198a28ec41b0a39 0x213a429c6610922) (w 0x15dc2f8484f87ca 0x1b2a42bc61310ab 0x11c1b6485989de 0x11c047485b86b6)) (q (w 0x21260df884903b2 0xd6242ec04f03b9 0x13c0ee836d01e2 0x14dc376855d011e) (w 0x15dc2d6839510b6 0x9140c982470c26 0x141c12e81bf0b12 0x183428483e507ce))))) (q (q (q (q (w 0x210a42dc3bf0fca 0x212412348438436 0x184c30685770b12 0x1c7c2b94849837e) (w 0x14c438fc10502de 0x1f9427d83c70792 0x14dc29e855d1092 0x84c3a481bf04ba)) (q (w 0x1632424c647072a 0x64c122885590aa 0x141c42fc1bf04ba 0x191c424821310c3) (w 0x2fc42a82469093 0x84c28481bf04ba 0xa0442d86471092 0x11840b348499082))) (q (q (w 0x21561c4862888c3 0x13ea19fc33f0805 0x6fc38f46e98dd2 0x14cc43086ec8e3f) (w 0x1f9427d83c30e3e 0x216e1f283e704ba 0x18342bb8589108d 0x6fc12e880d0c26)) (q (w 0x211e42b850910b6 0x210414086430426 0x16de29085b690af 0x15dc2c643cb8796) (w 0x28c12381d910b7 0xc3438f83cb0132 0x6fc12e87e509f6 0x217c05f853e8e3f)))) (q (q (q (w 0x14243a480970062 0x16240ec82470a0e 0x1c7c309860d0aee 0xa0410981bf04ba) (w 0xe5442088570c8e 0xa04423471f9092 0xe643f248479082 0x162430c82470a12)) (q (w 0xa042f885730afa 0x210412e88470d82 0x191a1ccc71f037e 0x1c7c1cc85dd8bba) (w 0x20161df88048733 0x1c7c2ee82130731 0x95c07182a28733 0x1c7e24184fa8bbb))) (q (q (w 0x72c047484784be 0x196a124c2450492 0xa042ee43998732 0x215e24185909093) (w 0x1f462fe85750fa1 0x59a425c1bf1095 0x217e37685698ad2 0x1e22430c30d0a65)) (q (w 0x13ac40c47898fa2 0xb7c16682e08fa3 0xf402f42cd801a 0xc142004863814e) (w 0x14dc2af48658806 0xa0412988148abf 0x16d61c885b4902b 0xc7a425c2151095)))))) (q (q (q (q (q (w 0x8643cc431f84ba 0x21a63b487e490cf 0x64c37684910ad1 0x1d2428380ff017e) (w 0x21ae2bb81d881ff 0x2062230c0f708c1 0x157c072486d872a 0x14cc08382c081cb)) (q (w 0xc4416441078b36 0x48440b42af855e 0x87c07182a48583 0x157e3ef84f88623) (w 0x97e12f847f09f5 0x11fe1e2826109f9 0x20ca2cdc44309c9 0x94c12c47df84a6))) (q (q (w 0x91c07f824484b3 0x15dc2c581050fda 0x1f7a07fc5950b26 0x15d4303859309aa) (w 0xa0412c41058afa 0x6fc12d885c8afb 0x20ce1eb837a8fbf 0x84c2d982810209)) (q (w 0x1eb615e87ac820b 0xa3614684970a0d 0x96229dc6ff0a75 0x2fc42f40ff81fe) (w 0x91412381030216 0x17f42ba858b0f46 0x124412981bf09aa 0x142414685070e92)))) (q (q (q (w 0x193c326881b0502 0x1cbc1b74105820a 0x1cbe08487e684b3 0x1e2a1f6c54707d9) (w 0xf3c1bd4547809a 0x119407b85688f17 0x64c0d7852f0dda 0x91c28382a1073e)) (q (w 0x15d42c48593048a 0xfa41f585b30ae6 0xa040df84eb0d8a 0x15f207bc21304a6) (w 0x1ddc2d985750b26 0x219a232c0f70a1e 0x94c109857d0eaa 0xe3c1c186a30c52))) (q (q (w 0x3de0df80f708ca 0xa04129821301fd 0xe643ea80f70dc2 0x1e6207bc105037e) (w 0x3dc32140ff842a 0x4162a2861881ef 0x11961dd83bd1061 0x1634122845f0a0d)) (q (w 0x1aec10985f488bf 0x5b40b3454581ee 0x854029416d81e2 0x1c440ee8031012e) (w 0x9c2a6856b02da 0x91412380bf0a6e 0x184c30685770b12 0x141c3a48491063e))))) (q (q (q (q (w 0x9740df8509051a 0x1e8438181d88ad3 0x14742a14573809a 0x1f7c023808f06ae) (w 0x15742b5816d03ba 0x2fc29b80270dda 0x15dc2c48245048e 0x124418f86130c1a)) (q (w 0x142414685070e92 0xa0412e81bf0ad2 0x3de07b85450c9a 0x141218fc3570745) (w 0x129421d453787d2 0x4bc11781588a8b 0xc9406186ec8ad3 0x1d8c2e784b88afb))) (q (q (w 0x124c23b8195031a 0x2940b985328b9f 0x13e427d85cf0afa 0x10a437f86150a0e) (w 0x12dc25c834305ae 0xb5e249841508ee 0x173c1a1c5330af9 0x141c0bb82bb014a)) (q (w 0x1c3421484f909f6 0x17a42f385cb0e76 0xb5c249841508ee 0xb2a16bc4930a0a) (w 0xd1a165c3250552 0x185427c830507fa 0x167416584290dfe 0x12dc29e85230b4e)))) (q (q (q (w 0x173c061841508ee 0x141419282d70a0e 0x8ac0fc42cb8926 0x2940bb834285af) (w 0x10a427c84fb0612 0x179c2e5873b0e1a 0x105423b82cb0bd2 0x124c28385cf0a0a)) (q (w 0x13ec14d84b88597 0x17442e9873b0bd2 0x124c28382cb0866 0x166214dc477082a) (w 0x1c7a165c41b0382 0x14ec214434384da 0x15f626681d68a77 0x16762e585770856))) (q (q (w 0x41e1a381070b51 0x1f341a3c7530bcd 0x84c084859c8b9f 0x16642c045d184ce) (w 0x9dc13c80228bd3 0x7c00e848c84f3 0x1c0e02d81e88beb 0x42c3e1471f846e)) (q (w 0x1dde297860c8eab 0x1e6615f82b90df5 0x3aa3bac7750801 0x1e860438085018e) (w 0x7623d1c61309f5 0x132c1b745f38be6 0x76c26582588f87 0x96608482bd0e1e)))))))) (q (q (q (q (q (q (q (w 0x145e20c841b0a2d 0x10e421f84ad026d 0x1f9e08485248fbf 0x1cb42cc842106d5) (w 0xda61b481da90bb 0x217639d885d09f1 0x217e14881970a0d 0x15ca3c2c78509f5)) (q (w 0xa3c4034573843a 0x8443a384d4900f 0x14bc2fd47478242 0x21be20b86e690cf) (w 0x183a179c2ab05e5 0xf1c27c487188e2 0xa4c03381f290e7 0x21d6018808c80cf))) (q (q (w 0x142243bc30909f1 0x30614981f30182 0x8ea0f9c49b0a79 0x184c3cd429388a2) (w 0xefc43cc1d90aee 0xfb243dc267009a 0x139243ec5090e92 0x99c150487f8896)) (q (w 0x75c0f8813d1103 0x4f62bb85830a5a 0x134626881210b0d 0x1f92192c3250865) (w 0x5c40eb4433877e 0xedc1b6417184c6 0x14343ac426386ae 0x1d661db84fc8b0f)))) (q (q (q (w 0x75a18dc31b0695 0x164a07ac0f501de 0xa8427d834b8e76 0x68e0d181389107) (w 0x14220cec19d0375 0x55a05cc0b90176 0x2ee0978297033a 0x1e7a0abc44b0ad1)) (q (w 0x15a61df887b099e 0x10b2031c0630ef9 0x141a15ac2b50832 0x1334387477d8932) (w 0x77a12cc10904b2 0x142243dc26f0092 0xef427e488587d6 0x22261c584de910f))) (q (q (w 0x96615e873304b1 0x13ea399c4470ec1 0x1c42445c48304d2 0x13412c486990d2) (w 0x2226227888884b3 0x223608181c103b5 0x10d2080c1010df5 0x1644080488f8942)) (q (w 0x8d408a41018e1a 0x24a386c1e903da 0x6040dd48918152 0x219e43384d28377) (w 0x1bf218bc3170591 0xb0434148938366 0x33c03842c18d6e 0x3841e08400912b))))) (q (q (q (q (w 0x6f410181f08783 0x2266211857c912f 0x1d2405c818f0dd9 0x12043db489b8a0e) (w 0x2f40cc86f88f6f 0xc7c284884f07fe 0x163c2e182bf057a 0x17f430285e50f02)) (q (w 0xd7a18fc3e309a6 0x984298435d86ba 0xd7e27c84fd08fa 0x8a37cc44b0e55) (w 0x7ea3c0c27104e6 0xa820d1c1fd0346 0x11bc233489d8a5a 0x114411784e088cf))) (q (q (w 0x228612b8668913f 0x228e21684cd03b5 0x14a2452c05b06f5 0x10a2294c2bd076e) (w 0xd1415e84b7068e 0x12de1db84f8868f 0x1cec137880f03bd 0x120427c480f8aea)) (q (w 0x22a6238842a914f 0x1c1626987050859 0x22ae0f5803b0161 0xa823c3c46f0f0d) (w 0x95c27d48ad84d2 0xa1c2508506915f 0x22ce02681de9163 0xa4624b82910a0d)))) (q (q (q (w 0x22d637985d10c25 0x224a41dc83b0c25 0x8c427241ad835a 0x22de1e484fc9127) (w 0xeec29948b984d6 0x27c15148bb877a 0x22fe1f1877a917b 0x135223dc47b0a61)) (q (w 0x3e408a48c18442 0x94407e81e69187 0x11c420b87af0856 0x15a610a8568918b) (w 0xf9c463c2890a11 0xcfe1f2833e9193 0x166a465c173036d 0x157c20048cd8712))) (q (q (w 0x211421387b88abf 0x15942cf85eb0286 0xd1420185bf0b82 0x3410f80e3036a) (w 0x141c0ca8800868b 0x105c3c341958942 0x10412881e88807 0x106c077842a884f)) (q (w 0xa9c0c681b681df 0xa1444b418d8546 0x128612e84fa854f 0x8ce02d823303d5) (w 0x7622e0c3e50edd 0x17ca102c04d040a 0x140d1478784ba 0x10fa0d1c0b11156)))))) (q (q (q (q (q (w 0x87c0a148ab81f2 0xec41ff48cf801a 0x36c3d448d187c6 0x1ec031813e81b7) (w 0xba031c5530aca 0x6840b4478d8f1a 0x5be0b7846082d3 0x1f9a0d0c41708cd)) (q (w 0x73407b44618436 0x119e23a875481ef 0xba2e8c5d10c91 0x33c3834755834a) (w 0x38c3ba879e8e0f 0x1a9c1db86c08eeb 0x1054214479f900a 0x1f9e23b868c8f53))) (q (q (w 0x1ed23bbc77709f1 0x71432947b58406 0xc8c2f048058caa 0x142428283a10332) (w 0x4d421d48d38ada 0x235e094815891ab 0x7ea46cc7c50ca9 0x7e246dc0d101a6)) (q (w 0xa6c33148dd834e 0xe8405f887491bf 0x6cc1504875874a 0x126433041b384d2) (w 0x238e05580e891c3 0xebc1ab8493063d 0x1c038431f8bca 0x239e225843a91cb)))) (q (q (q (w 0xbee19882b105f5 0x1c5c115803b0bbd 0xf6401148e9800a 0xe0416443d587aa) (w 0x10ea1ecc37b06fe 0x1c1e0fe843f0e0e 0x22ba475c3bf0f39 0x9ea476c8490696)) (q (w 0x22a205ac185016a 0x2b438148a9882e 0xf4c1e8802291df 0x71c08d87aa87a3) (w 0x1d242f0411b8412 0x88432143d38a0e 0x1bb445d835e8f57 0x14243a483eb0a7a))) (q (q (w 0xa342fe873b04be 0x119429e835e9177 0x14da12fc28f04be 0x22ec12f835f892a) (w 0x97e2fe873b051a 0xcde21d8337087d 0x11962d984150e81 0x22ba09ac13503f1)) (q (w 0x18c23dcc7b90ffa 0x83431047fd8446 0x27c43048bb8446 0x1bcc3cd81751136) (w 0x165430988810546 0x12740f9417584ce 0xe141ea837a83e7 0xcae19582d490c3))))) (q (q (q (q (w 0x452440c73b1005 0x2c60588061003a 0xb7616e831b05c1 0xa5a170c1b50ffd) (w 0x227430c431b844e 0x1c8e12887228fff 0x6e22b0c5610a69 0x60e26384bf0306)) (q (w 0xdda263c2670545 0x17a03fc37f00fe 0x91a02fc37d0bee 0x11bc2e74105820a) (w 0x1d3437a45cf8e5e 0x43c46b489d842e 0x23c61ab86b291af 0x1c640ec48f386d6))) (q (q (w 0x23d61bf80410e33 0x4fa38ec71d1001 0x1c1209fc1090426 0xa6c35b4801882e) (w 0x1df63be86b691ef 0xa6239bc7370755 0x10d214cc02d0056 0x24164441d883a)) (q (w 0x1de60df8778886b 0x1a3247cc0a70125 0x3341d548fb8536 0x230432140cd81a6) (w 0x23f645d84d49183 0x180436e846f0dc1 0x7c010827a91ff 0x240e14d86de9203)))) (q (q (q (w 0x1aea300c60109f5 0x241635f88f791ee 0x19ea47cc03d11f1 0x1b5a483c2170406) (w 0xb52484c6dd0932 0x238432f490b855a 0x17be0df85ee91c3 0xb0633782c10c85)) (q (w 0x1b5637189030da9 0x14ea481c78103d9 0xfc005453b838a 0x243611481ea807f) (w 0xba487c22703d5 0x1e743fc4911819e 0x424333491389fa 0x245e140868a922b))) (q (q (w 0xb0248cc2810d1d 0xa0434442c18502 0xb9c172840e9237 0xb9e385880485cb) (w 0x1a0a385c2850cd1 0xfbc01748058faa 0xe6434143ef87e2 0x247e1408682923b)) (q (w 0x432490c03b0015 0xefc351410d8ac2 0x1a0a491c6b50ac3 0x6440b342c18582) (w 0x1a0a0b3c24b048e 0x1ae424881918f8a 0x34406583aa8497 0x1a1c1df86808197))))))) (q (q (q (q (q (q (w 0x3dc33149258d1e 0x1040f649278d1a 0x245c24c891a9253 0xe14452491b8a12) (w 0x24ae140867e914b 0x1952496c06d005d 0x1fda497c25704ce 0x8dc03047f78242)) (q (w 0x1afa498c1ed03ce 0x16cc32f49339246 0x126435b49358c92 0x64449cc6b9126f) (w 0x32e06580709277 0x1adc35c87a50cdd 0x24f60ca86fc8f4b 0x18ba49fc3bf0d55))) (q (q (w 0xa1433a494181c6 0x245648a86509287 0x19da4a2c2850ced 0xce426249478ef6) (w 0x424320432d865a 0x12441a346418cb2 0x14121a3c46f082e 0x105c3df491b9236)) (q (w 0x252611381e88f7f 0x1b72125c24b0d75 0x13cc125494b882e 0x24fc365494d89de) (w 0x253e279893a927f 0x23e4448801d0e19 0x1f54343401d8126 0x23e64a084008127)))) (q (q (q (w 0x13e44a0c4710d71 0x253e277894e92a3 0x24c23a6c2170e99 0x48420e47818f02) (w 0x190c35b86b90cde 0x107613386648243 0x1bf24a9c1750db9 0x89430f495581ba)) (q (w 0x6fc12242258436 0x1ac005495784ba 0xb8612b82e080d7 0x88611082230c39) (w 0x23124acc4f30321 0xbca462c7530e76 0x120421442f38642 0xf0c453495b857e))) (q (q (w 0x22de13788b6914f 0x1ea2456c1af1159 0x1cec3a9848110ee 0x9ac45e84fc90ef) (w 0x181c29685fd0e76 0x25761868428917b 0x14cc1e2826b09f9 0x257e1f283e70dda)) (q (w 0x1e6a1a4c34907fd 0x1d0c344474d8e9a 0x258e1a1853092c3 0x6324b2c1d306dd) (w 0x6fc32d409f813e 0x85c150418d8d06 0x74c2d5496784a6 0x15d41b3859892d3))))) (q (q (q (q (w 0x71426843678ea6 0x25ae0df852e89a3 0xde63cd83ad06f1 0x1e9a4b6c2170c3d) (w 0xa6c36647a7840e 0x1f143bf866892df 0x25ce3a1868692e3 0x24cc4bac7430d05)) (q (w 0x11c445749778d7e 0x24fe4898925127e 0xf424bcc1c5048d 0xdfc2ef81eb0222) (w 0x1ad447586be8223 0xefc35443d18d46 0x13f412b87e691d7 0x105432f47e789f2))) (q (q (w 0xc26184895c92f7 0x2a60c280a90045 0x257636580e30c61 0x4124bec33305f9) (w 0x71412b88af04fe 0x9fe24c869a820b 0x2a24cc4990d71 0x3f43b5469b81f2)) (q (w 0xaf40f481e70082 0x14bc2e3870e8ed7 0xe3c416497f8212 0x84c0df8726905b) (w 0x1ec2393c6430cb6 0xaf429d47b181fa 0x5fc0c081ec8a77 0xf3c1c183769303)))) (q (q (q (w 0x199c48c884a9307 0x1a3c35886cf0c6e 0x124e24986e09097 0x13922b4c7670ad1) (w 0x29c03049858472 0x2404054403d807a 0x29e01e81e903d6 0x134054c86b02e9)) (q (w 0x160c3da486b842a 0x25bc36447b582ea 0x1c24355496f8d9e 0x262628984e0930f) (w 0x21aa10cc21904b1 0x1382435c257037e 0x80c3da498b8456 0x8e427047b5838a))) (q (q (w 0x80c105861e931b 0x21ae140886a931f 0x139a4c8c23909cd 0x2642273c38f046e) (w 0xd2c4244993871e 0xc40b3434b8e86 0xcd619a82d49093 0x1e1a179c30105e5)) (q (w 0xa143da4301837e 0xe341aa88128f0f 0x1434228898c8f6b 0x1a4c12987269027) (w 0x263610a86208e4f 0x264247dc8fb0d1d 0x13bc35c499188a2 0x113c272499588e2)))))) (q (q (q (q (q (w 0x266611889978722 0x100222ac4551309 0x9ac2cb40df81be 0x257c299861901c2) (w 0xa14404877b0dda 0x1c5c3ae87448b2f 0xefc2b4879a8ebb 0x9fc3bf866a8ad3)) (q (w 0x67c0dc48098d32 0x199a4c2c4c9097e 0x21e246fc65f11be 0xa8a4cdc1bd0406) (w 0xa6c319499d8172 0x6f4102499f8c5e 0x23ee47d8688840b 0x264a4d0c99f0c6d))) (q (q (w 0x1a624c9c51308a2 0x263c4c6427f84fe 0xccc1988438931b 0x10fc3aa84388663) (w 0x269624886aa9347 0x10fc21c81a50961 0xaf420b8518934f 0x26964d286ac9353)) (q (w 0x18cc32682190d39 0x67c0cd843a8c9b 0x26ae1698438833f 0x177a4d6c2370b69) (w 0xac44d140b18162 0x124435c49a38662 0x26c63838296935f 0x1a224d9c12f045e)))) (q (q (q (w 0x99c4cd4935926a 0x26d6109861c9337 0x10e24dbc2d50871 0x1ebc34549b98562) (w 0x199c23086509377 0x241c3728664937b 0xc0610a83008dcb 0x1b2c32e872f0c8d)) (q (w 0x1c9e393865a937f 0x1abc35588710d61 0x1a7e15e869e90e3 0x21ca4e0c44b0f91) (w 0x254072447d88fa 0x82c31a4095816e 0x18fc2e587ac816f 0x22bc17086130c96))) (q (q (w 0xb8634f86ae81cb 0x18620d0c4910341 0xa143cd8175027a 0x23bc043413d84ce) (w 0x21e02e82370712 0x166429a835d0795 0x1ebc18481cf04de 0x119c39d84170f3a)) (q (w 0x73e3a988a90206 0x8740e1804303b5 0xa5c09787068613 0x43c09381588797) (w 0x1e7c1d786c6824f 0x2552233c8f106da 0x1a7e15082a30356 0x1a0a17ec33105f9))))) (q (q (q (q (w 0x26ca383c66f020a 0x112c1e547ad8896 0x23be22584e090e7 0x1ac2054c2670151) (w 0x1e7c36386cf075e 0x37e1d980de8d9f 0xece08484770b39 0x19a223cc47908f5)) (q (w 0x19cc3298621102a 0x19cc1f1867088f7 0x2b406280ea8f3f 0x31613385f2815b) (w 0x17ce26f85130d69 0x1a0a127c273049d 0x1ad2139c5830fea 0x184a3fac6290f9e))) (q (q (w 0x12ac0c1481584e6 0x255614286708307 0xe5e1db8397130d 0x1a8c34982bd11e5) (w 0x141c2828955072e 0x184c30a85ad0bb6 0x9ec27986bf09f6 0x17d449882510312)) (q (w 0x1a2a13dc46d000a 0x142c1cbc67f1352 0x1041f086a311e2 0xf7407381ed0822) (w 0x13ac3a8848904f2 0x11b425e827b09da 0x137c1c1838b1316 0x39e24784430a26)))) (q (q (q (w 0x78c03080b30a01 0x9ee1a989848167 0x2cc0f6827704f2 0x240c138827a8167) (w 0xaf4350427183da 0x93a1eec26306de 0x9c401e80610f76 0x138400280b309ea)) (q (w 0x137c1c184e70f92 0x352127c4430a26 0xf601e80610156 0x19f2030c8170d05) (w 0x103406a40ab8fba 0x1a3a138c3f10756 0x1cec2c589791376 0x19a21f0c0610b02))) (q (q (w 0x1c2a1f0c3e10f8a 0x2241f0840d8502 0x94448082fd04e2 0x13cc14a803d03da) (w 0x39c059824f07e2 0x12ac3aa811901f6 0x1cc21c843f091e 0x1f244c584e7000a)) (q (w 0x138410084df0706 0xf6221883f0a26 0x19f405582bd0f7d 0x1ce33686770cd6) (w 0x1a8a073c48f12e1 0xf43ef40fb91e2 0x110c28987c91316 0xcac0168182807b))))))))) (q (q (q (q (q (q (q (q (w 0xe2c3ef818385aa 0x144c4c587c909be 0x60c01e88ab0886 0x144c26f838b0f92) (w 0x228433e403d8886 0x93e12b86828307 0x9c628384171289 0x19b433585290ce1)) (q (w 0x9c435f80fb0efe 0x1024280897109e6 0x1304264848f094a 0x79408a8981030e) (w 0xe0c1c580fd03c2 0x1f2400484e109be 0xf422185131316 0x1464128892883cb))) (q (q (w 0x19ac0558073057a 0x62449840ab8cda 0xc54260848d0bea 0x123c21d8137033e) (w 0x79400380ab0efe 0xe0c01e800901f6 0x262c3e484df0716 0x13ea055c5130886)) (q (w 0x1e041278073102a 0xc54260846d0bea 0x10ec08c8137033e 0x1afc0558271091e) (w 0x1c27082010716 0x7943e4803d0012 0x144c4c584df0706 0x11b427d40ab8886)))) (q (q (q (w 0x67c30982570982 0x46409b82730d06 0x138410080e70876 0x2405584f30d7e) (w 0x144c4c587c9007a 0x60c03940e78886 0x262c05584f301ce 0x144c26f83830716)) (q (w 0x184c45740738886 0x19bc35f82730d06 0x67c260846d09e2 0x129421d8119026e) (w 0x24270820100e6 0x144c4c587c9007a 0x213429d40738886 0x1041cb866f0d26))) (q (q (w 0x11b424584ff0e1a 0x13a407d80b30d46 0x79403984ed09d6 0xe0c01e80070012) (w 0x1f2426f84e10716 0x110c28984e71316 0x18a41a58682807b 0x166c10086bf1246)) (q (w 0x110c1c985870be6 0x20ec4bb4073807a 0x1afc49186a30d26 0x1cc11b87b30157) (w 0x160c0344073807a 0x82430983e507ce 0xd6c4bb87c50faa 0x19bc3518683099e))))) (q (q (q (q (w 0x1a8c1df834a80d3 0x1afc35a8069041e 0x190c07d868309d6 0xd2a034c40d0cde) (w 0x1afc49186830bf2 0x39e01e86b48167 0x26b407380b30c51 0x1a601e806900e6)) (q (w 0x2064039c3f50cdd 0x39e27580b38d06 0x19ba034c03d00d2 0x67e40c81898ef6) (w 0x1a603484f3007a 0x25cc3ce84f10d95 0x1a9c378836a83cb 0x19c0cb83ec841f))) (q (q (w 0x1f1430983290b06 0x71410581e50faa 0x22fc31540678ce6 0x10d438641978c42) (w 0x1d44244805d06fe 0x79628685010916 0x9e44c2831306fd 0x79413b81e309fe)) (q (w 0x1ecc2c3850d070e 0xab43ef41e38886 0x93e4aa850883cb 0xcda138c48f0321) (w 0x206412742738012 0x1941548002849f 0x46c16f8845059a 0x154c2c1859f00f6)))) (q (q (q (w 0x257a001c00d01c6 0x184c45683110356 0xff41f280030b2a 0x190c42a86930a12) (w 0x19bc1e18387050a 0x1ad41c484310bf2 0xeb403481e30d7e 0x110c2f94003807a)) (q (w 0x46e279897080f7 0x6e426181ab891e 0xc5c16480210626 0x110c004813106ee) (w 0x15c0f2800a8263 0x1acc1bd83770262 0x11c438340578886 0x22439b41318d72))) (q (q (w 0xbf4279840d0262 0xddc16182c709de 0x1ec1d880570886 0x93c1d680690006) (w 0xc03d803d0762 0xeb403481e30d7e 0x15e4ca86b28007 0x82c35f83b111da)) (q (w 0x8d43d986290d06 0x22601e80030d6a 0xec4098c4f30d65 0x1ecc35a80890d7e) (w 0x19bc01e8003046a 0x2241c485608113 0x1ad400184430e56 0x8d43d986bf007a)))))) (q (q (q (q (q (w 0xec05840038006 0xf4499403b8bbe 0x226001822b0f66 0xc058c4431365) (w 0x4cc4d5800a83c7 0x1c43ae81fd0956 0x78c2f68443119a 0x796001822b0112)) (q (w 0x1ad435f83b10d65 0xc11587b3007a 0x32c0668744849f 0x4cc158800a8197) (w 0x32c138843b0872 0x17b40f2824f09e6 0x8ac04488cd03c6 0xe22183ad0006))) (q (q (w 0x26da044c48f12b1 0x110c04489b90662 0xdd408840898b72 0x17b401481370196) (w 0x13cc00e83aa819b 0xfdc2f6811106ea 0x10ec15682d3019a 0xeaa00ec0090872)) (q (w 0x7ac279889106ea 0xcd416a81e70056 0x7421d84390d36 0x46a00ec5ed0b72) (w 0x17b400583370266 0x32c4b840cd8b72 0x17b42ef837509e6 0x12b40668009005e)))) (q (q (q (w 0x22400e848f0956 0x166c4668443007a 0x18c3d8807c803b 0x3407185bf0aa6) (w 0x215434987f5043e 0x740cf88190c86 0xc2cd88cd0b72 0x2c401e86b5007a)) (q (w 0x1a0a031c189003b 0x2c61a5808989e6 0x1afc33788550416 0xc01e80631032) (w 0x1ad400e859b0f66 0x1f843fa401d807a 0x1a4c0f489ad04a2 0x23cc23382bd0082))) (q (q (w 0x7435f880509e6 0x18e01e80030f66 0x184c1e884f10d71 0xf43d9801d0b5a) (w 0x18c2d6861312ee 0x18e01e87b3003a 0xd5c3ce8767041d 0x13cc27886c10d96)) (q (w 0x24c01e801d0006 0xf435f80630f22 0x1a02031c7b30b36 0x18c351409389e2) (w 0xf8c3634063803a 0x33627988188197 0x190a088c063007a 0x82c10f866f1366))))) (q (q (q (q (w 0x1ad434186290696 0x1afc22180030222 0x152209bc03d0f66 0x9141b980970326) (w 0x16b42c487c5048e 0xa0412b84cf06b6 0x2ac15e86130c1a 0xf9434989770d06)) (q (w 0x4dc03a89ad07ce 0xc00e86b5039a 0x1ecc01e80630d7e 0x7600e86a30222) (w 0x74115803d0165 0x1a1c033862c80c7 0x18a420685dc80cf 0x244a055c6190a5a))) (q (q (w 0x165a088c00309de 0xcfc283818f0682 0x38c18888ad080a 0x188c33f86690c7a) (w 0x186405585c30a5a 0xe5403381110c2e 0xc01e840d00c6 0x8d411582370402)) (q (w 0x25742004063803a 0x2ae40c877a80cf 0x1e7c3ee80e30abd 0xf427881970156) (w 0x8ac03184f3046e 0xf435a8003003a 0x18c1c3807a80c7 0x7411a822b00d2)))) (q (q (q (w 0x1844278894680c7 0x10042de873b0f3a 0xc3bd862101c6 0x18c00e822b046e) (w 0x1acc058862880f7 0x1ec11b820107c6 0xe00e800300c6 0x1e8a031c3830f15)) (q (w 0xcc42e407b8b3a 0x74428b85988157 0x14842a680ab00a2 0x5ec050830b0a62) (w 0xd5c3ac84f906d6 0x3a2055c73b0e5a 0x2be2078413015e 0x1a600e822b00d1))) (q (q (w 0x2a2058c2350039 0x2a61428203037a 0x5d2074c1bf08c9 0x223c2a04111842e) (w 0x7040e1851f106a 0x11f42994137899a 0x74623b8802832f 0x7620f1c2bd0c49)) (q (w 0x16cc32241e58e82 0x10415987288407 0x4241eb883306ee 0x110c22580f68417) (w 0x14140cc8508841f 0x16c1c28832849f 0x17e003805e84e3 0x1a8a161c05d0045))))))) (q (q (q (q (q (q (w 0x18a432186930432 0x13e418287ea858f 0x178c24088770946 0x1cec37685230a66) (w 0xb361c787148593 0xb7e09784470a89 0x13c423581690a89 0x8424384c3061e)) (q (w 0xf8c34b4169894a 0xc462488630860b 0xbee27782fb08d5 0xc4e25b876704c5) (w 0x150c38781d306e1 0x187a0e9c5cb0b5a 0x109c3ac43158f9e 0x16f42d6873b07ba))) (q (q (w 0x13b4343432b8b7e 0xcde13388b2866b 0xcfe0e285e9102d 0xade28d82b70a65) (w 0x184c0d988b9032d 0x106c09241978b2a 0xe2c28a4125882a 0x129c254802e8367)) (q (w 0xd2e1c187128683 0x111c1adc2270795 0x4bc22389b086e7 0xddc3f783aa86eb) (w 0x14041a98278872f 0xf0e28883db130a 0x1c5a1e8c3d7086d 0x189a1edc2d7112a)))) (q (q (q (w 0x95c3ff41e383c6 0x9c1f582f287c3 0xc840b2856b0b4a 0x186030847a82cb) (w 0x188a037c06f0015 0x8660df86810432 0xbce01580290965 0x2224059c89f0165)) (q (w 0x222427684eb123a 0x1a43d243218a1a 0x13a4190822b0fe6 0xb02190c50d09c2) (w 0x1a0c0e285990b02 0x1fcc337860907cb 0x13a4276822b007a 0x137c1c984e10402))) (q (q (w 0x13ac07d83210a1a 0x18f412c867e8727 0x1c9a12cc6550d02 0x96427486b9082e) (w 0xc8427580fb0726 0x13b428684e10402 0xf9c411865887cf 0x13b427580fb04b2)) (q (w 0x13a419086b9082e 0x143427082010726 0xb1c32d42598c86 0x86420b897e858f) (w 0x187c313861d0c4a 0x13a427686b904b2 0xe4c27580fb0642 0x13412981e48433))))) (q (q (q (q (w 0x18a43518683109a 0x86444f82e70cb6 0x138410084e909da 0xe4c27580fb0a1a) (w 0x1a1c45f868483cb 0x9661ae85348433 0x204c1cc82190cd1 0x7941c782370462)) (q (w 0x137c27084ed09d6 0x13b448e41e58a1a 0x143426f81e50706 0x86411581888433) (w 0x7941c1881909c2 0x2cc275850d09be 0x13b426f81e50706 0x1a62059c50d09d6))) (q (q (w 0x195c33f863f01d2 0x190c07486b68313 0x1262074c6830cb6 0x16142ea87d709d2) (w 0x190c35b86830fee 0x132c27681e58cde 0x866059844308a2 0x1bfc3c787db0859)) (q (w 0x20dc2bc80e30aa2 0x82c08485b30d6a 0x1adc34186290cb6 0x133c26586930c86) (w 0x110c22884e30402 0x20bc27680b3089e 0x962105c50d0432 0xaec08e81af0092)))) (q (q (q (w 0x10b409f88cf00fa 0x15ec37f85670aaa 0x4242d980e30af2 0x196c35a8213001a) (w 0x190c35b86830c52 0x82c1c186b30d26 0x2cc227844308a2 0x20bc27684cb09d6)) (q (w 0x1ae2024c50d0432 0x246a03ec6b70b8a 0x1d5c27483831032 0x13ac05984430092) (w 0x126286821909da 0x3ea09fc4e91235 0x3a2024c4eb0092 0x2cc221845109da))) (q (q (w 0x114407441af8092 0x3a605984430092 0x82e35a87c10d05 0x143410cc38f0b99) (w 0x6bc276820b04b3 0x230c47483da8577 0x13a4304876b04ee 0x110c228822b0346)) (q (w 0xc861b080490166 0x110c02483e50cdd 0x2cc22885f909da 0x2cc22183211056) (w 0x13ac35982bb035e 0x13b43ea867e835f 0x6bc34a82bb860a 0xc16059844f09d6)))))) (q (q (q (q (q (w 0xc1427682590311 0x6bc221804908a2 0x19aa12cc0b3089e 0x6243c9875709a2) (w 0xfec276867f1256 0x1a6420a80490a1a 0x964312821f0886 0x114422781af0c7e)) (q (w 0x6bc34a82bb0166 0x12627580b3089e 0x1ada0c4c5470c39 0x1a020d7c0b30886) (w 0x10540f2425989da 0x114422184ed035e 0x206403e41af8166 0x110c3ab838309d2))) (q (q (w 0x14340d784eb0166 0x13b402486a301d2 0x137c14984e28093 0x85410f863880fb) (w 0x2cc4da861e8167 0x99c1d986128167 0x4f2074c2130dea 0x268a09ec1bd0426)) (q (w 0xccc258897d0052 0x6bc4dc82fc835f 0x19b44d286f6835f 0xa4e117887e83cb) (w 0x1aea0f2c1e50d01 0x1a4c35a86b9068e 0xbf628a87c88577 0x13ac4a780b10896)))) (q (q (q (w 0xcc416a89a6860b 0xe2c20580a70756 0x13ac0038305080e 0x112c3e480b109e6) (w 0x1e11a894f0df2 0xeaa0d7c2f7035d 0x235c00581af014e 0x101c1c5840b0022)) (q (w 0x1f2405884f309d6 0x8d44a786f90896 0x2c422587c90a2a 0x1e00384eb129e) (w 0x29e02683010d05 0x188a0d7c85311b1 0x1f1211ac3110f8a 0x18ca17bc681134a))) (q (q (w 0x6bc17b80a7046a 0x23fc00384f30d7e 0x15a432d40a789d6 0x212c31486a30d6a) (w 0x6bc1c58714835f 0x1c053894f09e6 0x117c34140a789d6 0x3fc06285770d72)) (q (w 0x26343148267009a 0x103435f86a305ce 0x5fc08b41af8cb6 0x55c3ca8273022f) (w 0x440d7822f025e 0x112c27984eb014e 0x1e52003c007129e 0x792053c157022e))))) (q (q (q (q (w 0x8e443941178576 0x45e279811682af 0x25c20d7c38f10fd 0x253c279848f02ae) (w 0x225c32d4157800e 0x24fc309866f0b06 0x10ec08c840d0d7e 0x13cc27581170162)) (q (w 0x6bc4a781570896 0x45e0038239129e 0x45a096c12d11cd 0x253c22581570ec2) (w 0x253c00382390b6a 0xe2411c887e800f 0xabc1f783aa822f 0x18c4c183cf10c6))) (q (q (w 0x104062865a80c7 0x11b418b82e706fa 0xbc16987fb09e6 0xb54485805e82af) (w 0x10e40a681570056 0x1afc28a82010876 0x13ac37c811700c6 0x112c26f887f045e)) (q (w 0x1452015c12d000e 0x544174834d069e 0x35202fc2d1087a 0x3b427983a9052a) (w 0xddc1be85f71242 0x182031c00b0122 0x184c30c85830a5a 0x22bc3414061881a)))) (q (q (q (w 0x11b4279806101ab 0x145403182e30986 0x18626f84eb0d7e 0x1841e783f1072d) (w 0x534167800b0122 0x10ec21c81190252 0xac096805f005e 0x1be422584df022e)) (q (w 0x21fc117820109d6 0x8bc08d402b800e 0xae015848f10fe 0x194a02fc77f0cdd) (w 0x1864c78621042a 0x13ec142847112a5 0x16042c1873b04ce 0x18433784eb0f7a))) (q (q (w 0x4bc32d84eb0d7e 0x18e00381170232 0x246225822f014d 0x9cc04881ab0875) (w 0xe1c008844b00c6 0x18e00381170056 0xbf2048c6e9085d 0xac1c180630162)) (q (w 0xae00384eb0896 0x11443894063926e 0x3b642886c8814f 0x46e0ba82671021) (w 0x46a094c4f10db1 0x8240de811b8212 0x5461c484e4825b 0x10a20abc05b1219)))))))) (q (q (q (q (q (q (q (w 0x6ae26584f906c6 0xbe01784af0f19 0x194a0d7c8af1249 0x1d6431b41e5850a) (w 0x1c211ac6270c56 0x1540054005800a 0x15605880688017 0x6ba034c215066d)) (q (w 0x87c34f407189ee 0x10a408182b6835f 0xd9a139c51d0856 0x98a14ac4cb099e) (w 0x1a32055c72d0156 0xa1c28342af83a2 0x24f215dc497056f 0x12c29542d190ee))) (q (q (w 0x63c29e42e38792 0xa5416542e98652 0x33c00242f78206 0x4cc0fc871705fb) (w 0x143c48043018456 0x1f8c036802301d6 0x4c0428185010e 0x20bc02d81570e3e)) (q (w 0x8ac2dc81170712 0xa0c06c82a480db 0x6161c1871481d7 0xda2141c2310b69) (w 0x99c3ac4305884a 0xc5e1f588c68623 0x22da190c2850221 0xc92194c4d30e7a)))) (q (q (q (w 0x10ba192c76f093e 0xcde29884790216 0xffc200830701b5 0x714108886e81b7) (w 0x21c28987a08423 0x21e02d8389105e 0x72055c3b70155 0xcbc259401d8456)) (q (w 0xef4405432f8982 0x2261cc8088868f 0x26721a6c2290e05 0x1ac042434f8512) (w 0x1ed417582ad0016 0x3c0938355071a 0x9ac1e2873e8017 0x250445a8642810b))) (q (q (w 0x114400980870cb6 0xe2411884e5132e 0x3dc32d40138cde 0x1cc430540878d06) (w 0x49e15e847111e6 0x1922175c1a71221 0x1b721aac29b01d2 0x4424436389e2)) (q (w 0x7cc29b400180a6 0x1e521b3c3170a7a 0xaf43054369889a 0x19d44a1812c86fb) (w 0xe2624986d6870f 0x131a1c6c9af0d75 0xa921c9c28901b2 0x14b40a081f700f2))))) (q (q (q (q (w 0x1e630c85650b06 0x16540cb80eb0dd9 0x542075c21f036a 0x1bac35141418462) (w 0xfe20a8c6930d7e 0x22220cbc02d0052 0x13c434141f78a26 0xe5e27788188463)) (q (w 0x6ce4c581b30ee1 0xea636283e30d99 0xf8c065829b0d85 0x17a065c96f0752) (w 0xea648284490366 0xa1425b807901d5 0x1acc3378477036a 0x4642fc86430c52))) (q (q (w 0x6cc35f86a30876 0x123c48289ad0892 0x13bc1d48495092e 0x1e635d83a9071a) (w 0x7ea075c38d0a09 0x14ba09ac135125a 0x1cfa0d9c41b0392 0xef439f41c984ae)) (q (w 0xeae1cd85988753 0x1bd435d43c5882a 0x264c11a43cf8e76 0x97427b82030d82) (w 0x1d6427785750e76 0x6fc1b0843301fe 0x3fe2ba873b04ba 0x53436785b905a9)))) (q (q (q (w 0x66c25f81b90a26 0xcc40108169061e 0x11ac27782b105f6 0x110c2528545107e) (w 0xd2c40e414d89ee 0x24d20b4c3cf08a2 0x7341208203078a 0x1de40b48575037e)) (q (w 0x57c1e78941029a 0x11b42c5828112ae 0x13bc39d879b0de6 0x5a639d86f31282) (w 0x253c20a83ab0d49 0x3fc0a681690d52 0x1de40af83cf1282 0xa043cd846d12ae))) (q (q (w 0x162c39d81bf0de6 0x17c4242864081ff 0x6fc0ec8711039a 0x94047414d84ba) (w 0x5a6228834a82bf 0x5ba0b6c16d12ad 0x2f44ab877902be 0xd940238599011e)) (q (w 0x13f4250858b037e 0xedc39d88b704ba 0x15342b5800102ce 0xb2c29085390aba) (w 0xc342c581bf0686 0x97427e80a30942 0x15d412e81dd0e76 0x1cec250894108ba)))))) (q (q (q (q (q (w 0x145c4b14001837e 0xc342cc80010086 0x1cec27e80a30942 0x15d40df825d03ba) (w 0x15341a185208003 0x97427e84a1061a 0x87435e40438e76 0xd9401a804300a6)) (q (w 0x28c3f680ff0002 0x9740ee873b09fa 0x5b2000c575037e 0xe40478025017a) (w 0x162c0df87af02ce 0x14e42b585210aba 0x5e412e84fd061a 0xe6c000873b0942))) (q (q (w 0x3c404c84230b32 0x6fc14089570ef2 0x97427e80010b16 0x1d3a000c73b0942) (w 0x183a012c02307aa 0xd5c19540359282 0x8cc08988608073 0xf1c410404380b6)) (q (w 0xb5c41682fc80a7 0xb0c1ec408f8e2e 0xbf40fc409987aa 0x1c427c40bd83fa) (w 0x19241c386d680e3 0x4f433540f18cbe 0x57e32b86a10c7e 0x190c35f813d0cdd)))) (q (q (q (w 0x2a432d413d8cb6 0x2408a40a98d7e 0x144c3ab4009830e 0x31c0fd41678706) (w 0x48a063c8e30192 0x1bb2064c5410ac6 0x6d44414123892a 0x8640d1416d88ee)) (q (w 0x8ac289803d02ce 0x2e229800a82df 0x56e0ac817f02b5 0x10421682b306f1) (w 0x5fe13381df0afa 0x7f20c3c5390ae1 0x1e220cdc22d00d6 0x83433c41a38436))) (q (q (w 0x1aec3e3885883bb 0x1a0c40c894f0886 0x110c4a741fd819a 0x6d43dc42039032) (w 0x112c22486430d26 0x20640668683129e 0x80c35d84770d76 0xe5c35c41b583fa)) (q (w 0xe34066819083fb 0x141a0c8c1fd08ba 0x1a0c140845d00c6 0x22d2066c819019a) (w 0x6d44c5865b1282 0x6d6066864308ba 0x22606681cd0111 0x22432d80030ef9))))) (q (q (q (q (w 0x6d43378191050a 0x253a044c1fd1032 0x13dc28a83990006 0x22627986830112) (w 0x13bc35c80630f89 0x18e04484f30d06 0x226023804f0df5 0x4e2031c0631031)) (q (w 0x13c434740cd81f2 0x4e61c8889281f3 0x1bb20c8c4ef000d 0x92a0dac317049e) (w 0x1240fec4ed09d2 0x14bc1ce81a08407 0x80c35f41a18bae 0x86e27686be8407))) (q (q (w 0x1ca0c4c1890c7d 0x67c279868300c6 0x67e278894080e7 0x8ce39d84f112a1) (w 0x23211ac7f104fd 0x189212ec031012e 0x1d1213fc657009a 0x1424180827d0076)) (q (w 0xe446842b18456 0xbe4169833b067a 0x13bc03586b307e6 0x1d1416b81350266) (w 0x141413e848f071a 0x18c35a82b10a12 0x1e447b80730456 0xd6a01cc36109ee)))) (q (q (q (w 0x1cc47b80390896 0x8bc28a88ee8073 0x170c3fa413589ee 0x1aec3b9822f8c2e) (w 0x18c27b8515104e 0xac635a83bf00e6 0x13cc07d81510d75 0xefc01c8135010e)) (q (w 0x11241b0807309ee 0xe647b82b10d6a 0x15434181910731 0xe41b0894f09e6) (w 0x70c0e0851a80ab 0xbc417787770dda 0x234c4a083a108c6 0x1e6c30684f10ada))) (q (q (w 0x179412783170cb6 0xd5c01c84b50862 0x1acc1f187d50d06 0x4d635a83bf00aa) (w 0x4e431785c50c61 0x13c42d68235089e 0x1e6c3ba86130a0a 0x1f5434183570072)) (q (w 0xefc02a86b307c6 0x4e609a80730d6a 0x1f3c32b89990c3d 0x185c2d685c30fe2) (w 0x127c0da42358c26 0x222c29983e30bca 0x197c11a88b9114e 0xe403983bf0272))))))) (q (q (q (q (q (q (w 0x1ad402a86b307c6 0xc40284039826a 0xdb41d187cf0782 0x185c2d6856d0b86) (w 0x1461ab86130c1a 0x142039c3bf0465 0xa742a087590a96 0x1cc2de8401109e)) (q (w 0xefc284824f062e 0x1a0c01c81cd07c6 0x15435983e30faa 0xecc30e40398d6a) (w 0x1560de863a80a3 0x190a028c0510d75 0x15dc02880690212 0x1463cd82670c26))) (q (q (w 0x4f2039c74b00f1 0x190a03cc3b709ee 0xa0c03c40e981d2 0xe2c03984f30d66) (w 0xe427b836103ee 0x3a6074865a826b 0x3a405980510cc5 0x13cc35983b7026a)) (q (w 0xd840fb838b00e6 0x1aea028c03909ee 0x1cc02888df06aa 0x13dc1b081f70716) (w 0x81433740518072 0x99c48286290526 0x15dc32d845509ee 0x14435d87730c26)))) (q (q (q (w 0x1cc27986b3076e 0xd8401c838b03ee 0x3dc341405189ee 0x1d2404a84c6826b) (w 0x184310828d020a 0x267c14984770502 0x164c01c83fb10d6 0x4d422a86bb01fe)) (q (w 0xe2c03980510d06 0x196c27b83610072 0xd8401c838b00e6 0x14601c81f709ee) (w 0xedc026899b0cdd 0x1f2039c65b0c52 0x83c4c4407d8a26 0x1a0c32d823b01ee))) (q (q (w 0x1acc4a784f3000e 0x1e1b0803900e6 0x1acc45a80550e01 0x26444a786091012) (w 0x25040288513059a 0x15601c8007071e 0x154082c38d00bd 0x4e61c6850680ab)) (q (w 0x4e416688e10efd 0x1c02a865303ca 0x13bc35940078072 0x239a09cc07300ab) (w 0x1aca09ec48f0232 0x134062407380e6 0x3da062c62108ee 0x3140f886f7027a))))) (q (q (q (q (w 0xb9c20680ff0b02 0x1cc4a784f30d06 0x2412030c6bb00c2 0x4d4039c23910fe) (w 0x196c030838f09ee 0x1cc03c40c58072 0xe3c06284f30d66 0x196c27b803900c2)) (q (w 0x184c15e81d280c3 0xedc13384fd02be 0x3c4359841506ae 0xe3c1668991129e) (w 0x144c32d805109ee 0x1c09c803900c2 0x144c07486ba800f 0x18601c8007105a))) (q (q (w 0x144c03082931209 0x13dc01c838f105a 0x1f941184061800e 0xf744a085ad0c26) (w 0xd5c1db804d0626 0x1eb4359899f11be 0x1c1b084f70322 0x1932039c05100c2)) (q (w 0x1bac33140798dd6 0x14403c83b706ae 0xedc1ab807300c2 0x11dc18940798d66) (w 0x1acc03c869d04fe 0x39203cc05100c2 0x249c2778941071a 0x1cc03c84f30d06)))) (q (q (q (w 0xd840a6407380a2 0x1e41be865680f3 0x22bc30985cb0aee 0x80427789410d72) (w 0x253c279817d0d06 0x144c44f806100a2 0x1e603980070072 0x16a429982610461)) (q (w 0x1d64183848305ba 0x184c4228951096e 0xdac2d785ad0b42 0x187c31c82bd001a) (w 0x18402883fb0cae 0xe4289889f096a 0xedc1ab8073000e 0x1aca006c0790d66))) (q (q (w 0x4242a740c58622 0x394034862481cb 0x16b42bb81890212 0x14406286130b96) (w 0xe4289889f00c2 0xedc1ab8073000e 0x1e00680790d66 0x20243cb81270da1)) (q (w 0x40434c400d9282 0xaf4022804b0c7e 0xdac0f182b9057e 0xc4c30985cb0b5a) (w 0xedc1ab8361096e 0x10341f0874280c3 0x13040d484f10d06 0x804006806108da)))))) (q (q (q (q (q (w 0x1fcc02884e11316 0xedc1ab85130432 0xe401e894f0d66 0x71c3cc4069800e) (w 0x11402585430cd6 0x78c21082bd0906 0xd842d6836d06d6 0x1acc1db835700a2)) (q (w 0x1a4c40f876a808b 0x184c3ac825106ae 0x1acc10c84dd008a 0xf40288513129e) (w 0x1bf2025c039000e 0xb6c45c8317064e 0xaf447985af0b42 0x17c0bd84810d26))) (q (q (w 0x86402286130eb2 0x144c4a786b3076e 0xe4003803d00a2 0x12c19e80ae808b) (w 0x1acc3f98061008a 0x253c0cb818b0052 0x1c2898219007a 0xea022c0510072)) (q (w 0x114115875d000a 0x8643f9836100d2 0xb401c80070a26 0x174c09040058052) (w 0x69c4a882d70c26 0x142478341034a 0x253c35983b70052 0xe428987f3007a)))) (q (q (q (w 0x8413d4005800e 0x184c2c182c08053 0x3427886830e86 0x8643f980510bf2) (w 0x1acc1db83570a26 0xe4003803d129e 0x1c5c047803a801b 0x340b7822b019a)) (q (w 0x8643f9803d06c2 0x1401c80070a26 0x2532003c6bb000b 0xedc0a84005800a) (w 0xd8400286b301f6 0x16003805109ee 0x190c12b820902d9 0x1435140078cde))) (q (q (w 0x264c44f807c800b 0xe0c0e688f70a26 0x1bcc30985d1000a 0x1f64321400d9282) (w 0x250437986130b96 0x29c482400d801a 0x141c184f7001a 0xe0c05388f6801b)) (q (w 0x3dc1184039800a 0x190a01dc00d0072 0x8c414081bf0236 0xec28984e30402) (w 0x3400283830072 0x21e40e1808c801b 0x15641ae83a304ba 0x93c13381b50a82))))) (q (q (q (q (w 0x18342b685090512 0xed41d040398f36 0x13c4368403b85da 0x1161e38532807b) (w 0x141404b83230071 0x133c0e083a30742 0x99c3b6886903be 0x141424d80388097)) (q (w 0x1da402540398faa 0x1d34357404b8f36 0x250437940518d62 0xc404b853e80bf) (w 0x9142f78193017e 0x164c2bb858b03b2 0x18612981bf0b2a 0x1a620a832505a1))) (q (q (w 0xb42039c1bd10bd 0x10942d54079908e 0x5ac124407d8996 0x226c14f85590a66) (w 0x2194298408d8502 0x28423c408f813a 0x42423081a303ae 0x1b2c2e78646813b)) (q (w 0x1afa050c6cd0cba 0x2312053c4ed000a 0x1f3407485e70456 0x250435d86430d72) (w 0x2be3d68185071a 0x31605384f111ee 0x3406281670cb5 0x2be27880a7015e)))) (q (q (w 0x190c34983450d75 0x270403186290d6a 0x742dc8515105e 0x2bc27b80a70456) (w 0x3161f180ea803b 0x1eb4278838d0142 0x286057801d0d66 0x200c27d82670cb9)) (q (w 0x187406f8038819b 0xec408481030c96 0xec418a83b10096 0x18c35a856d0166) (w 0x28422181410f5a 0x185c2e1860d014e 0x2bc0cf801d019a 0xec4f10d66)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,229256563482677),(1,1121528813870030973),(2,16711843965),(3,6715371516294735577147),(4,130305215496357),(5,596755108429326495972593049753),(6,1121522766152966197),(9,75264524655613615191072822),(13,37480832969676653955743772),(14,9187519000080597573757),(18,8302007727800288903324),(19,222656339492894),(20,77380144848956865694507176),(21,1121524965579645097),(23,8671014676764122529950),(26,1053911040402096184),(27,104575551794423932041486355),(29,104576031423285595912945741),(30,126456387420262),(31,873787398487720084),(33,1013427026294808729),(34,14499703843022124187676),(36,16980582641),(40,9298276022411609145397),(41,1531292598487629901),(42,1925210),(43,8389501018),(47,208922913775669),(48,6510928334176216541603665642192949),(49,136904231067743),(51,871580518082181119781569806428),(52,126043725126588448725254172),(53,873798943896707223),(54,75264155626141707432009881),(55,873798943896756375),(56,14020534418896506036332),(57,1396146674501853231),(60,8458705747356076461236312177098780),(61,4612172440176251281444),(62,544989986441961492),(63,990909029164458135),(66,563016480384811037),(67,131953879056552),(68,25692477869176789232009237),(70,777453548306330980315197325340),(71,1039986911791292881122779037728),(72,563009331613106212),(73,129206844031034),(74,3542126168214151061528),(76,8301994212053134778540),(78,7870337533855223367627615618089001),(79,6491123774565774360724352868352029),(83,16711844027),(84,138550545145876),(85,1878069770197835800),(86,123157987205275),(87,1121520014824235133),(88,1121528813870031017),(90,1135028614817333413),(91,1116976278525124663),(92,270367),(93,594281041112291349212685435016),(94,828762947891519640),(96,1396146674501828639),(98,131957099602011),(99,828762947555885205),(100,23576045938032805247467550),(101,9298240003519054299231),(102,14020534401300226211931),(106,208919692550252),(109,871542734464583951421389783084),(115,139103254823094),(117,16108044382),(118,1053968771675185248),(119,195720317820963),(122,11363464596172608692259),(124,138554236698682),(127,1878137942200246325),(130,16108044470),(131,59152836550375828698353982977071194140),(134,22971509232241996432949276),(136,1891580571093024821),(139,1121523315103834265),(145,1765473183785664542),(146,1324112719359836199),(148,131953945608298),(150,562984041973194793),(152,1531994),(154,131953878958133),(155,886396200846176695743599157278),(159,139103657476190),(171,959367338091905177),(173,8560118007651766681736),(176,1914088669464338473),(178,235231277369251942769885536290),(179,9187564039926906806453),(180,1121528813467639977),(182,4612194959274168221737),(184,96725429042773705840017453),(186,1891580567133552693),(191,7708197155790864014957416508989476),(193,1135009372893061174),(194,1121528813870391509),(195,167680623869980),(198,12483723315),(202,24025817135),(205,7158160952250988773529),(206,131954214576300),(208,124825760321310163221569586),(213,14021128846213328314451),(214,4169315483214023999516),(215,6490564214786541294169268628471833),(217,227054654545955),(221,131954080358574),(228,563016480049291320),(231,15385147566257502584885),(232,1711436585461620827),(238,1080963974248136761),(249,213862461562910),(254,2072816),(255,8818593132952688189590),(257,2039932),(261,15033909339),(264,4464593996081776746537),(269,1532028),(272,92369178271801),(274,810731503931039785),(279,1715994613531787356),(293,16108044474),(295,770095),(298,66524413337641),(300,139102448681018),(302,1270046982769172501),(303,1697925786579460155),(305,1531292598890307604),(312,1139534415078531225),(313,118790096345335697382801426),(316,139101912670389),(328,7583752239),(330,15384967409075583623204),(331,1040435979876753577),(332,13893099706),(333,8389533799),(339,170427993727014),(343,114856808138283408859815994),(346,195717969240100),(347,901167),(349,925743),(352,11438017255881013788728),(355,7822320306145646018642),(356,567652135047507518371654696788342975217692),(360,1032550196237012590649919389724),(367,1085496718316200105),(368,1117009269243183173),(369,37783396357874051482624025),(370,77379849651506592546889925),(371,102266796671027),(372,1751961284318208030),(373,131405465510039),(377,131407344877727),(379,1878047777616207907),(386,762600988545306953025147281458),(388,11363739314099469885459),(395,745503),(397,1040435979809628329),(398,663631),(399,544992186270965845),(400,1891580571092967477),(402,196819494387791),(404,563016479579480093),(406,9445818463006825767088),(407,633898146602663654818626011310),(410,139103254085690),(411,117278939093348055045808156),(415,29621708125842119395303462),(417,208915598319661),(419,1711436583984865309),(420,7140240110045289805723028951760968),(422,959370087005331609),(423,175925887434783),(428,216059739791394),(429,1044962119425368233),(430,218259165700130),(431,7584047183),(433,138551015473258),(435,213862192996398),(436,69822882502625414641688712),(441,1085494516071702697),(442,1085494516138827945),(446,1603340848153141321),(452,1135039062928752751),(454,16108044399),(457,11806479187917416947737),(468,4612231004014105788445),(481,626470506366942362118397460648),(485,1044962119492493481),(488,9335137998564702724284),(489,4132548110150694977566),(502,3542202753600092225566),(506,6308716599),(513,66528037658660),(518,12483739711),(526,1116991672023973949),(527,1878059874593038386),(560,544994935116832809),(569,195720251088973),(572,213312839983132),(574,1711436585461522509),(575,1711436584387567645),(651,26106159122),(653,216058464321554),(654,26374594578),(655,218257487577106),(658,544994935116857380),(659,3449209),(662,3547457),(664,213310356422684),(665,216059135492124),(666,217708402933788),(670,213860246470686),(672,217708537167902),(673,231453774987314),(674,1085496718383702182),(683,3186971),(689,3252519),(691,3481897),(697,4464494904794943995929),(698,3416373),(703,3383607),(705,3449143),(709,3416379),(711,3416411),(712,1603340847884378153),(716,229254751731762),(721,3219787),(726,3449173),(728,1040432131384615062),(731,191869879681052),(732,1121523315104096440),(733,208915598811195),(736,6913007695),(737,3514721),(738,7181492318),(740,7584178270),(741,3449189),(746,3481959),(748,3416427),(752,33854018603831621241389086),(757,3481969),(759,1414164371814653978),(767,563016481458847800),(768,1711499815500619836),(772,15705358435),(775,563016481123041336),(776,12483739742),(781,1085498367583789254),(800,954862088324022309),(874,1135043461647220856),(882,136351657132089),(883,544989436484976690),(886,215509513912350),(887,2877989338365145890834),(889,208915598770229),(890,208915598811189),(892,1121523315305259177),(898,66527030706212),(900,1630371791967707210),(908,4464382312605236477972),(909,27649843256),(910,544996034964029478),(912,195719982514212),(913,1711471770639016027),(914,7584145470),(918,3416405),(919,1603343596931948585),(921,1085498367583641769),(922,27918278712),(924,6510305342),(925,3416445),(927,563016480049299512),(931,4464607518428148195369),(932,647230),(936,139104396091548),(937,3416421),(941,1873531533873578016),(943,1585320401323122720),(945,196820165517350),(946,196819964190790),(959,901175),(961,1957950),(962,68727597793340),(963,562982392705753110),(972,3136257265096450080786),(974,208915598762076),(978,15705358518),(979,11437526295343385714710),(980,195720318345284),(981,11275280441),(982,136904701305001),(983,208915598762044),(987,1603350193397932105),(993,1531278304836354068),(994,901179),(997,1531277205727518793),(1000,16980377695),(1001,11363464596172608708628),(1002,770107),(1011,1711499812279394396),(1012,1657393389933281360),(1018,1585390224338042972),(1020,1053944575775555645),(1022,1053925883809447993),(1024,66527634685988),(1027,6510043167),(1030,1711436584387518493),(1031,15385147538217070002205),(1037,98967321780281),(1042,1603340298128564265),(1044,1878054926186668085),(1047,1153058408100192409),(1048,2878034383708946268188),(1052,213860716535842),(1054,11363739317399145783337),(1056,15033401403),(1057,544968544220520489),(1059,208915598368813),(1062,1917027),(1063,193520556802127),(1067,1603350193733214249),(1069,2580789),(1071,1396146674501828655),(1075,66527030820914),(1078,15033163867),(1080,76171477274741064618967096),(1082,7018411948854286449054533474811925),(1083,229256563843149),(1084,37782326334113491792052244),(1085,93091900048575592447320089),(1086,432395046411943966),(1087,1121523315305283753),(1088,1878069771338784859),(1090,6107414559),(1091,1711436583984922653),(1092,1153058409979584713),(1093,25502392365),(1094,1387139475112747028),(1100,11363685296194319745077),(1102,68727597834293),(1105,107605761446326966176481300),(1106,1013430876733087897),(1108,195721459228708),(1112,843823),(1115,1711436583582212125),(1116,208915598581789),(1117,100065759666233),(1118,1697925783156621341),(1119,6510305335),(1120,25234309241),(1121,94569275646117),(1124,794655),(1125,11216124833512066236456),(1129,8376912496917237589239450678476830),(1130,1071984270166646959),(1132,102266661879860),(1133,122607896027295),(1134,1076461478293659814),(1135,1135039062929211444),(1136,1053968768722395188),(1138,107212988154007),(1141,8486457105753718923357),(1146,544757999817130445397331189810),(1148,106393958312964498731548764),(1149,1135039062929260602),(1150,206720401080441),(1154,16913400038),(1155,136351656124469),(1156,1135035764393869423),(1157,113263121064133),(1159,824258248953856148),(1162,1135006073419169829),(1163,128655343566911),(1164,138550948364351),(1167,1523775),(1168,106663500767381),(1170,9298167936026860560442),(1171,1080966177231274096),(1175,102266662002749),(1180,15705358447),(1181,15705358522),(1184,15704498285),(1188,846777347407683732),(1189,138554169589859),(1191,1884379),(1192,208922913775708),(1197,1603350193397997645),(1199,114852564986309594742898732),(1200,14020561426196525269084),(1202,102761830983068566870712357),(1203,11806461176817845182512),(1204,36573142359167619555549221),(1205,1860040527677186101),(1206,810731503931039768),(1207,1135039062929571936),(1208,12483739758),(1210,208919692550236),(1213,126455917600820),(1232,1135039062928982040),(1246,76168968220261088685293666),(1247,107603032030833776471711840)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2443936,get4 s2443936 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2443936 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x3b41d8822f09f1 0x18c4a086b30a0a 0x170c2e288f88073 0x1acc1d8879d0c2e) (w 0x22042de83b100ce 0xe2025c6b31282 0x29c0f784f10026 0x12a009c0af003a)) (q (w 0x25bc28a882f09e2 0x7427b80130196 0x13cc10d80a7015e 0x760d085c68027) (w 0x1fd201cc5c9082e 0x18c35a86b30762 0x250406686170b86 0x45c27686bf0d66))) (q (q (w 0x13c401584f1014e 0x29c0c281048057 0xae009802b09e2 0xe0c03180b101d5) (w 0xac27686bf0df2 0x1dfa015c4f1014e 0x13c43378003071a 0xe27686bf0026)) (q (w 0x190c35d801d0e5d 0x6f4282884d0d72 0x4c337865b0d66 0x6141c680030056) (w 0x7627984f1014e 0x19744df81bd0071 0x19bc06286cb0d9a 0x74001802b0026)))) (q (q (q (w 0x191a01cc13109e2 0xa1445f865d025a 0x7401580130cde 0xc01c80490d7e) (w 0x4c3d240038262 0x237a001c4f10006 0x4e10184f7001a 0x4d431c828102d9)) (q (w 0x249c00985b90402 0x80c0018683125e 0x1a0c0038202803b 0xc00e822b081a) (w 0x16e448240078d76 0x1e10184f7000e 0x19bc043806d0c51 0x139422c8209043e))) (q (q (w 0x190c00183830402 0x5b43214007800e 0x1a0c101828104ae 0x1e35d80070006) (w 0x80c27b86f91209 0x1dc3ad401d8706 0x18a405480ff0f0e 0x24bc27b86830cb6)) (q (w 0x103410082030006 0x1eb443f81170cde 0x741c180030026 0x3432d4007800e) (w 0x361018007030a 0x6ba009c0030581 0x1a4c31487b704ae 0xfac42384150c86))))) (q (q (q (q (w 0x1d244a786b30d6e 0x1d4c39d85950faa 0x103400985810b06 0x8040068167046e) (w 0x144c0b484e31112 0x80c1c18007030a 0x80a003c0030d06 0x1aca002c007000a)) (q (w 0x1f4435f400789d6 0x1a0c140850900c6 0x1842001c0050006 0x1184330400587c6) (w 0x17f42ec84690c96 0x19ea006c60909aa 0x4e00188bb016e 0x1b8c34782550ca1))) (q (q (w 0xc22d401d8006 0xe600184568057 0x1992024c0030c69 0xc357404b8006) (w 0x19e00186bc80c7 0x1b7a036c0030dc5 0xc36d40778006 0x286001864e810f)) (q (w 0x8f2053c003047d 0xc36a40a98006 0x2c60018906815f 0x21c2059c0030839) (w 0xc17040b78006 0x32e00186e4818b 0x1952001c00300a1 0x67414b405189e2)))) (q (q (q (w 0x1134097836902b6 0x85c32d400f801e 0x37e40d80a0819b 0x1da043c7fd010d) (w 0x230403340e583ba 0x2e114800a81d3 0x9201dc3570075 0x26f403640258702)) (q (w 0x3b610a839281d7 0xfe2039c20700e5 0x133418240f1872a 0xd4419c84be81ef) (w 0xb94199831881f7 0x60422381b881ff 0xd4425584c5097e 0xf2c1e14101805a))) (q (q (w 0x230c05e8114822f 0x9dc0f08117088e 0x104446d80f0822b 0x31a08bc1eb018e) (w 0x243c208840f0102 0x53c0a280fb0103 0x202063c22706a2 0x31c197832d0296)) (q (w 0xb411381f903f6 0x3fc262408186a2 0xa40dc802b065a 0x9e413b82990102) (w 0xb4288850109da 0x874314402986a2 0x125c091402d80ce 0x31e1d880548103)))))) (q (q (q (q (q (w 0x3ee0c682470d05 0x19ba06ec0dd0359 0x57207fc067041a 0xaa08dc0110072) (w 0xae25f84c502a6 0xac25981a511b9 0x144428081150052 0x45c08080288057)) (q (w 0x122401285010056 0x80400f802106a6 0x13a4003851101fe 0x1d42014c3d7114a) (w 0x9e40f4850100ba 0xf5c10085110052 0x8c08982208053 0xd340f481e700ba))) (q (q (w 0x19c07f820104f2 0x88c20186328047 0x79c27480fd010e 0x19c07f8201069a) (w 0x13a4043402b8052 0xa431980fd0806 0x4ac0dd408780ce 0x4401c811b02b2)) (q (w 0x4401580290176 0x3fc0338221004a 0x8c00f80210402 0x4411180868023) (w 0x19a008c27100ce 0x5240cd401f8f56 0x1ac01f80ad0106 0x7c087837f058a)))) (q (q (q (w 0x8040ab805b069a 0x8c1ef801101fe 0x7e11186288023 0x22008c0670022) (w 0x17404c81ed1292 0xf4424587510912 0x15040b1835c8013 0xe7c24e858b049a)) (q (w 0x219c2fe83eb07d2 0x71447e83f50efe 0x1b2c3438673082e 0x16003840d000a) (w 0x39a010c7390d69 0x24e44b8402389da 0x2a40a38155087e 0x7a41bf81ed055a))) (q (q (w 0x1224245805d0132 0x13b408283d10ea2 0x92a011c023114a 0x2601184ed0012) (w 0x92a011c4cf0749 0xf5c004402589da 0xa610580068013 0x26004802b89da)) (q (w 0x2201cc86d0a09 0x1e0c262400989d2 0x181c29682a10352 0x1444244835311fa) (w 0x9440338011004a 0x2413a840d04f2 0x9d40028066804b 0x1627480250012))))) (q (q (q (q (w 0xa8415180d901b9 0x1c35d862906be 0x4426d86070a5a 0x9e417f825100ce) (w 0x2413a891f0012 0x34c06881fe804b 0x104419c80f105e6 0x6a406b84c9098a)) (q (w 0x14b448f82a10546 0x12241a984d70c0e 0x942748511000e 0x9d412880670022) (w 0x14004827907be 0x1413a820a800b 0x432002c009000e 0x9c4002401181e6))) (q (q (w 0x1413a8028800b 0x13a408240058012 0x19407a851e8013 0xa9c20f82530a82) (w 0x1ae434180730f4e 0x18a41f5865b0cde 0x15fc2848749000e 0x135c2fe85fb0aea)) (q (w 0x103400282e70196 0x9627484ed00ce 0x1d441e882510e31 0xb9c065804100b2) (w 0x196c1bd84ed000a 0x94002838507ae 0x23d2004c0670012 0x196c016868304a6)))) (q (q (q (w 0x8b40074025831a 0xa6111896c801f 0x1427683d70049 0x25ac1cf80fa804b) (w 0x1a0c42682530502 0x190c399813e805b 0x245c24788010212 0x196c01685090a0a)) (q (w 0x7f427684e90012 0x135c2fd85fd0b16 0xacc0038009800a 0x19c0028029004a) (w 0xddc1598008804b 0x9400383d7070a 0x19c002865b042e 0x99423c40058056))) (q (q (w 0x961fd887c8013 0x324077800901e9 0x15d43a9853d013a 0x282004c4d50bfa) (w 0x2c41098049001e 0x232c151402b842a 0x83419f402d854a 0x2134337868306ae)) (q (w 0x1e0c21d81190d46 0x190c1ab8210807f 0x1a8c33786b90d06 0x10343d2803f088e) (w 0x140fe800709da 0x217c1e9403f89d2 0xfe01f80668083 0x22c1dc82f10045))))))) (q (q (q (q (q (q (w 0x7cc2a085310a3e 0x1f1418b8749093a 0x5840d984730396 0x17ec3a9858f0b32) (w 0x1a0c07485fd0c06 0xd5c35c884d0c86 0x13b400383730d46 0xfc276891f000a)) (q (w 0x14351403f83fa 0x17bc0c780948093 0x259c15187c50e92 0x15cc2a185930b1a) (w 0x63434182531052 0x247c1ab865b109a 0x13b402483fb019a 0x13b449d803f000e))) (q (q (w 0x1e644b2842c807f 0x13a401f40498386 0x1c436803f80ce 0xfc3ea833480b3) (w 0x143ea825880b7 0xebc3e5834880bb 0x18142e185fd0e5a 0x169c02e803b00b6)) (q (w 0x7f425a83670936 0x93c28285fd0b1e 0xebc18f88d28077 0xec35586cb06ae) (w 0x1640fe84b5000a 0x17ec003803f062e 0x16274806709a6 0x1e044807d03b5)))) (q (q (q (w 0xdbc19b80470a2d 0xfe11280de8077 0x16632181090529 0xb8c0e081c30f31) (w 0x164163405b8dce 0xfe01f84d30bfa 0x17c02cc0050d7d 0xa426b85fd0e76)) (q (w 0x1ac413380b680bb 0x17602e865a80bf 0x1bc0fd827d0221 0x23541678133005e) (w 0x1294222861b0a8a 0x29c293803f005f 0xa426b82df00b2 0x147a01fc05d0cb6))) (q (q (w 0x1a440e08535056a 0x21ec18481d70902 0x99c44586f3005e 0xfc31386b10c82) (w 0x17416f80a70cb6 0x149c3a9873b0aea 0x1401484d70bfa 0x3dc02d402980ce)) (q (w 0x134446883906de 0x135c2fe85750e5a 0x25441e385310c52 0x9b413785fd0e76) (w 0x2504065860f09ae 0xbe32d86a300b2 0x17f4396826300a9 0x18a402680cb09ae))))) (q (q (q (q (w 0x196c014802f00b2 0x1aaa014c0670d46 0x17f40e780010126 0xfe0558054805f) (w 0x1402f404d8bfa 0x176133860e80b7 0x17e02c865b1282 0x17a032c0ab0bf9)) (q (w 0x134a02fc65b042e 0x17c0148075009a 0x19ba026c0050cce 0x1d401f406b8642) (w 0x17c01484d90bfa 0xa60268059042e 0x135c2fe80010125 0x1ac432c821700b6))) (q (q (w 0xa603380050052 0x1c143d481790021 0xfe03284d28023 0x70c3cc89690e09) (w 0x256c298883910ce 0x1cec1a187530652 0x1054026c4d30bfa 0x13542fe82f70d6e)) (q (w 0x17f417b804c80bf 0x17c02c404d89b6 0xa632d82170052 0x1ac41fd802f09a5) (w 0xa60148659000a 0x16641a188b70091 0x1d4c396873b05ee 0xf240278878805f)))) (q (q (q (w 0xa4033404984de 0x106402980068053 0xba003c4cb0836 0x135c2fe84cd099e) (w 0x14c003804c80a7 0x196c02c80078686 0x17f42ba873b0e5a 0x31c001404d89ae)) (q (w 0xa4353865900b6 0x334002804d0d62 0x15d439d80068007 0x1e26b85fd0e5a) (w 0x1a001c00300cd 0x1e32d8059042e 0x1964358889d0d59 0x1e0028003000e))) (q (q (w 0x1cb401780f70075 0x22dc3a981ab0aea 0x1cec23e847709f2 0xc03b80630096) (w 0xa6002800700da 0x1bb4040831d0fd1 0xafc0238370805f 0xee022853304e6)) (q (w 0xdc40e182b90a35 0xec1e4804f0092 0xd3c017403b86b2 0x172c2d6803b0576) (w 0x1ec30981030216 0x164c2f380b30dea 0x11dc031804b0052 0x1c036800300ee)))))) (q (q (q (q (q (w 0x1f0c2144029800a 0x2442e585ad03aa 0xac37a80c50c26 0x11dc031804b0166) (w 0x1c036800300ee 0x1c0578029000a 0x41a001c0050006 0x10bc25d814305b2)) (q (w 0x17f43a981770362 0x135430185670bd6 0xaec18b853c800f 0x7441dd80070a62) (w 0x1cec27d80a506be 0x17fc23b84d50bfa 0xc5c299802e800f 0xa2c06080408053))) (q (q (w 0x7d428180368057 0x158c17a812503e2 0xbc2a085a30a3a 0x132c26684190182) (w 0x5cc45485250972 0x163c3a9847702ee 0x15fc30185eb0bfa 0xeec26a85fb0522)) (q (w 0xd7c1dd80290bfe 0x29414886030bd6 0x13542fe873b09f6 0xf32014c5ff08ee) (w 0x2940ef402f8b6e 0xbe01780378146 0xee0f982b706cd 0x10618b801b0a62)))) (q (q (q (w 0xaac14383e90ddd 0x70401182a30746 0xcc04b809b099e 0x22643e981d7085a) (w 0x1d4c017804104ca 0x14b42fe858f0aea 0x8e26a83170c0e 0xbe002847506c5)) (q (w 0xe942ad80310a3d 0x132c20d841910ea 0xc34181842d1146 0x1d7a00bc0170616) (w 0x10401180e1006e 0x163c2e18017005e 0x181412087530aea 0x245426a801d0bfa))) (q (q (w 0x196c00183610ca2 0x133c1d34017800a 0x4243e981d704ba 0xfa428283230c86) (w 0x5d418b82870dda 0x14cc298855704ce 0x15d42c78001068e 0x13542fe85270e76)) (q (w 0x196c00b84810906 0x252c278801c802f 0x1400b865b01d6 0xc618b803a805f) (w 0x196c00b805d005d 0x250416f806a802f 0x1802017c73b0de6 0xbc346826709e2))))) (q (q (q (q (w 0x17f4293873b0002 0x135402c80170cb6 0x196c098801c802f 0x17200ec005002e) (w 0x5c32d801d00ae 0x5c442d808c803b 0x15bc0db80150032 0xd3c151818f05d2)) (q (w 0x1f543a4806112ce 0x24640df82530f8a 0x196c09880050d1e 0x5600e813b002e) (w 0x103426b85270221 0x196c497803505be 0x7400b80150262 0x1cec02a8600802b))) (q (q (w 0x99c00b84d50bfa 0x5400286e10cb6 0x5444e865a802b 0x96c421401580b2) (w 0x30c01183ec802f 0x1414283882508de 0xc940ca89090dba 0x1d4c390830b082a)) (q (w 0x6a00cc0050dae 0x12d407c8017107a 0x2454390830b0cce 0x1422e86d70ca2) (w 0x30c09b8008802f 0x1d8c3a385050552 0x1b841c487650e4a 0x6541928019002e)))) (q (q (q (w 0x1d4c2ba85d50e42 0x135407585fd0c06 0x199c1fd800306c2 0x1b5c20a89150ca2) (w 0x592004c005002a 0x13ec38485070486 0x1cec2ec87a90b22 0x17f408f811d0ea6)) (q (w 0x135438e8505001a 0x197c330863911c2 0x192a006c941002a 0x135423085fd039e) (w 0xd8400689410c12 0x2400a83fb0006 0xd3c45e82c8801b 0x90449788d90502))) (q (q (w 0x14b42f5800d08ba 0x17f43a988570c0e 0x175419281950c72 0x25ec32f84d50c06) (w 0x340288009002a 0x1d4c084817e801b 0x18a200bc5750e76 0xe14407806901da)) (q (w 0xd0c3218109002e 0x175400186b70e76 0x17f4303852d0c06 0x24006801509aa) (w 0xb4441888848013 0x211c20a832510ee 0x9841d4400d8e76 0x180c2ea85fd001a)))))))) (q (q (q (q (q (q (w 0x5dc215401789aa 0x1a2200cc48309f6 0x1cec00087af007a 0x1cd400a865f04ce) (w 0x27c39f401b80b2 0x1a4013826b0ae2 0x7620a8325032a 0xa2445e81870059)) (q (w 0x181c296801d0172 0x10543a9873b0032 0x17540ca85fd10ee 0x4ec00ec4d50c06) (w 0x164004801b096a 0x401e88fa8013 0xfec26a85fd039e 0x4a200dc00506c2))) (q (q (w 0x73c00088fb0536 0xd841fd84d50bfa 0x2446f80050036 0x1400a800300b2) (w 0x1a414481108007 0x6430185d50a4e 0x17f439d84150ea6 0x42401b400989aa)) (q (w 0x15d4137873f003a 0x12d400484d50bfa 0x1a2004c0050d7e 0x197400c88c9010a) (w 0x1d4c20a80090cce 0x180c2ea85fd0e76 0x1adc001800509aa 0x20341684009802a)))) (q (q (q (w 0x232435f873b0686 0x237c4b78415064a 0x13542fe86030baa 0x1400a80090006) (w 0x74409888fa8037 0x6c36b86d30002 0x237c26a85fd0e76 0xc00a800912de)) (q (w 0x143474001800a 0x26002867c8007 0x241200ac0051249 0x140c1401b800a) (w 0x8e00289a0803b 0x19a002c0050169 0x201c03440018002 0x221a013c73b08fe))) (q (q (w 0x85c000402d84c2 0x1a1a000c0670cb6 0xa3c442402f855e 0xd60e680008067) (w 0x38c4af853d011d 0x21dc44585c11192 0x1a243438623032a 0x23ac4b040378e76)) (q (w 0x257c06d403b8d92 0x560388687002a 0x95c140834f0049 0x1a0c00b80270d6a) (w 0x1cec00c86070a5a 0x17540ca85fd0ea6 0x1adc26a84150c06 0xdf433f401780b2))))) (q (q (q (q (w 0x16ec36640198d02 0xbe3f3802f0762 0x201ec8a50001 0xedc351404186b6) (w 0x17f439d80d4808b 0x25d2023c94109ae 0x97c3564049808a 0x10622680408097)) (q (w 0xaa025c04b0d01 0x19a2015c66f038a 0xa626a825f0052 0x1363a4888b035d) (w 0x10c42bf802b0d05 0x5c16f871b002e 0x1782015c4b508ba 0x6641d888c9109e))) (q (q (w 0x170c01080390d6a 0x95c02640218c0a 0xf431486430502 0x72401983ad0776) (w 0x5c21880210d06 0x17f439d84b508ba 0xac26a86070a5a 0x1cec024402180aa)) (q (w 0x15401084d70bfa 0x239449089488043 0x16c401e80bd019e 0xa4097831b044e) (w 0x11dc27d82510276 0xeb41db804b0d76 0x1cec02a802f0fce 0x5c01084d50bfa)))) (q (q (q (w 0x1c31e40178002 0xedc35d825f002e 0x13542fe873b0fce 0x62003c02100aa) (w 0x1cec27d87f904ae 0x11a00bc9410ea6 0xa003c059000e 0x3436440039082)) (q (w 0x18bc2e08078801b 0x66403873b08fe 0x32010c05709f5 0x3639d8687005a) (w 0x82014c03f0d45 0x94426985fd0e76 0x1c00f8001069a 0xdc00c862c8043))) (q (q (w 0x1ad200cc0070446 0x6541928015004e 0x175420a84830902 0x1c430285c30c06) (w 0xec26985fd0e76 0x5626985fd0e76 0x1c8c1a640218042 0x17542e18019001a)) (q (w 0x180c30285270e76 0x8400084d30bfa 0x7a001c003002a 0x400380030086) (w 0x2fc0088246801b 0x1a8c01288b9057a 0xa0412b87d50d26 0x1d4c20a88770d06)))))) (q (q (q (q (w 0xd4458858b0e76 0x1adc01484d30bfa 0x4ec00180750016 0x1a001c001001a) (w 0x1eac02c8003003e 0x8340044003800e 0xc07f80068013 0xc1ba87aa8007)) (q (w 0x1c07f80070402 0x1fa005c01b0007 0x40ab834d000a 0x1f9c0228054800b) (w 0x134c2fe873b002e 0x242c00280590006 0x16c414c82eb0882 0x2c007812f0636))) (q (q (w 0x72002c0010006 0x39423b8785041a 0x1c00280090006 0x261118022800b) (w 0x33c47282d50881 0x16c4020829905d6 0xc004812f0636 0x400380050026)) (q (w 0x4c4000c0070f56 0x627880008007 0x9a429880310d71 0x1cec4a883bd0776) (w 0xc26985fd0f0a 0x19c02c80011282 0x0 0x0)))) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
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
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h43 h44 h50 h52 h58 h59 h61 h63 h64 h107 h114 h125 h191
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3919 u43 43) u107 107)
  have u66 := (R (R Z3920 u43 43) u107 107)
  have u3 := (R (R Z3959 u43 43) u107 107)
  have u67 := (R (R Z3960 u43 43) u107 107)
  have u8 := (R (R Z3995 u43 43) u107 107)
  have u72 := (R (R Z3996 u43 43) u107 107)
  have good : Claims4 f s2443936 := ⟨⟨⟨⟨⟨(R u1 Z15 1),Z1375,(R (R Z2458 u44 44) u64 64),Z3861⟩,⟨Z560,(R u63 (R u32 Z1538 32) 63),(R u50 Z2770 50),Z4079⟩,⟨(R u50 Z849 50),(R u6 Z1912 6),(R Z3210 u122 122),(R u50 Z849 50)⟩,⟨(R u70 Z1097 70),Z2260,Z3574,(R u70 Z1097 70)⟩⟩,⟨⟨(R u70 Z279 70),(R u32 Z1393 32),(R u50 Z2547 50),Z4017⟩,⟨(R u6 Z650 6),(R (R u32 Z1609 32) u64 64),(R u63 Z2824 63),Z4111⟩,⟨Z907,(R u7 Z1973 7),Z3327,Z907⟩,⟨(R u71 Z1148 71),(R Z2297 u61 61),Z3656,(R u71 Z1148 71)⟩⟩,⟨⟨Z421,Z1428,(R (R Z2646 u113 113) u123 123),Z4037⟩,⟨(R u7 Z704 7),(R Z1715 u2 2),Z2907,Z4132⟩,⟨(R Z976 u52 52),Z2022,Z3385,(R Z976 u52 52)⟩,⟨(R u57 Z1225 57),Z2342,Z3761,(R u57 Z1225 57)⟩⟩,⟨⟨(R Z469 u66 66),Z1491,Z2707,Z4058⟩,⟨(R u32 Z755 32),(R (R Z1825 u44 44) u52 52),(R (R Z3100 u122 122) u123 123),Z4163⟩,⟨Z1013,Z2117,Z3491,Z1013⟩,⟨Z1306,Z2382,Z3824,Z1306⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u32 Z1380 32),Z2472,Z3866⟩,⟨Z580,(R u63 (R u32 Z1544 32) 63),Z2793,Z4084⟩,⟨(R u50 Z860 50),(R u6 Z1923 6),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R u50 Z860 50)⟩,⟨(R u70 Z1103 70),Z2265,Z3589,(R u70 Z1103 70)⟩⟩,⟨⟨(R u71 Z311 71),Z1404,(R (R (R u50 Z2562 50) u52 52) u58 58),(R (R Z4022 u43 43) u107 107)⟩,⟨(R u70 Z667 70),(R u1 Z1644 1),Z2836,Z4117⟩,⟨Z928,(R u7 Z1978 7),Z3335,Z928⟩,⟨Z1163,(R u125 Z2305 125),Z3690,Z1163⟩⟩,⟨⟨Z433,(R Z1452 u61 61),Z2681,Z4042⟩,⟨(R u71 Z720 71),(R (R Z1742 u66 66) u114 114),Z2911,Z4141⟩,⟨Z980,(R Z2034 u8 8),Z3413,Z980⟩,⟨(R u57 Z1234 57),Z2348,Z3776,(R u57 Z1234 57)⟩⟩,⟨⟨(R (R Z496 u3 3) u43 43),(R u32 Z1496 32),(R Z2722 u61 61),Z4063⟩,⟨(R (R Z786 u72 72) u96 96),Z1850,(R u125 (R u121 Z3136 121) 125),(R (R Z786 u72 72) u96 96)⟩,⟨(R Z1051 u69 69),Z2135,Z3519,(R Z1051 u69 69)⟩,⟨(R (R Z1318 u89 89) u122 122),(R u63 Z2396 63),Z3828,(R (R Z1318 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z1384,Z2485,Z3875⟩,⟨Z619,(R u63 Z1552 63),(R u63 Z2808 63),Z4102⟩,⟨Z876,(R u70 Z1938 70),Z3304,Z876⟩,⟨(R u7 Z1124 7),Z2269,Z3613,(R u7 Z1124 7)⟩⟩,⟨⟨(R u1 Z373 1),Z1411,Z2594,Z4027⟩,⟨(R u70 Z676 70),(R u65 Z1679 65),(R Z2856 u127 127),Z4121⟩,⟨Z937,(R u71 Z1997 71),Z3372,Z937⟩,⟨Z1176,Z2332,Z3713,Z1176⟩⟩,⟨⟨(R Z442 u2 2),Z1481,Z2691,Z4046⟩,⟨(R u71 Z730 71),Z1778,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z4153⟩,⟨Z985,Z2045,Z3433,Z985⟩,⟨Z1275,Z2360,Z3786,Z1275⟩⟩,⟨⟨(R (R Z522 u67 67) u107 107),Z1512,(R u50 Z2758 50),Z4068⟩,⟨(R u1 Z798 1),Z1869,(R u125 (R u121 Z3149 121) 125),(R u1 Z798 1)⟩,⟨(R u6 Z1069 6),(R Z2142 u58 58),Z3550,(R u6 Z1069 6)⟩,⟨(R Z1344 u59 59),Z2412,Z3835,(R Z1344 u59 59)⟩⟩⟩,⟨⟨⟨(R u6 Z263 6),Z1389,(R u57 (R u50 Z2496 50) 57),Z3879⟩,⟨(R u6 Z642 6),(R (R Z1584 u96 96) u127 127),(R u63 Z2817 63),Z4107⟩,⟨Z898,Z1952,Z3318,Z898⟩,⟨(R u7 Z1130 7),Z2280,Z3620,(R u7 Z1130 7)⟩⟩,⟨⟨(R u1 Z386 1),Z1421,(R (R Z2641 u113 113) u123 123),Z4032⟩,⟨(R u7 Z694 7),(R u50 Z1701 50),(R (R Z2881 u52 52) u64 64),(R (R Z4127 u43 43) u107 107)⟩,⟨(R Z947 u67 67),(R u71 Z2004 71),Z3378,(R Z947 u67 67)⟩,⟨(R (R Z1210 u72 72) u96 96),Z2336,Z3756,(R (R Z1210 u72 72) u96 96)⟩⟩,⟨⟨Z460,Z1486,(R Z2696 u114 114),Z4052⟩,⟨(R u32 Z745 32),Z1812,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),Z4158⟩,⟨Z1001,(R u57 Z2072 57),Z3443,Z1001⟩,⟨(R Z1292 u58 58),Z2368,Z3803,(R Z1292 u58 58)⟩⟩,⟨⟨Z532,Z1526,(R u50 Z2765 50),Z4073⟩,⟨(R u65 Z821 65),Z1890,(R (R (R Z3179 u58 58) u61 61) u64 64),(R u65 Z821 65)⟩,⟨(R u6 Z1076 6),(R Z2165 u105 105),Z3568,(R u6 Z1076 6)⟩,⟨(R (R Z1370 u89 89) u123 123),(R (R Z2434 u107 107) u127 127),Z3854,(R (R Z1370 u89 89) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u32 Z1376 32),(R (R Z2460 u44 44) u64 64),Z3862⟩,⟨Z574,(R u32 Z1540 32),(R u50 Z2771 50),(R (R Z4080 u43 43) u107 107)⟩,⟨(R u50 Z854 50),(R u6 Z1915 6),(R u63 Z3231 63),(R u50 Z854 50)⟩,⟨(R u70 Z1099 70),Z2261,Z3575,(R u70 Z1099 70)⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u32 Z1394 32),(R u50 Z2548 50),Z4018⟩,⟨(R u6 Z651 6),(R (R u32 Z1610 32) u64 64),Z2829,(R (R Z4113 u43 43) u107 107)⟩,⟨(R Z919 u3 3),(R u7 Z1974 7),Z3328,(R Z919 u3 3)⟩,⟨(R u71 Z1153 71),(R Z2299 u61 61),Z3663,(R u71 Z1153 71)⟩⟩,⟨⟨Z424,Z1430,Z2678,(R (R Z4038 u43 43) u107 107)⟩,⟨(R u7 Z706 7),Z1721,Z2908,Z4134⟩,⟨(R Z977 u52 52),Z2023,Z3386,(R Z977 u52 52)⟩,⟨(R u57 Z1226 57),Z2343,Z3762,(R u57 Z1226 57)⟩⟩,⟨⟨Z474,(R u32 Z1492 32),Z2712,Z4059⟩,⟨(R u32 Z758 32),Z1826,(R (R Z3101 u122 122) u123 123),Z4165⟩,⟨Z1022,Z2122,Z3501,Z1022⟩,⟨Z1307,(R u63 Z2385 63),Z3825,Z1307⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u32 Z1381 32),Z2473,Z3868⟩,⟨Z590,(R u63 Z1547 63),Z2794,Z4085⟩,⟨(R u50 Z863 50),(R u6 Z1924 6),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R u50 Z863 50)⟩,⟨Z1110,Z2266,Z3591,Z1110⟩⟩,⟨⟨(R u71 Z312 71),Z1405,(R (R (R u50 Z2563 50) u52 52) u58 58),Z4023⟩,⟨(R u70 Z670 70),(R u1 Z1647 1),Z2838,Z4118⟩,⟨Z929,(R u71 Z1991 71),Z3337,Z929⟩,⟨(R u32 Z1168 32),(R Z2324 u105 105),Z3708,(R u32 Z1168 32)⟩⟩,⟨⟨Z434,(R Z1453 u61 61),Z2682,Z4043⟩,⟨(R u71 Z723 71),(R (R Z1768 u3 3) u43 43),(R u57 Z2926 57),Z4142⟩,⟨Z981,(R Z2035 u8 8),Z3415,Z981⟩,⟨(R u57 Z1235 57),Z2351,Z3778,(R u57 Z1235 57)⟩⟩,⟨⟨Z503,(R u32 Z1497 32),(R Z2749 u113 113),Z4065⟩,⟨(R (R Z789 u72 72) u96 96),Z1851,(R u125 (R u121 Z3137 121) 125),(R (R Z789 u72 72) u96 96)⟩,⟨(R u6 Z1060 6),(R (R Z2138 u44 44) u58 58),Z3524,(R u6 Z1060 6)⟩,⟨(R (R Z1319 u89 89) u122 122),(R u63 Z2398 63),Z3829,(R (R Z1319 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R u32 Z1386 32),Z2486,Z3876⟩,⟨(R Z627 u69 69),(R u63 Z1553 63),(R u63 Z2811 63),(R (R Z4103 u43 43) u107 107)⟩,⟨Z882,(R u70 Z1944 70),Z3307,Z882⟩,⟨(R u7 Z1126 7),(R Z2271 u107 107),Z3615,(R u7 Z1126 7)⟩⟩,⟨⟨(R u1 Z376 1),Z1415,(R (R Z2615 u52 52) u59 59),Z4028⟩,⟨(R u70 Z677 70),Z1693,(R Z2858 u127 127),(R (R Z4123 u43 43) u107 107)⟩,⟨Z939,(R u71 Z2000 71),Z3373,Z939⟩,⟨(R u32 Z1178 32),Z2333,Z3733,(R u32 Z1178 32)⟩⟩,⟨⟨(R Z443 u2 2),(R u32 Z1482 32),Z2692,Z4048⟩,⟨(R u71 Z732 71),Z1784,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4154⟩,⟨Z990,Z2051,Z3434,Z990⟩,⟨Z1277,Z2362,Z3787,Z1277⟩⟩,⟨⟨(R (R Z524 u67 67) u107 107),Z1513,(R u50 Z2759 50),Z4069⟩,⟨(R u1 Z800 1),(R Z1874 u5 5),(R u125 (R u121 Z3150 121) 125),(R u1 Z800 1)⟩,⟨(R u6 Z1071 6),(R (R Z2143 u44 44) u58 58),Z3563,(R u6 Z1071 6)⟩,⟨(R Z1345 u59 59),(R (R Z2429 u107 107) u127 127),Z3837,(R Z1345 u59 59)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z1390,(R u57 (R u50 Z2497 50) 57),Z3881⟩,⟨(R u6 Z644 6),(R u32 Z1589 32),(R u63 Z2820 63),Z4108⟩,⟨Z900,(R u7 Z1965 7),Z3319,Z900⟩,⟨(R u71 Z1142 71),Z2283,Z3633,(R u71 Z1142 71)⟩⟩,⟨⟨(R u65 Z396 65),(R Z1422 u96 96),(R (R Z2642 u113 113) u123 123),Z4033⟩,⟨(R u7 Z695 7),(R u50 Z1705 50),(R (R Z2885 u52 52) u64 64),(R (R Z4128 u43 43) u107 107)⟩,⟨Z951,Z2005,Z3380,Z951⟩,⟨(R (R Z1213 u72 72) u96 96),Z2337,Z3757,(R (R Z1213 u72 72) u96 96)⟩⟩,⟨⟨Z463,Z1487,(R Z2697 u114 114),(R (R Z4053 u43 43) u107 107)⟩,⟨(R u32 Z749 32),(R (R Z1820 u44 44) u52 52),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),Z4159⟩,⟨Z1002,(R u57 Z2074 57),Z3445,Z1002⟩,⟨(R Z1293 u58 58),Z2369,Z3806,(R Z1293 u58 58)⟩⟩,⟨⟨(R Z552 u44 44),(R Z1531 u96 96),(R u50 Z2766 50),Z4074⟩,⟨(R u65 Z830 65),(R Z1900 u69 69),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u65 Z830 65)⟩,⟨(R u6 Z1077 6),(R (R Z2166 u105 105) u122 122),Z3569,(R u6 Z1077 6)⟩,⟨(R (R Z1371 u89 89) u123 123),Z2435,Z3858,(R (R Z1371 u89 89) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1378,(R (R Z2461 u44 44) u64 64),Z3863⟩,⟨Z577,(R u63 (R u32 Z1541 32) 63),Z2777,Z4081⟩,⟨Z856,(R u6 Z1920 6),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),Z856⟩,⟨(R u70 Z1100 70),Z2262,Z3577,(R u70 Z1100 70)⟩⟩,⟨⟨(R u7 Z295 7),Z1395,(R u50 Z2551 50),Z4020⟩,⟨(R u6 Z653 6),(R (R u32 Z1612 32) u64 64),Z2833,Z4114⟩,⟨(R Z921 u3 3),(R u7 Z1976 7),Z3331,(R Z921 u3 3)⟩,⟨(R u71 Z1155 71),(R Z2301 u61 61),Z3668,(R u71 Z1155 71)⟩⟩,⟨⟨Z425,(R Z1450 u61 61),Z2679,Z4039⟩,⟨(R u71 Z714 71),Z1724,Z2909,Z4136⟩,⟨Z978,Z2028,Z3388,Z978⟩,⟨(R u57 Z1229 57),Z2345,Z3763,(R u57 Z1229 57)⟩⟩,⟨⟨Z477,(R u32 Z1493 32),Z2713,Z4060⟩,⟨(R Z761 u8 8),Z1837,(R (R Z3102 u122 122) u123 123),(R Z761 u8 8)⟩,⟨(R Z1025 u5 5),Z2124,Z3510,(R Z1025 u5 5)⟩,⟨Z1309,(R u63 Z2390 63),Z3826,Z1309⟩⟩⟩,⟨⟨⟨Z161,(R u32 Z1382 32),Z2474,Z3873⟩,⟨(R Z601 u5 5),(R u63 Z1549 63),(R Z2804 u114 114),Z4086⟩,⟨(R Z866 u2 2),(R u6 Z1925 6),Z3301,(R Z866 u2 2)⟩,⟨(R u7 Z1118 7),Z2267,Z3593,(R u7 Z1118 7)⟩⟩,⟨⟨(R u71 Z313 71),Z1409,(R (R (R u50 Z2565 50) u52 52) u58 58),Z4024⟩,⟨(R u70 Z673 70),(R u65 Z1670 65),Z2839,Z4119⟩,⟨Z931,(R u71 Z1993 71),Z3339,Z931⟩,⟨(R u32 Z1172 32),Z2329,Z3710,(R u32 Z1172 32)⟩⟩,⟨⟨Z437,(R Z1454 u61 61),Z2683,Z4044⟩,⟨(R u71 Z726 71),(R (R Z1772 u3 3) u43 43),(R u57 Z2927 57),Z4143⟩,⟨Z982,Z2042,Z3417,Z982⟩,⟨Z1269,Z2355,Z3780,Z1269⟩⟩,⟨⟨Z506,Z1499,Z2753,Z4066⟩,⟨(R (R Z791 u72 72) u96 96),Z1860,(R u125 (R u121 Z3138 121) 125),(R (R Z791 u72 72) u96 96)⟩,⟨(R u6 Z1063 6),(R (R Z2140 u44 44) u58 58),Z3531,(R u6 Z1063 6)⟩,⟨(R (R Z1320 u89 89) u122 122),(R Z2404 u43 43),Z3830,(R (R Z1320 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u32 Z1387 32),(R u57 (R u50 Z2490 50) 57),Z3877⟩,⟨(R u6 Z635 6),(R (R Z1582 u96 96) u127 127),(R u63 Z2814 63),Z4104⟩,⟨(R (R Z894 u66 66) u114 114),(R u70 Z1947 70),(R (R Z3314 u96 96) u127 127),(R (R Z894 u66 66) u114 114)⟩,⟨(R u7 Z1127 7),Z2276,Z3616,(R u7 Z1127 7)⟩⟩,⟨⟨(R u1 Z377 1),Z1416,(R (R Z2616 u52 52) u59 59),Z4029⟩,⟨(R u70 Z679 70),(R u50 Z1696 50),Z2859,(R (R Z4124 u43 43) u107 107)⟩,⟨Z942,(R u71 Z2002 71),Z3375,Z942⟩,⟨(R u32 Z1181 32),Z2334,Z3735,(R u32 Z1181 32)⟩⟩,⟨⟨Z450,(R u32 Z1483 32),Z2693,Z4049⟩,⟨Z735,(R (R Z1794 u67 67) u107 107),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z4155⟩,⟨Z992,Z2054,Z3437,Z992⟩,⟨Z1283,Z2366,Z3789,Z1283⟩⟩,⟨⟨Z527,Z1514,(R u50 Z2760 50),Z4071⟩,⟨(R u1 Z806 1),(R Z1875 u5 5),(R (R u125 Z3155 125) u127 127),(R u1 Z806 1)⟩,⟨(R u6 Z1073 6),Z2156,Z3564,(R u6 Z1073 6)⟩,⟨(R Z1346 u59 59),(R (R Z2431 u107 107) u127 127),Z3839,(R Z1346 u59 59)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z1391,(R u57 Z2499 57),Z4015⟩,⟨(R u6 Z647 6),(R u32 Z1590 32),(R u63 Z2821 63),Z4109⟩,⟨Z902,(R u7 Z1967 7),Z3320,Z902⟩,⟨(R u71 Z1144 71),Z2287,Z3651,(R u71 Z1144 71)⟩⟩,⟨⟨(R u65 Z399 65),(R Z1426 u96 96),(R Z2643 u113 113),Z4034⟩,⟨(R u7 Z700 7),(R u50 Z1707 50),Z2888,(R (R Z4129 u43 43) u107 107)⟩,⟨Z952,Z2011,Z3382,Z952⟩,⟨(R u57 Z1220 57),Z2339,Z3759,(R u57 Z1220 57)⟩⟩,⟨⟨Z466,Z1488,Z2700,Z4055⟩,⟨(R u32 Z751 32),(R (R Z1823 u44 44) u52 52),Z3098,Z4160⟩,⟨Z1003,(R u57 Z2081 57),Z3446,Z1003⟩,⟨(R Z1294 u58 58),Z2371,Z3817,(R Z1294 u58 58)⟩⟩,⟨⟨(R Z553 u44 44),Z1534,Z2767,Z4075⟩,⟨Z845,(R Z1901 u69 69),(R (R (R Z3181 u58 58) u61 61) u64 64),Z845⟩,⟨Z1079,(R (R Z2167 u105 105) u122 122),Z3570,Z1079⟩,⟨(R (R Z1372 u89 89) u123 123),Z2437,Z3859,(R (R Z1372 u89 89) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z1379,Z2467,Z3864⟩,⟨Z579,(R u63 (R u32 Z1543 32) 63),Z2782,Z4082⟩,⟨(R u50 Z858 50),(R u6 Z1921 6),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R u50 Z858 50)⟩,⟨(R u70 Z1102 70),Z2263,Z3579,(R u70 Z1102 70)⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1403,(R u50 Z2560 50),Z4021⟩,⟨(R u70 Z664 70),(R (R u32 Z1613 32) u64 64),Z2835,Z4115⟩,⟨Z926,(R u7 Z1977 7),Z3333,Z926⟩,⟨(R u71 Z1156 71),(R Z2302 u61 61),Z3689,(R u71 Z1156 71)⟩⟩,⟨⟨Z431,(R Z1451 u61 61),Z2680,Z4040⟩,⟨(R u71 Z717 71),Z1730,Z2910,Z4138⟩,⟨Z979,(R Z2033 u8 8),Z3390,Z979⟩,⟨(R u57 Z1231 57),Z2346,Z3775,(R u57 Z1231 57)⟩⟩,⟨⟨Z480,(R u32 Z1494 32),(R Z2721 u61 61),Z4061⟩,⟨Z769,Z1839,(R Z3103 u123 123),Z769⟩,⟨(R Z1027 u5 5),Z2126,Z3512,(R Z1027 u5 5)⟩,⟨(R (R Z1317 u89 89) u122 122),(R u63 Z2392 63),Z3827,(R (R Z1317 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨Z187,Z1383,Z2482,Z3874⟩,⟨(R Z602 u5 5),(R u63 Z1550 63),Z2806,Z4088⟩,⟨Z873,(R u70 Z1935 70),Z3302,Z873⟩,⟨(R u7 Z1120 7),Z2268,Z3596,(R u7 Z1120 7)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1410,(R (R (R u50 Z2567 50) u52 52) u58 58),Z4026⟩,⟨(R u70 Z674 70),(R u65 Z1673 65),Z2844,Z4120⟩,⟨Z933,(R u71 Z1994 71),Z3341,Z933⟩,⟨(R u32 Z1174 32),Z2330,Z3712,(R u32 Z1174 32)⟩⟩,⟨⟨Z440,(R Z1475 u89 89),Z2690,Z4045⟩,⟨(R u71 Z729 71),Z1775,(R u57 Z2928 57),Z4145⟩,⟨Z984,Z2043,Z3425,Z984⟩,⟨Z1274,Z2356,Z3784,Z1274⟩⟩,⟨⟨Z512,Z1500,(R u50 Z2754 50),(R (R Z4067 u43 43) u107 107)⟩,⟨(R u1 Z795 1),Z1866,(R u125 (R u121 Z3148 121) 125),(R u1 Z795 1)⟩,⟨(R u6 Z1067 6),(R (R Z2141 u44 44) u58 58),Z3545,(R u6 Z1067 6)⟩,⟨Z1322,Z2410,Z3833,Z1322⟩⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u32 Z1388 32),(R u57 (R u50 Z2493 50) 57),Z3878⟩,⟨(R u6 Z638 6),(R (R Z1583 u96 96) u127 127),(R u63 Z2815 63),Z4105⟩,⟨(R (R Z896 u66 66) u114 114),(R u70 Z1950 70),Z3317,(R (R Z896 u66 66) u114 114)⟩,⟨(R u7 Z1129 7),Z2278,Z3619,(R u7 Z1129 7)⟩⟩,⟨⟨(R u1 Z379 1),Z1417,Z2627,Z4030⟩,⟨(R u7 Z688 7),(R u50 Z1699 50),(R (R Z2880 u52 52) u64 64),(R (R Z4126 u43 43) u107 107)⟩,⟨(R Z945 u67 67),(R u71 Z2003 71),Z3376,(R Z945 u67 67)⟩,⟨(R Z1186 u8 8),Z2335,Z3746,(R Z1186 u8 8)⟩⟩,⟨⟨Z457,(R u32 Z1485 32),(R Z2694 u114 114),Z4051⟩,⟨Z739,Z1800,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z4156⟩,⟨Z998,(R u57 Z2070 57),Z3441,Z998⟩,⟨(R Z1291 u58 58),Z2367,Z3801,(R Z1291 u58 58)⟩⟩,⟨⟨Z528,Z1525,(R u50 Z2764 50),Z4072⟩,⟨(R u1 Z811 1),Z1883,Z3158,(R u1 Z811 1)⟩,⟨(R u6 Z1074 6),(R (R Z2164 u105 105) u122 122),Z3566,(R u6 Z1074 6)⟩,⟨(R Z1347 u59 59),(R (R Z2433 u107 107) u127 127),Z3841,(R Z1347 u59 59)⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u32 Z1392 32),(R u57 Z2505 57),Z4016⟩,⟨(R u6 Z648 6),(R u32 Z1601 32),(R u63 Z2823 63),Z4110⟩,⟨Z905,(R u7 Z1968 7),Z3321,Z905⟩,⟨(R u71 Z1146 71),Z2289,Z3654,(R u71 Z1146 71)⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R Z1427 u96 96),(R (R Z2644 u113 113) u123 123),Z4036⟩,⟨(R u7 Z701 7),(R u50 Z1710 50),Z2906,(R (R Z4130 u43 43) u107 107)⟩,⟨(R Z975 u52 52),Z2016,Z3384,(R Z975 u52 52)⟩,⟨(R u57 Z1223 57),Z2341,Z3760,(R u57 Z1223 57)⟩⟩,⟨⟨(R Z468 u66 66),Z1490,Z2704,Z4057⟩,⟨Z752,(R (R Z1824 u44 44) u52 52),(R (R Z3099 u122 122) u123 123),Z4162⟩,⟨Z1004,(R u57 Z2083 57),Z3472,Z1004⟩,⟨(R Z1295 u58 58),Z2372,Z3823,(R Z1295 u58 58)⟩⟩,⟨⟨Z557,(R u32 Z1535 32),Z2768,Z4078⟩,⟨Z847,Z1905,(R u125 Z3193 125),Z847⟩,⟨(R u70 Z1095 70),(R (R Z2168 u105 105) u122 122),Z3572,(R u70 Z1095 70)⟩,⟨(R (R Z1374 u89 89) u123 123),(R (R Z2456 u44 44) u64 64),Z3860,(R (R Z1374 u89 89) u123 123)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
