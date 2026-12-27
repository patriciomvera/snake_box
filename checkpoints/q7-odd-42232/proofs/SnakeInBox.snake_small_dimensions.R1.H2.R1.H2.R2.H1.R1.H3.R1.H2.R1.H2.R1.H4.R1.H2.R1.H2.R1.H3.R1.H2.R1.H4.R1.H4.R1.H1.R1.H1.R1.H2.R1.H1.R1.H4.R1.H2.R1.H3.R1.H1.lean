import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s2466374 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 14228267092) (lf 286725) (lf 286725)) (lf 11879686315) (lf 129207314768067) (lf 208915598770236)) (node (node (lf 1695879) (lf 17047142526) (lf 1695879) (lf 1695879)) (lf 29140480991253) (lf 680007) (lf 3277083)) (node (lf 10404368998033204142098) (lf 35738222026797) (lf 7181492323) (lf 3359067)) (node (lf 3020234789) (lf 11806208974138999439392) (lf 1135037413930401964) (lf 12080685108))) (node (node (node (lf 172037) (lf 98966247473176) (lf 172037) (lf 172037)) (lf 4228243499) (lf 7449747535) (lf 17249067249)) (node (node (lf 5570207763) (lf 131954281152576) (lf 5570207763) (lf 5570207763)) (lf 1515577) (lf 52232909905947) (lf 3211569)) (node (lf 12684894365) (lf 106115557187765) (lf 132506789404873) (lf 3457383)) (node (lf 10847144907794593103878) (lf 6644342851) (lf 132507192090855) (lf 16644087928))) (node (node (node (lf 40134926082057) (lf 105564391079976) (lf 40134926082057) (lf 40134926082057)) (lf 62125695688745) (lf 16040845519) (lf 3195139)) (node (node (lf 117110136283283) (lf 136353669906516) (lf 117110136283283) (lf 117110136283283)) (lf 101717107875993) (lf 16980336797) (lf 3277119)) (node (lf 14966595743) (lf 9298023808194401697964) (lf 13355938164705535475754) (lf 3359091)) (node (lf 10920724715757726105608) (lf 117111478853827) (lf 1657386792661942320) (lf 12886007872))) (node (node (node (lf 1679505) (lf 126455917625396) (lf 1679505) (lf 1679505)) (lf 132504104607913) (lf 5704933443) (lf 3195149)) (node (node (lf 1253401) (lf 138554169589866) (lf 1253401) (lf 1253401)) (lf 34638710399027) (lf 14967070927) (lf 3244363)) (node (lf 7084274890716363292816) (lf 106115691372719) (lf 7584194605) (lf 3416479)) (node (lf 102816082665643) (lf 1044949476249747652) (lf 2089209) (lf 17046757502)))) (node (node (node (node (lf 9518817198302440767492) (lf 15436226662) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11879686309) (lf 5436448837) (lf 140754468831420)) (node (node (lf 927837191354318982) (lf 119859250413626) (lf 927837191354318982) (lf 927837191354318982)) (lf 11363446580124630417428) (lf 696393) (lf 3227941)) (node (lf 102815008776339) (lf 33539064504349) (lf 7181459491) (lf 3539291)) (node (lf 95119098552483) (lf 141300197728441) (lf 69826572574827) (lf 12885426181))) (node (node (node (lf 1220741) (lf 109961363914776) (lf 1220741) (lf 1220741)) (lf 7449600047) (lf 6375989319) (lf 17249050873)) (node (node (lf 10403094675) (lf 116561655005256) (lf 10403094675) (lf 10403094675)) (lf 31339638497305) (lf 1558295504352788506) (lf 3195187)) (node (lf 1548445) (lf 103916399665325) (lf 136905372803273) (lf 3441003)) (node (lf 127005338443943) (lf 13356277955) (lf 132507192058063) (lf 17046741118))) (node (node (node (lf 7379382255801213173892) (lf 126455112319016) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 62126769446953) (lf 114912858317001) (lf 3326211)) (node (node (lf 117110136348821) (lf 128657491050586) (lf 117110136348821) (lf 117110136348821)) (lf 106115288703129) (lf 2072781) (lf 3408193)) (node (lf 14966579351) (lf 1564735) (lf 130857723322538) (lf 3539315)) (node (lf 101716705222793) (lf 6912811079) (lf 132507057660081) (lf 14228185172))) (node (node (node (lf 918828892453732484) (lf 138550545711156) (lf 918828892453732484) (lf 918828892453732484)) (lf 3959857203) (lf 679955) (lf 3326221)) (node (node (lf 101715094446217) (lf 139654083887216) (lf 101715094446217) (lf 101715094446217)) (lf 34638576115739) (lf 17114587295) (lf 3211601)) (node (lf 3422871587) (lf 140200686117023) (lf 8389500973) (lf 3359103)) (node (lf 129205167038635) (lf 1044949476249731208) (lf 2089143) (lf 11275477032)))) (node (node (node (node (lf 1204359) (lf 16107315312) (lf 1204359) (lf 1204359)) (lf 15906218149) (lf 1679563) (lf 210015244632126)) (node (node (lf 401425) (lf 136351925076026) (lf 401425) (lf 401425)) (lf 103366442524820) (lf 598041) (lf 3424553)) (node (lf 1286173) (lf 35738221977645) (lf 195719646969892) (lf 3391845)) (node (lf 774711505958748292) (lf 9445602264933595545760) (lf 69826572574767) (lf 14228168788))) (node (node (node (lf 188423) (lf 128653061865496) (lf 188423) (lf 188423)) (lf 16040468655) (lf 14027448519) (lf 17249050817)) (node (node (lf 46732801122323) (lf 131954818023496) (lf 46732801122323) (lf 46732801122323)) (lf 66524816023577) (lf 1794261) (lf 3424565)) (node (lf 6375612447) (lf 139100906021021) (lf 1117024664621465768) (lf 3342701)) (node (lf 8486322021408760414342) (lf 1613893) (lf 140203773485263) (lf 11274616839))) (node (node (node (lf 630801) (lf 138549740404776) (lf 630801) (lf 630801)) (lf 91882494649641645356941328) (lf 16174948559) (lf 3482023)) (node (node (lf 2080579607) (lf 139652607492186) (lf 2080579607) (lf 2080579607)) (lf 136901614280857) (lf 1135026967093543068) (lf 3424579)) (node (lf 106113677910173) (lf 69823350956063) (lf 1941613) (lf 3424633)) (node (lf 8560118005452542083208) (lf 113812943986883) (lf 8892402629997261095088) (lf 15704342535))) (node (node (node (lf 385055) (lf 13423263816) (lf 385055) (lf 385055)) (lf 3959840787) (lf 5704933445) (lf 3260687)) (node (lf 828746454143238280) (lf 11584825526706189451290) (lf 14966988961) (lf 3473749)) (node (lf 11476967587) (lf 140200551866527) (lf 132507057873069) (lf 3473791)) (node (lf 1053937981860438178) (lf 58829979607107) (lf 25233924152) (lf 1491089)))) (node (node (node (node (lf 1597587) (lf 16912621692) (lf 1597587) (lf 1597587)) (lf 3288719399) (lf 1679557) (lf 17114718399)) (node (node (lf 1450129) (lf 116561118134336) (lf 1450129) (lf 1450129)) (lf 105015642742935) (lf 8120770585) (lf 3244331)) (node (lf 10537361557) (lf 68723839311901) (lf 1612349146651181126) (lf 3539301)) (node (lf 56627600613411) (lf 1597507) (lf 69826438324271) (lf 15704342533))) (node (node (node (lf 1237127) (lf 139648178307096) (lf 1237127) (lf 1237127)) (lf 16040452263) (lf 14966972619) (lf 17248952513)) (node (node (lf 83417800140907063963435012) (lf 119860995244116) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 101717107974297) (lf 14698586317) (lf 3391803)) (node (lf 6375858207) (lf 139101174472877) (lf 61030211084331) (lf 3408241)) (node (lf 31338833174565) (lf 5704851525) (lf 9372022478413690945710) (lf 1490951))) (node (node (node (lf 630829) (lf 105565196386356) (lf 630829) (lf 630829)) (lf 132504104607919) (lf 16174948553) (lf 3178761)) (node (node (lf 100615985504407) (lf 138553901154406) (lf 100615985504407) (lf 100615985504407)) (lf 136901614182553) (lf 69825364451407) (lf 3342661)) (node (lf 106113677893785) (lf 106115691405495) (lf 7315742797) (lf 3187075)) (node (lf 58827831877675) (lf 1646665) (lf 811091) (lf 16644104312))) (node (node (node (lf 1302673) (lf 15704965226) (lf 1302673) (lf 1302673)) (lf 31339638579237) (lf 1531270608053633044) (lf 3227925)) (node (lf 50031738724379) (lf 103366643761306) (lf 843875) (lf 3424599)) (node (lf 29139809902627) (lf 1581121) (lf 139104396091565) (lf 1187973)) (node (lf 3288703013) (lf 129206509478091) (lf 2072701) (lf 12886089792))))) (node (node (node (node (node (lf 286739) (lf 14630469649) (lf 286739) (lf 286739)) (lf 11611234469) (lf 981897982156300482) (lf 208915598770236)) (node (node (lf 1433759) (lf 105565599039546) (lf 1433759) (lf 1433759)) (lf 33538930286629) (lf 778311) (lf 3522847)) (node (lf 102815008792731) (lf 35738222026781) (lf 6913024067) (lf 3391835)) (node (lf 3557105701) (lf 106115691421873) (lf 1135039063399170220) (lf 1490949))) (node (node (node (lf 303109) (lf 12215058456) (lf 303109) (lf 303109)) (lf 7449468971) (lf 5302214727) (lf 141304358904001)) (node (node (lf 3422773267) (lf 136352327729216) (lf 3422773267) (lf 3422773267)) (lf 35737953542185) (lf 1558297154224275530) (lf 3244337)) (node (lf 1319069) (lf 106115557187757) (lf 132506789404841) (lf 3506535)) (node (lf 100616656707747) (lf 5033746499) (lf 140203907735787) (lf 16912449541))) (node (node (node (lf 79791760533807327459983364) (lf 109962437656616) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 62126769446959) (lf 8781650092566125297862) (lf 3219847)) (node (node (lf 99516339658901) (lf 138552693194836) (lf 99516339658901) (lf 99516339658901)) (lf 136901614297257) (lf 1745101) (lf 3309887)) (node (lf 12819095707) (lf 9298023808194401697948) (lf 13355938164155175485482) (lf 3391859)) (node (lf 10920724719606218145800) (lf 117111747322053) (lf 1657386792527724592) (lf 13422362631))) (node (node (node (lf 1417373) (lf 128654940913716) (lf 1417373) (lf 1417373)) (lf 7084346957107568115856) (lf 5704933395) (lf 3244301)) (node (node (lf 18143619751945) (lf 139653681234026) (lf 18143619751945) (lf 18143619751945)) (lf 34638710399019) (lf 17114587355) (lf 3293515)) (node (lf 2617548835) (lf 106115691372703) (lf 68727060930637) (lf 3441021)) (node (lf 129204361732267) (lf 936859236700815496) (lf 2040039) (lf 10200743953)))) (node (node (node (node (lf 1204357) (lf 15704342545) (lf 1204357) (lf 1204357)) (lf 12685025453) (lf 7315529805) (lf 2089087)) (node (node (lf 1187857) (lf 126456320278586) (lf 1187857) (lf 1187857)) (lf 11363464594523139899412) (lf 991317) (lf 3211559)) (node (lf 120409073901723) (lf 68723570860085) (lf 7315431461) (lf 3318163)) (node (lf 99517145063587) (lf 141300197728433) (lf 69826572574823) (lf 12885991488))) (node (node (node (lf 1351813) (lf 116558433779736) (lf 1351813) (lf 1351813)) (lf 11879702699) (lf 7449731143) (lf 141304224751809)) (node (node (lf 1220629) (lf 119860189937736) (lf 1220629) (lf 1220629)) (lf 66524279119913) (lf 12765570287405265141786) (lf 3227955)) (node (lf 1302559) (lf 103916399665309) (lf 136905372803241) (lf 3457387)) (node (lf 127005875314855) (lf 13624713411) (lf 132507192058031) (lf 1187975))) (node (node (node (lf 7379454313395251101828) (lf 128654135607336) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 91880723694654925561987088) (lf 14027448525) (lf 3350935)) (node (node (lf 7822122132367603810436) (lf 131956025983066) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 136902151184565) (lf 2072733) (lf 3440961)) (node (lf 14966841503) (lf 35738356244511) (lf 1071986469458493610) (lf 3252619)) (node (lf 6789194545579406164104) (lf 6912794691) (lf 132506789224625) (lf 14630469639))) (node (node (node (lf 253969) (lf 139650057355316) (lf 253969) (lf 253969)) (lf 3557187619) (lf 6107586627) (lf 3162383)) (node (node (lf 101715631349897) (lf 138555109113976) (lf 101715631349897) (lf 101715631349897)) (lf 11584834534455804051498) (lf 1144036915530023070) (lf 3244369)) (node (lf 3422904355) (lf 105015911309487) (lf 110016824881924623630434348) (lf 3383707)) (node (lf 129205167055019) (lf 1663051) (lf 1892535) (lf 12080021521)))) (node (node (node (node (lf 1335431) (lf 16643981329) (lf 1335431) (lf 1335431)) (lf 15906349229) (lf 15906480331) (lf 210015244501054)) (node (node (lf 663569) (lf 138550948364346) (lf 663569) (lf 663569)) (lf 101167217803412) (lf 991257) (lf 3457321)) (node (lf 1946378261) (lf 35738221977629) (lf 195720318058532) (lf 3424613)) (node (lf 810740302977712260) (lf 9445602264933595480224) (lf 69826438324327) (lf 14630469637))) (node (node (node (lf 319495) (lf 131951596797976) (lf 319495) (lf 319495)) (lf 11745452199) (lf 14966989007) (lf 17249018097)) (node (node (lf 29139004497941) (lf 136352864600136) (lf 29139004497941) (lf 29139004497941)) (lf 66524279021593) (lf 1794253) (lf 3473717)) (node (lf 2080595991) (lf 106115557138605) (lf 1117020816129196200) (lf 3285391)) (node (lf 8486322024707295297670) (lf 4899512387) (lf 140203773485231) (lf 11275395112))) (node (node (node (lf 368645) (lf 139649252048936) (lf 368645) (lf 368645)) (lf 106114751783085) (lf 14027432137) (lf 3514795)) (node (node (lf 10256524826167014998022) (lf 128658296356966) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 106115288604825) (lf 1826911) (lf 3457347)) (node (lf 106113677910169) (lf 69823216705583) (lf 7584194667) (lf 3449251)) (node (lf 8560118009301034123400) (lf 127007083520195) (lf 9445818464107209818288) (lf 16107044871))) (node (node (node (lf 647199) (lf 14228570196) (lf 647199) (lf 647199)) (lf 11289668610479358230546) (lf 5704933397) (lf 3293455)) (node (lf 828750302635278472) (lf 11584834533905444192282) (lf 17248805025) (lf 3490133)) (node (lf 11476983971) (lf 7084410014100092207262) (lf 139104127639757) (lf 3506559)) (node (lf 1417261) (lf 12175256455500821782594) (lf 17249018089) (lf 12482723857)))) (node (node (node (node (lf 1597603) (lf 17046683665) (lf 1597603) (lf 1597603)) (lf 4228259887) (lf 15906480325) (lf 17114587327)) (node (node (lf 1712273) (lf 119859653066816) (lf 1712273) (lf 1712273)) (lf 12819292311) (lf 1549304248150851608) (lf 3260715)) (node (lf 12684861595) (lf 68723570810925) (lf 1612349146651181094) (lf 3359079)) (node (lf 56628003282983) (lf 4765294659) (lf 69826438291535) (lf 16107044869))) (node (node (node (lf 1368199) (lf 98967321215016) (lf 1368199) (lf 1368199)) (lf 16040583343) (lf 16040714443) (lf 9482770506747171700928)) (node (node (lf 83418980732527781374738436) (lf 126458065109076) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 106115288719529) (lf 16980336853) (lf 3440955)) (node (lf 86441664369572614550798358) (lf 139101174472861) (lf 61030076801099) (lf 3441009)) (node (lf 31339370061861) (lf 5704884293) (lf 1974385) (lf 1491079))) (node (node (node (lf 9887797121271134814212) (lf 109963242962996) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 106114751766697) (lf 8855378520966094717072) (lf 3211529)) (node (node (lf 711652314142883974) (lf 139653412798566) (lf 711652314142883974) (lf 711652314142883974)) (lf 7084382990303170461848) (lf 69825364451359) (lf 3227975)) (node (lf 10805813401) (lf 106115691405487) (lf 7315742765) (lf 3219847)) (node (lf 58827831861283) (lf 5436416071) (lf 811059) (lf 16912449543))) (node (node (node (lf 1695889) (lf 16107618416) (lf 1695889) (lf 1695889)) (lf 31339638579221) (lf 14295802005) (lf 3277077)) (node (lf 50031738740763) (lf 104466155389082) (lf 876643) (lf 3473751)) (node (lf 2751766563) (lf 11806208975238779568176) (lf 1135039063399416012) (lf 10201636888)) (node (lf 7315267629) (lf 129206375243971) (lf 25502392428) (lf 13422362641))))) (node (node (node (node (node (lf 548883) (lf 14630920282) (lf 548883) (lf 548883)) (lf 12684992683) (lf 5167996997) (lf 17249050861)) (node (node (lf 1695903) (lf 109963645616186) (lf 1695903) (lf 1695903)) (lf 11363464596172608782372) (lf 6376022087) (lf 3211553)) (node (lf 102814874558611) (lf 68723839311931) (lf 6913024035) (lf 3440987)) (node (lf 3557138469) (lf 106115691323553) (lf 1957999) (lf 1491077))) (node (node (node (lf 565253) (lf 102264782405656) (lf 565253) (lf 565253)) (lf 4228243495) (lf 6375989323) (lf 17249067201)) (node (node (lf 5570256915) (lf 138551351017536) (lf 5570256915) (lf 5570256915)) (lf 35737953542169) (lf 1558297154224275482) (lf 3309873)) (node (lf 12684861589) (lf 106115557187741) (lf 136904835915977) (lf 3359083)) (node (lf 127004935774371) (lf 6644359235) (lf 132507192090831) (lf 16912523388))) (node (node (node (lf 110512261243017) (lf 116559507521576) (lf 110512261243017) (lf 110512261243017)) (lf 35737416605737) (lf 1712209) (lf 3227907)) (node (node (lf 117108525703317) (lf 139652204838996) (lf 117108525703317) (lf 117108525703317)) (lf 136901614297241) (lf 2072789) (lf 3350935)) (node (lf 14966579355) (lf 9298023808194401632412) (lf 130307900137643) (lf 3424627)) (node (lf 10920724719606218129416) (lf 954875284410613892) (lf 132507192107185) (lf 13422878792))) (node (node (node (lf 1679517) (lf 131953475846196) (lf 1679517) (lf 1679517)) (lf 8855234388183685070992) (lf 745555) (lf 3260685)) (node (node (lf 88520954929301) (lf 136355548954736) (lf 88520954929301) (lf 88520954929301)) (lf 34638710399003) (lf 14967070879) (lf 3342667)) (node (lf 2885984291) (lf 140200686117047) (lf 68727060930605) (lf 3473789)) (node (lf 102815948431523) (lf 1044945627757707400) (lf 2039991) (lf 10201735192)))) (node (node (node (node (lf 1335429) (lf 15704662122) (lf 1335429) (lf 1335429)) (lf 15906250925) (lf 7315497029) (lf 69826438225983)) (node (node (lf 139273) (lf 128655343566906) (lf 139273) (lf 139273)) (lf 11363464596172608667668) (lf 696345) (lf 3227943)) (node (lf 120409073868947) (lf 68723570860077) (lf 195720318304324) (lf 3514795)) (node (lf 99517413499043) (lf 7121298999747529801888) (lf 62129856897071) (lf 13422862408))) (node (node (node (lf 1613957) (lf 119856968712216) (lf 1613957) (lf 1613957)) (lf 11879702695) (lf 7449862223) (lf 17249050865)) (node (node (lf 29138736029715) (lf 126457259802696) (lf 29138736029715) (lf 29138736029715)) (lf 66524279119897) (lf 14967070875) (lf 3375413)) (node (lf 2214846491) (lf 139100906021045) (lf 132506789159081) (lf 3178861)) (node (lf 100617059360931) (lf 13624729795) (lf 140203907735759) (lf 10200743943))) (node (node (node (lf 237585) (lf 131952670539816) (lf 237585) (lf 237585)) (lf 91882494582086001678942224) (lf 14027448521) (lf 3416479)) (node (node (lf 7822230220957683957892) (lf 136354072559706) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 101716973658265) (lf 16980287693) (lf 3522881)) (node (lf 35736342749209) (lf 69823350956091) (lf 129758144315562) (lf 3375481)) (node (lf 8560118009301034123428) (lf 6912860231) (lf 9445818464107210014928) (lf 15435874311))) (node (node (node (lf 385041) (lf 12483739706) (lf 385041) (lf 385041)) (lf 3557187603) (lf 6107586579) (lf 3211535)) (node (node (lf 720660063086346376) (lf 139654620758136) (lf 720660063086346376) (lf 720660063086346376)) (lf 11584834534455804051482) (lf 1827025) (lf 3342673)) (node (lf 6644129827) (lf 105015911309471) (lf 139104396091627) (lf 3408255)) (node (lf 129205167022243) (lf 58829979623499) (lf 139654621610166) (lf 12080783412)))) (node (node (node (node (lf 1597575) (lf 16644186232) (lf 1597575) (lf 1597575)) (lf 8707709976289488486564) (lf 14027432133) (lf 1720444884026638398)) (node (node (lf 1187977) (lf 139650460008506) (lf 1187977) (lf 1187977)) (lf 103366241058964) (lf 8120868937) (lf 3522857)) (node (lf 4093911069) (lf 68723839311925) (lf 1892455) (lf 3457381)) (node (lf 810742502000967812) (lf 9445602264933327044768) (lf 61030076833839) (lf 15435874309))) (node (node (node (lf 581639) (lf 136349643374616) (lf 581639) (lf 581639)) (lf 12819226795) (lf 16040730831) (lf 141303956250817)) (node (node (lf 46732801155093) (lf 138551887888456) (lf 46732801155093) (lf 46732801155093)) (lf 106115288719541) (lf 2072795) (lf 3522869)) (node (lf 6375596059) (lf 106115557138589) (lf 1925227) (lf 3309935)) (node (lf 1384489) (lf 5167947843) (lf 9372026984762366017742) (lf 12080021511))) (node (node (node (lf 368669) (lf 12215287860) (lf 368669) (lf 368669)) (lf 106114751783081) (lf 132505178579145) (lf 3547567)) (node (node (lf 87421443301523) (lf 131956831289446) (lf 87421443301523) (lf 87421443301523)) (lf 136902151184553) (lf 8523604059) (lf 3195205)) (node (lf 10805829785) (lf 69823216705567) (lf 68727060930667) (lf 3473785)) (node (lf 8560118009301034107016) (lf 127007486189767) (lf 9445818464106941382832) (lf 16107233392))) (node (node (node (lf 647215) (lf 14631223386) (lf 647215) (lf 647215)) (lf 1482805) (lf 46734814781461) (lf 3326223)) (node (lf 828750302635262088) (lf 104466222637226) (lf 1712289) (lf 3359063)) (node (lf 93469629776035) (lf 9371810785588483047582) (lf 139104127639725) (lf 3539327)) (node (lf 3288703019) (lf 12175328513094859710530) (lf 16712016057) (lf 12483436602)))) (node (node (node (node (lf 873787397950718084) (lf 17046839422) (lf 873787397950718084) (lf 873787397950718084)) (lf 7449485359) (lf 1941709) (lf 1153061708313116862)) (node (node (lf 1204243) (lf 126456722931776) (lf 1204243) (lf 1204243)) (lf 12282290327) (lf 1794139) (lf 3309867)) (node (lf 1286299) (lf 68723570810909) (lf 1612345298024710182) (lf 3408231)) (node (lf 56628003266595) (lf 5033730115) (lf 69826438291503) (lf 16107217008))) (node (node (node (lf 1630343) (lf 12215189544) (lf 1630343) (lf 1630343)) (lf 8781505959783715651750) (lf 14966972615) (lf 3162371)) (node (node (lf 99516071190675) (lf 128657088397396) (lf 99516071190675) (lf 99516071190675)) (lf 106115288719513) (lf 14698586269) (lf 3522875)) (node (lf 10805829783) (lf 139100905971885) (lf 61030076801067) (lf 3457393)) (node (lf 10920724719606218145828) (lf 97926090784102505085681668) (lf 1657386792662171728) (lf 12483354682))) (node (node (node (lf 1286289) (lf 116560312827956) (lf 1286289) (lf 1286289)) (lf 132503030833321) (lf 696403) (lf 3227913)) (node (node (lf 819742003801809030) (lf 131957099724906) (lf 819742003801809030) (lf 819742003801809030)) (lf 9150449853405433495704) (lf 8523604047) (lf 3162443)) (node (lf 12953329821) (lf 106115691405471) (lf 8389533805) (lf 3375485)) (node (lf 10994520702001000833058) (lf 44535120437257) (lf 679987) (lf 16912539772))) (node (node (node (lf 1302663) (lf 16644489336) (lf 1302663) (lf 1302663)) (lf 33538661834789) (lf 14295793812) (lf 3277079)) (node (lf 50031738707987) (lf 1548349) (lf 811075) (lf 3490135)) (node (lf 3557072931) (lf 11806208975238779568160) (lf 1135039063399415980) (lf 11275378728)) (node (lf 4094009381) (lf 120410416439491) (lf 208915598770236) (lf 13422960712))))) (node (node (node (node (node (lf 548899) (lf 15435874321) (lf 548899) (lf 548899)) (lf 15906218155) (lf 7315497035) (lf 16980484285)) (node (node (lf 1695919) (lf 116560715481146) (lf 1695919) (lf 1695919)) (lf 11363464596172608782356) (lf 1540282755110715414) (lf 3178789)) (node (lf 120409073885339) (lf 33539064504365) (lf 7181459523) (lf 3490139)) (node (lf 88253503491431971867082756) (lf 141300197744817) (lf 62129856929895) (lf 12483338298))) (node (node (node (lf 1122437) (lf 105563317338136) (lf 1122437) (lf 1122437)) (lf 7449468967) (lf 7449731147) (lf 141304224751857)) (node (node (lf 10134659219) (lf 139650862661696) (lf 10134659219) (lf 10134659219)) (lf 66524816023605) (lf 1558297154224209946) (lf 3162419)) (node (lf 1286293) (lf 139101174472891) (lf 128108608430249) (lf 3391851)) (node (lf 100617059377319) (lf 97322144410151951708749891) (lf 132507192090799) (lf 17046683653))) (node (node (node (lf 6198790635083801870468) (lf 119858042454056) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 62125695672361) (lf 12396576851988690042896) (lf 3293443)) (node (node (lf 117110136316053) (lf 126458467762266) (lf 117110136316053) (lf 117110136316053)) (lf 106115288703145) (lf 1745053) (lf 3375425)) (node (lf 12819095703) (lf 9298010295745849426076) (lf 130857723322570) (lf 3473779)) (node (lf 128104984289445) (lf 1630279) (lf 141303419347121) (lf 14227767303))) (node (node (node (lf 1679533) (lf 136351522422836) (lf 1679533) (lf 1679533)) (lf 8855301943827497320592) (lf 680003) (lf 3293453)) (node (node (lf 101715631349909) (lf 138554572243056) (lf 101715631349909) (lf 101715631349909)) (lf 34638576115755) (lf 17114587343) (lf 3178833)) (node (lf 2886000675) (lf 140200686117039) (lf 8389501005) (lf 3539325)) (node (lf 129204227498147) (lf 1044949476249747592) (lf 2089191) (lf 11274616849)))) (node (node (node (node (lf 1597573) (lf 16107044881) (lf 1597573) (lf 1597573)) (lf 12684992677) (lf 13758980293) (lf 210015244632158)) (node (node (lf 270353) (lf 131953878499386) (lf 270353) (lf 270353)) (lf 103366442524836) (lf 991305) (lf 3309863)) (node (lf 981871590655615122) (lf 68723570860061) (lf 195720318304292) (lf 3375461)) (node (lf 99517413531813) (lf 9445602264933595545776) (lf 69826572574799) (lf 14227767301))) (node (node (node (lf 73735) (lf 126454038577176) (lf 73735) (lf 73735)) (lf 12819243183) (lf 14027448523) (lf 141304224686273)) (node (node (lf 29139004465171) (lf 128656283091016) (lf 29139004465171) (lf 29139004465171)) (lf 66524816023593) (lf 14698504347) (lf 3391797)) (node (lf 4228128799) (lf 139100906021037) (lf 136904835670185) (lf 3309933)) (node (lf 8486285992611741450374) (lf 111063963566275) (lf 140203907735727) (lf 10201653272))) (node (node (node (lf 368657) (lf 136350717116456) (lf 368657) (lf 368657)) (lf 91882494649641645491191824) (lf 132505178595529) (lf 3449251)) (node (node (lf 1237015) (lf 138553095848026) (lf 1237015) (lf 1237015)) (lf 136901614280873) (lf 16980287645) (lf 3547567)) (node (lf 10625473221738958618640) (lf 69823350956079) (lf 130857655943338) (lf 3408249)) (node (lf 8560081976655523119240) (lf 98531217785703672605851654) (lf 9445818464107210014896) (lf 15436144742))) (node (node (node (lf 647185) (lf 12886392896) (lf 647185) (lf 647185)) (lf 3959840803) (lf 1744981) (lf 3244303)) (node (node (lf 828750302635278484) (lf 139654889193596) (lf 828750302635278484) (lf 828750302635278484)) (lf 11584834534455803985946) (lf 1826977) (lf 3424597)) (node (lf 11208532131) (lf 140200551866543) (lf 132507057873101) (lf 3441023)) (node (lf 837765199746654370) (lf 58829979639883) (lf 2039929) (lf 1490961)))) (node (node (node (node (lf 1335443) (lf 16912449553) (lf 1335443) (lf 1335443)) (lf 3288719403) (lf 1712333) (lf 1720444884026638398)) (node (node (lf 1319057) (lf 109964048269376) (lf 1319057) (lf 1319057)) (lf 846777897163456660) (lf 8120868889) (lf 3195179)) (node (lf 4093878293) (lf 68723839311917) (lf 61029808136231) (lf 3506533)) (node (lf 1368103) (lf 9445602263833815416992) (lf 69826438324303) (lf 15436128358))) (node (node (node (lf 1122439) (lf 138548666662936) (lf 1122439) (lf 1122439)) (lf 12819226791) (lf 13893198023) (lf 17249018049)) (node (node (lf 46732801187861) (lf 139651399532616) (lf 46732801187861) (lf 46732801187861)) (lf 101717107974313) (lf 1794205) (lf 3359035)) (node (lf 4228112407) (lf 139101174472885) (lf 61030211084363) (lf 3375473)) (node (lf 26940786663461) (lf 5704818755) (lf 9372026984762366017710) (lf 12080701492))) (node (node (node (lf 630813) (lf 102266661453876) (lf 630813) (lf 630813)) (lf 132503030849705) (lf 16174948557) (lf 3383707)) (node (node (lf 100615582834835) (lf 136354877866086) (lf 100615582834835) (lf 100615582834835)) (lf 136902151184537) (lf 6376087583) (lf 3227973)) (node (lf 12953329823) (lf 11732417495893935505438) (lf 8389501035) (lf 3539321)) (node (lf 1400875) (lf 1035941177349128326) (lf 9445818463007429755056) (lf 16643981319))) (node (node (node (lf 9961593105864873607174) (lf 15436529766) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 33538930286643) (lf 5704818709) (lf 3195157)) (node (lf 1269787) (lf 104466222637210) (lf 140752388227232) (lf 3408215)) (node (lf 1351717) (lf 9371806279240076607646) (lf 139104396091597) (lf 1089553)) (node (lf 3020251173) (lf 12175328519692063703115) (lf 140754200363192) (lf 12885426193)))) (node (node (node (node (lf 73733) (lf 92369177608216) (lf 73733) (lf 73733)) (lf 3154468903) (lf 6376005711) (lf 17249067257)) (node (node (lf 1812111379) (lf 128655746220096) (lf 1812111379) (lf 1812111379)) (lf 855785096552431766) (lf 52232909905995) (lf 3178801)) (node (lf 10805813397) (lf 95509714830349899919622172) (lf 136905372803303) (lf 3424615)) (node (lf 10846892702916925472774) (lf 5570601027) (lf 110620845065368920025317422) (lf 16643981317))) (node (node (node (lf 1122313) (lf 102265856147496) (lf 1122313) (lf 1122313)) (lf 1450033) (lf 16040714439) (lf 3187075)) (node (node (lf 117108257235091) (lf 131955623329876) (lf 117108257235091) (lf 117108257235091)) (lf 136902151184567) (lf 16980336845) (lf 3309885)) (node (lf 12819112095) (lf 139100905971869) (lf 13355938164705535475786) (lf 3482023)) (node (lf 10920688686960707141640) (lf 112713432342723) (lf 1657386792662171696) (lf 12885426183))) (node (node (node (lf 1417361) (lf 119858847760436) (lf 1417361) (lf 1417361)) (lf 132504104607917) (lf 6107603027) (lf 3178765)) (node (node (lf 819742003734659206) (lf 136355146301546) (lf 819742003734659206) (lf 819742003734659206)) (lf 1531963) (lf 8523603999) (lf 3195211)) (node (lf 12953329817) (lf 140200686117051) (lf 7584194637) (lf 3391869)) (node (lf 10994736874783114616866) (lf 128107132035271) (lf 203416228479026) (lf 17046683655))) (node (node (node (lf 1433735) (lf 16912924796) (lf 1433735) (lf 1433735)) (lf 33538661834773) (lf 778323) (lf 3195163)) (node (lf 10404224882845128286226) (lf 35738222026805) (lf 811043) (lf 3227993)) (node (lf 29140078370853) (lf 11806208975238511067168) (lf 1080994218401956012) (lf 12080021509)) (node (lf 7315365933) (lf 129206509461699) (lf 25502392380) (lf 14227767313))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x20f2478c48f10e1 0x23d643788f3855e 0x11f247bc2a710dd 0xb0407948f9818e) (w 0x23f6327876291f7 0x19b403b48ff8bf6 0x19043ad866c9203 0x17f2481c00900ee)) (q (w 0x241e2ae8905862a 0x1a2484c32105ed 0x197a2b9c5750ae6 0x2402d863d0eb2) (w 0x1532486c0b71217 0x18f4004490f8802 0x244631f80b10c7b 0x1982489c5870a35))) (q (q (w 0x19b4330c05b0c86 0x84c20980688cdb 0x1a2209c5490a9e 0x19040044915897e) (w 0x246632180b1122f 0x143448dc6510e29 0x1c8639f8720923b 0x247e38887610e9d)) (q (w 0x222490c4fb0a85 0x1dac39249238476 0x14fc493c75d124b 0x24a627d8557120a) (w 0x24ae27d85570a7d 0x1502496c1770529 0x248a497c4fb0aa6 0x85c0ee4923887e)))) (q (q (q (w 0x190427e80089263 0x117c2ef49338c86 0x24de1998068926b 0x1c6a49cc4f90a1d) (w 0xc2c142493b8ed6 0x1ccc34d493d84d2 0xcdc304469b8d02 0x1b6e3a586da927f)) (q (w 0x1d4c3b749418cde 0x8c01082889287 0x1ade32b86b6928b 0x1d52346c74b0d19) (w 0x13e428849478e7e 0x1d443a9873a9293 0x253649d874c9297 0x1d344a7c76b0ed1))) (q (q (w 0x1aca4a9c61112a3 0xa2428889559236 0x194c379495789f2 0x1d8435782888ca7) (w 0xce403446f38e9e 0x1ad632a86b492b3 0x1a4a4adc261072d 0x116427b4947928e)) (q (w 0x24261af890892bb 0x1d3c4afc7610ebd 0x1ab43b5874092c3 0x194434949638bbe) (w 0x259e18285fe92cb 0x16fa4b4c4510ba5 0x25ae3b486570e6e 0x184a4b6c2610729))))) (q (q (q (q (w 0x183a4b7c6570ed2 0x254430949718b1e 0x25be4b786ac92a3 0x19fa4b9c55d1271) (w 0x10b4308467f8eb6 0x1d442f849758c26 0x1d4c36549778c9e 0x1d342f849798ea2)) (q (w 0x25f63b4865712f7 0x193c3a8497f8c26 0x260e4a186109303 0x254e2f8858b12a5) (w 0x1c424c2c57900d1 0x25f430749878ec2 0x262e3b086ae9313 0x183a379c6f30be1))) (q (q (w 0x8dc04444218842 0x13e42c5851a846f 0x263e27c851c931b 0x162c4c8c4f90a31) (w 0x1ac24cac3c91327 0x15dc4c2499791fa 0x9401189488aef 0x26664a7870e930b)) (q (w 0x183a348c7530d21 0x195434a499b8b36 0x26762ae85fa8d2b 0x19d24cfc9850f29) (w 0xa3a325c0770c96 0xb1c4ad46758642 0x2686163896c92b7 0x10824d1c47b0529)))) (q (q (q (w 0x15742fe4421883e 0x19c439986c0934b 0x1e0a360c07706ae 0x1dac37a49a78bca) (w 0x26a63a986f88deb 0x1d724aac9550519 0x1c5428849ab929e 0x17c2378c6f10ca2)) (q (w 0x26b632687158e9e 0x1aba4d7c5570f31 0x16144c446af935a 0x26c6245878e935b) (w 0x26ce2eb82310b99 0x17c24dac1230aed 0x194634986510eaa 0xb4c349c15f01e5))) (q (q (w 0x14fc24f85de936f 0x127e32b87250e82 0xce4392c4c11229 0x15e439249158c12) (w 0x10641e24915922a 0x1a426585809373 0xcec4ac49bb883a 0xa8417e839692b3)) (q (w 0x15da4dec2890516 0x25624dfc609099e 0x26fe31789bf099a 0xd061a180630681) (w 0xd0e1d5840f0789 0x242a1d5c7590db9 0x3e407e83f107da 0x7640ed84a50946)))))) (q (q (q (q (q (w 0x19cc385873483b3 0x1c4a0edc0770b3e 0x1b76286840f91fe 0xe524e0c3150bfd) (w 0x155c2fd49c386ca 0x271e326875f138b 0xbf41c949c98e9e 0x18fc31e49cb8692)) (q (w 0x1d4231fc26d0c7b 0x197c02d48ff91fe 0x9a417f82848cbf 0x2cc14349cd854e) (w 0x150420383f28167 0x19b403b44078a86 0x190c1db89168cdb 0x19063ad86408c87))) (q (q (w 0x245e27d85530a19 0x14324e7c5570bf9 0x274627d85590776 0xe5a233c4670c79) (w 0x164c28d49d3856a 0x23f647e871293ab 0x23f44e749d78c02 0x276e2c9851893b3)) (q (w 0x195c4eec70f0a1d 0x195436649df8ed2 0x1b3627d850e8cab 0x1d3c32687110a1d) (w 0x16244ef860e93c3 0x183a4efc4fb0aa6 0x9242df49e38b12 0x279e245881493cb)))) (q (q (q (w 0x1ff24f4c48d0fc9 0x17944f349eb8912 0x1e43d580a701be 0x37c15c80f493db) (w 0x25403c87ab01b6 0xb4407a40db812e 0x122c40a85e501ba 0x25403c87ab13da)) (q (w 0x33407a40dd812e 0x1de43f880d7058a 0x27a404b809500ba 0x20044f3880101ba) (w 0x27b60c1828881bb 0x27be1d883c707c5 0x25224f8c2d113d1 0xf5c1f149f38306))) (q (q (w 0xf1424487fd0a4a 0x1ec3d580610ef2 0x1496400809b012a 0x1de41e283e913d5) (w 0x200404d809500c2 0x3b406680190a4a 0x1de44f8848d0fca 0x200404b809500ba)) (q (w 0xbf42ff452581ba 0x149407989e88ef3 0x200404a80dd012e 0x1f9206ec80113ce) (w 0x25415082b101e6 0x1d042ef4525812e 0xbfc17647ab8cae 0x16142a3880c93d3))))) (q (q (q (q (w 0x183c1f5853b101b 0x1d043b484a30bbe 0x1d4c38f453b8e02 0x1da4f5c76f0e83) (w 0x1dbc30749419282 0x1fd2327c71f0c9e 0x60c49c47f585ee 0x27d60c1828493e3)) (q (w 0x2676326875f1339 0x1d8a34ac6950389 0x27e62ff89f792ee 0x183a4fdc8ff0be1) (w 0x27fe2fd89fd9356 0x1cda500c9ab0bfd 0x28163b48a038ed6 0x23fa503c93b0eb9))) (q (q (w 0x13aa504c5f10aba 0x37403d80790962 0x19343af85fa80f3 0x195c3ae85fa80f7) (w 0x154447f40dd8e36 0x1e42f487f08caf 0x19343af89c080f3 0x35c06380da8c9b)) (q (w 0xac429287f10fca 0x149615385f081b7 0x17fa47fc30b0bfd 0x249c2a04a0b8ec6) (w 0x28362aa85fa924f 0x1b32337c66f00ed 0xf244c84a0f8aa6 0x284e1a686109423)))) (q (q (q (w 0x1fb250ac4030a99 0x18a427b40db81b6 0x286639f873c942f 0x1fd250dc7710b82) (w 0x184c07b834905d2 0x1c0c3b7853b094a 0x1d343b087530ed6 0x1354232874f0ea2)) (q (w 0x278c1f5880c8a77 0x1c043b484a30c1e 0x13542fd875d0ed6 0x20442c1881d0aba) (w 0x17c03086330c3e 0x14ea02fc4651032 0x17ec2ff855105fa 0x1d84310875f103a))) (q (q (w 0x17c4504874f1022 0x201440c805f102a 0x1e404d809709ee 0x205415380da8a77) (w 0x36e31c86330ff2 0x1fe426a86251039 0x1fb41e382a7090e 0x33c23d80c707c6)) (q (w 0x1ff43f280f301ea 0x254232848f0926 0x1d8c3a986f90542 0x2064402855d0bf6) (w 0x13dc29d80db1022 0x36e03c809b012e 0x13dc06d805f1029 0x201403c809b012e))))))) (q (q (q (q (q (q (w 0x36e327899280bf 0x177c30789430e89 0x1be627c858b0a77 0x279a02fc4c500bd) (w 0x17c40084d1142e 0x26c04b805d00c2 0x16142a4405d80f2 0x1864e5861080bf)) (q (w 0x264a3a8c5851321 0x1c4a06ec55d01ba 0x1ec39c47698ea6 0x1bbe3a986ee80f7) (w 0x1fd604d809709ed 0x207440883c901b9 0x1432402c5e31012 0xf8c3a983b10e26))) (q (q (w 0x3742fd83c70ec6 0x20143fe84f90aba 0x187c319881d1022 0x178c404809b012a) (w 0x1e404d809709ee 0x187e02e84b51032 0x3cc07a80a701bd 0x20261348284900b)) (q (w 0x34c33887330cf9 0x122c40040d380ee 0x187c40a805d0962 0x187e48e874680bb) (w 0x234a335c7590cd5 0x24d233ec4f909f6 0x21b21dcc3b90c3e 0xb423e461f84d2)))) (q (q (q (w 0x16bc2ea480d8052 0xec11b481984ae 0x1d0e3a185de846f 0x207626484cb00d1) (w 0x247626784cd00d1 0x184a49ac9830e3d 0xd34437494389be 0x144c27e83bc9307)) (q (w 0x19c2be49cb8a1e 0x46c209457b8af6 0x1ce208dc2fb05ea 0x15f62df85fd12be) (w 0x17524f3c4f90a35 0x22e250bc63908b2 0x157445f4a1d88ca 0xc8419280cc943f))) (q (q (w 0x280e501871a9443 0x16fc0bb823f0395 0x1dac38887370a1e 0x1c4638e871b0ec2) (w 0xec438dc44507c5 0x1c4c39e850d0b7a 0x1dbc3b887530e7e 0x264c1e384830c1e)) (q (w 0x230c022855d0e22 0x124c31888a91056 0x13e42c588c1091e 0x17ac45d82bb0bca) (w 0xa7614e85e9118a 0xa7614e8639117d 0x57c1c88a2101e9 0xaec3c880d7008a))))) (q (q (q (q (w 0x124c415429d853a 0x1c4e24788a88e23 0x17944608711053a 0x1cde02289b6853b) (w 0x179446084931056 0x17944608713053a 0x1c6e1e3871a853b 0x183a39ec1ed05e9)) (q (w 0xa744394a218b26 0x288e10182f4853b 0x3ca512c04507d1 0x5cc17a4a27808a) (w 0x28ae0b881949453 0x17da516c5531179 0xc9c3044a2f8a5e 0x1b563ad86d49463))) (q (q (w 0x1b5a519c1eb05e9 0x190400446d78e96 0x28d60ae83928c83 0x1d7e3b0875f1349) (w 0x199e02d870b0ccd 0x7c251bc31d0bfd 0xfe42a34a39840e 0x19ae33580769477)) (q (w 0x1a251ec1e905e9 0x182251fc56f0ae2 0x51417b49b5936a 0x1c9e3b087269483) (w 0xa14358c7530d61 0x291602280f49487 0xf9a395c73f0e55 0x10d42eb4a47808a)))) (q (q (q (w 0x10cc2ea4a498b9e 0x28143084a4b8882 0x28bc4ca88a8940b 0x18443b787530e3e) (w 0x22fc2c582d50692 0x22ec14e835f118a 0x17da38fc6370bc6 0x1c7c4cac6350a56)) (q (w 0x114402471f85aa 0x123c24988a91056 0x57c41548058f92 0xd641ae8493100a) (w 0xa7638f88c1053a 0x230414e82d30e21 0x804133429d8e3e 0xd0e016834284cf))) (q (q (w 0x6420c9c02b0325 0xac0ca41918056 0xf1601683c4832b 0x6ca0d7c03b035d) (w 0xec0d841b38076 0x37e01c80de8363 0x24c238fc03d1245 0xdc02441f583ea)) (q (w 0x11e01b80468093 0x98a0b0c09702c1 0x26413242638132 0x33601480cc84cb) (w 0x116a014c0290195 0xdc025409b8136 0x32e01e83d68097 0x99a016c02d1371)))))) (q (q (q (q (q (w 0xb2c33a40998132 0xf5e3158a3084cf 0x2e222dc2031455 0x7c02140b98042) (w 0x10e0498446803f 0xf3a1dec0250779 0xcc0d043cf806a 0x67e019819e8343)) (q (w 0x92a0c3c023030d 0x8405d424b8122 0x53e047814e8177 0x932128c09104a1) (w 0x244127424d8122 0x111e3178914849f 0xee204bc0971369 0x191400443b989f6))) (q (q (w 0x191e32380088c8b 0x16a004c6490011 0x198c02d46498cca 0x16e334805a8cc7) (w 0x1da332c67100ed 0x1a0c09d40778ce6 0x19a635582728277 0x9ca338c6a704e5)) (q (w 0x1b441d342738d52 0xe9e36983a68ce7 0x177a33ac7470bbd 0x1d242ef46838e8a) (w 0xe9e39f83a68bbf 0x1c1a353c70d0df9 0x1b3c35e46a98e1a 0x4ee367813a8d57)))) (q (q (q (w 0x1ae235ec76b0e01 0x1d8438146b98ec2 0x1b463b087428d9f 0x1a0a339c7530ce5) (w 0x1d6433846838ea6 0x19de3ad86768ce3 0x1b7a34bc75b0d2d 0x1d6c13946d38eb6)) (q (w 0x19763a5865c84e7 0x1a2233cc74b0cf1 0x1d2c37f46898e96 0x19163a586448dbf) (w 0x1922334c74b0cd1 0x1ccc33246498e66 0x1b8e38586e28ccb 0x1da323c70b0c8d))) (q (q (w 0x1b1400440778e16 0x16e362805a8013 0x7201cc0390039 0xdc00e40818102) (w 0xee01d801c806f 0x7201ec03d0039 0x1fc00e407d80fa 0x1b163de801c80ff)) (q (w 0x7237ec7b30039 0x1ebc00e46ff8f9e 0x1c0e3db801c8e03 0x72383c7c50039) (w 0x1f6400e470b8fc2 0x1cce3ee801c8e1b 0x7239fc7bb0039 0x1f2400e47438f82))))) (q (q (q (q (w 0x763ea801c8e8b 0x222008c0110111 0x5404440138026 0x234017801e802b) (w 0x1260138048803f 0x12a023c027008d 0x8ac04c404b804e 0xae015845a8113)) (q (w 0x1b12013c027006d 0x1df437e40378f0e 0x116e3cb86fe8133 0x1c0a362c77b0e01) (w 0x1e3438346fd8f02 0x1c063d4870a8dff 0x1cca381c7a10e19 0x1e1439f47078f4a))) (q (q (w 0x1c363c587428e17 0x72399c7910e89 0x60449c401d8f3a 0x151c103854e8e7f) (w 0x9a415189f48e87 0xa4410781908e8b 0x1d2606087478526 0x160a3a5c1831279)) (q (w 0x17f23a9c5470e86 0xc2c2ae874b132e 0x1d2600b87488eb3 0x8343adc2010a91) (w 0x1d64433476184ca 0x1a23b5c84f1122 0x12a3bdc7a1102a 0xf0c1f14095812a)))) (q (q (q (w 0x15742ab88dc8f03 0x1e5e27d850c8f0f 0x1e9633e85570a19 0x238a3d4c5870a7d) (w 0x260c30947af8aae 0x14044ea47b390da 0x153c3a181ee8f6f 0x151a3ddc0870872)) (q (w 0x28fc2a447bd947e 0x1040e247c183da 0x155c43c47c58566 0x20f415988228f93) (w 0x32419a82908f9f 0x1f660f6811a8fab 0x1f76219843d07cd 0x1d120f1c1e30a95))) (q (q (w 0xaac42a454b85fe 0x1f862f88745907a 0x201642082ab10b1 0x201415782a71075) (w 0x245627f8902900b 0x248e1a6896f0a95 0x2452498c0b513d9 0x13e445d491589fa)) (q (w 0x265e368876c92df 0x1502069c35301a5 0x26d635e892503b2 0x18224dcc2690da1) (w 0x13344eac57312b2 0x25041e744cd899e 0xd41a9860f0856 0x250633c86628857)))))))) (q (q (q (q (q (q (q (w 0x21da4f6c0fd1215 0x179443a49f58bc6 0x28c627d86d09457 0x1e8440a84cd11bd) (w 0x293e15585f0949b 0x29461aa83530cd9 0x143c48085590cc1 0x20443ce84cc94a7)) (q (w 0x133252ac8dd1142 0x1e36457878d0ffa 0x14ea3fec76d0c1d 0x17da29dc5010b26) (w 0xa8c1bd4a5785ae 0x19543ba4a598492 0x1c140ec82ea94b7 0x58c0d046bb8d76))) (q (q (w 0xa1252ec1c50386 0x29861838a5f82fe 0x2392531c24906f5 0x240a52cc84f14b2) (w 0x1b42532c19b0332 0x19b2533c50708d6 0x184a403c8070f9a 0x20142f84a6986aa)) (q (w 0x15ac02d873094d7 0x1824267857294db 0x133e3c587f9113e 0x1e2e1a682af12fd) (w 0x14423fcc46d0c89 0x298223ac5d908ea 0x29be1558a6184d2 0x2752538c5730c11)))) (q (q (q (w 0x21fa25fc4bf0982 0x60c28944c18bca 0x60c357880893ab 0x13ec2cc8a5294e7) (w 0x13ec2ac854094a7 0x29de17e8a7294eb 0x77c178809f0201 0xea53cc67f0d2e)) (q (w 0xe4a01dc0150022 0x2dc14341418282 0x20f253dc2690612 0x11743414a7d8bca) (w 0x2a060f3854894ff 0x141e23085070d05 0x1a6e080869b03bd 0x1b42541c58b1139))) (q (q (w 0x89c0de43a18742 0x13ec46f4a85843a 0x23404881c4950f 0xbc01981c09513) (w 0x27763d589dc9517 0x2a3614484fb12c5 0x7ba069c35501a5 0x8fc1ca417382e6)) (q (w 0x1184231864083df 0x2a3e27f81a088c3 0x190a499c4ff1265 0x24cc3d5851104de) (w 0x1d8c358874a8c87 0x17944c1474b91fe 0x2a4e05b828a9523 0x23fa54ac2ab14e5))))) (q (q (q (q (w 0x2a663b68a9792be 0x40454dc0b10515 0x14f40ef805502fe 0x1adc17682eb02da) (w 0x1d8c3ae86b10d06 0x14f41784a9d84d2 0x2ec050809f0d06 0x1994480867b14f2)) (q (w 0x2a862f28872953f 0x27d2551c5e50f71 0x17943f749f58bca 0x2a9e2f588d6954b) (w 0x175a554c59311ad 0xc05d4aab84be 0x19ee3328a9f0cf6 0x2ea54fc1830515))) (q (q (w 0x4c38149419282 0x1ad43b388fe955b 0x5400986fc955f 0x1a0a37ec7ed0022) (w 0x3f41748427122a 0x1d7435e84a50946 0x15a42fe40fd8ec6 0x1cfa48ac30d0fdb)) (q (w 0xd4c4804ab18ad2 0xc240594ab386aa 0x5e414440b384d2 0x2ade34b81de956b) (w 0x162c5534ab99202 0x294e0c18a52954f 0xbc01981830381 0x294e2cb8a52805f)))) (q (q (q (w 0x23aa1e7c3cf090d 0x258447f4abb949e 0x162c2f5889c92c3 0x2afe1a68612957b) (w 0x227a560c4f90d05 0x29843304ac38aa6 0x1b42562c2a90166 0x179443d4ac788ca)) (q (w 0x2b2e18589a49593 0x121a4cec99d0ed9 0x184c1aa842b01a6 0x84011828a8857) (w 0x6ee0dd85c0959b 0x2a4a3a5c2a90e95 0x118c230810102f2 0x240434e8681153a))) (q (q (w 0x1ac456680770cca 0xbac11182ed0ec6 0x118e134875d0d6e 0x2ada3afc75f0ed9) (w 0x4d411189010b12 0x2a764ba861102f2 0x2a6e0c18a9b1265 0x29ca567c75f0c25)) (q (w 0xc2c54a4ad185fe 0x2b562f2888095a7 0x141628281990a35 0x17f250dca1b0c21) (w 0x17fa186c30d0aca 0x90450d4ad7861e 0x257c4b342418b22 0xd34309876d1437)))))) (q (q (q (q (q (w 0x143c056893295b3 0x2b6e0c1855f0512 0x205c3ed8269158a 0x262c4c382ab0f46) (w 0x8fc53b838c958b 0x7c0af82bd14ba 0x1a344b28ac5106e 0x19bc3a787550cba)) (q (w 0x162c2c785f11566 0x23ac473887f0556 0xf6431887db102e 0x183c1a983550692) (w 0x143c54781c094ef 0x294456d855f003e 0x29bc0c18a730612 0x1a344c3898b12ca))) (q (q (w 0x19bc3a787550cba 0x162c2c785f11566 0x22843c487f70f7e 0x183c53b88a3100a) (w 0xd4c1aa83d904d2 0x29ac4514a77869a 0x1dbc4c08abb0c62 0x296253bc34d14ee)) (q (w 0x293c52cc8a305fe 0x260432a8abb0c62 0x29dc309876f0eea 0x2acc56d8a5094ef) (w 0x122c25888c2951f 0x2b7626a88cf15b7 0x228256fc63111d6 0x2b4647282ab15a2)))) (q (q (q (w 0x226a570c4bb1131 0xbfc5314ae38a96 0xbb454e82ea94c7 0x1ae44a78a611012) (w 0x1b2c36486c70d62 0x2b9652c82ff153b 0x13542458ae11135 0xd344518ae1869a)) (q (w 0x2ba6245889895cf 0x1d5c32a8a5914c6 0x17c42a588a295d7 0x2b9c57184bb15d6) (w 0x2962568c4d515a2 0xa8c4514a598be2 0x1b2452c4ae38556 0x296635a898b0eae))) (q (q (w 0x18ec5738ae315a2 0x23aa53bca7715be 0x18c456fc8b5091e 0x1e2e3c588a095d7) (w 0x296c3094aed91ca 0x1eca52dc34d14c6 0x1d344a7860f157a 0x2bb452d88a30be2)) (q (w 0x40255ecae305be 0x1a7434081df14ce 0x1dc33289010c82 0x4d404f81130446) (w 0xbac4ba861102f2 0x29844e6828705da 0x1d344c586b9129e 0xd3417f85f10e9e))))) (q (q (q (q (w 0x1f4c3cd880f1142 0x1996571826911ca 0x2b84531848f112d 0x299e2f887570caa) (w 0x204c451834d15c9 0x2af43328a670fae 0x2bac31d8ae30ccb 0x232a31dc26914ee)) (q (w 0x117423288bf0976 0x1f4c5298a5494cf 0x22fa529c80f0f36 0xd541bc8a53092e) (w 0x262415580b314c2 0x1c52529c2ab130e 0x262c5294a558556 0xce440e4a5394aa))) (q (q (w 0x57c15e839114ab 0xd2443d8a531066 0xaac4bf879d1022 0x2a3a4bfc8e511ce) (w 0x2a2414480b50f8e 0x9a44a28a610306 0x163c26282a90166 0x25944a786130c1e)) (q (w 0x1d543a689871316 0x2ce15485f10e9e 0x28c2529caa710f9 0x293425d88cd08ca) (w 0x131449888c09463 0x294c307876f0d62 0x2ce05982a904d2 0xaf453982fd0721)))) (q (q (q (w 0xaac415887302be 0x2a2c3218ab29263 0x2a2414484750162 0x163c26289310306) (w 0x2514309860f0692 0x261c4c58965129e 0x17c43a787550e9a 0x278a529c2690556)) (q (w 0x28c65268a310eda 0x24041c882fd1535 0xd541a9858f057a 0x184c307887d0692) (w 0x204c3eb879f04d2 0x157c4ea4a7782be 0x244432f4a8b8776 0x9a45308a7b0512))) (q (q (w 0x9a41848a929223 0x2a4e0f9881c951f 0xd2403a80430481 0xbf40df83910342) (w 0x2c44de828b047e 0x1a2c374863d003e 0x2a4c330865f0cb6 0x2a2c48882a1151e)) (q (w 0x60c27e84f909fe 0x20543d0879f04d2 0x20d40af88130fae 0x1b4453b876f0d22) (w 0x20d41ec89871316 0x9a451888c108ba 0x8ac3b0407594a6 0xe441ca833b0826))))))) (q (q (q (q (q (q (w 0xd242c288df057a 0x184c30789e310fa 0x1db2120c8150f42 0x20d40af824100ea) (w 0x297203ac0b314a6 0x7c0af82bd03de 0x19743468ac5106e 0x162c2c7866f1202)) (q (w 0xd241aa835310fe 0x25944a786130c1e 0xaac3a787550e9a 0x1f6c40b88eb1576) (w 0xf6431d897f00ea 0x2ce24588be80eb 0x7be26a88cb0976 0x93a120c5010da1))) (q (q (w 0xcee0e281c10432 0x7be47281ef11cd 0x22f232ec5890c21 0x1e442658a71141e) (w 0x29cc17e84c51002 0x17c43a789870306 0x295453846e98556 0x70401989108ec3)) (q (w 0x1b4400f84fd09fe 0x198405a84750cb6 0x60c5458a890512 0x261c1ec86e914f6) (w 0x9a44a2875512ca 0x17c43a7898b14de 0x27720e0cadd0556 0x1d8446f84fb0aa6)))) (q (q (q (w 0x233426288c108be 0x23ac2658183096a 0x7bc0e087a1102a 0x1d631d826900ea) (w 0x133c5288a8b1131 0x163c53982fd0612 0x29bc309860f13c6 0x1d344c3898b129e)) (q (w 0x1e243fb87bf0e9e 0x2b8c3c58a5b0be2 0x239452d88a28383 0x29620e0cae30382) (w 0x2b8c0e08ad115ce 0xd344bc8a628383 0x7be47388a51576 0x18ec03a8ae30382))) (q (q (w 0x131424a88be80eb 0x70647288e71162 0x1fd2267c4c50f21 0x123c3c6407980f2) (w 0x1c4e24587128dd3 0x1d344a789e30dd2 0x2302374c2ab0be2 0x1ba44598a4d0912)) (q (w 0x22a2374c18313be 0x135445584bb0916 0x57c15e83908f13 0x1e360c18a888f17) (w 0x18423c4c48f0f11 0x24461a987f58b22 0x25e604980910b81 0x25fe26a84b51199))))) (q (q (q (q (w 0x25fa4dec91b0ce9 0x70456f86e90f12 0x298a0e0c0750c76 0x9a4332463b953a) (w 0x70457181ef15c6 0x13ec341407580ea 0x212c23289e30ede 0x1fa425d84cd108e)) (q (w 0x21120e0c6310efa 0x9a40e081ef8916 0x245c4cc89e28383 0x1ba626587608ccb) (w 0x21323b0c5eb1091 0x12ec0f741c18382 0x70442884d5108e 0x70603a8851109e))) (q (q (w 0x5f40c281351571 0x1ae44e682eb05da 0x9a42f8874f1316 0x18444ba858905fe) (w 0xd344be86131222 0x21340e08841100a 0x1d43f387b1109e 0x14ec2f188d480eb)) (q (w 0x1ba446e826914ce 0x239c31b879d1022 0x278c2c588d28383 0x154c43c477d8c1e) (w 0x19f43b787690a1e 0x60c3c286e90efa 0x18dc2f180790bca 0x1e260c18a0e8efb)))) (q (q (q (w 0x1d40e0877d0981 0x1df649188a08383 0x21ba3cec2a314b5 0x7043be879d0bca) (w 0x12d443a41c180ea 0x1e2424f870e8efb 0x21e42c484fb0aa6 0x1e43c2877d0dd2)) (q (w 0x127e31b82690bca 0x1df6359891b0f11 0x127e260849f1591 0x240429e816d156d) (w 0x128411182450f56 0xbac176861106f6 0x262c35b894f0d92 0x136426d854b0d5a))) (q (q (w 0x1f4c13484b51196 0xa8c17f834d101e 0x162453c453d9142 0x18440bc81131202) (w 0xa1c53082ed1222 0x1ac435c894f1012 0x298c36586c90d8e 0x200c1a682ff0546)) (q (w 0x137426a889b0f96 0x14f425a826909be 0xbfc151863a82f3 0x205c47388a5069a) (w 0x70424f81790fb6 0x1d453e807504d2 0x5e656988e480eb 0x128a0e0c9610be1)))))) (q (q (q (q (q (w 0x2a7a24fc75d0d7a 0x126a29ec30b04d2 0x2ac07a804b07b2 0x163c33786df0a7a) (w 0x1d7c1a983550c1e 0x2054150830b08de 0xaa441a88130fae 0x10aa24dc7590556)) (q (w 0x26a43418487074a 0x12c1ec88ff0ec6 0x2ac05880f501a6 0x183c2c5858f0a7a) (w 0x230454c845d04d2 0x1f5c40a82a10936 0xaac15488351026 0x1d9c4d2404b8eb2))) (q (q (w 0x2b3c185804b0d6a 0xaac154883502be 0x1d40bc830b0eb2 0x1e740e088a28097) (w 0x1d40258ae315da 0x2b4c16f876a8097 0x12c446040d382f2 0x4040b682f08383)) (q (w 0x102423c80b114f2 0x40633f826900ae 0x19ac37384890085 0x24621d2c35306aa) (w 0x40423c85070a12 0x1dec0f983a50812 0x1e7c13484b70966 0x2334377835306aa)))) (q (q (q (w 0x11743eb88131566 0x29440dd8a8e8203 0x4042de85630aca 0x13740e0845d0f56) (w 0x1e7c1858269119a 0x1d8c30688130fae 0x1d7435b87651432 0x13540bc8ad31596)) (q (w 0x34c56587630d62 0x118c0e040d382f2 0x2b2c3ae894f0c22 0xc2c46684df09ba) (w 0x5e456988130fae 0x1d402580d309aa 0x170c1ee81be8097 0x19ec02c8247077a))) (q (q (w 0x24cc34680af0342 0x1a44480866f0daa 0x1ac4134828b159a 0x143c27e84ff13aa) (w 0x286407e87690306 0x2b343ae86b70eca 0x143c2ec86b104d2 0x34e3b187690306)) (q (w 0x34c04980910b85 0xd54185855d1546 0x28643ac82a906a6 0x183c2c7858b0eca) (w 0x143a069c75d129e 0x24040c1855d1536 0x2b343b4835306aa 0x9a418587630d62))))) (q (q (q (q (w 0x1d744a7860f0b1e 0x121a069cacb01a6 0x60c2ae850f0bb2 0x1da406980350062) (w 0x2b2456587631352 0x2442ae85c281a7 0x1d9450c80d30126 0x2b245678ac91596)) (q (w 0x2bc49940d38616 0x10842048ab30cc2 0x2754566828b0b7a 0x1ac450c894f0a1e) (w 0x1d943ae82470ed2 0x15742fe857d0ec6 0x183418582690306 0x2b240698aa51546))) (q (q (w 0x162c5028978815f 0x4d404f890281fb 0xbac176816d09fa 0x1ac435b850f0516) (w 0x17f43b1875d0ed2 0x24444ba81830aba 0xc2c1348a970eda 0x3f44fa41019546)) (q (w 0x2b2405789a70202 0x12e03a804b01a6 0x2132057c9f71595 0x162c3b040d39596) (w 0x1d744a7884d0c1e 0x7ba069c83d01a6 0x34c26a88470962 0x34e41e85e5109e)))) (q (q (q (w 0x3f60b281f703bd 0x1d603a804b01a5 0x34e26284b1119d 0x4060d0824f0379) (w 0x24c20b2c427094d 0x34c46188990c5a 0x5b6249834d0692 0x11ac05d8ab50c81)) (q (w 0x2acc33b84a508da 0x1d3c4c5816d02ca 0xb9418482ab04d2 0x124c3b7860f0e0a) (w 0x1f1a0b2c2ab0be2 0x25120b6c7db098a 0x5920bcc2ab0d5e 0x9a40b6817912ee))) (q (q (w 0x97c2e941658556 0x20dc31c878a8377 0x29ca0dfc87f114a 0x596155807502ca) (w 0x205c3ff89bf0fed 0x1d40b287770116 0x1034288408b869a 0x2acc52889330a1e)) (q (w 0x6fc05680d309b2 0x25941448a89098a 0x1d3c3aa89871316 0x5b40bc81830be2) (w 0x9a417e8309060e 0x29cc155834d0692 0x29d452840ad8556 0x1ba445c88bd09b2))))))))) (q (q (q (q (q (q (q (q (w 0x1f1c3ff860d088e 0x22643c888010f1e 0x1d3c393862d069a 0xc2418382e30be2) (w 0x2b453988c30556 0x22e03a82ab0116 0x23ac46089bf1145 0x1d404587a1102a)) (q (w 0x117c252408b869a 0x13fc27c8100815b 0x190c368868b0d42 0xa2401780b108ea) (w 0x261c4c58965128a 0x17c43a787550e9a 0xc1c15582690306 0x29cc1a683530b76))) (q (q (w 0x4a41a3402f8556 0x57c15e83950416 0x117c0c18a8c8163 0x111c37488cd11be) (w 0x2d415488150f42 0x21f4316878b106a 0x205447588a314aa 0x9a4045802f0f42)) (q (w 0xbe1a6834900ea 0x14ea045c4d90c1d 0x28ac43c845f09aa 0x1e1443b84470dd2) (w 0x178c03c82690bca 0x26fa05aca910c66 0x2a84548863300f2 0xbc26080b5099e)))) (q (q (q (w 0x57c41a402f80ea 0x1e615082ab0722 0x2d643e878b1069 0x2d2080c74b005d) (w 0xd24080807914e6 0x1d431c802f0616 0x2b8c53988a280f3 0xbc185834d00f2)) (q (w 0x2d654a883480f3 0x2d20b2c4d91335 0x2a5443e81010162 0xd0431c830b0692) (w 0xb7c01785f900f2 0x5401c402f80ea 0x140448940798026 0x2d63ea89368163))) (q (q (w 0x40621481391201 0x86c4c68a030b7d 0x5b62c5855d044a 0x1ea0bcc6610201) (w 0xf6c2de41bf8aba 0x6fe2c5855d037e 0x1b7421484090085 0x25e42de866b0dce)) (q (w 0x5b409c84f90aba 0x10a40df80350c22 0x5b62c5899d0c1e 0x5b20bcc03502f1) (w 0x1ee06e855d00f6 0x37627f826b0da1 0x1a0a0b6c31b0fd9 0x14320dfc4ff04d6))))) (q (q (q (q (w 0x176c14241c1937a 0x1ac4123c50f03ef 0x261c39c42e38ed2 0x60c17142e593ca) (w 0x28e2183c3150546 0xd0617b82f9046a 0x87e10f816703b9 0x16f41a9c94b0be1)) (q (w 0xbdc10282fa874b 0xf76232868287b7 0x32a210c7690a19 0x11641f3442b8752) (w 0xcf419f806888c7 0xf2c1e68902867f 0x11d629483e888db 0x126e03280630b01))) (q (q (w 0x1b32267c0c70521 0xc5c3014507830a 0x1eac3ae45098ad2 0x15961db890a8a7b) (w 0x1d8c2fe45818776 0x18ee0c189568c07 0x1cca321c687030d 0x27842f8467b901a)) (q (w 0xe52357c1830cff 0xc4414246c782be 0x4541bd46cb830a 0x8c4132411586fe) (w 0x1b5619382f48d9b 0x19ea1cec39d07e5 0x19ee006800b001e 0x17ea36ec09f01fd)))) (q (q (q (w 0x165c33546df8ace 0x18d429485f68e97 0x4f609e80de8c6b 0xdea3acc48b0e05) (w 0x8ec1ba475f862a 0x1dae21485188ec3 0x297a3bbc1f906f5 0x8641bd477b8622)) (q (w 0x5a40b182848f17 0x1e2e112878a8f23 0x1b423cec1390d81 0x4c430947a184da) (w 0x17943c2412f825e 0x1e1626a86128263 0x14423f4c3510cd9 0x17423f6c3b309fa))) (q (q (w 0x164c3084801847e 0x203603d801c9013 0x184a408c4dd1335 0xc642ff481589b6) (w 0x3ec1a5813a9227 0xc440c2828c8277 0x246626a89e28697 0x1d62498caaf1279)) (q (w 0x34005867b0262 0x9ac144400b801e 0x5ec485400d82fa 0x1ba2098c181001f) (w 0x2a1428d467b8c62 0x7ec33046e98336 0x1d665328901037a 0x3e49c873f001d)))))) (q (q (q (q (q (w 0x4c400786e90eb1 0xd4430a400f89f2 0x2c33d413189be 0xa5416781908cf7) (w 0x242e09387598522 0xe4a49bc11d021d 0x15e4304411f823e 0x15fc108828e927b)) (q (w 0x183a4a2c609083a 0x123c37f495789aa 0x15ce00585728dff 0x1a2209c00b0825) (w 0x2c39240698016 0x111e00584468e4b 0x26fa4acc00b12b1 0x2c2bb49618016))) (q (q (w 0x25de00589ba8aef 0x46a4bfc00b147d 0x2c40e411b8016 0x2476005891c903b) (w 0xf204bc00b012d 0x2c040403d8016 0xe600580388103 0x1ef203ec00b00f9)) (q (w 0x2c03f47bd8016 0x1f6600587d880ff 0xea3e0c00b0f81 0x2c25f403b8016) (w 0x133600584cc897f 0x1e24cec00b14e1 0x2c19f40798016 0x2e00580b4867f)))) (q (q (q (w 0x4c00a80110d89 0x247c48b40b58fca 0x8c28946c58be2 0x5438547e5804a) (w 0x1c2e3f880130022 0x1da435881f70a21 0x15dc197860883ef 0x1fe23f8c4cb103a)) (q (w 0x4a403447f988d6 0x252c2df4917883a 0x1dca4d3c2490be2 0xb4402346a98d52) (w 0x81403442cf859e 0x1dce17b82fb0252 0x17fc2b1830f0cbd 0x86c3fa45638bf6))) (q (q (w 0x26ee10980688feb 0xcae194832b00d1 0x4944dd49bd851e 0x15324ddc293051e) (w 0x6401449bf83da 0x277e2a9853e93ab 0x21b24f0c2610b9d 0xad41484a03860a)) (q (w 0x28ae347819e941f 0x28c61f3842b07d1 0x28e628885db0511 0x3d407980a701bd) (w 0x29361358ab4947f 0x265e23289970f09 0x283639c895f1419 0x294e25185370c1d))))) (q (q (q (q (w 0xbe252ac5570a1d 0x7ec1bd4a59821a 0x107c21685bc94b7 0x297e18285fc94bb) (w 0x29861a7859d0c21 0xc1e48283070ec5 0x7540e9816f0329 0x162450289e494c7)) (q (w 0x299e2b0865e940b 0xa3a538c2af0be1 0x273c28782fd02ee 0x184a539c55709f6) (w 0x7fc1c04a7786a2 0x10ac1f341fb83f6 0x8944f34a7988ea 0x143a53dc59d0c22))) (q (q (w 0x91a0b1c4ff02c6 0x2912123c9871316 0x152253ec2cd018e 0x5c40c84a8d83da) (w 0x2a4e18585fc9523 0x2a6606382cd0525 0x8da01dc0130075 0x54386423780ba)) (q (w 0x1c3602e80130022 0x4c008801508b5 0x10c41f4445b80ba 0x8cc0b9443187ca) (w 0x8ce2f08ad482e7 0x276a080c0350201 0x11043dd49db8a02 0x1dee151877a8f77)))) (q (q (q (w 0x201a4efc4fb13bd 0xaac35748078f2a 0x29960198a648d5f 0x11b203ac27500e9) (w 0x182c025446d806a 0xbe0da802e8097 0x16d62da80870b6d 0x16de02e811900d1)) (q (w 0x1e92283c55b0a0d 0x182c03a47a58a6a 0x12e0da804a80eb 0xea017c275005d) (w 0x74a01dc23900ba 0x10541e24a9b808a 0x2a7606583e507ce 0x4c00a80110e0d))) (q (q (w 0x13e4286470780ba 0x1740088078953f 0x2a8e2ae888e80f3 0xb2553c52907c1) (w 0x11c23a83e70752 0x116431a82d705aa 0x76a557c05d0a52 0x183c2518229084e)) (q (w 0x76e4a786bd0c26 0x2ad652f89ab157d 0x137c3098137090d 0x2ade21e8236826f) (w 0x185a4fec9fd1389 0x74255cc6d10eda 0x26ac52f4abb834a 0x25fc2e94abd9426))))))) (q (q (q (q (q (q (w 0x13c602e84f102ba 0x2192562c20104c5 0x35403e4acd80f6 0x1740e48046959f) (w 0x207253cca790393 0x2b4602e85cf04be 0xf8a56ec25f072d 0x14b42eb4adf808a)) (q (w 0x128c09a86dc95c3 0x286c3a741358952 0x1b760af84f68953 0x2782572c48f10b5) (w 0x14b454d49e18c72 0x2b9e2c988629537 0x7c600d83ff03e1 0x12fa1ffc2d51329))) (q (q (w 0xda25fc05d0c56 0x1740098011002a 0x130c2638068806f 0x52c520499580ba) (w 0x1742b985489483 0x19de33b868495d7 0x1a1610781290689 0x17426782930016)) (q (w 0xcae02e832a8017 0x26a254c4a90be1 0x1dea04dc4f7082e 0x2bb6320866104d6) (w 0x2ab602e80151559 0x1824577c2110529 0x652578c05d067e 0x13ec52a4195841e)))) (q (q (q (w 0x2e063800a94ab 0x61449c81ff0509 0xbd40a1893695e7 0x1742b9493785f2) (w 0x104e02e84128ae7 0x1c7a034c05d00d1 0x174024471f80ba 0x11e02e80468093)) (q (w 0x111a392c05d0e49 0x1744ac444780ba 0x258602e896092b3 0x25da2bbc05d0aed) (w 0x1744bf497780ba 0x46e02e811a92ff 0x247240ec05d1039 0x17400a491d80ba))) (q (q (w 0x4602e8010802b 0x1ef2009c05d0025 0x1743ec47bd80ba 0x1f0602e87c08fb3) (w 0x2672266c05d0999 0x17419f499d80ba 0x19ee02e867a867f 0x26f23f8c05d0fe1)) (q (w 0x1744dd49bd80ba 0x1dce02e87729377 0x245a167c05d059d 0x7f43bb405d80ba) (w 0x245e0ff8a5a8eef 0x13ec4e78557124d 0x1fc631687f0924f 0xcc6198832f00d1))))) (q (q (q (q (w 0x296e192832300d1 0x136c2b1c66b0ac5 0x257c186861312ea 0x1d344a789110e9e) (w 0xd54186856295eb 0xc342c7808a861b 0x257c4a7891115ea 0x258a045c74f0e9a)) (q (w 0x25fa186c54b09f2 0x193c3db4563898e 0xcdc4a2458f8b26 0x208c158886e8c9f) (w 0x258e15b89ba928b 0xb0e16282c3008d 0x1a24ddc7631381 0xa4219ac3350666))) (q (q (w 0x16643a54af58186 0x96c09180688e97 0x1a408e82f695ef 0xbd208ec41d041a) (w 0xe4c0918069040e 0x47620e862b023a 0x95e2d382570ba1 0x198a57cc20904c9)) (q (w 0x83413146898d12 0x143a57dc5d50b9a 0x1c0257ec55305ca 0x174a380c011002a) (w 0xd6417b4aff845e 0x2c0e15e829e9603 0x2c163a789870f11 0xb963c4855305c9)))) (q (q (q (w 0xa5a4f6c0f913d9 0x247419f8b07831e 0x2c2647c80c70832 0xcd2585c4931045) (w 0x27dc4834b0d8832 0x62c55d49f7854e 0x1a419a8af49577 0x24f619e893c95eb)) (q (w 0x954587c3610729 0x1c0600987009623 0x66c2cac5950a35 0x279c4a685f09627) (w 0x2c5631c86dc929b 0x1e92554caa911bd 0x235c47588091332 0x155c357499991be))) (q (q (w 0x2c6616484ce962f 0xa3a58dc45d110d 0x2c7e19a8b1d856a 0x2c7c064818d00d1) (w 0x2c8e03d888e9643 0x23124ccc99911d9 0x18e42e94b258916 0x8ec11a8548964f)) (q (w 0x2ca64a285f0846b 0x239a595c48d1069 0x2cb63c388e10aa6 0x28fa597c48f116d) (w 0x124441a4b3182be 0x15542be4b339166 0x2cd624788b48afb 0x19603280670689)))))) (q (q (q (q (q (w 0x230a1a2c48b1179 0x1ec4724b378916 0x2cee3c385fc9673 0x174a59ec48b11d9) (w 0x122c439462f8c5e 0x23de47b887c967f 0xa420c9c1930429 0x164c46c4b41859a)) (q (w 0x2b9c4304b4391c2 0x227c404889c95cf 0x27a613489e8968b 0x20aa5a3c4931049) (w 0x1cca454c8a90922 0x1d44364b498916 0x27ac4044b4b90aa 0x23ac59c88d6969b))) (q (q (w 0x124c41c4b3991da 0x2d461958294969f 0x2d4e461848b11d5 0x18ba5aac5570689) (w 0x21c1bb462f84be 0x2d5e19a829086ef 0x216257fc23b15fd 0xa4a5acc30b060a)) (q (w 0x2cac4604b5b8572 0x1b7631286dc9657 0xdda5aec2b9051d 0x4a414a4377810a) (w 0xae40144b5f824e 0x21725b0c295051e 0x2d8e44388c500ea 0x219a5b2c4b700d1)))) (q (q (q (w 0x21ea5b3c89111fe 0x1e22aac8790aaa 0x12c40164b69828e 0x110e270844296d7) (w 0x237646a859311b9 0x23742c5858911a5 0x2db612c85d291bb 0x227a5b7c18310d1)) (q (w 0x2292446c88d069a 0x3c25b8c893069a 0x4f607a8749027a 0x20a23a4c8f710a9) (w 0x2c9447648f7891e 0x187e30f885496e7 0x2d8a5bac8051311 0x1ec4504b638916))) (q (q (w 0x21ea5bbc89d114a 0x63c1474b7980f6 0x2df647e8a9296f7 0x116c009880d0e01) (w 0x72a406c0110e0e 0x162c43d4b7f8312 0xab44114b8190ee 0x2e1624988209707)) (q (w 0xe25c3c2dd0e8d 0x1a240c340a7814e 0x47e092811e8d13 0x1872576caed1201) (w 0x8840ef4b898b46 0x1c42176c2f105da 0xa3a178cb2b0916 0x2afc3804711856e))))) (q (q (q (q (w 0x2282380c70d006e 0xa9c4534a839506 0x94c10a4b2b90d6 0x2e065c0860e84a7) (w 0xe5247bc49311ed 0x2a0c3074b8b8b96 0x27044414a83957e 0x2e362ff8b5910ae)) (q (w 0x2e3e2f882af03dd 0x284a5c8c48b110d 0xa24d5c9671356 0x2e4e14a828f05a2) (w 0x212444e854b10c1 0xa4e2fa8292972b 0xa425cbc07510a9 0xa4e2fa8293041e))) (q (q (w 0x1fc040807d1019 0x23c6478887c8beb 0x22b25ccc2af1311 0x122c45d4b9b891e) (w 0x2e7e53d866c973b 0x236445285931731 0x1e925ccc8eb10a2 0x161c4f249d993b2)) (q (w 0x2e8e2ab889e9743 0x288e1958a2316a1 0x150217dc1ed05f5 0x2dbc4284ba58e4e) (w 0x21ec3c4883c96df 0x7960f28174974f 0x25ae4f1858912d5 0x276646f89d911d5)))) (q (q (q (w 0x2db62d7862316d9 0x174a5d4c8dd0c1d 0xbd2219c4330882 0x8ac17a4bab8402) (w 0xc8c0f08252975b 0x1224246882883c3 0xbd4115838e84a7 0x1dca414c3210596)) (q (w 0x27f443144ad895a 0x218c4e0889e975f 0x2ece27a83929763 0x22025a9c5ff16a5) (w 0x17cc04d49839306 0x228c18a88668137 0x219a4ecc9d90be7 0x27ce46b884f13e6))) (q (q (w 0x2ed646b89db11bd 0x23625dbc9bb11c1 0x2b9c5db88091376 0x26044a78b450c22) (w 0x525a2ca6b0e9a 0xd6458143fd87fa 0x2d962598b649607 0x1bfa11ac2351465)) (q (w 0x1bfe00980150022 0x2bd2556c0111559 0x28a40f24af58592 0xf6c5b241e58646) (w 0x16b42e94a29821a 0x16bc12c823c976f 0x2ee646e8610847b 0xbaa5ddca5b1601)))))))) (q (q (q (q (q (q (q (w 0x276a5dec30b04d2 0x2974214873b0e82 0x140e2818518977f 0x1dc201cc0d70071) (w 0x284c44c4bc18e56 0xac440f4bc3910e 0x1943884bc5855e 0x2724535406592c6)) (q (w 0x29ac3a7895f1762 0x87c1f9892092c7 0x156434b86d30736 0x10a45d8c1010a22) (w 0xb7c1a785070d5e 0x21a43db89db16de 0x22944288b991686 0x205c46c88e116e2))) (q (q (w 0x261c393872112c6 0x2d14535874f0eaa 0x29524b1c67d093a 0xd6417a4b458306) (w 0x2f1e22c8b149733 0x1db430782f109a6 0x21825e4c593138e 0x19f45e48849162e)) (q (w 0xbc3604b17868a 0x2f2640484290272 0xef25e5c4830c1d 0x12c458b4bcd8db2) (w 0x276a58bc9630a66 0x66c390894f1792 0x26244a687550e9a 0x2d0c43482ab0be2)))) (q (q (q (w 0x205c46c88e110a2 0x258c1bc8b170fb6 0x1abc0c18bb092c7 0x894214878d005e) (w 0x340cf4b178a0e 0x274432f868f016e 0x1f9c422866b00ee 0x10a40198507162e)) (q (w 0x87a58bc2250272 0xfcc29f85430ab6 0x1b44139c273000a 0x274434b86d308c2) (w 0x21740808505069a 0x2c5c3f5883b10b2 0x201433e849d130a 0x1d3c393898b130e))) (q (q (w 0x276c214803312ca 0x2024112859316ea 0x1c843db874d129e 0x258c25d8a6b0eaa) (w 0x2e721f9c963088e 0xfce4b183f30976 0x40453284610f41 0x262430884290272)) (q (w 0x146c3a6894f0e9e 0x1d5439085050a32 0x259437482ab0be2 0x14441db87550e42) (w 0xaac2f8874f130e 0xc4c1be45438306 0x1cbc3358667025e 0x1e8648b856b0e5a))))) (q (q (q (q (w 0x154579826d001d 0xaac335872d0ad6 0x3c1a887a0801f 0x253c4c585430b36) (w 0x1ba43ab86550e9a 0x10343aa872112ca 0x261c28883b70d5e 0x60c15585f10e9e)) (q (w 0x293431f8288801f 0x1cb43978667016e 0x1c922a1c2ab0ad6 0x22f41db854303e6) (w 0x262c28884bb081a 0xaac2f8874f130e 0x218c42586af0306 0xfcc40587d10f32))) (q (q (w 0x19f42dd89630bf2 0x150e0af895c87e7 0x9ce369869704e5 0xb7c17089cf16e1) (w 0x29941d1892085c3 0x29ca173c27105ce 0x18fe3f78817056a 0x9cc02c81dd14e9)) (q (w 0x121436882e10dd3 0x1c9c4af81010d2e 0x271c40b42e18852 0x1b42170c49d05c2) (w 0x1b0c1ab848505ce 0x1c9c0cd803300ee 0x18fc173c1390852 0x262413a82e106f2)))) (q (q (q (w 0x164c4a681990336 0x1d3c4c3898512be 0x20243aa872113b6 0xb862f8874d129e) (w 0x284c24286e90da1 0x164c08082e70d2e 0x10a439381990336 0x1fc43f941999012)) (q (w 0x111c0cc87f71426 0x253c4c289db05c2 0x1d543a689870e42 0x17c44a689890e9e) (w 0x6662c98275093a 0xb864c3895f14e5 0x2b6a173c48313b5 0xb9a31fc95f138a))) (q (q (w 0x18fe31f86e98e3a 0x20dc1d888f9166d 0x6e43b48a550a22 0x164c307858f0ede) (w 0xb8437441b98566 0x19f431f81b88dd3 0x122c25888988373 0x66415781b9088e)) (q (w 0xa8437441998cfa 0x6e642889c90be2 0x253c50987f1107d 0x2e3a31fc5930e9a) (w 0x210431f86e98976 0x21020dcc1b9088e 0x27f442884470dd2 0x6e4307876f1302)))))) (q (q (q (q (q (w 0x6661f985930332 0x2e720dcc4250739 0x14320ccc1990962 0x1cfa1cec3bb0ace) (w 0x244c3f443f3922e 0x18fe1018a90888f 0x6660cc84b10689 0x2d92374c57116c9)) (q (w 0x1cb644c86390376 0x1cbe3f582ab0f19 0x1cfe01a80330a39 0x257c0bc831916a5) (w 0x1d3c4c38ab1130a 0x257c36f41798ffe 0x9c40bc83568f43 0x11b424286c30da2))) (q (q (w 0x141428c842900ee 0x261c4c2860d0272 0x1d54390873f0e9e 0x244a0bcc7ff09f2) (w 0x1cb41abc74f12be 0x2404330811112fe 0x1c8439f845909be 0x16144ba87ff0eaa)) (q (w 0x5e43a6894f0c22 0x261c558898509f2 0x253c3aa872114f6 0x5e63a787a10e9a) (w 0xbf417a81e916c9 0xd241a683810fe6 0x1a2361c091011e 0x15c40dd472d83d2)))) (q (q (q (w 0x1fa622c863916ca 0x24404786c306fd 0x1b0c58f87f68d87 0x1b0e54481770fde) (w 0xfca0bcc48b02f1 0x1d5c32a874f130e 0x6442db829487e7 0xbd439e82f703d2)) (q (w 0x24861a48b710656 0x25360cd859d13cd 0x14cc0cc8179166d 0x169c0ab80b482f3) (w 0x1fa458a84f70b4a 0xacc57484590c72 0x14cc0bc8a710be2 0x5e60f784d30332))) (q (q (w 0x6f24b1c39d0cc1 0x2a14308821b044a 0x12d40bc8b9c844b 0x257c3d0844682f3) (w 0x2484007886892eb 0x266c3098975001f 0x26143a6894f0a6a 0x13e439f874f130e)) (q (w 0xde43aa8721129a 0x24862f884b30b76 0x2484558800f07e5 0x261425985350b76) (w 0x1c8439f874f130e 0xde427c85f10eaa 0x4344878732801f 0x1a454083db03d2))))) (q (q (q (q (w 0x2404330811112fe 0x184c2c2834906a2 0x1e8455889891336 0x12cc00788c3110e) (w 0x1cfc3a78987130a 0x1d54390894d09f2 0x17c43a6894f157e 0x12cc361872e801f)) (q (w 0xbd4083872c8223 0x26b43f443f385ee 0x444007848b1132 0x25940cc853302f2) (w 0x17c43ab86550eaa 0xe5c12f8b64801f 0x20ac31c833502be 0xacc245889910ba))) (q (q (w 0x3c15082af0556 0x296c519400f8966 0x12d400781ee8223 0xd241f9400f973a) (w 0x23c048837e82f3 0x3e258800e8333 0x26fa1f9ca5b07e5 0x296417c8703095e)) (q (w 0xcac5b281e9121e 0x11b41db8672895f 0x9c413783f70c82 0x117448087ab0da6) (w 0x16743b4839d09be 0x26ac3b1875d085a 0x1f5c3cf849d0bfe 0xc1429a84f91026)))) (q (q (q (w 0x23f428446739122 0x12bc33946c39562 0x159c207839c8ce7 0x23ac33988c0881f) (w 0x12cc25746738966 0x12bc56c8890895f 0x12be47588a30ce6 0x2ab40ab89d310f9)) (q (w 0x1fa412f85a50b4e 0x12cc19a863916ca 0x3c46b8533095e 0x166c1e68518895f) (w 0x12be25884ae879b 0x2bb2223c34f088d 0x25341db826d016e 0x1d040fb8683051a))) (q (q (w 0x60c27c89bb0d62 0xe7447e8b52816f 0x137c22e80b70ce7 0x228c2f98ae309ba) (w 0x13e440987d70f3e 0x2de460886711d6 0x169c556815709ed 0x2dc31c87e90b4a)) (q (w 0x2de269884f08b2 0xa341db826d1219 0x1ac40fb81bf0d06 0x117433984f91376) (w 0x13e440987d70f3e 0x2b8c36188c111d6 0x23ac46b88a30be6 0x3c42788670306))))))) (q (q (q (q (q (q (w 0x296c0bc86128ce7 0x28dc2b241798966 0x1a0c4af89f304da 0x1dbc3b68769037e) (w 0x13e440987d70f3e 0x22422b2c86711ae 0x5e63098179005e 0x1da4558839d0ac9)) (q (w 0x213c22e81790ede 0x230443388eb09f2 0x3c46b80b70ce6 0x2de25884af0a66) (w 0x2c4c28282731201 0x1d0434187270f6e 0x20241dd876f0eda 0x13e440987d71332))) (q (q (w 0x5e646b88df0b26 0x1ca418c876912c5 0x9ce2ab8541124e 0x14140b582410e39) (w 0x240434b827303ba 0x137c22e8179069e 0x204c3eb879f09ba 0x164c47586c309f2)) (q (w 0x127416f88d711be 0x27c447e890482d7 0x164c55e889102d6 0x23ac46f855711ae) (w 0x5e64e3871c82d7 0x2c4c40484290f39 0x1f5c38e876d176a 0x271c46f88d71026)))) (q (q (q (w 0x213c46f84f905be 0x1ca4495424191ae 0x70434183bb0372 0x4e4369846d04e2) (w 0x1414404810108c2 0x1c743b68bb51626 0x13e424e82b505c2 0x237c43e85570b26)) (q (w 0x1e7c3eb881311ae 0x219c5be89f08383 0x228c12088910382 0x155c42788d702d6) (w 0x5ae46088eb11be 0x235c46f859313f9 0x704258816a8383 0x3c47580b702d7))) (q (q (w 0x5ac37480b7896a 0x1c92007c00f11d6 0x3e05b800f0af2 0x9740f4818f0429) (w 0x14b438940b78652 0x57c1cb416b801e 0x12c40b541c185a6 0x85631c895a82d7)) (q (w 0x2da120c32916f5 0x122445940b78ae2 0x2304007852d04e7 0xcd41c7400f82d6) (w 0x5ae13082c70c72 0x3a139c2731181 0x63c0e5400f8962 0x169c0f1439d858e))))) (q (q (q (q (w 0x169c27841e392fe 0x814209442984b2 0x118613487aa8827 0x23120a0c14b0281) (w 0x2dca257c8b7092a 0x12c459244f18962 0x3e00784f08acb 0x13c645f807b1185)) (q (w 0x13c4339c48b1671 0x3c59c8b9d001e 0x124c41746e98962 0x23e45868b188e07) (w 0x2ce437485648e5f 0x56c522400f801e 0x3a2b2c2cd0186 0x122c42e400f896a))) (q (q (w 0x83c10581ca8dd3 0x1fa64dc87fc8f3b 0x209230ac76f0c29 0x16fa3fec857055a) (w 0x28642c689e70432 0xd9c11e42198e42 0x16365ac85fc847b 0xe5247ec5e910fd)) (q (w 0xdcc30e490d85a6 0xdce04280870b5a 0x21f2392c93d0e49 0x1d8c4b3490f8bd2) (w 0x243c00749218d06 0x16bc1b3861c9257 0x25d656f82f092c7 0x2d5a4c2c25b0719)))) (q (q (q (w 0xc144504999858e 0x17ec2ff8aa30aba 0x27163a7895f135b 0x3c25885e9167d) (w 0x273e50389e6801f 0x22123d4c5010f51 0x13e443049d3891e 0x85c096869a93cf)) (q (w 0x24aa096c37b06fa 0x164c462400f801e 0x2b9c4354217917a 0x24ae24488ac8d37) (w 0x2e2a4f9c4891109 0x3cc27b8a3f028e 0x14ac04a82d702be 0x21ca503c6330a52))) (q (q (w 0x17944388a338912 0x12c40078529149b 0x31c168813c94b3 0x29ce260800e827b) (w 0x29d62f28b791101 0x29d2540cb231129 0x3c2f0800f14b2 0x29d603d888094b3)) (q (w 0x29ca542c5e5001d 0x82c14a4a5994b2 0x161c4714a738412 0x1ec43f458791ba) (w 0x160e20e85829523 0x2a8e473858b11dd 0x19aa56dcb4b1101 0x294432f861709be)))))) (q (q (q (q (q (w 0x25341e68a8f1516 0x1c743b686b50e1e 0x11744dc85df0f56 0x2dbc551826909f2) (w 0x239c461885111de 0x224c3d187db102e 0x296454288768bbf 0x1c9631387248d6b)) (q (w 0x193a502c5531409 0x18ae392862b0596 0x175a327c4b50d69 0x193c2fb46b5882e) (w 0x1ad620e86b48e4b 0xa605481190051 0x2afc08cc9b90ed9 0x18cc3924a5988ba))) (q (q (w 0x2a1615f88728e4b 0x175c2ea85710b71 0x2140418a791517 0x13dc0918b6502c2) (w 0x94c53cc63308b2 0x2daa547c64f0bc2 0x3ac23a83e70752 0x2b7e319845912ba)) (q (w 0x2b7c573c48910e1 0x1c94550864f151e 0x2a3e2f088da8c9f 0x193a412c48d1049) (w 0xb5c129464f8bca 0x1c94550864f155e 0x1c962ae887a8c9f 0x193c43d85e114e9)))) (q (q (q (w 0x2b6a327c9f50bca 0x18dc52b4a758bc2 0x2b6e27888c494af 0x18cc2fb8adf14f1) (w 0x130632784c094f3 0x17da16cc2d90bed 0x11a423342d185a2 0x130625a84c088cf)) (q (w 0x193e04780910701 0x14f6134853d11fd 0x7c202ec21300b9 0x10140dc41f1810e) (w 0x23fe31189628373 0x2c424b1c459154d 0x15e43174aa78576 0x161e28a85868c5f))) (q (q (w 0x78a1cec25b0739 0x18e456841e380c6 0x288e0338a2295a3 0x10a2414c35b1051) (w 0x9d4025442989e6 0x13ce0338af08097 0x203208ec6070239 0x281c52b4607802a)) (q (w 0xbe305802e901b 0x20724e5c7e51395 0x161a49ec62d127a 0xb3458445878b76) (w 0x47608e83d6940f 0x24e24d3c2af134d 0x248256fc561030a 0x228c13488c108ba))))) (q (q (q (q (w 0x2486260889111d6 0x2482523c459148d 0x12d426088d709f2 0x22cc2a182f09243) (w 0x2bb646086390912 0x1d7457689a511c9 0x1174475830b0f56 0x224425a82691182)) (q (w 0x235c27c89210982 0x117429e49218982 0x229452c88ee934b 0x2bb6009873294b3) (w 0x2bb2541c1191505 0x18d2576c011002a 0x2b64461463585ae 0x22da578c899118a))) (q (q (w 0x26ca579c897157e 0x26ce319852908b2 0x2a0c584c55d11d1 0x1c042a88af31366) (w 0x1d743b684890b1a 0x9d452c87ab0da2 0x1636578845d04d2 0x18dc2948a850bed)) (q (w 0x2541b08a3e8e03 0x57c16b852b072a 0x18dc38088a914ae 0x2bb446284f104b2) (w 0x9641b0811e89e3 0x3cc06b8079019a 0x14ac04a8a3f01ea 0x295c0af82d70c6a)))) (q (q (q (w 0x11c518411f8c6e 0x22a622c83ff0e03 0x134c2c689a509e1 0x269627284e109c6) (w 0x47e08f85291151 0x17dc2978adf0bbd 0x47c473887f057e 0x1eac3878489116a)) (q (w 0x18dc27889a508ba 0x139426982750b1a 0x9a449084e309c2 0x17dc2f282da857f) (w 0xafe25a82be85b7 0x1a0c30f82c51049 0x15442fb89050ec6 0x9d431989b30a52))) (q (q (w 0x224c59188831126 0x225444384b513e6 0x9d408f8b2289e3 0x12d444389f31126) (w 0x2c6c44a803709e2 0x138c27084e5057e 0x14ac16c40379242 0x117429e888a857f)) (q (w 0x12d446c42d99176 0xde01b82d909e3 0x236c44e8ad911b1 0x12d427184d309f2) (w 0xb5616a8a2e85b3 0x18dc13a811f00ea 0x13e445d892b11b6 0x138c27084e505b2)))))))))) (q (q (q (q (w 0x47c27c888a823f 0x18aa01bc921006e 0x8b40d9411f897e 0x21c216cc1d503a2) (w 0x2ad424485511366 0x2204437870b10fe 0x138427284d30bca 0x12fe55084c109c6)) (q (w 0x14f643d8a911101 0x16362e0855f0085 0x138c25f85e50a79 0x2b6225fc4b50982) (w 0x130427188db09a6 0x12fe25f889d09e2 0x11642fb82cf1461 0x27cc278c5290c66))) (q (q (w 0x12d444588931502 0x1304271888709c2 0x215225fc4bf10ae 0x13c457345df8bca) (w 0x179455084c109c2 0x18ae5bc887e89e3 0x13c443b811f0a79 0x47e26085e509c6)) (q (w 0x183c1a485850fb1 0xf2c28144c18c26 0x13c656d88ba89c7 0x140e43c855310f5) (w 0xa1a29ecb4d13b5 0x155c43147d988e6 0x17341188262904b 0x69c0e948638bae)))) (q (q (q (w 0x1f44405866c9153 0x85c45d466d8f32 0x21ac5668868842f 0x18ac43b479990c2) (w 0x12d42f287d19102 0xdf6097837c9243 0x24ae417807b1065 0xb5c59849a5891a)) (q (w 0x12fc08f85de93e7 0x8bc2ea4037806e 0x80410582f4823f 0x7ac08d426384c6) (w 0xfce25983f28237 0x11341e883fd0885 0x110e280854087fb 0x14a453c84b30959))) (q (q (w 0xdd2256ca4d1242 0x29e42728761023e 0x18cc2f28459095a 0x47e52689210a52) (w 0x13c443f89a51101 0xfce1f9811e895b 0x181a25fc92b106d 0x7940f085f507fa)) (w 0x42c083802b00d2 0x12cc52d877305ea 0xfcc2bd85b51452 0x47608f8a4d023a)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,15089733908562725355524),(5,76170185867533629189955737),(6,1387139475112747028),(7,136355080093915),(8,113261375897747),(9,113261375938718),(10,113262785314974),(14,1080970574069645424),(15,145140366901257),(19,106663500726409),(20,116558635663509),(21,12080996517),(22,14228693186),(23,9150157052351189786665),(27,9187514497032403763320),(28,873798943896707223),(29,131405465313438),(30,109414427410578),(33,1513254010252525640),(35,11275534473),(36,13423018121),(37,1080933733517140009),(45,15089778950057228369924),(46,1941693),(47,129758144053359),(48,945863568387721800245870182461),(50,623993415739031319780380713124),(52,13691617436),(58,1080956278068961333),(59,14942214005766452543494),(60,113261375897751),(61,69827377897575),(62,106663500832914),(63,106664373272722),(64,113812473921682),(68,131954281685163),(69,7646782895129759473395760938139652),(74,13423149193),(75,1153060609002537121),(76,873790697559441448),(77,75264487757626819504308384),(83,106663500767381),(86,1558297154224300058),(87,4612231016108666585141),(88,1612350796187099174),(89,131955623403632),(90,927837191354384408),(91,8892389092256921264297),(92,10182836931263069331474),(93,10182981046451145187346),(101,126457663250626),(102,954862087519248530),(105,14295203930),(109,4685981961960171487302),(110,229253677752355),(111,100066162565266),(126,1342130966160039973),(128,14462675234789779685392),(136,8670888555083097137327),(138,11806208975238511067165),(140,1724932538856071221),(141,1071985916682657967),(142,5152348606011124072616037845524660),(143,76775977060025984997654715),(150,29231214808626033813761762493379106538569716686866),(151,210015244001311),(152,1720444884026400799),(154,856739739813442738857416294421),(155,14094852773211150008351),(157,1072084487135500449676905406486),(158,75263491403740715653734536),(160,9445737374571684036767),(167,1297054836638056472),(176,864779649745649816),(177,195720317820963),(178,1720444883556851791),(181,8892249483967611707561),(182,208915598319661),(185,102266125508775),(188,24093106283),(195,10773132750418941878306),(200,94569275629730),(201,584364524697841972512619298978),(202,103915929772194),(204,1441187619047669777),(207,1324083581899038754),(208,1324114368627269666),(215,1035923583082487970),(216,1035927981128999074),(217,1035927981531652258),(220,1486240109874995269),(221,77380144857966262831554733),(223,231452701007907),(224,9445602263833278488729),(228,101716705083529),(236,57491281268285435705404506314727538692),(237,562167573919715776909369585446283225726982),(241,1085496716369977517),(247,116559507824680),(248,932356736383549611),(250,1342104578082299938),(251,15532464787827211018276),(253,11806407135271382786080),(266,8892199941622327484576),(267,9371999958215322099796),(268,1914091971288031279),(271,1342104577746755623),(274,115463336817676664395079716),(281,2039934),(282,1062978717293699247),(283,113262516822174),(286,9408924951216685138086),(288,842274297536159913),(291,15385070979222629425188),(293,11215908654132681343016),(294,11216124826914795126824),(295,11216124835161333678124),(296,11216124835161333661736),(297,13423018069),(299,72846488553457668425375913),(305,7084405511049885106344),(306,1080961229026328744),(307,1121502422638174372),(313,136353670561912),(329,1121524412468011156),(334,954869236425367636),(351,1153058409979125913),(353,136901614297225),(359,136901614280841),(360,1153058409375244441),(362,1153058407294967977),(364,574473698252265855907775398024),(365,77380439978825653285093528),(368,1878102211830980715),(369,15532644931812305838116),(370,4169459615445604016169),(371,1612358492768493663),(374,6369414459848786694579663816376346),(376,16644735128),(381,1058450378587398298),(387,563009331411722281),(390,31132865413871204544430121),(405,112162871140533),(408,139101912670395),(410,112163139592373),(413,6166585413865649138679527527186440),(415,139101912670389),(416,8744810636617775857818),(417,14228742341),(418,128657088520298),(421,11363487114170745593876),(425,24764162104),(427,207266330976285),(441,633902378027445689815859151030),(443,1144028117624897718),(446,945882908765365463143800045599),(462,7121258459103539544200),(464,1878046129221296178),(466,4464621033075992297528),(467,128451984265228652957433923),(469,3187019),(476,3984978655114875707442),(478,11953868503918762827842),(482,116561924366530),(486,1612358492500017231),(487,6937391252185562110326150749765654),(491,1139547610761666747),(493,104466155413658),(494,231453775061042),(511,136905372475561),(515,7343049350197241128486661276581930),(519,68726054101069),(521,1071985916615434396),(528,231454446207044),(532,8892389112048935887009),(533,126457663250629),(536,1044948926493917320),(537,9445818463006825767088),(545,13355938164705535516714),(547,517250301749753892078388006708163721084932),(557,1035941175671111782),(560,1860040527677186101),(561,1085495067035615368),(563,1751945887061426180),(566,255037108223340089959562477572),(570,9187564030580252770440),(589,138554371817629),(591,1715923141182242890),(596,563016478237351992),(598,76776087785532470842540184),(599,1144030867007455353),(607,9298240003514221715480),(608,14094370921041806483550),(614,1153060608600088769),(615,959370087072440473),(625,196819964190787),(632,9372081028507381694548),(633,1153060604975882388),(641,131957100298349),(642,1612349146650714147),(643,195720250826797),(644,208915598417965),(658,206716306726965),(669,4685954936513512489010),(670,572015983460925502),(673,9445818455308767862937),(677,1387144423317872681),(682,1080992565644206189),(689,132507057873109),(690,905323042246467737),(697,139104127639708),(699,139104396091548),(701,138554573168874),(702,4612194985665601437744),(704,1724175665335251888982071854546948),(705,138554573168812),(707,1144042955796766823),(710,911225422852347127722418962480),(711,572015983461122086),(714,13208350698567593484326),(730,1144046262788374758),(731,112161730027669),(761,9150449850652828827709),(769,230905831325756),(771,76776087785532470439821470),(778,1891581669866717246),(783,102266796671027),(789,1135039059707551847),(791,9335137999663073337517),(794,1121528811856863385),(797,31132348864501445294366740),(798,14351864145614343290884),(799,11476992165),(800,14499438098204019703812),(801,14314907612571175788578),(802,14647012050793696116740),(803,14942159955973048942596),(804,14794631044877875544068),(805,15089787958356128956422),(806,229256563531829),(807,1441187618913452049),(808,19932323896),(809,3514709),(810,3547457),(811,25301983357),(814,1720444884228071486),(815,14315015698961427202052),(816,14499483139698522718212),(817,14610163604140780027908),(818,572019282264440900),(819,14942204997467551956996),(820,14646976031894496624658),(821,14351918195407746891782),(822,579387977797812130688010534940),(823,14610172612439680614406),(824,14351828126715143798802),(825,9372081032906099441749),(826,233103042428978),(827,2367765),(828,3252501),(829,16980467905),(830,15705358435),(831,544994935116857380),(833,231453774987314),(834,1135012671898730661),(836,1541591888941272553707278082113540),(838,3252519),(840,3449129),(841,869295893421146248),(842,15975132595802635272200),(843,3219755),(845,9371999958213174616116),(851,3514711),(852,3137883),(853,3547451),(855,544994935116832809),(856,3449141),(858,1153054011328929968),(859,3383611),(860,3416379),(861,4683302148164747874172463977097869418901323780),(862,3383643),(864,193137991266184144307630505990),(865,563006582632587305),(866,544997684500004920),(867,9445602264933327044761),(869,11363487114170745634861),(870,1080995314088116392),(871,3416411),(872,229254751731762),(873,3219787),(874,1139516821349032106),(875,3252549),(877,3252551),(878,1148539964730384537),(879,25502392397),(881,3318091),(884,116560313131060),(887,3449173),(888,187473309761572),(889,4464364296557258113044),(890,3383639),(892,4685981958111276711986),(894,927840490963058740),(895,927851486079336569),(896,70126183976784384207683736),(897,126454038732902),(899,1135020367473262716),(901,113261912899742),(902,927847088032825408),(904,846777347407683748),(905,14228717689),(906,27918278712),(909,905331286368460871),(911,131404995747998),(912,3481959),(914,131953610170477),(915,3416427),(917,3481963),(918,1058458075168858268),(919,117110941851801),(921,954869784503271508),(923,905329639316201622),(926,1058450378654703779),(927,196819494387719),(928,3449191),(929,130857655943341),(930,819754099503210553),(931,828761848514101396),(932,1116998272919437369),(933,117572721930475793989894150),(936,196828621234246),(937,9298240007917838893258),(940,9187325324954648723604),(941,1071986469458288813),(943,96718677547956825762471984),(944,9372022455321329320094),(948,3449189),(949,13208364209366475989071),(953,112162938249370),(955,11806208975238511042597),(956,25502916733),(957,11363487112521276825641),(958,1391674414445535273),(960,7859249836836194402440),(962,210015244476478),(963,131957099831405),(964,1603343596931948585),(965,11806208974138999431207),(966,1333096279584350225),(968,11363464596172608692259),(971,195720318378052),(972,9372081028507381432372),(974,6973698017312745242760),(976,27985420365),(978,1603407919570575428),(980,13355951675504417628234),(981,227055728476210),(983,1144042956669296749),(985,14094177265709348806750),(987,1612358492768493606),(989,1058468521871622306),(990,1085498367852232860),(992,8892402629444485013660),(994,89464975092337560468619289),(996,128655075287149),(999,819747501359702073),(1000,1144052859925217462),(1002,959372835851509917),(1004,93090424430650735255265330),(1006,1044957722989633672),(1008,1693453527530406009),(1010,23891640325),(1012,38387453497865138430500917),(1014,195717969240100),(1016,16980517051),(1018,1720444884227596335),(1020,14647124667723489001476),(1022,6862999526923884249145),(1024,8892402629997261094961),(1026,864790095776915513),(1027,569483248557709473859642834972),(1028,1720444883825385534),(1030,9187564038276297179289),(1032,210015244574799),(1034,1720444882751307807),(1036,77380661380308926557708457),(1038,2072748),(1042,1053941277240696884),(1044,9445854468161928601775),(1073,633898146602654634422681567400),(1094,8633941019887630368831),(1108,70124486763723117825433736),(1134,1080992568865448047),(1144,16644636854),(1145,819747499278868537),(1146,864791195288543289),(1147,13423018105),(1148,117111143178393),(1149,6752269527285920612488),(1150,17114824828),(1151,1148550411030372527),(1152,14462598659850004201478),(1153,1582191371073917402547305542893572),(1154,1711436585125814325),(1155,1711436585461358645),(1156,1148524020402397338),(1157,9187325324954648723613),(1158,77378373754329416634466457),(1159,17114792056),(1160,1720444884227678255),(1161,208915598417949),(1162,208915598368813),(1163,11806407135271785529389),(1164,1720444884228071515),(1165,3481957),(1166,16980287660),(1167,3088741),(1169,4685896368825286697001),(1170,3383659),(1171,563010433741979690),(1172,4612181473215237333045),(1173,8855473066866287550488),(1174,103366240927781),(1175,1630365194897940522),(1176,562982392772861988),(1177,1769969080590188548),(1178,197370860912702),(1179,981888085410529426),(1180,195720318345252),(1181,3383655),(1182,16980517045),(1183,1153060608667033781),(1184,1703910586891928834940339568640004),(1185,210015244238879),(1186,864791194214801465),(1187,3088681),(1188,195719982514212),(1189,3088753),(1190,1612358492499599401),(1191,3383679),(1192,207266465431614),(1193,4686017992406457630776),(1194,13171245515396144726036),(1195,210015244632155),(1196,139101912703165),(1197,77380144655277889508679840),(1198,1153054010657808544),(1199,3416445),(1200,139104395894977),(1201,1121528811856904388),(1202,3481897),(1203,208915598417979),(1204,9445818464107209810096),(1205,4685981960860928294960),(1206,77380144655278989221634208),(1207,126458065084500),(1208,1720444884227965007),(1209,1603350194404778020),(1210,74961223172453498382483625),(1211,15906717868),(1212,202317723713553),(1213,27649843256),(1214,25703686200),(1215,132507057873052),(1216,3449209),(1217,1144019870682701883),(1218,58337681405931763935813792),(1219,3416421),(1220,572023680512278584),(1221,3416373),(1222,1612358493171146790),(1223,196819494158374),(1224,196819964190790),(1225,1612358493171146822),(1226,1745068),(1227,572011034853228594),(1228,918840439003750548),(1229,1720444883556876367),(1230,1153060608599883932),(1231,23892639749),(1232,77380144655278989020307616),(1233,959375035143200932),(1235,4464621033075992174633),(1236,3449175),(1237,572025879535296571),(1238,1711499812682547325),(1239,128651249950725),(1240,14228070405),(1241,1121528814205739183),(1242,4605253625684767295239665535438140985753780228),(1243,869287647083937928),(1244,1878054926186668085),(1245,230905830973493),(1246,918837140670292132),(1247,1062978718233223331),(1248,208915598417973),(1249,77380661164109754487144608),(1250,1697989013800435837),(1251,27985420395),(1252,25301065835),(1253,107606351922296704683540516),(1254,11363739320698083385380),(1255,209464347910182),(1256,195720251088973),(1257,109963646017594),(1258,954870333856481429),(1259,196271215050812),(1260,5111781309110353309970863294971972),(1261,1612358492768493638),(1262,486442641329111076),(1263,1630365194897940554),(1264,8892402629997260972201),(1265,1720444884228071518),(1266,13577312605488510672937),(1267,126455917600820),(1268,11584848046354197815322),(1269,3137895),(1270,15121510078609214046209153087049875460),(1271,936859232539041861),(1272,1603340847884443689),(1273,9187347843501601792136),(1274,2039910),(1275,563016481458626613),(1276,68727597400120),(1277,68727597793336),(1278,572025879535640670),(1279,572025879535648862),(1280,25703718972),(1281,837769594638180413),(1282,4685981960308353646633),(1283,1139527815861182617),(1284,68727597834296),(1285,28186746940),(1286,202868284858475),(1287,869298094457921684),(1288,196819964190793),(1289,1720444884026400827),(1290,71335294308875746953150634),(1291,8892402627796157341872),(1292,3481969),(1293,229256563531835),(1294,119860995194963),(1295,1080980467190964308),(1296,1720444883825385566),(1297,855786745685713044),(1298,8560226109437798326425),(1299,7416419872882147139734),(1301,1819479540909793314),(1302,1053958868621434964),(1304,8560325192478562525320),(1305,14228570185),(1306,9445602264933595480221),(1307,208915598319645),(1308,107605761446326966176481300),(1309,1071986469458534605),(1310,1058450378654703789),(1311,6789221562228831101064),(1312,122608164495519),(1313,15532428756830967447588),(1314,7416419872882147139732),(1315,8892375589155761365145),(1316,9445818463007429746864),(1317,9445818460807802511536),(1318,16711844040),(1319,206716306628649),(1320,21103076649220553042591711637287256068),(1321,945890766783391141358333550674),(1322,195721459228708),(1323,136904768495769),(1325,112163139592379),(1326,1657386792527847503),(1327,1711436585125814331),(1328,1720444883556638767),(1329,70124486750212318741995656),(1330,2089281327771039405301756061679620),(1331,117269973957713831009583108),(1332,1720444882952609823),(1333,1693459025088544889),(1334,2515296122368746694291070814126084),(1335,11363739317399145783337),(1336,206716306726953),(1337,99517682000020),(1338,9187559514884722294952),(1339,1720444882952658975),(1341,1720571878760570927),(1342,7859218298442515480729),(1343,231453775011890),(1347,136355146301539),(1348,1333096278779002897),(1349,42540448193913860576739585414705561773),(1350,1071986469458370723),(1351,136904633729126),(1352,1135007170179244135),(1353,1711436585125765173),(1354,544968544220520489),(1355,229256563482677),(1356,959366237774971033),(1357,72845197051658138817970329),(1358,70126183994798782717378696),(1359,195720318345284),(1361,9372081028500267327591),(1362,2039825),(1363,9445602261084432310432),(1364,9150639029325103300719),(1365,77380144848956864553558189),(1366,1117005968963780728),(1367,1121528812595126465),(1368,1603350193733214249),(1369,118479416146543790858043398),(1371,1004412131129745566),(1372,38387453497865138430525490),(1373,70126220762172394527023240),(1374,4686036005156035239995),(1375,1720444882952659003),(1376,231454110531634),(1377,1053947873505157184),(1378,864788446912536744),(1379,229254751805490),(1380,16712073328),(1381,1711436585461309493),(1383,873787398823288983),(1384,9335137999664952705217),(1385,563016477834649641),(1386,17047691390),(1387,208915598368797),(1388,572025878461554747),(1390,77380144655277889710039200),(1391,1603343596663513133),(1392,77380144848943669944123561),(1393,1116998264529788969),(1394,109963243364404),(1396,116561118437440),(1397,1139541563380416668),(1399,1067456477927940244),(1402,918840439003775129),(1403,918840438735315105),(1404,1080961229026295973),(1405,633898146676441610717519790248),(1406,34156213169748530847621156),(1407,9445818463005819003055),(1408,869298094726373530),(1409,7121285486198660472982),(1410,1697919189106729001),(1411,6936804533563641110676),(1412,1144046255204180077),(1413,12215058553),(1415,77378373727311667630825632),(1418,1085489569947197593),(1422,869298094457921700),(1423,918840439138066596),(1424,64382827035356422594650261),(1425,8855274894738653503546),(1426,139652204839033),(1427,8892402629995650359472),(1428,1693459025222631545),(1429,9371810779537410564153),(1430,138554573144173),(1431,139651399532665),(1432,7121271974849485676680),(1433,136352864862328),(1434,138551887888505),(1435,138552693194873),(1436,9372081032906099441784),(1437,1711499815500619836),(1438,139654620758101),(1439,14228570233),(1440,846776247090618516),(1441,9298212981914779746415),(1442,1603350194001715241),(1443,102264782921786),(1444,954869784503271545),(1447,139648178307193),(1448,918837140468826260),(1450,1053958869426839661),(1453,824258248618221716),(1454,846777347407642777),(1455,12148048029),(1456,64080005239605309669081234),(1457,76775644937549720843518073),(1459,14020642490993509113976),(1460,113262516879511),(1461,14698455234),(1462,9408924974858399916207),(1463,1135006073419169829),(1464,9298023806541174374463),(1467,9298240003516906070080),(1469,846777897163530409),(1471,55617081735402543207702664),(1472,14094393462680718401630),(1473,819738703185780789),(1474,98966248038452),(1475,614076294640320205283031974036),(1476,9445881516151193452734),(1478,1711473424000778365),(1480,116560715784250),(1481,75263454537274165730443410),(1482,93095774477390448622878779),(1483,8855256909480088035387),(1484,869298094726373546),(1485,126457259958374),(1486,126458065264742),(1487,4259929638372363518329334689455885696635027460),(1488,111225344855154132972478505),(1489,1053947874310463552),(1490,15385080012813586153514),(1491,13135162744458602962997),(1492,14094393464882962882654),(1493,855787295844212909),(1494,855787295844212911),(1495,70728801847348221694427188),(1497,9445674324177035165872),(1499,77380661380311125581226160),(1500,14094393464882962882622),(1501,918840439406518426),(1502,11585118262331840045098),(1503,38387564223372725196677199),(1504,3137899),(1505,115460238057477730594570324),(1506,756688308402659385),(1507,1085489569477435545),(1509,210015244632135),(1510,15052921508301967499330)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2466374,get4 s2466374 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2466374 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18dc16a8a570e01 0x13dc0af84ac83c3 0xd6c30384e1089a 0x29342f2811d06ba) (w 0x47608f8637096a 0x18fc0af802905f1 0x20a457c83970522 0x47413383210596)) (q (w 0x47c31b8a4d05aa 0xdc526811f155e 0x114427b40378bde 0x47e31982be823b) (w 0xda0f2ca5b0721 0x162445e40378bc2 0x14fc5e0861084cf 0x7a42b88548857f))) (q (q (w 0x99e13388be85ab 0xda1f9c0eb008d 0x280430743fd8bc6 0x13965ca888a895b) (w 0x268a2efc721131d 0xbe22fac05d0422 0x80e5a883290406 0x23aa2a5c77d0a95)) (q (w 0x2142303c8df0aae 0x2362380c8690d5e 0x17423bec8610616 0x20a612e81d50422) (w 0x752490c049039d 0x222a4d1c25d031e 0xb4c513477d8efa 0x28065c18854934b)))) (q (q (q (w 0x2bba513c99111b1 0x1145184a2980ba 0x27664ec88ea945f 0x29360d48045039d) (w 0x39e1c980e7071d 0x8ae2e3822b0a91 0x152e42a854b1079 0xcd41098121068d)) (q (w 0x4861c7839514b6 0x2e22180c3010cc1 0x2d7c5c945c78c46 0x24360a9890c94b3) (w 0x17a443e84b1167d 0x16f602185bc94f3 0x2a0642082b3104d 0xe4a512c44d1449))) (q (q (w 0x173a541c20d0426 0x29e23adc5710eb6 0x16244ef4a798bc2 0x3241088068950b) (w 0xcfa550c291137a 0x2abe31486090992 0x10d621a844109ed 0x2ad6169815f1489)) (q (w 0x2b360c581a303a1 0x2c1c0344adb81be 0xf940ac8415066a 0xb4c0228a4507ce) (w 0x74c11b838c95cf 0x2bb6043808304aa 0x74c1c682990365 0x9540e9429995da))))) (q (q (q (q (w 0x26140344aed8352 0xf9420a8aef866a 0x29141e980c307ce 0x3540a3815300fa) (w 0x149c16980451576 0x2f42f580de81ab 0x35403c83d515ce 0xb4c022852715da)) (q (w 0x1a412d829881ab 0xa6605383bf066a 0x1e406f82551151 0x29c14c83e507a2) (w 0x2f406180e515b6 0x2ad406a82d3008a 0x63c20b806881bf 0x1140428a3105b2))) (q (q (w 0x291406180d501b2 0xa6616980df02a6 0x29f414c801b1539 0x11406f808502a6) (w 0xb41f140df81aa 0x51c577801b08a6 0xefc22983e28533 0x51c5778299014e)) (q (w 0xb6633984f08533 0xa641ef881d0dba 0x29140618aef00ce 0x1140a381530292) (w 0x14bc29680d505a6 0xb4c0228b3101be 0x11f420c89988533 0xa6614c83bf818e)))) (q (q (q (w 0xe321e8c3d107c5 0xcdc5b081c70536 0x3542f482d8838f 0x3940e3852f0a5a) (w 0x35c1df8ab50186 0x35616980df0532 0x237a06bc39d00d1 0x2c647288d70162)) (q (w 0x1cda06fc1591489 0xd8c38f40d581aa 0x1824197881c81cb 0x7e40db868882b3) (w 0x71e49c85bf02c6 0x7e60c1855d05c5 0x299a14cc5751039 0x2dec034429b8abe))) (q (q (w 0xcbe22e8a1c85b3 0xe7646785571191 0x21fa1efc7af11dd 0x260c43644158f92) (w 0x14be1a482f5082f 0xbe417a81430ec1 0x21bc501887e8aeb 0xc0618183008ce7)) (q (w 0x3ca171c2e30c05 0x48c0b046038292 0x28c404287dd09ee 0x27cc042809a82c3) (w 0x179452b815f101a 0xac04481ca8137 0x22609484d08057 0x1a2603181e915d5)))))) (q (q (q (q (q (w 0x1bfc22c852107cd 0x54008803d004e 0x24b44a4471f8026 0xbf418a89870dfa) (w 0x1c342f889f90e9e 0x3b4078815f0542 0x1e4262847b0e0e 0x4c00a8011004e)) (q (w 0x2d222dc45b0762 0xf8a22dc45b0926 0x116c37f87af88b2 0x54008803d004e) (w 0x2ab438f8aad0026 0x4c00a80111692 0x1a4c05a403d955a 0x4401380790566))) (q (q (w 0x116e1508013002a 0x1e424989b70169 0x540098011004e 0x54008845b0132) (w 0x31c5a440998026 0xac437e80b501e2 0xa8404c870d054e 0x54008802700f2)) (q (w 0x282438340278026 0x742458733098a 0x4c0088015007a 0x1e02008caad004e) (w 0x56c076401388a6 0x14a42314015818a 0x442f2870a803b 0x9e134830c8023)))) (q (q (q (w 0xf6130852d142d 0x1e622c852d07cd 0x146a04cc29902b1 0x1914532866f0b3a) (w 0x2d62ed826b04da 0x4214cc33d0c11 0x1f6040807f00fa 0x296409381710eb1)) (q (w 0x24dc103891d00d2 0x1fe1968609083a 0x13ca040c0631215 0x267403483410152) (w 0x182420e80170102 0x12ec1fe40a9865a 0x18a4054807f02e3 0x2a6043837480ff))) (q (q (w 0x2652186c4cb1339 0xa4e16880c70526 0xb2e16586370bed 0x25b219ec9571101) (w 0x8a4309434185a6 0x45c4a042298c1e 0x5f4001800d050a 0x1e602280788007)) (q (w 0x253c3a786cf14a5 0x12b4476445b8e9a 0x1b7c330446391d6 0xe42279c95f1202) (w 0x20da31bc63112b2 0x16a400846938926 0xd741c945a98b56 0x115c2e645ab94b6))))) (q (q (q (q (w 0x17ac44046fd8ade 0x1c2e20885468dff 0xb1c3ea833505b1 0x239238fc41d0e1b) (w 0x96c0e047338b12 0xd74008475980d2 0x1f261ae82f48f03 0x642406c149147d)) (q (w 0x23dc59948a98422 0x247624988329217 0x23b445189ab1121 0xf041f0492d91d6) (w 0xd9c008493787a6 0x127c2fd494186d2 0xdc41b78010893f 0xdc62c5895686df))) (q (q (w 0xbe417a814306e9 0x2b7c2b081c692db 0x24bc0ec81f4838f 0x1b841fa855312d6) (w 0x28c21186450d32 0x286405684a312f2 0x1db43b886cf0e4e 0x1a0c39f860f02d2)) (q (w 0x117c4c6858b1326 0xedc1dd80250e82 0x10ec2a6416989f2 0xed433043bb8a92) (w 0x21405443b58c82 0x16942d380108153 0x10f40a480108b4f 0x139c27480108dc3)))) (q (q (q (w 0x30c15c829089d3 0x266635484a29307 0x26ae186805d155d 0x2b72501c259161d) (w 0x13da50bc81d0672 0xd8c00884510866 0x97c1cb839500ba 0x57c50181ef132a)) (q (w 0x1d441f41ef903e 0x28761b2835910a6 0x46c2c5857d1095 0xc9c2f588511092) (w 0x28744268075107e 0x17a4429407585fa 0x82c13286cd00ea 0x28741ca8391047e))) (q (q (w 0x207c0af883b03de 0x2eac5d6826480eb 0x1ec42441ef871a 0x214442688530bd6) (w 0x1d431886390c4a 0xab440287450542 0x155c42540759076 0x9641b3839484cb)) (q (w 0x15f6106881c871b 0x1b360af8639072d 0x6e240fc4fb15f9 0x1a74371807709b6) (w 0xff2212c42503ba 0x5ec0ee43fd8962 0x240434b881f0302 0x1c9c49789df07de))))))) (q (q (q (q (q (q (w 0x1fac2a989e50e72 0x28141a783510f6a 0xff442f417b85ca 0x29c4172886702f6) (w 0x154c4f2873b1302 0x8e411685ce82f7 0x16e400d8a148303 0x24820c0c1810366)) (q (w 0x2b042724239823e 0x231a172c61f0d62 0x284443843ef89aa 0xfbc27c86d10e3a) (w 0x8e4172876f0c2e 0x116419782330302 0x29242c284c5096a 0x105c30f85d70b9e))) (q (q (w 0xcc4102820f0416 0x4a4034833f12b2 0x178c2f086270c12 0xe4a094c4c90bca) (w 0x15b44bb418186d2 0x4a6094820b8af2 0x4a428f84bb006d 0x217401388988473)) (q (w 0xfbe44388451176 0x210c44b80271159 0x236a25dc85b110a 0x22544538853004e) (w 0x12241f744e590d6 0x8e419785290976 0x1fc4094852b0a3e 0x177e2ef86fa87df)))) (q (q (q (w 0x21d21f7c4c507dd 0x8e611c861f88ca 0x8e209ec13d07dd 0x24f425d42398bca) (w 0x147c11c852b0fe2 0x8e609485290912 0x285a1f7c4c912b1 0x8e4313815f05ae)) (q (w 0x8e6094852904a6 0x21c4129c4911045 0x21ca25dc1290a52 0x25409e451f8472) (w 0x4f625d85290a56 0x8e611c896110e5 0x8e428f813d0251 0x16cc00841298bca))) (q (q (w 0x12fc41c413d8b62 0xc540fc87628473 0x290a0fcc2a3120e 0x167a151c9bb062a) (w 0x23a2038c07100e6 0x12c401b40738bc2 0x12fe0638b5a8977 0x57c4f986030135)) (q (w 0x8bc57c409b85ae 0x48c106806885af 0x147e20e8391071e 0xc9e1ac83270c12) (w 0xe422d8c3490721 0x32a16bc39705ae 0x11447d45b38036 0x5e00b810e8c07))))) (q (q (q (q (w 0x332087c019021d 0x27403e40198032 0x336086807c813b 0x1f205ec0bd00f9) (w 0x42403e40bf817e 0x416082807c8213 0x8aa03ec0c100f9 0x17bc01740c18462)) (q (w 0x16602c81c6805f 0x143c286817d0769 0xd3c308410d9266 0xd444a141c78b22) (w 0x8c63d08b9e8457 0xed6216821d0cd5 0x132c40e84130619 0xaf41ca44138b46))) (q (q (w 0x1794436442d82be 0x18d404a809a8b23 0x13744b843ff87fe 0x189e34a871889bb) (w 0xd0234ac14d06fd 0x17f2371c15f0c72 0x1b444b9827d84fa 0x1bee27c898712be)) (q (w 0x27e238cc4db14ed 0x166c3b5473b863a 0x974570476b9336 0x20fe5b684e8903f) (w 0x55c0c0484b962a 0x221631289c28303 0x1a230ec4e90c39 0xe441c7815d04be)))) (q (q (q (w 0x20c247dc639066a 0x179430349078aae 0x214441b89218566 0x24841324933882a) (w 0x248620a8933120e 0x181c499c5e50829 0x227c4b0c2af1287 0x22924b8c2650aae)) (q (w 0x25864b8885112c2 0x22d44b8c48f0c0d 0x11042a148b58bca 0x2bd42618b369337) (w 0x181c2a8899b0376 0x113c49089610bca 0x42227cb2d116a 0xcd21b0c36106c6))) (q (q (w 0x1d1c07385d308aa 0xec38381ad045a 0x2cda01dc361053e 0x20c0d7816f097e) (w 0xd842f5829f0076 0x1c1c0af8a028077 0x22d4227803b01b2 0x25842f286070aa2)) (q (w 0x18e459682a11242 0xee20a8961165a 0x21a4073c2ab1285 0x22ba01dc8510076) (w 0x155c45e416f8aae 0x9940738824835b 0x179404d40e78076 0x24845968635012a)))))) (q (q (q (q (q (w 0x8c4469409b92c2 0x8b62ab85691016 0x133c227c3331329 0x258449082a116aa) (w 0x39c01d809b0c0e 0x155c2b4866c8077 0x39e12f89948137 0x234a22ac03b13f1)) (q (w 0x29242dc45578aae 0x188c5db45d38b9e 0x19b624c89068c0f 0x1052383c03b0be1) (w 0xdfa405c5f90bd6 0x114430348af849a 0x116429985ce8c0f 0x10522d7cb6d0b5e))) (q (q (w 0xd0421988b586c2 0x1e1c31c815f04c2 0x52490c5f90aa2 0x96403480110292) (w 0x14cc04a85cf04be 0x18e422b845908a2 0x540dd8994802b 0x248401d89890b0a)) (q (w 0x6b42f785f907be 0x202c31c84d30916 0x16ba00ac5510f0e 0x13a412c83670682) (w 0x17bc4058551002a 0x560af87870c72 0x6041a082fd08a9 0x57c47f801106d2)))) (q (q (q (w 0x2c54228899504be 0x6b43c38639002a 0xe4a0a4c5f90916 0x173c2e982fd0476) (w 0x17e401d853313f2 0x202c2f787870aa2 0x115445a834088ab 0x2c5412f84510292)) (q (w 0x6b400a8543132a 0x18e42fc815f0916 0x12640b740158f0e 0x5221a0c4590293) (w 0x18e42a885d70a5a 0x1e1c1308015120e 0x155e405855688ab 0x54483834108a9))) (q (q (w 0x5433643418f0e 0x16be22c8ae088ab 0x8b22e9c45502dd 0x19f42ab873f135e) (w 0x3c2e6422d9016 0x136c308839d0b0a 0x136e2f785510272 0x19b64ca84970359)) (q (w 0x1b0245ac015120e 0x66c116804d15ae 0x2624308851b09b6 0x116445a81bb0b0a) (w 0x1cfc3b5845502de 0x1d344af8721129e 0xec2f8874f0eaa 0x17e41ef834104ca))))) (q (q (q (q (w 0x155c405867d0aa2 0x66e3c3863906f2 0x6ee31c82610b5d 0x181c00887790301) (w 0x19b2132c8ff0c72 0x1d3c4af826504be 0x15440dd803b0be2 0x66c00a89070f0e)) (q (w 0x5448381490bf2 0x116441f819a802b 0x1e1c2a880150ba6 0x52605f80f0802b) (w 0x562fc80151285 0x133a0cdc5f91265 0x66c4b842658572 0xd441be419b8bf2))) (q (q (w 0x147411385188683 0x1144d18994844f 0xa9c2968907104a 0x17c4150803b0562) (w 0x66c0b787870bf2 0x3c21bec0151746 0xfa41d480bd0072 0x1145668459148e)) (q (w 0xa9c20a8825017b 0x2e8c3c385f90542 0x3c60cd816f002a 0x6b424b89070be2) (w 0x17e4383852d06fa 0xdf60cd816f0f0e 0x26c22ac31913f1 0x1dac530856706a2)))) (q (q (q (w 0x1c84405867d0aae 0x253c00a8ba30eaa 0x22ba26dc37d0e9a 0x198404d86a1025e) (w 0x16ec0cc8357122e 0x19544d785670f0e 0x1d344a78a610eae 0x155c00a8ba306fa)) (q (w 0x202c33e876b09b6 0x1d344a787550e42 0x26e0da855706fa 0x26c15880f1120d) (w 0x2e8a04dc0151746 0x1d3c4af80151226 0x161440040f186fa 0xd44097861106fe))) (q (q (w 0xec078876b045a 0x19f42a885f90136 0x545d185571016 0x253c3aa87210e9e) (w 0xdf43ab86550e9a 0x66c0b7878708b2 0x1c64489822c8137 0x26c007876b073a)) (q (w 0x1d344af8721129e 0x17e41be874f0eaa 0x17bc2ab880b0cfa 0x241a04dc0151746) (w 0x116424b84f702aa 0x1e1c310819b02de 0x6b42fc809b07be 0x13a42d689950022)))))))) (q (q (q (q (q (q (q (w 0x188440c881f0b9a 0x26c1ef855108b2 0x66c0b7852d0bf2 0x99420a409b8f0e) (w 0x26c01d89f905fa 0x270441240f18bf2 0x1c1c3a7895f01e2 0x17e400a8ba30136)) (q (w 0x26e249890716aa 0x175c2fb81c902c1 0x250a078c52908b2 0x21c2097c5f90136) (w 0x1db419e416f8922 0x21d42f08593138e 0x178c1fe823310ee 0x55c008419990f2))) (q (q (w 0xdec124883c8337 0xc143b3865510f6 0x72611d8b68835b 0x8b63b48ba710f1) (w 0x21e42aa8a0d1741 0xcf6437883d10ee 0x7e603d81f91091 0xdee1b889eb1319)) (q (w 0xb5e19b82d7051d 0x444c281a70f39 0x18a404c41a786c2 0xe7655188d886fb) (w 0x161a039c8dd00e5 0x237454743df8bc2 0x1ce2f1807307be 0x21ba068c0d10275)))) (q (q (q (w 0x232209dc8790a96 0x175a1efc8cb0b12 0x116431989b304c6 0x11c2f1816087fb) (w 0x1164319852902c3 0x21c21f8afa882b 0x8042a6442b8856 0x100c54585b90b8a)) (q (w 0x13aa26dcafb086a 0x136c2a5c0870106 0x3ac258899509ee 0xf041e1842b003a) (w 0x10542fb84590bc2 0x7631985290bc6 0x7423e80e908e9 0x14a431985f708b2))) (q (q (w 0xb9430a401d882a 0x15bc3b940e9882e 0x16142dc80e907fa 0x20c0a5814515f6) (w 0xdc119832f09d6 0xb1416885e10bc6 0x13dc21e84d3003a 0x17dc20a847501d6)) (q (w 0x258c31984590a52 0x13942c280e8828b 0x13ac0418a4115f6 0x98a074c4d3065e) (w 0x1eec0438a4b0152 0xf1424d80e90036 0x56c27b806310c6 0x178c01b808909a2))))) (q (q (q (q (w 0xb4422c81290bc2 0x18cc2fb8415058a 0x760a2801d0a52 0x74033841b10c5) (w 0x14a43198459028a 0xde2f18a30803b 0x290400840898fba 0x17fc19e82fd046a)) (q (w 0x2e043b6895f171a 0x3a643f84d30466 0x10d40a2c5470679 0x2b2443f80e90872) (w 0x2e5c2c840e9803a 0x3a40ac8a7482b7 0x3ac16185e3003a 0x17dc0448047059e))) (q (q (w 0x17940a2887e8113 0x516262802c81d3 0x10dc21f8ac901d2 0xf9c1d485e3006e) (w 0x22427b83f307d2 0x1642044c5f7003a 0x3ac27b40e98276 0x21c041803709d6)) (q (w 0x267410380e912da 0x17440e84b50996 0x7456482c50112 0xde2f085f705a2) (w 0x2204043c1f916ed 0x178401b887f0f32 0x2b242fb82c505a2 0xde0b085e3003a)))) (q (q (q (w 0x160c5b584030e85 0x51422684530af6 0x22a44ea82948113 0x17400d83c10102) (w 0xf142fa858281d3 0x3a404485b5061a 0x178c02e84530bc2 0x2ddc0d68a5e8113)) (q (w 0x15d42c8888110fe 0x14bc262857b0e86 0x1a414a820713aa 0x15442f080811152) (w 0x32c1d6801b00ba 0xb6c2f2808907ca 0x17dc150801d0bc6 0x11c01b844d08a6))) (q (q (w 0xdb41b580108103 0x8b43b7408985ea 0x2154103852f1772 0x56c1be83310afe) (w 0x21c3cc40cb8bc2 0x178c11980cb10fe 0xb4401b84530bc2 0x20456485f7058a)) (q (w 0x13542564037803a 0x742f087d08103 0x29d2043c5e50bc6 0x17940438159155e) (w 0x100a01bc01d006e 0x21e2a4854d0876 0x21d2065c1570b55 0x135456c40e989aa)))))) (q (q (q (q (q (w 0x16741a7893481d7 0x3a4307413b929a 0x51600d808681d3 0x211c42f804b1111) (w 0x13fc13787aa82b7 0x6b64a585c282c3 0x2bfa0fcc30905d9 0x57c366839500ba)) (q (w 0x1332103c2590c72 0xe7c1d0422d8c62 0xb0e2f587ee84c7 0x242a162c95f1595) (w 0x1e7c48142cf85a6 0xe3427442d18fae 0x98431c842c85b7 0x231456a8b3c85cb))) (q (q (w 0xc642b38666865f 0x1b3219ec5ff0bf6 0x169c593436b8592 0x289a1b6c15709ea) (w 0x92a1cfc8ef1686 0x81440e424b8fea 0xe8631489aa840b 0x2a221d6c6510f19)) (q (w 0x27ea1f3c5f1128e 0x13143ff43f3825e 0xc5432743fd892e 0x206c2f487ee882b) (w 0x2a941d688128857 0xcde19b8b1c875b 0xeb61d6893d0fd5 0x203c2c5835312f1)))) (q (q (q (w 0xb0c4038aa51026 0x13c037804d00a2 0xd4e215806b00da 0x10de55284931025) (w 0x105417e8b5d0fd5 0x150c389443d8c9e 0x1fdc23ac6390962 0x200c21b87e3087a)) (q (w 0x5dc4c484d309aa 0x1fbc3ab865507ce 0xd4c1d688170be2 0x126e55288130856) (w 0x121c23284b11005 0x122c14f87ff019e 0x183421e87f7057a 0x1bd41f381770692))) (q (q (w 0x65c3ab86550e9a 0x70c24d85170fde 0x205c2f8875512ca 0x204c2158353075a) (w 0x201c048808d154a 0x1bc02680510586 0x236035806d009e 0x1fdc26a84751005)) (q (w 0x2443ab865506fe 0x23430984d3011e 0xd4c2f8874d129e 0x2362158aa51026) (w 0x23604684370fc5 0x122c3ff844f04c9 0x1fac3f787f70fc6 0x23415582af0566))))) (q (q (q (q (w 0x2dfa046caa51026 0x1a4053825b0346 0x2dfa047c3c30782 0x130c03441c384b6) (w 0x70e05381a30386 0x26540d3844d07a1 0x1fbc06c808f0386 0x57c39b80f5018a)) (q (w 0x1f8c3ff87fb008a 0x1f9c249848b091e 0x1c32047c2a1011a 0x63c4ca41a78986) (w 0x1ffc161ca990387 0x1f8c3f583538916 0x23c3fb82b1054e 0x17f2047c08d0fce))) (q (q (w 0x55c17e85a7002a 0x18441a489a1071e 0x1d3c3a6895f129e 0x1f9a00ac63904c2) (w 0x1f8a1a9c08d06a6 0xd4e1a9837f8926 0x24c2f8855d0359 0x1f8a048c08f0122)) (q (w 0x200a049cb1507fa 0x205c04984e108ca 0x1c542288a971372 0x201c27c8953101e) (w 0xd843f9881b0bd6 0x23c1a4835906ca 0x1bc02683530fd6 0x13c028806b00da)))) (q (q (q (w 0x1f9c172837e809b 0x131440b404f811a 0x122c3ff809100a3 0x136026804f101e) (w 0x142027c08f0be1 0x13c3ab8655082a 0x1fdc1a987eb011e 0x13624587ff009a)) (q (w 0x1fba027c10500d1 0x161401e404d809a 0x1ae1698a9a80a3 0x51c4ca825b1219) (w 0xb4c0af8737147e 0x984035406d808a 0x4402e818080d7 0xf40dd82610b5a))) (q (q (w 0x1be29684591032 0x257c4a780610bf9 0x204a030c74f0e9a 0x652026c04d154a) (w 0xe2c0e981d5034a 0x54c56789a4811b 0x214044896c811f 0xfec03440838106)) (q (w 0x7b40f481090206 0x14f41d182be810b 0x29c43df40918b26 0x14c43d88459162a) (w 0x1d5424384d30586 0x263c39187210d4e 0x124c3e187c70f5a 0xc401a848f0916))))))) (q (q (q (q (q (q (w 0x3c3e584650066 0x2212049c5150bde 0xb4c036899504b6 0x14943df815f0c4a) (w 0x40e2f785150a62 0x11642968b1514d5 0x134c26a87df0206 0x1c843538755090e)) (q (w 0x1f1c3d6898f0e46 0x123c24584930f86 0x1f2c23280930f6a 0xc401a85ef001e) (w 0x121a007c5150066 0x5c43e5846509aa 0x17843ef807b0fb6 0x1a9c00787d70062))) (q (q (w 0xd4019898f0e46 0x40e26a82328127 0x1a9c0188465090e 0xd4019898f0e46) (w 0x1f2a082c00f0fae 0x12243e381050962 0x24c3e985290f86 0x12ea007c00f0fae)) (q (w 0x122c3e340938a2a 0x24e04987d70962 0x4160198035131d 0x168c22c86210b99) (w 0x15442ae809b0fa6 0x26c26287da8137 0x9dc26787b48137 0xa842fe86d105fa)))) (q (q (q (w 0x13143ed895f0be2 0x13543ef84f90136 0x1c843538755090e 0x1eb4082871d0e46) (w 0x1f1c24784930f86 0x3c01880350916 0x3e04987cb08ca 0x1f5c08185df090d)) (q (w 0xcc0188035001e 0x3e04987cb08ca 0x1ee400785eb0f99 0xc60a084f6801f) (w 0x18940af82db0a85 0xd63978b3e8067 0x122c4618a09117d 0x26e2d886128127))) (q (q (w 0xf82081c6230719 0x48c27b41058a5a 0x48e47984a88213 0x3a20a0ca5511bd) (w 0x21dc50887210ee2 0x178456a88710b0a 0x12c407441818976 0x6562f28a3281d3)) (q (w 0x18cc08f8635006d 0xde294848d1046 0x7608f86350039 0x654438803710e5) (w 0x17944fa862b0bca 0xde2f08ad50bf2 0x27d42f08a9115a9 0x5ba08fc5f90bca))))) (q (q (q (q (w 0x208c2f182cb01e2 0x6644bf86330526 0x47c43d8037098e 0x14a40b741958bca) (w 0xdc1498823032a 0x179408f887b0c66 0x65616a899482df 0x6542f285e30301)) (q (w 0xffc43789230b22 0x21c443a84d504a6 0x14a4258883d0332 0xdc2f08ad50a56) (w 0x5bc42a811f10f6 0x1dc4074416f8bca 0x2b542c289910e42 0x179401b83c90bc2))) (q (q (w 0x1d6c03440e993ea 0x66426380e90dfa 0x47c43d8633006e 0x3a62f2887102de) (w 0x6642e685a503c1 0x3a422c801d01e2 0x21ec31985e302de 0x66200ec5e5023e)) (q (w 0x47c43d80370ac6 0xdc200ec01d0bca 0x21d430f84d51332 0x741be887e806f) (w 0x7d44b540e98bca 0x21ec2c585510886 0x5ec10c819e81e3 0x1dc42c5850306f6)))) (q (q (q (w 0x21bc43c887b06e2 0x1a6434580f107ae 0x9b413586450c82 0x3a443c853b07e2) (w 0x13541b8876d0e4e 0x5c443a861f006e 0x1e0c4fa85e115aa 0x215416f812910f6)) (q (w 0x179400e887f00fe 0x5a43324037801e 0xe84262887910e6 0x178c26a8b810ede) (w 0x27d42f08ad510ea 0x7443f812910f6 0x26e442a407f8bca 0x187c4fa84f900fe))) (q (q (w 0xdc2c88b810eda 0x2b5443a84d50bc6 0x7443f81290bc2 0x7443f81710bca) (w 0x1ec426401d8bca 0x1340ec40379092 0x13432f407f801e 0x3c6026866081d3)) (q (w 0x16a08fc04d0cc5 0x134333405b809a 0x5a602686488253 0x1de007804d00ed) (w 0x5be007804d0c95 0x5c6026800f0cd5 0x606007804d0cdd 0x656007804d1201)))))) (q (q (q (q (q (w 0x19120ccc00f0c79 0x3c35d41ad801e 0x3c32041d9809a 0x26007800883c3) (w 0x29420f6c00f0c8d 0x2aca0fac04d001e 0x11b2119c00f009a 0x1340804253809a)) (q (w 0xa4e00787f88203 0xafe007804d1369 0x76e007804d03b5 0x22e026800f0115) (w 0xb2e007804d0e95 0xb6e007804d13d9 0xb96007804d088d 0x119a1a9c04d14d9))) (q (q (w 0x1342c0437b801e 0x3c05a437d801e 0x13427940b5809a 0x134001437f801e) (w 0xa6e026829a8007 0x162180c04d0601 0x1342124059809a 0x3c118438b801e)) (q (w 0x1343604231809a 0x3c1da438d801e 0x3c08643a1809a 0x134168400f809a) (w 0x136026833c821b 0x1ef2168c17101d1 0x1d1443e433d8822 0xed639988de875b)))) (q (q (q (w 0xed21e4c12f0bf5 0x108c3d4407380e6 0x1db43a087270a32 0x162c5df860f0ede) (w 0x18fc2a743b58a02 0x52e0a58ab687af 0x3b60aa8acf01d9 0xf860c0868d033d)) (q (w 0x97c0f481450325 0x32c008414580ce 0x32e593845108ae 0x21d208dc11b0c39) (w 0x122c45c41938bd2 0xff600e88cd07cf 0x291205ec52d0179 0x11241f443ff8582))) (q (q (w 0x8240e944158786 0xe40a441d383a2 0x10c41e081d30346 0x114160841500d2) (w 0x68e06c86028293 0x144a20ac1830de5 0x37a212c5f1123e 0xaac20a40df85a6)) (q (w 0x14440048bcc882b 0x262ed826b04da 0x65206fc0c501bd 0x16c376442b8d2e) (w 0xef428844318086 0x1c641148194886f 0x111e0d68698887b 0x3ce0aa80d901e5))))) (q (q (q (q (w 0x55638c816502e1 0x20720e0c2610381 0xd8447d44498c5e 0x119e15a845708a2) (w 0x421f6c3ed0945 0x13dc12f81570c0e 0x11645b684e9132a 0x11d603b86a488db)) (q (w 0x235a24dc4991159 0x22c42f44bb803a 0x7ba162c74f058a 0xc841ac83910c72) (w 0x35a0f7c15f0572 0x256c09f815d046e 0x115c31c816b066a 0x125c45c40d788a2))) (q (q (w 0x2a0209fc01d119a 0x1a0c0ec4237978a 0xec401f871a83b3 0x14440e289930b82) (w 0x1da434887411432 0x13e42c5876f0ee2 0x263c11383e0807f 0x2fc07644cd89f2)) (q (w 0x73c52681a50022 0x16842e841cf808a 0x7424588cc89b7 0x139624b882c89c3) (w 0x233424b80351059 0x1a7c12644eb803a 0x13ce13086cc849b 0x232c2c585eb118d)))) (q (q (q (w 0x183c30983490dc6 0x13d626984e911a2 0x37c26181d300d1 0x22aa281c0450a4e) (w 0x6ac2818513891e 0x23420d5c01d119a 0x1a403d825b110a 0x2f1c06f84c31196)) (q (w 0x6ac463848f1156 0x6ae0af801d119a 0x13d42a58625154d 0x6ae0af876d0356) (w 0x13d628782830bf9 0x257c4c384f90aba 0x17ac46386e31196 0x6ac54b888906b2))) (q (q (w 0x211c156882d07fa 0x226c43a82a10556 0x6ae00e88cd054e 0x23420a9c1530345) (w 0x217a0d1c07b0bd2 0x1dac11841ab8356 0x161400a451789f2 0x211c161882c802b)) (q (w 0x7446682af0562 0xacc0d388468a4b 0x74466872f105a 0x138445c85251136) (w 0x126446645258356 0x39447d4529803a 0x232c2338b270f5e 0x14a445583c11412))))))))) (q (q (q (q (q (q (q (q (w 0x1a403e88a90412 0x20b402384c31642 0x113c2678a0f051e 0x1f54292801d119a) (w 0x2332072c3fd056a 0x25da104c01d0be2 0x18c433d893f0422 0x131445c43fd919e)) (q (w 0x233c1fe833709d6 0x23342928a08866f 0x113e19b83fd803a 0x3c2267c4931059) (w 0x154459344eb8ace 0xbf419a85fd08ae 0x5616380148a53 0x14ae13082c7071d))) (q (q (w 0x39619b80e510e9 0x574404897f1191 0x14ac10a88c70692 0x2c9c2ea85290a46) (w 0x253c0728261002a 0x17c43a7874d12be 0x74466887508ce 0x232c31c83370a4a)) (q (w 0x14941f94015889e 0x2342072c01d119a 0x5600a81938326 0xcde1c2838709ed) (w 0x5442f8951149d 0x13a4468801d119a 0x984423833709a6 0x232219bc22f0692)))) (q (q (q (w 0x113e4a7865d061a 0x233a294c57d0c11 0xcdc46585291412 0xe0c1c3801d119a) (w 0x1524100881c866f 0x15442ae83df119e 0x1d5450c85c30b82 0x7446688cb0be2)) (q (w 0x2b4c4444201847e 0x44568835d119e 0x11442e585c9108e 0x5442f820104c2) (w 0x1114117801d119a 0x233a100c8d1066e 0x11444658529015e 0xd7c1b488890022))) (q (q (w 0x8bc1c183370402 0x233400a885f070e 0xd9443a40af803a 0x8be24a88b88403) (w 0x253c32e88c9045a 0x232c45585f10e9a 0x744668451089a 0xcde1ad8780845b)) (q (w 0xd24116836110e9 0x113a116c20111a2 0x74466897b0c62 0x804468834907de) (w 0xd6c22488ca86b7 0x15444fd422d845a 0x8b446780af164e 0x21d2057c01d119a))))) (q (q (q (q (w 0x1e4c162888906b2 0x232c10488cf002a 0x80411688d1015e 0x10bc2258752815f) (w 0x2224308833707be 0x8243a682c5129e 0xd2400a87930b76 0x804468822d119e)) (q (w 0x11642894201815e 0x233405782011196 0xce43ac40af803a 0x18c4265881d0992) (w 0x8b6423882d0403 0x6ac15582ad119e 0x233400a885f015e 0x2bdc1c740af803a))) (q (q (w 0x6ae31889590c6e 0x20b2162c5250411 0x7c4027413f827e 0x7a4042801107f2) (w 0x19ec467404f83d6 0x13240d5408587fa 0x7ae1fe88cf015e 0x23340f582d3099d)) (q (w 0x2c142f841eb803a 0x5442f81eb108e 0x214464801d119a 0xaac156822c810b) (w 0x217c00e88cd03d7 0x2141fe88cf002a 0x2b442e58bb2810b 0x172451a41f18c72)))) (q (q (q (w 0x18e422481f10aee 0x2bc04288cb07de 0x744fc88cc810b 0xbf404288cf0a4a) (w 0x233c32b82c483e3 0x13c17b422d810a 0x8b417a873d0a8e 0x1d3c54b888903e2)) (q (w 0x21446780af058a 0x233c072801510be 0x1684072404f810a 0x1d543908a11118e) (w 0x13c2c285250be2 0x8ba042c01d119a 0x233404288cf098a 0x13141f34085803a))) (q (q (w 0x211a057c01d119a 0x21445581bb149e 0x74466801510be 0x134c4c488d083e3) (w 0x13c2c28bc71096 0x6ec42382ab08b2 0x5442f80851156 0x4ba116c01d119a)) (q (w 0x265419185fb028a 0x2a5c444822d027e 0x217c0f8874f12be 0x21445581bb002a) (w 0x2332042c0af119e 0x1544057c01d13f6 0x82c4678525010a 0x14940574085810a)))))) (q (q (q (q (q (w 0x23241a4865c815f 0x132c40e85731506 0x253c31880851196 0x154405788cf0e9a) (w 0x86c23a824a827f 0x141c2df8a5d0272 0x23243c489e30cba 0x28644a7815d0ae6)) (q (w 0x1d543a6813f130e 0x5442f83790e9e 0x214465804f0b0a 0x13e2a880af119e) (w 0x233c02781eb0411 0x5442f8551015e 0x22e2027c01d119a 0x2334262820109ca))) (q (q (w 0x5640ad40af803a 0x13c0428015015e 0x1cb404340158c62 0x541fe88ce809f) (w 0x1b4200ac0851196 0x540c9408588d2 0x21e2f58874802b 0x13e1e083c3009d)) (q (w 0x6dc1bf83510d29 0x234428e82270ed6 0x13c3d785e9078e 0xa5442380470192) (w 0x226c3c981770e22 0x1d54390874f09f2 0x1d5c32a874d129e 0x233c00a85250be2)))) (q (q (q (w 0x20b400e88cd098a 0x19c4131404f84ca 0x14441de8005000e 0x3a402d86d9009e) (w 0x217c4fd85510ace 0xc6418b83151112 0x226c3c982fd060a 0x17c43a7898707b2)) (q (w 0x231c27c80e50a4a 0x131446788cd010e 0x27e400a801d1172 0x233c292801d119a) (w 0x34a00ac8b9098a 0x5446388cb0346 0x144c43a80871172 0x56270801d119a))) (q (q (w 0xa5414882c70321 0x9b40d6404f8642 0x2be0638b40810f 0x32619f898305b1) (w 0x67c0b38007080d 0x396206835281a7 0x216129826d0109 0x105414281170535)) (q (w 0x1b2a09fc1830d5e 0x10ec0444145854e 0x8d42a6854912da 0x59e56a88ec82b7) (w 0x10f20c9c5911121 0x28ec03441a382ca 0x7ae1958aa0836f 0x1d820f8c4c11751))))) (q (q (q (q (w 0x10ac0ee413d827a 0x82e07d82ee8413 0x1a1210dca790029 0x2bc54c8a070656) (w 0x20e2057c8f90832 0x188408d42278562 0x23ac49388de8237 0x744ec422d803a)) (q (w 0x11641678532845f 0x9643108b6d0b9e 0x1bc4854235803a 0x8f400d81b105a6) (w 0x8d42b785450806 0x139c2f385e914f2 0x18742e384290206 0x6e00e86210b46))) (q (q (w 0xe4c00d805d0a8d 0x171c30e842904b2 0x13da00dc6210b46 0x984303897f02ba) (w 0x250422886210c36 0x74139406f8036 0x17541c284f68207 0x168c310861b0a66)) (q (w 0x6c2f3894108a2 0xbc2037c01d00de 0x6c30d806f178e 0x158c236401b803a) (w 0x6e310806f0036 0x168c53c833d09a1 0x1fc422889950212 0x1884273837305aa)))) (q (q (q (w 0x1be2d1801b0bd2 0x21f2084c01d1215 0x23c20d8c01d128a 0x3e40744235803a) (w 0x98e00e887c847b 0x6c4139c52d145d 0x21bc33989f90246 0x8d428a845910fe)) (q (w 0x6c037836f0826 0xdbc43685e90c42 0x17a443e85e900de 0x179c43b406f803a) (w 0x21da037c06f0bd2 0x188420941238bd2 0x46c50d886c8523 0x1be2f485a300de))) (q (q (w 0x1d2408dc2c311e9 0x122c2f88b2910e6 0x17a400d806f0e9e 0x74487406f803a) (w 0xa4443f806f052b 0x17a400d886f0bd2 0x1be00e85328037 0x20d2148c01d0bd9)) (q (w 0x7443342c5803a 0xb3e00e88c0858f 0x23aa16cc01d1165 0x744724305803a) (w 0xcae00e88de862b 0x1e7a19bc01d1145 0x744274339803a 0xb7600e82dc867b))))))) (q (q (q (q (q (q (w 0x2d9a19fc01d15c5 0x741784351803a 0xd6e00e8b3885e3 0x25d21aec01d0be5) (w 0x740584365803a 0xda600e84628163 0x2a1a1b9c01d1259 0x740a0437f803a)) (q (w 0x43600e810c8283 0xeb21c1c01d170d 0x743a44385803a 0x7600e8aa8870f) (w 0x28aa1c7c5eb070d 0x13145bb43ad83da 0x17a4595848b1132 0xcf21dec387071e))) (q (q (w 0x2e6c25d407580ea 0xf7e59b83048787 0xcda1f3c7fd0325 0x6c37f43f995d2) (w 0x101e4d8833887fb 0x12ea209cb3f04c5 0x17428f44298e06 0x32615c80c88857)) (q (w 0xdf2101c0670405 0x18c450b437d804a 0x2f615c80bc885f 0xfb2041c7c90105) (w 0x1c0418243ed88be 0x34626b80d08877 0x3a0bdc58902f5 0xe24046400f8fca)))) (q (q (q (w 0x60008002811b 0x52001c05300b1 0x12c400a40538802 0xe26259801480b3) (w 0x52200c4b50029 0x42c00a443d896e 0x41e08380148217 0x52222c4bd0029)) (q (w 0x33400a444b8972 0x33624e8402802b 0x5a087c49d021d 0x12742684017893a) (w 0x3460a680d08807 0xa000c26b0001 0x92c128400380aa 0xac1988088829b))) (q (q (w 0x1141f18453089a 0x264c4f583708113 0x20a44ca83f88497 0x1e422c8a31087e) (w 0x123c44b852d008a 0xab441383bd0542 0x946402838f10b2 0x174405f80ed0b51)) (q (w 0x9740e782110312 0xf540228459126e 0x124c413899500f2 0x1702076c33707f2) (w 0x20da0c4c5bf0816 0x9d415683e7152e 0xa843638a00839f 0x18941b382550663))))) (q (q (q (q (w 0x12644104255870a 0x2804371838486cf 0xe3e2f4885486e3 0xef6280878b0b29) (w 0xc521eaca2d117d 0x2282205c32b0aa6 0x9bc16d443f9586 0x113e36786d1015a)) (q (w 0x1b3c22783f10945 0x14e410582ca87e3 0x3ec07c82d08417 0x165c2cc8537094e) (w 0x3ee2f5826281f3 0x34a104c2210411 0x14043db83cd033a 0x8862628942833b))) (q (q (w 0xb62107c20f1329 0xd841c942cb8912 0x13b4224825f0882 0xfbc31c881d09de) (w 0x250a168c2631286 0x124416c43ef87de 0x11260ab85a88883 0x10f61c4843d00d1)) (q (w 0x18e41c9811d06c1 0x97c13183ef05a2 0x25a08ec943103a 0xfbc4a1811d0c72) (w 0xd341ed8192812f 0x3dc29b8ab90692 0x1a0c38284a50946 0x11e406880b8823b)))) (q (q (q (w 0x47c1be81950cf2 0x2e622e83030602 0x2e4177820b0479 0x1c1438486ef0d56) (w 0x14e42cc859701f2 0x9c4137876d0c2e 0x64c1a683f104d2 0x59c26a811d0fe2)) (q (w 0x100440e85590ab6 0xce44a1837f0bd2 0x25c19b82630656 0x25e11082cf08ba) (w 0x18e03380630805 0x2b40c980f705f1 0x117c19c86cf07e2 0x1b3c1f683f080cf))) (q (q (w 0x117c1a686170eda 0x3460d686ea8173 0x102a05cc4d50171 0xaac03a4097812e) (w 0x52c035407584ea 0xe1c1b88bc700f2 0xb207cca01070a 0xf8c093847b0032)) (q (w 0x51c51f4019808a 0x1141c3815f136e 0x18aa08ec2a1070a 0x18aa0d6c3950c62) (w 0x57c0d6825b103a 0x95427486dc835b 0x10f2105ca01070e 0x140c09384190806)))))) (q (q (q (q (q (w 0x149c0e983e9103a 0x57c07a81ad10ee 0x23c51f4127808a 0x57c02281a507a6) (w 0x13dc31887d1035b 0x1140af80f50032 0x1144db815f101a 0xa841058881024e)) (q (w 0x3e408e8385070e 0x6a43e840199402 0x114c0d587d0824f 0x6415080f9023a) (w 0x6a61c2838704c6 0xf9404783c10825 0x440d48527034a 0x47422981ab024e))) (q (q (w 0x6422682a101f2 0xe14022838704c6 0x6b42d981b2811f 0x6ac2268127011e) (w 0x3e408e801908a6 0xe141c382a104c6 0x1f442818412811f 0x47400c84530356)) (q (w 0x3e41c283870542 0x23e305808f04c6 0x96c0928a5b068d 0x220431283310722) (w 0x47422981ab011e 0xa840af801901ea 0xe140228263070e 0x6611a82631402)))) (q (q (q (w 0x13d2047c5850a8d 0x75207cc98712be 0x1142968a630422 0x1b40468984823b) (w 0x28fc0a384c300d2 0x164167406d8e6e 0x1140af806c811b 0x151a036c0df0a4e)) (q (w 0x130c52d405380a6 0x14c3e08014824b 0x14b40244053820e 0xe5a093c1cb039a) (w 0xcd412f857106da 0xb1a0a3c389087a 0x6a60c982690532 0x15e43168159103a))) (q (q (w 0x25c16c83b9103a 0x100426282cf0a6a 0x24f44f882c682b3 0x14d404b87ab0e1e) (w 0x100426282cf08be 0x116440f833d0a02 0x56440e85790c5a 0x7741d184468357)) (q (w 0x25344ed853f0886 0x27c4387893b124a 0x24f4163826b04da 0x14d404b833905be) (w 0x6ac0d485930a02 0x56422c881f067a 0x20742bc81f30c5a 0x131422c810282b3))))) (q (q (q (q (w 0xcdc19c80b88353 0x175c2e6825f0b0a 0x131416784010c5a 0x64c40e857903e6) (w 0x6a429a837f0fe2 0x2e429081028173 0x2e626281590976 0x1cac382807f0a81)) (q (w 0x25c19c86750d06 0x1fe167845f0a6a 0x5662ee82e90949 0x1a0c28782790be1) (w 0x10b20d4c7691302 0x284425d40e781ce 0xabc42941ab803a 0x246444741ad914e))) (q (q (w 0x13543c28abf111a 0x227c48c88a08367 0x1e1441c41b38366 0x736104892e8397) (w 0x216a0e9c2a704a1 0x42c2d341d586ce 0x374042405380a6 0x776189829a8217)) (q (w 0x47a104c3c70ea1 0xa4c16d869903f2 0x9ac04341f984d2 0x22f448c88be810f) (w 0x297409c81cc8417 0x253c4f1865d0b12 0x6140be87271432 0x19fc3a787550e9a)))) (q (q (q (w 0x217427d81d30be2 0x131438941cd945a 0x88621885c08423 0x40e10884c50205) (w 0x20740adc1e902b5 0x13140594211865a 0x99c4d38844846b 0xa3c16682f0847b)) (q (w 0x63e19684c5031e 0x8d42458a2d0479 0x13141fc818f098a 0x19a0c7c4c5164a) (w 0x1c9c1f6892f03ae 0x246426a876d0d9e 0xc54167807306fe 0x7cc0c7832b02ce))) (q (q (w 0xcb42628401103a 0x122c0e688bc80cf 0x3ec0c7cb250166 0xedc04341cd85be) (w 0x8f64c386d10f2e 0xf8406981bf0e51 0x1a3c11e871d0162 0x65403b81810da6)) (q (w 0xce44ab8131038e 0xc5403984bb076a 0x16f2069c32b08ba 0x8f450c89d10dd6) (w 0x1dbc3b687710ed2 0x5ec1da845d01a6 0xb3c03984bb058e 0xcdc1958167062a)))))))) (q (q (q (q (q (q (q (w 0x73433e818f0672 0x25a069c2df07b2 0x40c06983d50916 0xf82033c067098a) (w 0xeac0dc40d384d6 0x253c3738a850366 0x107c20480430e4e 0x1b141d2874f0e9a)) (q (w 0x4c62c485f11312 0x122c0bdc5eb10e5 0x6ce07d84c5031f 0x14f422989ef153d) (w 0xd3402280c90ed2 0x21cc422882b0ede 0x13145e188871176 0xac4245855311ba))) (q (q (w 0xf642a98131055e 0x13141a284c50166 0xeb20dcc4c507f2 0x864058826f04e2) (w 0x1dbc3b8874114fe 0xd345098a050122 0xc5416784bb0326 0xce419b80970656)) (q (w 0x6cc33e88dd0372 0xcbc0338103098a 0xa9c3744091898a 0x2cc1ec85530262) (w 0x94409840b1868a 0x2cc058889f087e 0x117408c40b187b2 0xdfc16381931426)))) (q (q (q (w 0x2c419b82cf00e6 0x40c2628091065e 0x1814108406780ce 0x22ea048c0670132) (w 0x162c24584c502f6 0x12140854099846a 0x58c0ee87908163 0x261c0b8813f07c2)) (q (w 0x42e2f8874f1316 0x253c08cc9570801 0x21740e985f10e9a 0x122c04c84c50122) (w 0x1614344881c8263 0x624110413f80ce 0x90c08a85bf0ac2 0x4c407d4115869e))) (q (q (w 0x14342a8854c82c7 0x22401583b10686 0xcfc162833d008a 0xcdc26282a1054a) (w 0x60c01f402b858e 0x784345819f0492 0x45406e8a7f04da 0xf1c0cb82630056)) (q (w 0x26444c684e3079a 0x19540b184bb09f2 0x1dd43b487411432 0x4643b7876d0ee2) (w 0x117409f8091058e 0xce419b8315059e 0x40c1ec84c50262 0x122c5e1402b80ce))))) (q (q (q (q (w 0x6643218510807f 0xd9413782710762 0x120c24084530df2 0x138c0648003078e) (w 0xbc442e851b0a32 0x25bc45d8873108a 0x17c424582a7110e 0x1d044c08a1914e2)) (q (w 0xfc3b787710ed2 0x63c05984c5080e 0x131404c83f9098a 0x100201fc02b0206) (w 0x3ec25d40678f0a 0x22601f83150b16 0x67c49c82430b19 0x1a1c373868f030e))) (q (q (w 0x9bc138819903da 0xc1e686d11372 0x12ec27c898d09c6 0xce41ec81b50bd6) (w 0x1dbc3a087690eda 0xc5450987711432 0x10c13880d08007 0x138c28283cd0da2)) (q (w 0x6242f584bb09f2 0xc19e82490b82 0x1dc43a08a1904c6 0x224509876f0eda) (w 0xc54167819308ba 0xac01f8339066e 0xcbc08183d9098a 0x108c2514003898a)))) (q (q (q (w 0x5c17d402b89b2 0xfe49e8002802f 0x19a044c7f10005 0x2c9420b874d129e) (w 0x6426285f10112 0xc32033c003127a 0x16842a4862d040a 0x2e400140918ada)) (q (w 0x173204cc32b02ce 0xb642c284590a5a 0x32626a84890c2e 0x17ac033c06704c5) (w 0x40e05e871281a3 0x85c0e9897d1785 0x131401f848b10ba 0x2c9201fc08901a2))) (q (q (w 0xfe01f80d1898a 0x4564c587d90da1 0x28425081130259 0x1ddc175828702fa) (w 0x27344dc8abf13d2 0x221c1a6826905fe 0x1ae44a786550fe2 0x1d3c3a687571316)) (q (w 0x74c2f5896f0be2 0x14d4262889910ba 0x19c01f848b127a 0xfe2628b250006) (w 0x32420040678132 0x11743b78027067a 0x13e42b6862d14fe 0x64c134834d0976)))))) (q (q (q (q (q (w 0x244044893d058e 0xcdc0b382cf00ce 0xe2628003007e 0x840118a390efd) (w 0x17a40014021804a 0x8e26284128007 0x189c28740038006 0x9e22c8272804b)) (q (w 0xa01fc0ff0955 0x80417840678cf6 0x24626280898006 0x253c200848b0415) (w 0xbc401a87e10e9a 0xb5a04cc003098a 0x18c417882c902be 0x24404c40a18006))) (q (q (w 0x2d8a04cc0030cf6 0x57c15e82d7064e 0x224001863105e2 0x2260688099098a) (w 0x26641582ad10b9 0x32600183590da9 0x8e04485e90045 0x2260ab83630729)) (q (w 0x1fa068c02304c5 0xcac25d801d0a02 0x21cc15e842e80ff 0xbc4001815f0916) (w 0xa5405c81668227 0xe4a05cc1130656 0x19c05c411386da 0x98c064819280cf)))) (q (q (q (w 0xcf43c4870f08c2 0x24bc0eb845d0122 0x1e24387892500e6 0xc54048833d0656) (w 0x17a406840738046 0xb1c1bf807302ce 0x19ec0338023059e 0x24f4001c4c50006)) (q (w 0xc04880a08047 0x62001c4c50046 0x63c07d40238bd6 0x169c0a8806080cf) (w 0xf42a8897f0b0a 0x18631c81bb04c2 0x1b8a039c00307bd 0x2f1c03c806b0296))) (q (q (w 0x14a035c1d300ea 0x27ea048c10712fe 0x4bc1c782f100d6 0x1ac04c40a18036) (w 0xe8c09b406b90ba 0x3a411884a30332 0x1e8436784d5146e 0x26606e895f02da)) (q (w 0x154417e80531601 0x27044fd89f91132 0x253c4af86f50132 0x22f43aa87210e9a) (w 0x2a5c443878f138e 0x21cc46185f10e9e 0x1d3c368826d0006 0x253c3aa87210ed6))))) (q (q (q (q (w 0xdea029c5f10e9a 0x1cec07484930002 0x262c3d0816d00a6 0x1e3c2f8874f12be) (w 0x230a029c0031186 0x22ec02988c50142 0x2174033896f00d6 0x14e38980030916)) (q (w 0x1ae18d818505c5 0x28613082d30239 0x282a05cca2504e5 0xc14140827f03ee) (w 0x60c37840c98006 0x3460dd833d08f2 0x65c28e87411375 0x1e416081d1078e))) (q (q (w 0x60c19e852d008a 0x12ec27c830502ee 0x255428840dd8006 0x34419b835d01ba) (w 0x1774182855105e2 0x12ec27c80c904c6 0x37600182c7059e 0x143438b865308f1)) (q (w 0x13e416780c901ba 0x32616385dd0976 0xcec00f80e105e1 0x270419b81bb067a) (w 0x1acc35889650ec6 0x142c1be831d051a 0xc142dd85510ad2 0x21c351847707b2)))) (q (q (q (w 0xb3c1db81990cb2 0xc135826d0672 0x8fc0c1802481bb 0xd64371842d067a) (w 0x98c13481930c72 0xcf429680b8804b 0x7c0128337060e 0x196406e82f101c2)) (q (w 0x3241d883b70332 0x13e416783050672 0x9ac22c83d90976 0x14c00182c704da) (w 0x11cc3d5402580ce 0x60c4a4863b0e1e 0x2840dd40b989f2 0x106c04785188143))) (q (q (w 0x8bc08a83c50e3a 0xf1c1ae83430752 0x11403c80a107d2 0xbc405c833d0a5a) (w 0x13e416782c7060a 0x116403380530976 0x41205cc003004a 0x60c19e803d0412)) (q (w 0x1ab44e08289066e 0x1b443d5871d0eba 0x2e41d8847108ee 0x13e416782c7060a) (w 0x116402980670976 0xb3c1658003004a 0xebc01c402580a6 0x2e60d78b030dc2))))))) (q (w 0x26fc04b89d70281 0x296c1d884110172 0x81c215839101a2 0xaa41628bc702be) (w 0x12ec27c8305067a 0x9e42ee84590542 0xd6431c827704f6 0x2e600182690326)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,762596454446163486473525157912),(1,253),(4,7220745815798841815902688892977156),(5,76170185867533629189955737),(6,1387139475112747028),(7,118790096345335697382801426),(8,13825851550),(9,959379434062266504),(10,873801142919979098),(11,71031402507370224764026971),(12,12215287865),(13,17114734827),(14,1053968765165699183),(15,145140366901257),(16,1603450804214628357),(17,15503622201),(18,132505379700792),(19,8892366584705487020185),(20,116558635663509),(21,12765718906192968409159),(22,14228693186),(23,4686017964915714072617),(24,77378927170169024342655135),(25,9408924955615939723417),(26,869294795788591225),(27,8855473075662380572712),(28,873798943896707223),(29,1135035760232996921),(30,1085498365570457769),(31,57494830689966074747796259325390061586),(33,1513254010252525640),(35,11275534473),(36,13423018121),(37,1080933733517140009),(38,14943574136286976770052),(39,7121285485099551572116),(40,1085478024068276335),(41,132505379700857),(44,1744986),(45,1842014031989407748),(46,1941693),(47,129758144053359),(48,933479636072683552964520960125),(49,138552693596251),(50,623993415739031319780380713124),(51,1892564),(52,13691617436),(53,563009330807742509),(54,4685764041655915147538889065177241),(55,128108541313192),(56,13503521126143666995231),(57,1736828),(58,92367097372725),(59,222656339492894),(60,1085478024403820697),(61,69827377897575),(62,959373385405841557),(63,4746653363750316607183817321963570),(64,572025879535509564),(65,1144017671995867295),(66,8458019849992141612055585842511876),(67,1787965339506991108),(68,9445602261634725052575),(69,113945944534685603877838852),(70,8053801044),(71,129758144315503),(72,1085496715363180634),(73,1135039061720768568),(74,13423149193),(75,15704457325),(76,38094646352610753158482789914758298377145483935748),(77,945863568387775856637752893534),(78,13020446739),(80,8892235973168058409113),(83,106663500767381),(84,1144028117692047542),(86,1558297154224300058),(87,959372285894271129),(88,8458019849993027136839766289661956),(89,131955623403632),(90,59485528932433873656068965696794771460),(91,8892389092256921264297),(92,328070421093905725613743911873455692619827),(93,10182981046451145187346),(94,8892235967670567379097),(95,959373384130699413),(96,1157557611157397679),(101,633898146676459616869356535982),(102,927853687049044059),(105,23576009067065954567249950),(106,905329640121639065),(107,8892272001965144481928),(109,4685981961960171487302),(111,7859218305039585222809),(114,307042983687591145357162283012),(115,77380144745352631439253657),(116,1747438439814627332),(117,572025878260228155),(118,72846340961473636735459392),(120,1769956437951479812),(121,828762947421675656),(124,15385147566807392395317),(125,1892472),(126,1342130966160039973),(128,1765463285496799278),(129,72845602875526909579698297),(132,1638552),(133,1349348908425576101511832698336607035675885572),(134,36270652577777240387076114),(135,878288799226093659),(136,8670888555083097137327),(137,633898146602668136975092383920),(141,64382384263957956273315897),(143,1783467236833591300),(144,633901471185425953764293410992),(145,17114644582),(146,117110941917371),(147,72844569826326987182211224),(148,1823999633479925764),(151,15704498285),(154,856739739813442738857416294421),(155,14094852773211150008351),(157,572013781887344681),(158,8818602118711533289630),(162,11363739320697680707629),(163,77380144844431822838734938),(164,574468561166168297214259200153),(166,115463631965586241928658984),(167,1297054836638056472),(169,7416460412975978897561),(170,117582129842008784969932846),(172,12765570287403989950515),(173,76775497467183221668536493),(176,227054654545955),(178,1720444883556851791),(179,17046683768),(180,1805985234970443780),(181,8892249483967611707561),(182,208915598319661),(183,224855362748446),(184,213860246470686),(185,102266125508775),(188,24093106283),(192,217708537167902),(200,94569275629730),(201,12483231802),(202,215509513912350),(204,1751936541212688388),(205,113262651097249),(206,492788356948253386415883458833864940912675),(208,1324114368627269666),(209,118488824206719757052502081),(211,117110941851817),(212,15532703504998559531061),(213,13208922725541204656201),(214,9371810772940340797497),(216,105565331324985),(219,8781713157804315213980),(221,1085497266058829993),(224,9445818439364976648345),(225,117110136447141),(228,131405465510039),(229,14094456470188440666136),(231,126039814691591342772396085),(233,864790092622274613),(234,900818891722137652),(236,17780412352524641137382975011207659524),(237,8376949636931952490052127621267486),(241,1085496716369977517),(242,77378779596217534916264096),(245,8744716069821694279861),(247,7121285486199667228825),(248,115461271246283196341411934),(250,314460346836157933512206548996),(252,427412266969547655196163672719884716097540),(253,11806407135271382786080),(257,842272647731691668),(263,14295736485),(266,8892199941622327484576),(269,2089050),(271,1342104577746755623),(274,115463336817676664395079716),(275,9371630605865165791289),(276,210015244501039),(277,210015244263455),(278,9298212921440498843690),(279,76170960747881613568704580),(280,567654465922341199449848743887566182514692),(281,1765480878152605755),(283,864783497633407033),(284,9372081028507381202968),(288,842274297536159913),(291,15385070979222629425188),(293,572019281995980870),(294,14315177831297999798312),(295,11216124835161333678124),(297,31132459499919444575141892),(299,72846488553457668425375913),(305,1491064),(306,959370087005331609),(318,14020088505349865627685),(328,17047535798),(329,1787979085415464964),(330,2089080),(334,954869236425367636),(337,4611978783193049743396),(351,68623626614880074489707731238575890436),(353,117110136447129),(354,10201530392),(355,12080578612),(357,13422755925),(359,14228062292),(362,1085498367852109997),(364,13422755912),(366,864792845495894168),(368,1878102211830980715),(369,4612172440176251281444),(370,7707630123939423145031750302138372),(371,1612358492768493663),(374,6369414459848786694579663816376346),(376,1736856),(386,16912449656),(405,15704457322),(410,112163139592373),(411,12885884992),(412,983045),(413,6166585413865649138679527527186440),(414,11275272232),(415,105556941905961),(416,115464222261397151128420383),(421,11363487114170745593876),(424,1711470125062791288),(425,307042983687591149205452980228),(427,207266330976285),(429,1144052859925217400),(430,864790092891226173),(432,113262651236535),(436,9372080962528629997628),(437,8892199941622327541913),(439,140201558532283),(441,9372081002116149084270),(443,1144028117624897718),(446,3136257265096450080786),(449,58035154771588933066358932),(452,1679450),(453,2576101250941131395784070798860322),(454,2877980340513350729758),(455,17114234932),(462,9372081028507380973679),(463,108208232936534519982293062),(464,1751961284318208030),(467,128451984265228652957433923),(477,129758144356522),(478,886461786141968585435367538735),(479,959372835650085017),(481,15436677222),(484,25503285373),(487,6937391252185562110326150749765654),(488,7674777890300112691336),(491,1071985917487808677),(494,231453775061042),(499,837768496938434617),(505,128651250049080),(508,14228652096),(510,132506923622526),(511,7416415369282519769236),(513,1135023668021395547),(515,1736709),(519,68726054101069),(522,544964695325745172),(523,1144019870952112191),(528,231454446207044),(530,544994933103591460),(532,15436284006),(533,1153051809688305848),(537,9445818463006825767088),(538,140753529069728),(539,881511234578519723293373120548),(541,9297969753449839820898),(542,1409114),(544,13422755865),(546,14295474266),(548,1085498917339537569),(549,14295867482),(554,563016478237327389),(557,113945944462624711506616402),(563,1085482422114902197),(589,1035937873578999833),(591,4612172458870298001482),(596,563016478237351992),(598,572025879535534140),(599,1144030867007455353),(605,15436021862),(607,959367338091905177),(608,14094370921041806483550),(614,108202661236107751830339614),(621,72846488553457669969150128),(622,210015244656719),(629,14499703851815465615364),(632,9372081028507381694548),(633,8892199941622528811161),(642,1612349146650714147),(644,208915598417965),(651,69293758047160790948467845551450456068),(689,132507057873109),(690,905323042246467737),(711,572015983461122086),(723,132507192090782),(724,132507192058014),(731,112161730027669),(799,11476992165),(806,229256563531829),(810,3547457),(820,14646976031894496624658),(827,2367765),(830,15705358435),(833,231453774987314),(838,3252519),(841,138548666663033),(845,9371999958213174616116),(852,3137883),(855,544994935116832809),(856,3449141),(858,1153054011328929968),(859,3383611),(860,3416379),(862,3383643),(865,563006582632587305),(870,8892199941622528868505),(871,3416411),(872,229254751731762),(873,3219787),(875,3252549),(877,3252551),(879,25502392397),(881,1085473625820438681),(890,3383639),(893,126035128889809657284673589),(901,130857723322573),(905,14228717689),(906,27918278712),(908,1720444882751332383),(911,1067470222628659369),(912,3481959),(914,131953610170477),(915,3416427),(919,117110941851801),(923,905329639316201622),(926,1058450378654703779),(928,3449191),(931,828761848514101396),(943,96718677547956825762471984),(948,3449189),(949,14094924830806597451855),(957,11363487112521276825641),(958,9298194943330571042877),(962,210015244476478),(972,9372081028507381432372),(976,27985420365),(978,1603407919570575428),(981,227055728476210),(985,14094177265709348806750),(994,89464975092337560468619289),(999,819747501359702073),(1012,38387453497865138430500917),(1014,195717969240100),(1026,864790095776915513),(1032,210015244574799),(1034,1720444882751307807),(1146,864791195288543289),(1147,13423018105),(1148,117111143178393),(1149,8892249483967611732149),(1150,17114824828),(1154,1711436585125814325),(1156,1148524020402397338),(1160,1720444884227678255),(1161,208915598417949),(1162,208915598368813),(1165,3481957),(1166,131951596871792),(1172,4612181473215237333045),(1173,8855473066866287550488),(1176,562982392772861988),(1179,8560329698827103183043),(1180,195720318345252),(1181,3383655),(1188,195719982514212),(1191,3383679),(1193,4686017992406457630776),(1195,210015244632155),(1198,1153054010657808544),(1199,3416445),(1202,3481897),(1203,208915598417979),(1204,9445818464107209810096),(1206,76773873942032803559751850),(1207,126458065084500),(1209,1603350194404778020),(1215,132507057873052),(1216,3449209),(1219,3416421),(1220,572023680512278584),(1221,3416373),(1222,1612358493171146790),(1224,196819964190790),(1225,1612358493171146822),(1226,1745068),(1227,572011034853228594),(1231,23892639749),(1233,72846340749793457857699976),(1236,3449175),(1238,1711499812682547325),(1245,230905830973493),(1246,918837140670292132),(1248,208915598417973),(1250,1697989013800435837),(1251,27985420395),(1252,25301065835),(1253,107606351922296704683540516),(1255,209464347910182),(1257,109963646017594),(1262,486442641329111076),(1264,8892402629997260972201),(1267,126455917600820),(1272,1603340847884443689),(1275,563016481458626613),(1276,68727597400120),(1277,68727597793336),(1278,572025879535640670),(1279,572025879535648862),(1281,77380144655275690619691168),(1284,68727597834296),(1287,869298094457921684),(1295,1080980467190964308),(1296,1720444883825385566),(1297,855786745685713044),(1299,13209003790334295916614),(1300,130304276013204),(1307,208915598319645),(1310,1058450378654703789),(1327,1711436585125814331),(1332,1720444882952609823),(1335,11363739317399145783337),(1337,99517682000020),(1341,1720571878760570927),(1343,231453775011890),(1350,1071986469458370723),(1353,1711436585125765173),(1354,544968544220520489),(1355,229256563482677),(1365,77380144848956864553558189),(1368,1603350193733214249),(1374,4686036005156035239995),(1378,864788446912536744),(1379,229254751805490),(1381,1711436585461309493),(1385,563016477834649641),(1388,572025878461554747),(1394,109963243364404),(1408,869298094726373530),(1412,1144046255204180077),(1413,12215058553),(1422,869298094457921700),(1423,918840439138066596),(1425,8855274894738653503546),(1426,139652204839033),(1427,8892402629995650359472),(1430,138554573144173),(1431,139651399532665),(1434,138551887888505),(1437,1711499815500619836),(1439,14228570233),(1441,9298212981914779746415),(1442,1603350194001715241),(1443,102264782921786),(1447,139648178307193),(1448,918837140468826260),(1463,1135006073419169829),(1464,9298023806541174374463),(1467,9298240003516906070080),(1472,14094393462680718401630),(1474,98966248038452),(1480,116560715784250),(1484,869298094726373546),(1485,126457259958374),(1486,126458065264742),(1490,15385080012813586153514),(1495,70728801847348221694427188),(1501,918840439406518426),(1502,11585118262331840045098),(1507,1085489569477435545),(1509,210015244632135)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2466374 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x2e4064c0a105e1 0x9400c82cf00ce 0x17fa05cc053058e 0xc14288891b0eca) (w 0xec400184bb09f2 0xb14296804507d2 0xcdc19f82a5067a 0xb1c13c82770172)) (q (w 0x1164012805300ce 0xa2c17e809a8173 0x1c3c356851108ee 0x29fc22e876f0f56) (w 0xb145e3815f09a6 0x12ec27c81830552 0x26e0b386390542 0xaa404d80330589))) (q (q (w 0xb1c03380c9067a 0x941508053059e 0x29fc4dd40258172 0xc1405c8025066e) (w 0x12ec27c82cf058e 0xb2c001805300ce 0x2ca012c053059e 0x9404940339412)) (q (w 0x1d8a029c0230006 0x221c1348a9307ba 0x1abc10d8845053a 0x2264029896f09e2) (w 0x230c45f89f70aba 0xc012848b10ba 0xd6a033c0fb00a7 0x940298067052a)))) (q (q (q (w 0x14842e640258006 0x964008405388b2 0x7e249801e80cf 0x2782049c5eb10a9) (w 0x26e2a8812f0b42 0x148422c8aab1329 0x1f1421b40b98c72 0x684003800109fe)) (q (w 0x60c112824f037a 0x154405c8b348193 0x322068c00311ce 0x1d544b2898b130e) (w 0x1b5c347874d129e 0x159c09486a5023e 0x17c43a7895f146e 0x123c42140dd8ad2))) (q (q (w 0x34406e884d0172 0x1d3c4c3898b0042 0x9423783790be2 0x3462a880930a2a) (w 0x38600185eb10fd 0x262c4c380c91081 0x1d344a7875512ca 0x1b5c09486a50d1e)) (q (w 0x1d3c4af8a37023e 0x26ec2b485670be2 0x26044c3898b0042 0x38428a85f10e9e) (w 0x24c012846f01a2 0x184411181de8193 0xc7c04f802f05e6 0x3a434e86bf0332))))) (q (q (q (q (w 0xc08b87a30252 0x940f98994805f 0x101426a84a2813f 0xde404f802e81a3) (w 0x253c3a786b910a2 0xbe00185f10e9a 0x47c36b848f1395 0x34401788a5028a)) (q (w 0x262c3678247022e 0x13f43a78415130e 0x17642ed84fb09fe 0x2dbc21d85f1084a) (w 0x9423787a310a2 0x27ec00180c90126 0xa4c09a402f8192 0x1040438001082a))) (q (q (w 0x262c56981830fda 0x5a4340811f0d9e 0x257c36f816d146e 0x62f8874f130e) (w 0xcec00080b9116d 0x25940c1846f06f2 0x28dc09486a50eaa 0x257c36f816d0f4e)) (q (w 0x16842a8854707d6 0x261c5a288e311d2 0x23bc42985f10e9e 0x270445340018006) (w 0x1d3c4af80010083 0x27ec00188ef0be2 0x24c012802f11de 0x19dc05d40018006)))) (q (q (q (w 0xa341c0826d029e 0x1540bf82450ef6 0x135422d81da805f 0x26a02ac74d08ca) (w 0x1b204dc5fb0a46 0x123c458891d05a6 0x257c04d85eb004a 0x1b607080010e9e)) (q (w 0x119404e8427007d 0x1ecc26080710b3e 0x1a0426a860f0452 0x17ac09481690e6a) (w 0xfe28a812f0ace 0x24dc01f890501d9 0x5b451b894f08b2 0x26ec44b403f8a46))) (q (q (w 0x844e3803f091e 0x262c4af8987004a 0x2282010ca970d9e 0x260403680211376) (w 0x4049874f0e9a 0x17c2000c5f101c2 0xff447188ef1392 0x600088e90006)) (q (w 0x162010c0590049 0x2cd2000c0250002 0x304562403f8006 0x148422c80530ba2) (w 0x382029c5a10a92 0x2a52000c0011412 0x179c000406d8612 0x1c600188fc8003)))))) (q (q (q (q (q (w 0x17542d481570061 0x2e44ca8213041a 0x212018c52108b2 0x262430885050272) (w 0x29ec3d18b43073e 0xc46c84f911de 0x1b453783528127 0x1a4a036c0030f46)) (q (w 0xc43f863901ce 0x1b4449887f06b2 0x252420685350b76 0x21a442888d916de) (w 0x38c0e2406d8006 0x9140fd834b005e 0x5bc398856b0622 0x16ec03688a50456))) (q (q (w 0x1dac53d886908de 0x2dbc4a4840d09f2 0xc29a88d910a2 0x2d4085838c805f) (w 0x26344c4839b0272 0x12c1ce899112a6 0x1dac049802f11ce 0x253c32a894914f6)) (q (w 0x261c4c589650e42 0x1d3c3aa874d0eae 0x1e8c01285f10876 0x23bc5b7885110d2) (w 0xc00088d909f2 0x15c412f8432805f 0x2f1c073899506c2 0x1b623280588097)))) (q (q (q (w 0xd2431c80e71709 0x253c02c878510aa 0xd5c11840938e9a 0x1dfc04988590456) (w 0x20ec3a789871562 0x1c843a6894f0ed6 0x24e43585f10eaa 0x253c0aa845501d1)) (q (w 0x218204dc5f10e9a 0x943cc89e70126 0x24e001802f0002 0x11bc42480dd13f5) (w 0x26204ec3790b76 0x13e423286d104da 0x1c8404fc0590133 0x1d3437a894f0eaa))) (q (q (w 0x1dac3a78987133e 0x267c04e84f90e42 0x1d543a6894f130e 0x27a04ec5f10e9e) (w 0x19a05ac4f90ed6 0x169c2e685cf08a2 0x270444e40678c72 0x1c84012809d016a)) (q (w 0x1d3437a894f0eaa 0x1d3c4af8987133e 0x235204ec0010be2 0x267c04f40b59412) (w 0x1c8427c876b130e 0x1d3437a894f0eaa 0x1d3c04e80b5013f 0x401780930be2))))) (q (q (q (q (w 0x7c19d409d804a 0x21c32d86a10766 0x28dc36880f1023e 0x257c36f816d08ca) (w 0x60c4a4897309f2 0x25941bc8059130e 0x236c429899f0eaa 0x1042f8874f130e)) (q (w 0x17c43a7895f013a 0x24c0178001004a 0x255c0ce8084803f 0x1dac0c0868d0e4e) (w 0x184409c81010da6 0x2d0c470839f1312 0x1d54390874f0f46 0x23bc2f8874d129e))) (q (q (w 0x422017c00311b2 0xd242c286e3007a 0x253c02c878512ae 0x2c2049c5f10e9a) (w 0x264c4a989890272 0x1e8c04988e7073a 0x1d543908a7b0e9e 0x17c43a6894f11de)) (q (w 0x24e00188d909f2 0x1d3c27c80850999 0x2162f887550e42 0x24e4288811701c9) (w 0x5f40068145050a 0xc27c87a304d6 0x29ec1158084801b 0x253c3aa87210ed6)))) (q (q (q (w 0x3427c85f10e9a 0x261c43487a30b76 0x14d42f8874f1316 0x42a006c003114a) (w 0x26344c4813901a6 0x34473839d12a6 0x1dac0178093114a 0x1d34390894f14f6)) (q (w 0x6d401285f10eaa 0x23bc43487a3003e 0xc00088d909f2 0x702017c3f3001b) (w 0x28445b4085824a 0x24e249848f1072 0x126a042c6390109 0x21441785f100c2))) (q (q (w 0x7c0128a971116 0x446d8861005e 0x2762f8874f001a 0x1e8411881f51029) (w 0x257c48a84f90ed6 0x2c618789f88143 0x1d54390874f0142 0x2862f8874d129e)) (q (w 0x15a42fe81fd0a1d 0x215c04281d48173 0x18605085f100c2 0x2c9c06584570221) (w 0x1bd404c80608177 0x253c3aa87210ed6 0x13e42f8874f0e9a 0x1d3c4c3899f00b2))))))) (q (q (q (q (q (q (w 0x3400080250be2 0xbe04e802f003e 0x7a030c46b03f1 0x227200fc02f0126) (w 0x1c5400088610c9a 0x2162017c01f001a 0x2e437a809b0132 0x1d3c3d0898712be)) (q (w 0x1c8427c876b14f6 0x17c43a6894f0eaa 0x26622a85168127 0x21aa049c09300b1) (w 0x257c4cf80930082 0xbc2f8874f130e 0x340008025003e 0x17c404f874e803f))) (q (q (w 0x1e6450488e9016a 0x4012800d003e 0x7e038800d8006 0x257c49c827d158d) (w 0x86c38a84f9130e 0x6c00f812f071e 0xbe000800d0246 0x17a443d855d0df5)) (q (w 0xe3c091821b08ca 0x7c006802f0002 0x18e405d40018e2a 0x7e2b181ba801b) (w 0x2e92017c56909d5 0x28842c7876d043e 0x1c600188928083 0x23ba049c00310a1)))) (q (q (q (w 0xc46c409b8006 0x27e00188e6813b 0x20da05ac0031185 0xc43440bb8006) (w 0x32600188a48183 0x21fa065c0030609 0xc3d140d18006 0x2e001800a81a7)) (q (w 0x2cb206ec00316e1 0xc1ad40e18006 0x196001806481c7 0x1e62072c00309e1) (w 0xc51340e98006 0x406001812081e3 0xda2082c0030ef9 0xc1b941078006))) (q (q (w 0x4460018b768217 0xe7208ac0030471 0xc01d41178006 0x466001822c8077) (w 0x73a08ec003045d 0xc20141218006 0xe00180628247 0x182031c38b1441)) (q (w 0x1d740be86830d6e 0xd4413489310ec6 0xb1c06583390326 0x6ec084406189f2) (w 0x44a042c025010a 0x18e44ca825f0646 0x84030826306b2 0x942a885690ace))))) (q (q (q (q (w 0x425d85350196 0x1d8c036868280c3 0x32c27c82691526 0xe5c15d826280db) (w 0x2144bf815d064a 0x184036819304c2 0x9416386390976 0xf2c09b40858002)) (q (w 0x204453d8087071a 0x1bd43d5811f0f0a 0x1c3c18e894f1276 0xcf40c189f105c6) (w 0x13e41bc8339010a 0x16423280cb00d6 0xb1c25d806100da 0x1082036c001004a))) (q (q (w 0x17ec24f8763080a 0x16426a846500da 0x9425d84f900c2 0x407d80010196) (w 0x1bd426e83ce80c3 0x3ec071406d929e 0x40b38061010b 0x7400080fa80c3)) (q (w 0x271c3b6802112ae 0x18400080cb0656 0x792030c00102ce 0xd640af84c3057a) (w 0x60c0c2824c810f 0xa8c1a083a1043a 0x1db4309875f0c22 0x9a454b834d0d92)))) (q (q (q (w 0x1db41de80628227 0x4640be86c90e3a 0x1ac17189c71252 0x25c195801d023a) (w 0x32c1ae8337058e 0x17a031c0010976 0x2654083857103d2 0x59c26a80cb06ba)) (q (w 0x64c031805f80b2 0xcdc1ae85bb0226 0x32c163816700c2 0x6da030c001004a) (w 0x17ac030406385aa 0x4042800104c6 0xd64261810080c3 0x18e40dd82610576))) (q (q (w 0x18614a806080d7 0x3743c240858002 0x10d402e8b2681bb 0x7040af836108a2) (w 0x98404280190dc6 0x14430741018c72 0x32028c76d11ee 0xd6441885510b4e)) (q (w 0x22409089c701f2 0xa8431c807504c2 0x162006c2ad0176 0x3402880f989aa) (w 0x40400c802509f2 0x20e4042807503a6 0x1d40e98101105e 0x12a006c085055a)))))) (q (q (q (q (q (w 0x1a6c5d7404b8c72 0x64247885b0096 0x94042886b0182 0x21ac01280f9001a) (w 0x131c0a44051801a 0x2b9407cc0270a5a 0x20140068019004a 0x2e12028c08500a2)) (q (w 0x185a006c051001a 0x12c1a484d3003a 0x14631c80e7178e 0x3d403380c512fd) (w 0x25403781ab01e6 0x1c743b6805105b2 0x940438193152e 0x32c04280190542))) (q (q (w 0x18e40068167058e 0x162028c15f0202 0x13e41a68269132e 0x19c02f819280cf) (w 0x144012833702ce 0x17e00684bb058e 0x17c19581790355 0x6401280f905b2)) (q (w 0xcfc19e81670196 0x34163808500a2 0x13541a481d880a3 0xc2c02c842b08ca) (w 0x1ac19583e704d2 0x64150801f0376 0xaa419e83390196 0xb1415283370c72)))) (q (q (q (w 0x42401282c7010a 0x14425d816709f2 0x21400c85e9001a 0x2006c0850046) (w 0x137c534401f80ea 0x2a4c51b802e8047 0x1a0c2cd82330ec6 0x13e413487e9132e)) (q (w 0xe2028c46509aa 0x2cec0048399002e 0x344c3895f0f42 0x2eea00bc02508de) (w 0xf1c0538013021e 0x1bdc3b6848703e2 0x4e23284d5019e 0x1b4413c8277002d))) (q (q (w 0x14459183590026 0x1e6c474802108ca 0x1cdc02288d509f2 0x37c0af83ff02a6) (w 0x20cc012848f1162 0x400c8865055a 0x400c85e9001a 0x5e0068865003e)) (q (w 0x277200fc1e90879 0x1d8c2fe82770506 0x119427c855d0352 0x8600b80010042) (w 0x34010838f01d1 0x14306806c8043 0x3f400780a5177a 0x10c2c4805705da))))) (q (q (q (q (w 0x5f40a685c30b7e 0x33c055828b030a 0x1a7c373869d0db6 0x6040ca873707fe) (w 0x1adc1e1817100ee 0x244401187690d62 0x1d8c3ae848f09ba 0x2a5c56587390eda)) (q (w 0xde4445810504d2 0x6403a815f0556 0x443082ad105e 0x1600b80210aba) (w 0x1cf4580810f017d 0x271c2fe88d305fa 0x37c0a9801312be 0x3439b804507fe))) (q (q (w 0x1645cd835902be 0x5c012855d000a 0x218403a82ad105e 0x1601080010032) (w 0x8400285e911b5 0x36a002c0010032 0x3e04e848108fe 0x16400483cb0495)) (q (w 0x1b4413c850f0abe 0x13e4012846f130e 0x2f2c078400987b2 0x34c004871d0eda) (w 0x45c04d800f013a 0x30400080190bd2 0xfc002800d013e 0x2052002c5eb000a)))) (q (q (q (w 0x1400c400986aa 0x3e03080058002 0x38a009c3231479 0x3c00c800d0bd2) (w 0x3c00c85eb000a 0x140e98000800b 0x38c00680e90003 0x41c74005801a)) (q (w 0x17a40024001800a 0x140008262800b 0x604280190bd6 0x70c000400584ea) (w 0x43978b46801b 0x28402c400f9722 0x17c43a78987133e 0xad431c8146802f))) (q (q (w 0x405089fb025e 0x3c03d80170166 0x17c43a78987133e 0x43978b4e802f) (w 0x5e00b8b25002e 0x234c456804b0851 0x22c170848f11aa 0x1e5415a85f10e9e)) (q (w 0x236c5ce80590002 0x3e148800f002e 0x13543c281590da1 0x1b3c4a7805908ca) (w 0x1c42f8874f0e9a 0x3c04e84f90136 0x262007c00f00e6 0x2e44cf88830456)))))))) (q (q (q (q (q (q (q (w 0x1c843a7898712be 0x1d344a784f90eaa 0x145a00bc00f0be2 0x267c00b80230162) (w 0x1d3c4c3895f0172 0x253c27c87550e42 0x227200bc5f10e9a 0x3c00b888b0952)) (q (w 0x225425488a6802f 0x1ca00bc017001e 0x1d344a780dd00b2 0x3c00b809b0be2) (w 0x1e0c045887a801f 0x3c00d83f2802f 0x8618786008033 0x992011c5e90069))) (q (q (w 0x4012c4bf041e 0x439780728073 0x10e24980ba807f 0xea44d189950059) (w 0x14b403c804507d2 0xb600082cd08b2 0x344022c03900e5 0x6600c80430032)) (q (w 0x28240008035123a 0x17c2007c00f0bd2 0x64007804b938a 0x3c01280d0801f) (w 0x6600780730002 0x10a012c4970169 0x17ac007c00f0032 0x14638f81ba8033)))) (q (q (q (w 0x401e84490429 0x18e401882f0807b 0x40078019006a 0x5d40f3899480af) (w 0x17e00081a50316 0x26545398a2909b5 0x148449b805f00fa 0x3b202fc00108b2)) (q (w 0x1db44af8b4714be 0x18602b800f0a42 0x16403084930395 0x105c161805f025e) (w 0x400780570032 0x131c4bf805280c3 0x3c02b806107e6 0xfe42548b9080c3))) (q (q (w 0x3c2f3805700c2 0x400c803480af 0x19e02c82f080c3 0x69c000406b80c2) (w 0x2d3c00b8b4680db 0x6403080570be2 0x12c00785e700d6 0x164389401780ae)) (q (w 0x42202bc0170097 0x1c4c00080170e5e 0x1544fd4061802e 0x17c43a6894f0012) (w 0x16ec007851513a6 0x5c597801700ae 0x1844d640098036 0x242f8874f12be))))) (q (q (q (q (w 0x18e4018400987e6 0x2400c80d0801f 0x5e1df80008013 0x6642982b31071) (w 0x406a872f0e25 0x14602880008063 0x66a02ac03111ed 0x5ac10a83770476)) (q (w 0xbc202bc001066a 0x146018805500a2 0x10f419a825f06d5 0x15603380010712) (w 0xa5a030c0350f9d 0xd8406183bb0c7e 0x1cbc19a88fb0246 0x23c25640678002))) (q (q (w 0x169c2a3406b85fa 0x1044035839106c6 0x57c2a8803b00ce 0x19f201dc6390542) (w 0xe44215868300d6 0x1af4309834902b2 0x1d8c3ae83eb129e 0xec2fd849f1722)) (q (w 0x134c00482a108ca 0x1cbc0af863912ba 0x174219403b8002 0x280c04486cd0022) (w 0x460af863912ba 0x1cbc028803b1649 0x1cbc389800100aa 0xf4403e403b8002)))) (q (q (q (w 0x283c1b0818d08f6 0x130c19988fb163e 0x1ae0008467132a 0xec02382a105e2) (w 0xec084800900a2 0x4004805100c2 0x9201fc03f0077 0x2ec159809300da)) (q (w 0x9601d8009007e 0x24a01dc0af0001 0x227201fc0c9055e 0x229a028c82f0562) (w 0x16144e7406f844e 0x49c2e885ff032e 0xa3c032825d05fa 0x342968459132a))) (q (q (w 0x2415082c30212 0x9416180510002 0x40c006c0010012 0x3600682f10002) (w 0xac405d82c30205 0x94004800d0192 0xabc422400d8002 0xe4028c48b07f2)) (q (w 0x94004800d046e 0x1961618000801b 0x2cfc000811b0361 0x24012800d00e3) (w 0x24c15980ba801b 0x1d62f5800c804b 0x148c27986b50669 0x1de000863904c2)))))) (q (q (q (q (q (w 0xf40dd841d0669 0x107402b403d8002 0x12406b85d50bae 0x98431c8077007a) (w 0x3400482a10a46 0x24030800100ea 0x3ba006c00100ea 0x23ec03481c90186)) (q (w 0x1c201ec00102be 0x36004800d00ea 0x392024c2c30e25 0xc408a806d092e) (w 0x2c2a02bc5eb001a 0x1c4a02bc05700ca 0xbc4000805701aa 0x1cbc000405780ae))) (q (q (w 0x23e420c800a80c3 0x2e00080090542 0x9449582b3006d 0x1f3c00c800d0bd6) (w 0x2e02b80090016 0x3400cc48b01c9 0xd42f5800b004b 0x2e00582f10002)) (q (w 0x17ac01280578076 0x452012c057167e 0x17ac03781110562 0x2c01281b1001a) (w 0xabc01b40258012 0x17ac01bc03f0222 0x9447a81ad001a 0x17a4005c0090016)))) (q (q (q (w 0x3400b8b0a801b 0x406a8713002f 0x9400b82f0804b 0x4011800a802f) (w 0x2c2f487ce8047 0x2e00480170046 0x5e0068b3f0076 0x24005800d11e9)) (q (w 0x340d84017802e 0x26004800b002e 0x2401881ef0069 0x124000400b8002) (w 0x54101400d805a 0xf040348b51031a 0x31c23e84450896 0x7c17c40158002))) (q (q (w 0xf2417e80178122 0x17c43a7895f0bfe 0x3400580510012 0x4ba00ac009002a) (w 0x7e4fd855100a6 0x1c844a787190a2d 0x1d3c3aa874d03fe 0x17c44fd89f90632)) (q (w 0x1441fc8b9d080e 0xe459280238016 0x9600a800d0bd6 0x2a40f1810f0199) (w 0xbd44b6808305f2 0x130c1e4832903d2 0x1d3c4af8995098e 0x447a80090be2))))) (q (q (q (q (w 0x340058025002a 0xc6428b8876805b 0x27e40ff886f0e32 0x253c4cf800b11ea) (w 0x1d344fd89870e42 0x23d42f8874f0eaa 0x2c47a801f0016 0x54012802d164a)) (q (w 0x7e0258015801a 0x12bc2f580390045 0x54006801f0072 0xca4514815a803f) (w 0x31c00089950792 0x17c43a7895f0012 0x2c006801f11ea 0x54389401f8002))) (q (q (w 0xe40684015803e 0x5600a8073002a 0x25a200fc8f513f5 0x288c539836f0c32) (w 0x188406389951452 0x23d41f940238002 0x6c2f4800b001a 0x540118073002a)) (q (w 0xae4000400d8012 0x8e15b8000802b 0x2012c3210001 0xa5c000402d8652) (w 0xd606180008063 0x201dc0c70001 0x1d1c000403f856a 0x1600286688093)))) (q (q (q (w 0x2025c9bd0001 0x288c000405196a2 0x15e120800080a7 0x2034c0b70001) (w 0x80c000406f8aca 0x1ce514800080e3 0x203ac1eb0001 0x2424000407780fa)) (q (w 0x1ee05e800080f3 0x203ec2650001 0xe0c0004083963a 0x21e0f78000810b) (w 0x7a000c04f0001 0x4f42a4401f8016 0x38403880530286 0x14403e863f003e))) (q (q (w 0x2654261802d00e6 0x2c004803b00ca 0x122c50f404f801a 0x14e0328051801a) (w 0x3410d80590031 0x2e0400a804880e3 0x1d342c2894f151a 0xdc2f8803b1312)) (q (w 0x24584805109aa 0x3407085510016 0x1c92005c07100a6 0x2e00585e9001a) (w 0x17a4032800d0031 0x7a00ac065167e 0x6400a800b0072 0x17a400f400d801a))))))) (q (q (q (q (q (q (w 0x17ac00a800b001a 0x2e027848b10e6 0x2e00580d1008a 0x4bc00480691329) (w 0x362ae800b123a 0x265200ac1b113f5 0x66004802300ae 0x3400c800b0029)) (q (w 0x2c178400d80da 0x18fc0414019801a 0x2414880251732 0x56c4ca401f8032) (w 0x27ec4fc855105fa 0x7c00c800b046e 0x15bc03a40238012 0x2c01182f0806f))) (q (q (w 0xe63e789fa8047 0x2c00f823713f5 0x7e011812f0032 0x6400585e90071) (w 0x6e00f801b025e 0x4c00084c30b6d 0x9403c835f0e7a 0x282448e40238012)) (q (w 0x2c01182370016 0x8e00c801b003e 0xa4009873d0001 0x2c012807906be) (w 0x8dc01940018012 0x6400580230002 0xe2000c01b003e 0x7c2f4812f0016)))) (q (q (q (w 0x422000c0190002 0xbc4000800b001e 0x17c084400f8016 0x12a009c0010016) (w 0x2140c8807707f6 0xb740048547151a 0x17ac16e80370016 0xb54007800b0026)) (q (w 0xbc400480010b42 0x17ac00a40098016 0x4bc00780010016 0x1f3c50440098012) (w 0x24005891d0016 0xbc4000800d0bd6 0x600580430016 0x2621e802d002d))) (q (q (w 0xce2005c0010195 0x744fe400d8002 0x400581670656 0xfc0358440801f) (w 0x40308047058a 0x403682630027 0x5e0008262802b 0x5c16c807b05e1)) (q (w 0x400a82cf0912 0xfc3858066802f 0xc421c83d68033 0x10ac02e803506c2) (w 0xfc31c801912fe 0x10440b9854c8033 0x3641b1803d053e 0x642d385a50b8a))))) (q (q (q (q (w 0x841be4019807e 0x1c3c3ae8ab10f4a 0x7415f827104de 0x59c195809700fe) (w 0x12ec167845f09f2 0x6e000800d0016 0x445e380030031 0x6c1788263007e)) (q (w 0xcf426a848905b2 0x64c00a82cf002e 0xe000805502ce 0xb14036848d059d) (w 0x401286390382 0x4400982908023 0x21c13140138006 0x123416240158002))) (q (q (w 0x4400982cf002a 0x2af2001c0010006 0x2c0b38097003a 0x3ac02c40118002) (w 0xc19b819302ce 0xb2a009c00b0002 0xb3c131800100f6 0x4c17880010026)) (q (w 0xfdc1db83a68027 0x1b941388253021a 0x1d740b78a7f02c2 0x166c26f87630eca) (w 0x14d40858ad912ce 0xcdc09d81930022 0x12ec27c8167081e 0x2c006800108ba)))) (q (q (q (w 0x4c19e8003011a 0x59c0c980eb0002 0x40058003066e 0x1b3c01585188023) (w 0x166c3b7876d0e82 0x1d04173401382ca 0xcac00783c90ec6 0x4425d81670012)) (q (w 0x1e12004c0010016 0x3dc1a484a50d52 0xb40f482f905ea 0x59c26a8465132a) (w 0x1a7402040158002 0x1db44af8509009a 0xcac04b801d1442 0xcdc25d84f9002a))) (q (q (w 0x135400882df0006 0x2c00681670012 0x25fc03140158002 0x3c008802700de) (w 0x54167848905b2 0x40b3800909aa 0x5e00a858505e2 0x4ac178807b06e9)) (q (w 0x3dc05182f701fe 0x1b3c12b8681015a 0x15442b3816914fe 0xc5c18c876f0eda) (w 0x2044ab89ff05fa 0xb7c27c852d002e 0x122416c84590022 0x1354167800f0976)))))) (q (q (q (w 0xcdc00a81670012 0x2c00680010006 0xfd40038004802f 0x1af405684a30146) (w 0x1b4c3b1875d14fe 0x1e140d1818105ca 0x135423284bb0456 0x16005800d0002)) (q (w 0x4cc1fa83cb090d 0xbc02d81950dca 0x17ec48980ad0946 0x1db44d4895f0d9e) (w 0x103c00980050ede 0x5c19e86c30276 0x54167800f0a6a 0xb7c004846509aa))) (q (w 0x13e400183370022 0x2c00681670976 0x17ac00082950002 0x38a001c00104c6) (w 0x98c2f480030002 0x80fb0002 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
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
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h43 h44 h50 h52 h58 h59 h61 h64 h107 h110 h112 h114 h123
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u108 := (R u44 Z2223 44)
  have u46 := (R u110 Z2329 110)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2466374 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3994,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u70 Z1086 70),Z1895,(R (R (R Z3183 u46 46) u58 58) u61 61)⟩,⟨⟨(R u71 Z310 71),(R Z4076 u27 27),(R u71 Z310 71),(R u71 Z310 71)⟩,Z1277,(R u44 (R u43 Z2172 43) 44),Z3446⟩,⟨(R Z602 u5 5),Z1483,(R u57 Z2499 57),Z3733⟩,⟨(R u50 Z858 50),(R Z1613 u64 64),(R Z2804 u114 114),Z3908⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4016,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u7 Z1124 7),(R u7 Z1968 7),(R u112 Z3298 112)⟩,⟨⟨(R u1 Z377 1),Z4098,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1375,Z2289,Z3546⟩,⟨(R u70 Z673 70),Z1508,Z2679,Z3789⟩,⟨(R Z924 u27 27),(R u1 Z1650 1),Z2833,Z3934⟩⟩,⟨⟨⟨Z161,Z4035,Z161,Z161⟩,Z1170,(R u71 Z2004 71),Z3319⟩,⟨⟨Z457,Z4120,Z457,Z457⟩,Z1409,(R u110 Z2365 110),Z3610⟩,⟨(R u71 Z721 71),Z1529,(R Z2722 u61 61),Z3833⟩,⟨(R Z975 u52 52),Z1721,(R (R Z2884 u52 52) u64 64),Z3954⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4057,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1207,(R u57 Z2072 57),Z3373⟩,⟨⟨Z527,Z4160,Z527,Z527⟩,Z1429,(R u112 Z2410 112),Z3665⟩,⟨Z786,Z1565,(R u50 Z2766 50),Z3875⟩,⟨Z1032,(R Z1846 u108 108),(R u123 (R u121 Z3026 121) 123),Z3978⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4004,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u70 Z1095 70),(R u6 Z1918 6),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z4081,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R Z1293 u58 58),(R u44 (R u43 Z2225 43) 44),Z3491⟩,⟨Z618,Z1487,(R u57 Z2506 57),Z3741⟩,⟨Z872,Z1626,Z2808,Z3913⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4020,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u7 Z1130 7),(R u7 Z1976 7),(R u112 Z3302 112)⟩,⟨⟨(R u65 Z399 65),Z4102,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1389,(R (R Z2301 u46 46) u61 61),Z3555⟩,⟨(R u110 (R u70 Z679 70) 110),Z1512,Z2690,Z3805⟩,⟨Z931,(R u65 Z1670 65),Z2838,Z3938⟩⟩,⟨⟨⟨Z189,Z4042,Z189,Z189⟩,Z1181,Z2038,Z3327⟩,⟨⟨Z466,Z4135,Z466,Z466⟩,Z1413,(R u112 (R u110 Z2369 110) 112),Z3615⟩,⟨(R u71 Z730 71),Z1534,(R (R Z2748 u113 113) u125 125),Z3841⟩,⟨Z994,(R u43 Z1754 43),Z2901,Z3958⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4061,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u57 Z1223 57),(R u57 (R u43 Z2080 43) 57),Z3380⟩,⟨⟨Z567,Z4164,Z567,Z567⟩,Z1440,(R u112 Z2418 112),Z3690⟩,⟨(R u1 Z806 1),Z1570,(R u50 Z2771 50),Z3880⟩,⟨Z1039,(R Z1851 u108 108),(R u123 (R u121 Z3038 121) 123),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4008,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u70 Z1102 70),(R u110 (R u70 Z1940 70) 110),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4087,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R (R Z1318 u89 89) u122 122),(R u44 (R u43 Z2232 43) 44),Z3510⟩,⟨Z633,Z1492,(R (R (R u50 Z2565 50) u52 52) u58 58),Z3776⟩,⟨(R Z894 u114 114),Z1636,Z2815,Z3918⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4027,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1146 71),(R u71 Z1991 71),(R u112 Z3306 112)⟩,⟨⟨Z431,Z4109,Z431,Z431⟩,Z1394,(R u112 (R u110 Z2356 110) 112),Z3566⟩,⟨(R u7 Z695 7),Z1517,(R Z2695 u114 114),Z3817⟩,⟨Z948,Z1693,Z2846,Z3945⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4046,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1189,(R u112 Z2045 112),Z3335⟩,⟨⟨(R u43 Z481 43),Z4139,(R u43 Z481 43),(R u43 Z481 43)⟩,Z1417,(R u110 Z2380 110),Z3625⟩,⟨Z768,Z1544,Z2753,Z3860⟩,⟨Z1001,Z1773,Z2908,Z3969⟩⟩,⟨⟨⟨(R u7 Z295 7),(R Z4065 u27 27),(R u7 Z295 7),(R u7 Z295 7)⟩,(R u57 Z1235 57),(R u44 Z2119 44),Z3386⟩,⟨(R Z577 u108 108),(R Z1453 u61 61),(R u112 Z2470 112),Z3712⟩,⟨(R u65 Z824 65),Z1576,Z2783,Z3884⟩,⟨(R Z1053 u69 69),Z1869,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),(R Z3986 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4012,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1116 7),(R u110 (R u70 Z1949 70) 110),(R u123 Z3255 123)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4091,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1365,(R u44 Z2243 44),Z3521⟩,⟨(R u70 Z664 70),Z1497,(R (R Z2615 u52 52) u59 59),Z3783⟩,⟨Z902,Z1640,Z2821,Z3929⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4031,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1155 71),(R u71 Z1999 71),(R u112 Z3310 112)⟩,⟨⟨Z442,Z4114,Z442,Z442⟩,Z1404,(R u110 Z2360 110),Z3591⟩,⟨(R u7 Z706 7),Z1522,Z2704,Z3827⟩,⟨Z953,(R u50 Z1707 50),Z2858,(R Z3949 u27 27)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4050,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1198,(R u112 Z2054 112),Z3351⟩,⟨⟨Z506,Z4156,Z506,Z506⟩,Z1421,Z2396,Z3641⟩,⟨Z777,Z1561,(R u50 Z2759 50),Z3866⟩,⟨Z1013,Z1799,(R u57 Z2926 57),Z3974⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z4072 u27 27),(R u71 Z301 71),(R u71 Z301 71)⟩,Z1271,(R (R Z2142 u46 46) u58 58),Z3415⟩,⟨Z590,(R (R Z1479 u89 89) u125 125),(R u57 (R u50 Z2490 50) 57),Z3719⟩,⟨Z847,Z1587,Z2794,Z3902⟩,⟨(R u6 Z1069 6),Z1881,Z3158,Z3990⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3997,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u70 Z1089 70),(R Z1900 u69 69),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨(R u71 Z311 71),Z4077,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1280,(R u44 (R u43 Z2175 43) 44),Z3467⟩,⟨Z609,Z1484,(R u57 Z2502 57),Z3735⟩,⟨(R u50 Z860 50),Z1615,(R Z2805 u114 114),(R Z3909 u27 27)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z4017 u27 27),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u7 Z1126 7),(R u7 Z1971 7),Z3299⟩,⟨⟨(R u1 Z385 1),Z4099,(R u1 Z385 1),(R u1 Z385 1)⟩,Z1386,(R (R Z2297 u46 46) u61 61),Z3547⟩,⟨(R u110 (R u70 Z674 70) 110),Z1509,Z2680,Z3791⟩,⟨Z926,(R u1 Z1653 1),Z2834,Z3935⟩⟩,⟨⟨⟨Z163,Z4036,Z163,Z163⟩,Z1172,Z2005,Z3320⟩,⟨⟨Z459,Z4121,Z459,Z459⟩,Z1410,(R u112 (R u110 Z2366 110) 112),Z3611⟩,⟨(R u71 Z726 71),Z1530,(R Z2726 u61 61),Z3835⟩,⟨(R Z976 u52 52),Z1730,(R (R Z2885 u52 52) u64 64),Z3955⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4058,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1210,(R u57 Z2074 57),Z3375⟩,⟨⟨Z538,Z4161,Z538,Z538⟩,Z1430,(R u112 Z2411 112),Z3668⟩,⟨(R u1 Z795 1),Z1566,Z2767,Z3876⟩,⟨Z1034,(R Z1847 u108 108),(R u123 (R u121 Z3027 121) 123),Z3979⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4005,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u70 Z1097 70),(R u6 Z1921 6),Z3211⟩,⟨⟨Z315,Z4084,Z315,Z315⟩,(R Z1294 u58 58),(R u44 (R u43 Z2226 43) 44),Z3500⟩,⟨Z622,Z1488,(R u50 Z2560 50),Z3756⟩,⟨Z873,Z1628,Z2811,Z3914⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4021,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u71 Z1139 71),(R u7 Z1977 7),Z3303⟩,⟨⟨Z421,Z4104,Z421,Z421⟩,Z1390,(R Z2302 u61 61),Z3557⟩,⟨Z686,Z1513,Z2691,Z3806⟩,⟨Z933,(R u65 Z1673 65),Z2839,Z3942⟩⟩,⟨⟨⟨Z190,Z4043,Z190,Z190⟩,Z1184,(R u112 Z2039 112),Z3328⟩,⟨⟨Z469,Z4136,Z469,Z469⟩,Z1414,(R u112 (R u110 Z2371 110) 112),Z3616⟩,⟨(R u71 Z732 71),Z1537,(R Z2750 u125 125),Z3854⟩,⟨Z998,(R u43 Z1760 43),Z2904,Z3961⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4062,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u57 Z1225 57),(R u57 Z2081 57),Z3382⟩,⟨⟨Z570,Z4165,Z570,Z570⟩,(R Z1450 u61 61),(R Z2434 u107 107),Z3691⟩,⟨(R u1 Z809 1),Z1571,Z2777,Z3881⟩,⟨Z1045,Z1852,(R u123 (R u121 Z3040 121) 123),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4009,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u70 Z1103 70),(R u70 Z1941 70),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4088,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R (R Z1319 u89 89) u122 122),(R u44 (R u43 Z2233 43) 44),Z3512⟩,⟨(R u6 Z638 6),Z1493,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3778⟩,⟨(R Z895 u114 114),Z1637,Z2817,Z3921⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4028,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1148 71),(R u71 Z1993 71),(R u112 Z3307 112)⟩,⟨⟨Z433,Z4110,Z433,Z433⟩,Z1395,(R u112 (R u110 Z2357 110) 112),Z3568⟩,⟨(R u7 Z697 7),Z1518,(R Z2697 u114 114),Z3823⟩,⟨Z950,(R u50 Z1696 50),Z2847,Z3946⟩⟩,⟨⟨⟨(R u6 Z259 6),Z4047,(R u6 Z259 6),(R u6 Z259 6)⟩,Z1191,(R u112 Z2048 112),Z3337⟩,⟨⟨(R Z495 u27 27),Z4153,(R Z495 u27 27),(R Z495 u27 27)⟩,Z1418,Z2382,Z3627⟩,⟨Z771,Z1549,(R u50 Z2754 50),Z3861⟩,⟨Z1002,Z1775,Z2909,Z3971⟩⟩,⟨⟨⟨(R u7 Z296 7),(R Z4066 u27 27),(R u7 Z296 7),(R u7 Z296 7)⟩,(R Z1237 u27 27),(R u44 Z2121 44),Z3388⟩,⟨(R Z578 u108 108),(R Z1454 u61 61),(R u112 Z2471 112),Z3713⟩,⟨(R u65 Z830 65),Z1581,Z2787,Z3885⟩,⟨Z1057,(R Z1874 u5 5),(R u123 Z3083 123),Z3987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4013,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1118 7),(R u70 Z1950 70),(R u123 Z3256 123)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4093,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u123 Z1367 123),(R (R u44 Z2249 44) u48 48),Z3522⟩,⟨(R u70 Z667 70),Z1499,(R (R Z2616 u52 52) u59 59),Z3784⟩,⟨Z905,(R u1 Z1644 1),Z2823,Z3931⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4032,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1156 71),(R u71 Z2000 71),Z3312⟩,⟨⟨Z443,Z4117,Z443,Z443⟩,Z1406,(R u110 Z2361 110),Z3593⟩,⟨Z709,Z1523,Z2712,Z3828⟩,⟨Z962,(R u50 Z1710 50),Z2859,(R Z3950 u27 27)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4051,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1200,Z2060,Z3352⟩,⟨⟨(R Z522 u107 107),Z4157,(R Z522 u107 107),(R Z522 u107 107)⟩,Z1422,Z2398,Z3645⟩,⟨(R u112 Z778 112),Z1562,(R u50 Z2760 50),Z3868⟩,⟨Z1022,(R u44 Z1804 44),(R u57 Z2927 57),Z3975⟩⟩,⟨⟨⟨(R u71 Z303 71),(R Z4073 u27 27),(R u71 Z303 71),(R u71 Z303 71)⟩,Z1272,(R u110 Z2161 110),Z3417⟩,⟨Z596,(R (R Z1480 u89 89) u125 125),(R u57 (R u50 Z2493 50) 57),Z3721⟩,⟨(R u50 Z849 50),(R Z1609 u64 64),(R Z2800 u114 114),Z3904⟩,⟨(R u6 Z1073 6),Z1884,(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64),Z3991⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3998,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u70 Z1091 70),(R u6 Z1912 6),(R u110 Z3198 110)⟩,⟨⟨(R u71 Z312 71),Z4078,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1291 u58 58),(R u43 Z2181 43),Z3470⟩,⟨Z612,Z1485,(R u57 Z2503 57),Z3737⟩,⟨(R u50 Z863 50),Z1621,Z2806,(R Z3910 u27 27)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4018,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u7 Z1127 7),(R u7 Z1973 7),(R u112 Z3300 112)⟩,⟨⟨(R u1 Z386 1),Z4100,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1387,(R (R Z2299 u46 46) u61 61),Z3550⟩,⟨(R u70 Z676 70),Z1510,Z2681,Z3801⟩,⟨Z928,(R u1 Z1656 1),Z2835,Z3936⟩⟩,⟨⟨⟨Z187,Z4037,Z187,Z187⟩,Z1174,Z2011,Z3321⟩,⟨⟨Z460,Z4122,Z460,Z460⟩,Z1411,(R u112 (R u110 Z2367 110) 112),Z3613⟩,⟨(R u71 Z727 71),Z1531,Z2736,Z3837⟩,⟨(R Z977 u52 52),(R Z1744 u114 114),Z2889,Z3956⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4059,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1212,(R u57 (R u43 Z2076 43) 57),Z3376⟩,⟨⟨Z554,Z4162,Z554,Z554⟩,Z1431,(R u112 Z2412 112),Z3670⟩,⟨(R u1 Z798 1),Z1567,Z2768,Z3877⟩,⟨Z1035,(R Z1849 u108 108),(R u123 (R u121 Z3029 121) 123),Z3980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4006,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u70 Z1099 70),(R u6 Z1924 6),Z3231⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4085,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R Z1295 u58 58),(R u44 (R u43 Z2227 43) 44),Z3501⟩,⟨Z625,Z1490,(R (R (R u50 Z2562 50) u52 52) u58 58),Z3763⟩,⟨Z876,Z1634,Z2813,Z3916⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4023,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u71 Z1142 71),(R u7 Z1978 7),(R u112 Z3304 112)⟩,⟨⟨Z424,Z4107,Z424,Z424⟩,Z1391,(R u110 Z2306 110),Z3563⟩,⟨(R u7 Z688 7),Z1514,Z2692,Z3810⟩,⟨Z935,(R u65 Z1679 65),Z2840,Z3943⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4044,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1186,(R u112 Z2042 112),Z3331⟩,⟨⟨Z472,Z4137,Z472,Z472⟩,Z1415,(R u110 Z2372 110),Z3619⟩,⟨Z745,Z1538,(R (R Z2751 u113 113) u125 125),Z3858⟩,⟨Z999,(R u43 Z1763 43),Z2906,Z3967⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z4063 u27 27),(R u7 Z286 7),(R u7 Z286 7)⟩,(R u57 Z1226 57),(R u57 Z2083 57),Z3384⟩,⟨⟨(R Z575 u108 108),Z4166,(R Z575 u108 108),(R Z575 u108 108)⟩,(R Z1451 u61 61),(R u112 (R u110 Z2463 110) 112),Z3696⟩,⟨(R u1 Z811 1),Z1572,Z2781,Z3882⟩,⟨Z1048,Z1860,(R u123 (R Z3050 u107 107) 123),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4010,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1105,(R u70 Z1944 70),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4089,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R (R Z1320 u89 89) u122 122),(R u44 Z2237 44),Z3515⟩,⟨(R u6 Z647 6),Z1494,Z2594,Z3780⟩,⟨(R Z896 u114 114),Z1638,Z2819,Z3927⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4029,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1150 71),(R u71 Z1994 71),Z3308⟩,⟨⟨Z437,Z4111,Z437,Z437⟩,Z1402,(R u112 (R u110 Z2358 110) 112),Z3570⟩,⟨(R u7 Z701 7),Z1519,Z2700,Z3824⟩,⟨Z951,(R u50 Z1699 50),Z2853,Z3947⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z4048 u27 27),(R u6 Z261 6),(R u6 Z261 6)⟩,Z1194,Z2049,Z3339⟩,⟨⟨Z501,Z4154,Z501,Z501⟩,Z1419,(R u43 Z2394 43),Z3633⟩,⟨(R u112 Z772 112),Z1550,Z2755,Z3862⟩,⟨Z1003,Z1778,Z2910,Z3972⟩⟩,⟨⟨⟨(R u7 Z297 7),(R Z4068 u27 27),(R u7 Z297 7),(R u7 Z297 7)⟩,Z1269,Z2126,Z3390⟩,⟨(R Z579 u108 108),(R (R Z1476 u89 89) u125 125),(R u112 (R u110 Z2476 110) 112),Z3716⟩,⟨(R (R Z840 u89 89) u113 113),Z1585,Z2788,Z3886⟩,⟨(R u6 Z1060 6),(R Z1875 u5 5),(R u123 Z3087 123),Z3988⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4014,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u7 Z1120 7),(R u110 (R u70 Z1951 70) 110),(R Z3261 u125 125)⟩,⟨⟨Z368,Z4096,Z368,Z368⟩,(R u123 Z1368 123),Z2276,Z3524⟩,⟨(R u110 (R u70 Z668 70) 110),Z1500,(R (R Z2618 u52 52) u59 59),Z3786⟩,⟨Z911,(R u1 Z1647 1),Z2824,Z3932⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4033 u27 27),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1158,(R u71 Z2002 71),Z3317⟩,⟨⟨Z450,Z4118,Z450,Z450⟩,Z1407,(R u110 Z2362 110),Z3596⟩,⟨(R u71 Z717 71),Z1525,Z2713,Z3829⟩,⟨(R Z973 u52 52),Z1715,(R (R Z2880 u52 52) u64 64),Z3952⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4052,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1202,(R u57 (R u43 Z2067 43) 57),Z3353⟩,⟨⟨(R Z525 u107 107),Z4158,(R Z525 u107 107),(R Z525 u107 107)⟩,Z1426,(R u43 Z2399 43),Z3661⟩,⟨(R u112 Z781 112),Z1563,(R u50 Z2764 50),Z3873⟩,⟨(R Z1025 u5 5),Z1812,(R u57 Z2928 57),Z3976⟩⟩,⟨⟨⟨(R u71 Z308 71),(R Z4074 u27 27),(R u71 Z308 71),(R u71 Z308 71)⟩,Z1274,(R (R (R Z2167 u105 105) u108 108) u122 122),Z3427⟩,⟨Z599,Z1481,(R u57 (R u50 Z2496 50) 57),Z3722⟩,⟨(R u50 Z854 50),(R Z1610 u64 64),(R Z2801 u114 114),Z3906⟩,⟨(R u6 Z1074 6),Z1889,(R (R (R Z3180 u58 58) u61 61) u64 64),Z3992⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4003,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u70 Z1093 70),(R u6 Z1915 6),(R u110 Z3204 110)⟩,⟨⟨(R u71 Z313 71),Z4079,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1292 u58 58),(R (R u43 Z2196 43) u59 59),Z3488⟩,⟨Z616,Z1486,(R u57 Z2505 57),Z3739⟩,⟨Z866,Z1622,Z2807,Z3912⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4019,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u7 Z1129 7),(R u7 Z1974 7),Z3301⟩,⟨⟨(R u65 Z396 65),Z4101,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1388,(R (R Z2300 u46 46) u61 61),Z3553⟩,⟨(R u110 (R u70 Z677 70) 110),Z1511,Z2683,Z3803⟩,⟨Z929,Z1661,Z2836,Z3937⟩⟩,⟨⟨⟨Z188,Z4039,Z188,Z188⟩,Z1176,(R Z2033 u48 48),Z3325⟩,⟨⟨Z463,Z4134,Z463,Z463⟩,Z1412,(R u112 (R u110 Z2368 110) 112),Z3614⟩,⟨(R u71 Z729 71),Z1532,(R (R Z2747 u113 113) u125 125),Z3839⟩,⟨Z990,Z1746,Z2900,Z3957⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4060,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1213,(R u57 (R u43 Z2078 43) 57),Z3378⟩,⟨⟨Z565,Z4163,Z565,Z565⟩,Z1439,(R u112 Z2416 112),Z3689⟩,⟨(R u1 Z804 1),Z1569,(R u50 Z2770 50),Z3879⟩,⟨Z1037,(R Z1850 u108 108),(R u123 (R u121 Z3036 121) 123),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4007,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u70 Z1100 70),(R u70 Z1938 70),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4086,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R (R Z1317 u89 89) u122 122),(R u44 (R u43 Z2231 43) 44),Z3505⟩,⟨(R Z628 u69 69),Z1491,(R (R (R u50 Z2563 50) u52 52) u58 58),Z3775⟩,⟨Z882,Z1635,Z2814,Z3917⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4026,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1144 71),(R u71 Z1988 71),Z3305⟩,⟨⟨Z427,Z4108,Z427,Z427⟩,Z1393,(R u110 Z2311 110),Z3564⟩,⟨(R u7 Z694 7),Z1516,Z2693,Z3816⟩,⟨Z947,(R (R Z1687 u105 105) u113 113),Z2841,Z3944⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4045,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1187,Z2043,Z3333⟩,⟨⟨Z474,Z4138,Z474,Z474⟩,Z1416,(R u110 Z2374 110),Z3620⟩,⟨(R Z761 u48 48),Z1543,(R (R Z2752 u113 113) u125 125),Z3859⟩,⟨Z1000,Z1769,Z2907,Z3968⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z4064 u27 27),(R u7 Z287 7),(R u7 Z287 7)⟩,(R u57 Z1234 57),Z2117,Z3385⟩,⟨⟨(R Z576 u108 108),Z4167,(R Z576 u108 108),(R Z576 u108 108)⟩,(R Z1452 u61 61),(R u112 (R u110 Z2465 110) 112),Z3710⟩,⟨(R u65 Z821 65),Z1575,Z2782,Z3883⟩,⟨(R Z1051 u69 69),Z1866,Z3052,(R Z3985 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4011,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1113 7),(R u110 (R u70 Z1946 70) 110),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4090,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1321 u122 122),(R u44 Z2239 44),Z3519⟩,⟨(R u6 Z650 6),Z1496,Z2613,Z3782⟩,⟨Z898,Z1639,Z2820,Z3928⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4030,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1153 71),(R u71 Z1997 71),(R u112 Z3309 112)⟩,⟨⟨Z440,Z4112,Z440,Z440⟩,Z1403,(R u112 (R u110 Z2359 110) 112),Z3589⟩,⟨(R u7 Z703 7),Z1520,Z2703,Z3826⟩,⟨Z952,(R u50 Z1701 50),Z2854,Z3948⟩⟩,⟨⟨⟨(R u6 Z262 6),Z4049,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1196,(R u112 Z2051 112),Z3341⟩,⟨⟨Z503,Z4155,Z503,Z503⟩,Z1420,(R u43 Z2395 43),Z3635⟩,⟨(R u112 Z775 112),(R Z1555 u27 27),(R u50 Z2758 50),Z3864⟩,⟨Z1004,(R Z1798 u107 107),Z2911,Z3973⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z4071 u27 27),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1270,(R u44 Z2132 44),Z3413⟩,⟨Z580,(R (R Z1477 u89 89) u125 125),(R u112 (R Z2486 u108 108) 112),Z3718⟩,⟨Z845,Z1586,Z2793,Z3901⟩,⟨(R u6 Z1063 6),(R Z1876 u5 5),(R (R Z3104 u108 108) u122 122),Z3989⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4015,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u7 Z1122 7),(R u7 Z1967 7),(R u112 Z3296 112)⟩,⟨⟨(R u1 Z373 1),Z4097,(R u1 Z373 1),(R u1 Z373 1)⟩,(R Z1369 u89 89),Z2287,Z3545⟩,⟨(R u70 Z670 70),Z1505,Z2678,Z3787⟩,⟨(R Z919 u27 27),(R u1 Z1649 1),Z2829,Z3933⟩⟩,⟨⟨⟨Z141,Z4034,Z141,Z141⟩,Z1163,(R u71 Z2003 71),Z3318⟩,⟨⟨Z451,Z4119,Z451,Z451⟩,Z1408,(R u110 Z2363 110),Z3603⟩,⟨(R u71 Z720 71),Z1526,(R Z2721 u61 61),Z3830⟩,⟨(R Z974 u52 52),Z1720,(R (R Z2881 u52 52) u64 64),Z3953⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4054,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1204,(R u57 Z2070 57),Z3372⟩,⟨⟨(R Z526 u107 107),Z4159,(R Z526 u107 107),(R Z526 u107 107)⟩,Z1428,(R u43 Z2401 43),Z3663⟩,⟨(R u112 Z784 112),Z1564,(R u50 Z2765 50),Z3874⟩,⟨(R Z1027 u5 5),Z1831,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z3977⟩⟩,⟨⟨⟨(R u71 Z309 71),(R Z4075 u27 27),(R u71 Z309 71),(R u71 Z309 71)⟩,Z1275,(R u44 (R u43 Z2171 43) 44),Z3443⟩,⟨(R Z601 u5 5),Z1482,(R u57 (R u50 Z2497 50) 57),Z3727⟩,⟨Z856,(R Z1612 u64 64),(R Z2802 u114 114),Z3907⟩,⟨(R u6 Z1077 6),Z1890,(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64),Z3993⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
