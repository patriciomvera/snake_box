import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s2476082 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 128654135607336) (lf 286739) (lf 286739)) (lf 11363464596172608782372) (lf 1531270608053633044) (lf 140754603065534)) (node (node (lf 7822230220957683957892) (lf 139651399532616) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 104466155389082) (lf 122060489179290) (lf 3293473)) (node (lf 1297071879269613584) (lf 106115691421873) (lf 811043) (lf 3359067)) (node (lf 10994736874783114616866) (lf 58829979623499) (lf 8389500973) (lf 12482723845))) (node (node (node (lf 1220741) (lf 136351522422836) (lf 1220741) (lf 1220741)) (lf 104465954168982) (lf 122609976533143) (lf 1157563659344150720)) (node (node (lf 14564139157) (lf 138552827412566) (lf 14564139157) (lf 14564139157)) (lf 68723570810909) (lf 9298154428528259072156) (lf 3375413)) (node (lf 87650737709102135901454371) (lf 5033746499) (lf 61029808365639) (lf 3359083)) (node (lf 12684992683) (lf 7315497029) (lf 69826438291535) (lf 917509))) (node (node (node (lf 1417349) (lf 105565599039546) (lf 1417349) (lf 1417349)) (lf 11511308769138242404392) (lf 66526963769417) (lf 3178761)) (node (node (lf 12550627475) (lf 15435956326) (lf 12550627475) (lf 12550627475)) (lf 9298023808193998979228) (lf 15101321435) (lf 3277117)) (node (lf 1368103) (lf 97926090784102505085681668) (lf 925769) (lf 3375481)) (node (lf 4228243495) (lf 5302214727) (lf 679987) (lf 14630469639))) (node (node (node (lf 3422724115) (lf 123158187999296) (lf 3422724115) (lf 3422724115)) (lf 16711688377) (lf 15101272265) (lf 3178773)) (node (lf 14832345237) (lf 12953575607) (lf 1585320401457250336) (lf 3195211)) (node (lf 3288670245) (lf 127008023060679) (lf 130307900137643) (lf 3359103)) (node (lf 12886352044) (lf 15034097868) (lf 25502392428) (lf 15033171985)))) (node (node (node (node (lf 1335429) (lf 139649252048936) (lf 1335429) (lf 1335429)) (lf 11363464596172608667668) (lf 14564368533) (lf 141304359002361)) (node (node (lf 1252047976952643590) (lf 126458065109076) (lf 1252047976952643590) (lf 1252047976952643590)) (lf 68723839311931) (lf 123709890977949) (lf 3227943)) (node (lf 12953329821) (lf 141300197728441) (lf 7181459523) (lf 3318163)) (node (lf 102266125508770) (lf 12175328513094859710530) (lf 138554371817644) (lf 13422362629))) (node (node (node (lf 188423) (lf 105565330604086) (lf 188423) (lf 188423)) (lf 1515577) (lf 999917878962077846) (lf 3219847)) (node (node (lf 972878685320429716) (lf 128657491050586) (lf 972878685320429716) (lf 972878685320429716)) (lf 106115557187741) (lf 53332690034767) (lf 3522869)) (node (lf 93469629776035) (lf 97322144410151951708749891) (lf 15973802182) (lf 3285391)) (node (lf 15906250925) (lf 15906480331) (lf 140203773485287) (lf 16912449541))) (node (node (node (lf 1679533) (lf 119859250413626) (lf 1679533) (lf 1679533)) (lf 106115288719529) (lf 14564384981) (lf 3244301)) (node (node (lf 1286173) (lf 15704391786) (lf 1286173) (lf 1286173)) (lf 35738356211759) (lf 140202699612375) (lf 3309887)) (node (lf 56628540137507) (lf 954875284410613892) (lf 598057) (lf 3473785)) (node (lf 1450033) (lf 7449862223) (lf 2039989) (lf 16643981319))) (node (node (node (lf 10134659219) (lf 136352327729216) (lf 10134659219) (lf 10134659219)) (lf 34638710399019) (lf 1794139) (lf 3162391)) (node (lf 1319063) (lf 140200551866551) (lf 141302345490641) (lf 3244369)) (node (lf 97318121824393) (lf 126458200121538) (lf 129758144315562) (lf 3473791)) (node (lf 3557187603) (lf 5704933395) (lf 141304224522429) (lf 16912449553)))) (node (node (node (node (lf 1597603) (lf 109963242962996) (lf 1597603) (lf 1597603)) (lf 34638307581975) (lf 52232775720983) (lf 141304358969537)) (node (node (lf 1761431) (lf 138552693194836) (lf 1761431) (lf 1761431)) (lf 68723570860077) (lf 139103053766861) (lf 3195179)) (node (lf 2617548835) (lf 9445602264933595545776) (lf 811045) (lf 3440993)) (node (lf 1417261) (lf 119860459299010) (lf 69826572574827) (lf 14362001413))) (node (node (node (lf 13490266249) (lf 119858981978166) (lf 13490266249) (lf 13490266249)) (lf 35737953558569) (lf 48934106603593) (lf 3326211)) (node (node (lf 1269787) (lf 139652607492186) (lf 1269787) (lf 1269787)) (lf 139100906021037) (lf 69825498701903) (lf 3506487)) (node (lf 29140078370853) (lf 111063963566275) (lf 925799) (lf 3482023)) (node (lf 8707709976289488486564) (lf 14832738501) (lf 17047609574) (lf 11274616839))) (node (node (node (lf 1216014783430656006) (lf 12483166266) (lf 1216014783430656006) (lf 1216014783430656006)) (lf 136901614297257) (lf 136903762043081) (lf 3162383)) (node (node (lf 2214830101) (lf 16643981424) (lf 2214830101) (lf 2214830101)) (lf 69823216705591) (lf 1144037465621479638) (lf 3440961)) (node (lf 127005875314855) (lf 47834058006599) (lf 8120770601) (lf 3219847)) (node (lf 62126769446957) (lf 53331750395977) (lf 138555109834932) (lf 12080021521))) (node (node (node (lf 46732801122323) (lf 117661166649416) (lf 46732801122323) (lf 46732801122323)) (lf 11584834534455804051498) (lf 1558297154224275530) (lf 3326231)) (node (lf 1564827) (lf 35738356260921) (lf 9445746397716005191888) (lf 3424597)) (node (lf 828759099802173576) (lf 48933703852103) (lf 68727060930667) (lf 1089543)) (node (lf 3959840803) (lf 6107586627) (lf 69826438225983) (lf 102265856147496)))) (node (node (node (node (lf 172037) (lf 123157382692916) (lf 172037) (lf 172037)) (lf 11437260579666835849238) (lf 103366625961301253300994070) (lf 141304224555201)) (node (node (lf 14563860629) (lf 126458199326806) (lf 14563860629) (lf 14563860629)) (lf 68723839311925) (lf 139103322218701) (lf 3375405)) (node (lf 3422871587) (lf 1597507) (lf 565285) (lf 3391845)) (node (lf 7315365933) (lf 5167996997) (lf 69826572574799) (lf 15033171973))) (node (node (node (lf 368669) (lf 12214730806) (lf 368669) (lf 368669)) (lf 66524816023605) (lf 66526426882121) (lf 3482023)) (node (node (lf 1270064574820999186) (lf 136354475212896) (lf 1270064574820999186) (lf 1270064574820999186)) (lf 139101174472877) (lf 69825364418639) (lf 3359035)) (node (lf 99517145063587) (lf 5704818755) (lf 8121098343) (lf 3473779)) (node (lf 7449485359) (lf 5436465227) (lf 7583965233) (lf 12885426183))) (node (node (node (lf 663569) (lf 109964048269376) (lf 663569) (lf 663569)) (lf 12416622761) (lf 15101272277) (lf 3293455)) (node (node (lf 12684861595) (lf 139654620758136) (lf 12684861595) (lf 12684861595)) (lf 11732696719620923899950) (lf 53332689952801) (lf 3342661)) (node (lf 126456052375714) (lf 98530627489893313900199942) (lf 58830516477995) (lf 3441021)) (node (lf 91882494649641645491191824) (lf 101553901283135817486237712) (lf 17249018041) (lf 13422362641))) (node (node (node (lf 10537312403) (lf 128656283091016) (lf 10537312403) (lf 10537312403)) (lf 104466222637226) (lf 122060556427466) (lf 3277083)) (node (lf 1827007) (lf 11806208975238779568176) (lf 9445746396616225063072) (lf 3408215)) (node (lf 58827831877675) (lf 972891882211819656) (lf 8389533805) (lf 12080021509)) (node (lf 29140480991253) (lf 48933972254741) (lf 1720444884026638398) (lf 117659019165736))))) (node (node (node (node (node (lf 548883) (lf 11275206696) (lf 548883) (lf 548883)) (lf 11363464596172608782356) (lf 1531272257522401300) (lf 140754602934462)) (node (node (lf 1237015) (lf 117661971955796) (lf 1237015) (lf 1237015)) (lf 1548349) (lf 123709890978005) (lf 3326241)) (node (lf 1297089471455658000) (lf 141300197744829) (lf 7181492323) (lf 3391835)) (node (lf 129204227498147) (lf 58829979639883) (lf 139104127639757) (lf 12483338298))) (node (node (node (lf 1351813) (lf 138550545711156) (lf 1351813) (lf 1351813)) (lf 101167352037526) (lf 122060287959238) (lf 3162371)) (node (node (lf 14564139169) (lf 139652339056726) (lf 14564139169) (lf 14564139169)) (lf 95507501207548606221221916) (lf 9298167940976408625308) (lf 3391797)) (node (lf 11208532131) (lf 5570617411) (lf 56631493189671) (lf 3391851)) (node (lf 15906218155) (lf 14027432139) (lf 69826438291503) (lf 1089648))) (node (node (node (lf 1679493) (lf 109963645616186) (lf 1679493) (lf 1679493)) (lf 106115288719541) (lf 12691900403601495457864) (lf 3227913)) (node (node (lf 14698111123) (lf 136354877866086) (lf 14698111123) (lf 14698111123)) (lf 1564735) (lf 140202833862871) (lf 3309885)) (node (lf 30239321546787) (lf 112713432342723) (lf 925737) (lf 3408249)) (node (lf 7449468967) (lf 7449731147) (lf 203416228479026) (lf 15033171975))) (node (node (node (lf 1812127763) (lf 126456722931776) (lf 1812127763) (lf 1812127763)) (lf 16711622825) (lf 16711950553) (lf 3195157)) (node (lf 14832607389) (lf 140200686117047) (lf 12986944728738332016672) (lf 3260747)) (node (lf 89462576903014139050622984) (lf 127008023044291) (lf 131407411765419) (lf 3383707)) (node (lf 3691421747) (lf 5839167571) (lf 208915598770236) (lf 15435874321)))) (node (node (node (node (lf 1597573) (lf 100067638165556) (lf 1597573) (lf 1597573)) (lf 846777897163456660) (lf 14832804037) (lf 141304359002337)) (node (node (lf 1237139) (lf 128657088397396) (lf 1237139) (lf 1237139)) (lf 33539064504365) (lf 121510733455565) (lf 3309863)) (node (lf 15100813469) (lf 141300197728433) (lf 7181459491) (lf 3342687)) (node (lf 128654404575394) (lf 120410282221763) (lf 138554371571884) (lf 13422862408))) (node (node (node (lf 319495) (lf 109963377180726) (lf 319495) (lf 319495)) (lf 35737953558581) (lf 122060220711062) (lf 3227907)) (node (node (lf 972878684649324680) (lf 14630649946) (lf 972878684649324680) (lf 972878684649324680)) (lf 139101174472891) (lf 69825498701915) (lf 3359031)) (node (lf 1351717) (lf 13356277955) (lf 15973802150) (lf 3309935)) (node (lf 12684992677) (lf 14027432133) (lf 139654017663206) (lf 16912523388))) (node (node (node (lf 112161730035844) (lf 123157785346106) (lf 112161730035844) (lf 112161730035844)) (lf 12953526455) (lf 123709622509769) (lf 3260685)) (node (node (lf 2214830107) (lf 136355146301546) (lf 2214830107) (lf 2214830107)) (lf 69823350956087) (lf 14967070935) (lf 3350935)) (node (lf 56628540203047) (lf 954875284611965060) (lf 8121098313) (lf 3506553)) (node (lf 35737416622121) (lf 1712209) (lf 2072789) (lf 16912449543))) (node (node (node (lf 10403094675) (lf 138551351017536) (lf 10403094675) (lf 10403094675)) (lf 33539064487979) (lf 52232909905995) (lf 3211543)) (node (lf 1564833) (lf 17114325179) (lf 141302345474265) (lf 3342673)) (node (lf 828759099802173604) (lf 1646665) (lf 130857655943338) (lf 3506559)) (node (lf 3959873587) (lf 6107619411) (lf 16980484317) (lf 17046683665)))) (node (node (node (node (lf 106663500726404) (lf 116560312827956) (lf 106663500726404) (lf 106663500726404)) (lf 11437260579666835947558) (lf 52232641470535) (lf 141304358772929)) (node (node (lf 14429905047) (lf 139652204838996) (lf 14429905047) (lf 14429905047)) (lf 68723570860061) (lf 139103053766813) (lf 3244331)) (node (lf 2885984291) (lf 9445602264933595545760) (lf 7315677253) (lf 3490145)) (node (lf 3288703019) (lf 128656552321218) (lf 62129856929871) (lf 14362386518))) (node (node (node (lf 237585) (lf 123157516910646) (lf 237585) (lf 237585)) (lf 66524816023607) (lf 66526426882133) (lf 3350935)) (node (node (lf 50031738724379) (lf 126458870415456) (lf 50031738724379) (lf 50031738724379)) (lf 139100906021021) (lf 52232909938767) (lf 3522871)) (node (lf 3557105701) (lf 1613893) (lf 991335) (lf 3359091)) (node (lf 3288719403) (lf 15906480325) (lf 62129856946225) (lf 12080021511))) (node (node (node (lf 139273) (lf 136351925076026) (lf 139273) (lf 139273)) (lf 16711622839) (lf 14564384969) (lf 3211535)) (node (node (lf 4093911069) (lf 16912449648) (lf 4093911069) (lf 4093911069)) (lf 69823216705583) (lf 1843297) (lf 3522881)) (node (lf 127005875298467) (lf 56630687899719) (lf 1925227) (lf 3375485)) (node (lf 62126769446953) (lf 62128917192781) (lf 2039929) (lf 12214255633))) (node (node (node (lf 46732801187861) (lf 119860189937736) (lf 46732801187861) (lf 46732801187861)) (lf 11584834534455804051482) (lf 1558297154224275482) (lf 3162395)) (node (lf 1826971) (lf 35738356260897) (lf 8302034753247350751392) (lf 3490133)) (node (lf 828759099802157192) (lf 972891882211819716) (lf 8389501035) (lf 1089553)) (node (lf 1482805) (lf 6107586579) (lf 210015244632158) (lf 105564391079976)))) (node (node (node (node (lf 303109) (lf 126455917625396) (lf 303109) (lf 303109)) (lf 11437260579116744491030) (lf 12617996333166656897046) (lf 141303956119745)) (node (node (lf 14563942551) (lf 128657222615126) (lf 14563942551) (lf 14563942551)) (lf 68723839311917) (lf 139103322218653) (lf 3457327)) (node (lf 6644097059) (lf 4765294659) (lf 1603340847549022244) (lf 3424613)) (node (lf 90673421238059478307651620) (lf 7315497035) (lf 69826572574767) (lf 15033475168))) (node (node (node (lf 630829) (lf 136351656640566) (lf 630829) (lf 630829)) (lf 66524279119913) (lf 53332287332425) (lf 3514795)) (node (node (lf 1270064576834273307) (lf 138553498501216) (lf 1270064576834273307) (lf 1270064576834273307)) (lf 139101174472861) (lf 12913153249393756520526) (lf 3391803)) (node (lf 99517413531813) (lf 46734412161093) (lf 7584145481) (lf 3506547)) (node (lf 3154468903) (lf 5436465223) (lf 13577312605488510795824) (lf 13422362631))) (node (node (node (lf 1204243) (lf 116561118134336) (lf 1204243) (lf 1204243)) (lf 16711622837) (lf 14564368585) (lf 3326223)) (node (node (lf 14832345243) (lf 139654889193596) (lf 14832345243) (lf 14832345243)) (lf 106115691405495) (lf 1585320401457315920) (lf 3162439)) (node (lf 1384489) (lf 98531217785703672605851654) (lf 13355938164705535475786) (lf 3473789)) (node (lf 106114751766697) (lf 123709085556937) (lf 16711884985) (lf 14227767313))) (node (node (node (lf 12147925139) (lf 13422690376) (lf 12147925139) (lf 12147925139)) (lf 104466222637210) (lf 122060556427418) (lf 3178785)) (node (lf 999903581619568790) (lf 11806208975238779568160) (lf 843875) (lf 3424599)) (node (lf 58827831894059) (lf 972891882211803272) (lf 68727060930637) (lf 12080685108)) (node (lf 33538930286629) (lf 1531272257522516036) (lf 141304358887615) (lf 119858042454056))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 136350717116456) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11363446580124630417428) (lf 14832836821) (lf 1153061708313116862)) (node (node (lf 47832446984211) (lf 119860995244116) (lf 47832446984211) (lf 47832446984211)) (lf 35738222026805) (lf 123709890977997) (lf 3359011)) (node (lf 1581217) (lf 141300197744817) (lf 6913024067) (lf 3440987)) (node (lf 129205167038635) (lf 58829979607107) (lf 139104127639725) (lf 12885426181))) (node (node (node (lf 1613957) (lf 139650057355316) (lf 1613957) (lf 1613957)) (lf 855785096552431766) (lf 122060287959190) (lf 3187075)) (node (node (lf 828750302433935496) (lf 123159932829786) (lf 828750302433935496) (lf 828750302433935496)) (lf 106115557187765) (lf 1826911) (lf 3424565)) (node (lf 11476967587) (lf 6644359235) (lf 13208364209366475784230) (lf 3441003)) (node (lf 11879686309) (lf 13758980293) (lf 110620845065368920025317422) (lf 16643981317))) (node (node (node (lf 1417373) (lf 116560715481146) (lf 1417373) (lf 1417373)) (lf 101717107974313) (lf 123709622509781) (lf 3178765)) (node (node (lf 14698373275) (lf 138553901154406) (lf 14698373275) (lf 14698373275)) (lf 35738356244535) (lf 15101321431) (lf 3162431)) (node (lf 30239724216359) (lf 117111478853827) (lf 991305) (lf 3424633)) (node (lf 7449600047) (lf 6375989319) (lf 2072825) (lf 15435874311))) (node (node (node (lf 3422740499) (lf 128655746220096) (lf 3422740499) (lf 3422740499)) (lf 9150449853405433594024) (lf 16711885001) (lf 3227925)) (node (lf 8117414157133615939732) (lf 17114341567) (lf 1585320401054597152) (lf 3342667)) (node (lf 97318121824421) (lf 117661167575234) (lf 130857723322570) (lf 3408255)) (node (lf 3959857203) (lf 6107603027) (lf 25502392380) (lf 917521)))) (node (node (node (node (lf 1335443) (lf 102266661453876) (lf 1335443) (lf 1335443)) (lf 1499191) (lf 990910679573102740) (lf 141304359002305)) (node (node (lf 14429642899) (lf 14227996756) (lf 14429642899) (lf 14429642899)) (lf 33539064504349) (lf 139103053766869) (lf 3408169)) (node (lf 123708011454621) (lf 141300197630113) (lf 893027) (lf 3375457)) (node (lf 128655344107691) (lf 129207314784459) (lf 1957999) (lf 14227767301))) (node (node (node (lf 581639) (lf 116560447045686) (lf 581639) (lf 581639)) (lf 31339772813353) (lf 1777753) (lf 3260675)) (node (node (lf 972878685320429704) (lf 136354072559706) (lf 972878685320429704) (lf 972878685320429704)) (lf 103916399665325) (lf 53332690001999) (lf 3408183)) (node (lf 29139809902627) (lf 13624713411) (lf 15503769766) (lf 3342703)) (node (lf 15906218149) (lf 14832771277) (lf 16040935654) (lf 17046683653))) (node (node (node (lf 385041) (lf 126456320278586) (lf 385041) (lf 385041)) (lf 136902151184567) (lf 136904298930391) (lf 3293453)) (node (node (lf 1946378261) (lf 138554169589866) (lf 1946378261) (lf 1946378261)) (lf 69823350956079) (lf 17114587355) (lf 3375425)) (node (lf 88859811084653856798556166) (lf 1630279) (lf 8121098281) (lf 3539321)) (node (lf 62126769446959) (lf 53331750412361) (lf 2072757) (lf 17046683655))) (node (node (node (lf 84672462880915) (lf 139650862661696) (lf 84672462880915) (lf 84672462880915)) (lf 33539064487963) (lf 52232909905947) (lf 3227927)) (node (lf 1826977) (lf 17114325175) (lf 141302345474257) (lf 3375445)) (node (lf 792726454291169416) (lf 44535120453701) (lf 1941613) (lf 3539327)) (node (lf 3691405347) (lf 5839151171) (lf 1153060608667254972) (lf 98967321215016)))) (node (node (node (node (lf 1089541) (lf 117659824472116) (lf 1089541) (lf 1089541)) (lf 11437260579666835947542) (lf 52232641372183) (lf 141304224751841)) (node (node (lf 118209782145171) (lf 119861129461846) (lf 118209782145171) (lf 118209782145171)) (lf 35738221977645) (lf 123709890928845) (lf 3260715)) (node (lf 6644080675) (lf 9445602264933327044768) (lf 7315677221) (lf 3514795)) (node (lf 3020251173) (lf 1679437) (lf 62129856929839) (lf 14630469637))) (node (node (node (lf 368657) (lf 126456051843126) (lf 368657) (lf 368657)) (lf 66524279136297) (lf 53332287348809) (lf 3416479)) (node (node (lf 50031738707987) (lf 128657893703776) (lf 50031738707987) (lf 50031738707987)) (lf 106115557138605) (lf 69825364451415) (lf 3178809)) (node (lf 3557138469) (lf 46734143692867) (lf 843849) (lf 3391859)) (node (lf 3288719399) (lf 15906611405) (lf 7584211025) (lf 12214255623))) (node (node (node (lf 270353) (lf 138550948364346) (lf 270353) (lf 270353)) (lf 106115288703145) (lf 16711885015) (lf 3244303)) (node (node (lf 4093878293) (lf 17046683760) (lf 4093878293) (lf 4093878293)) (lf 69823216672815) (lf 53332690018385) (lf 3547567)) (node (lf 100066833784994) (lf 56630687883331) (lf 61030076801099) (lf 3391869)) (node (lf 91880723694654925561987088) (lf 62128917192777) (lf 206716306915384) (lf 12482723857))) (node (node (node (lf 10182836931262867980292) (lf 123158724870216) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 11584825526706189451290) (lf 1558295504352788506) (lf 3195163)) (node (lf 1564823) (lf 35738356228129) (lf 9445746397716005191840) (lf 3539285)) (node (lf 1400875) (lf 936859236700815496) (lf 68726792478797) (lf 11274616837)) (node (lf 31339638579221) (lf 1744981) (lf 210015244632126) (lf 109962437656616)))) (node (node (node (node (lf 565253) (lf 128654940913716) (lf 565253) (lf 565253)) (lf 101717107859607) (lf 12617969311018801217558) (lf 1157564759124410592)) (node (node (lf 14564139159) (lf 14362214486) (lf 14564139159) (lf 14564139159)) (lf 68723839311901) (lf 139103053717709) (lf 3178801)) (node (lf 3422904355) (lf 5033730115) (lf 1892455) (lf 3424615)) (node (lf 11879686315) (lf 5436448837) (lf 69826438324327) (lf 15435874309))) (node (node (node (lf 9887797121271134814212) (lf 138550679928886) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 66524816023593) (lf 66526963769429) (lf 3547567)) (node (node (lf 14698127515) (lf 139653010145376) (lf 14698127515) (lf 14698127515)) (lf 7084401006900703232156) (lf 123710025195735) (lf 3440955)) (node (lf 810742502000967812) (lf 5704851525) (lf 8121016361) (lf 3539315)) (node (lf 4228243499) (lf 6376005711) (lf 811091) (lf 14227767303))) (node (node (node (lf 1543675923) (lf 117660629778496) (lf 1543675923) (lf 1543675923)) (lf 12953526441) (lf 16711885013) (lf 3358995)) (node (lf 14832378013) (lf 12953575611) (lf 12986944728738332016672) (lf 3227975)) (node (lf 26940786663461) (lf 118210990497987) (lf 13355938164705535475754) (lf 3506557)) (node (lf 105564995944616) (lf 123159329734856) (lf 140754200232120) (lf 14362001425))) (node (node (node (lf 12147990677) (lf 136352864600136) (lf 12147990677) (lf 12147990677)) (lf 855787295844155546) (lf 999920078253801626) (lf 3211553)) (node (lf 1318945) (lf 11806208975238511067168) (lf 876643) (lf 3490135)) (node (lf 58827831861283) (lf 1663051) (lf 68727060930605) (lf 12214255621)) (node (lf 33538930286613) (lf 1531272257522515988) (lf 140203773386943) (lf 123156577386536))))) (node (node (node (node (node (lf 1204357) (lf 138549740404776) (lf 1204357) (lf 1204357)) (lf 11363464594523139899412) (lf 121510599237781) (lf 140203706269886)) (node (node (lf 1252030384766599174) (lf 123159530176596) (lf 1252030384766599174) (lf 1252030384766599174)) (lf 35738222026797) (lf 139103322218715) (lf 3211559)) (node (lf 1843361) (lf 141300197744801) (lf 6913024035) (lf 3490139)) (node (lf 129205167022243) (lf 12175256455500821782594) (lf 138554371817676) (lf 12885991488))) (node (node (node (lf 73735) (lf 102266795671606) (lf 73735) (lf 73735)) (lf 104465886920854) (lf 118761685827734) (lf 3195139)) (node (node (lf 972865490509791368) (lf 126458467762266) (lf 972865490509791368) (lf 972865490509791368)) (lf 106115557187757) (lf 53332690034775) (lf 3506485)) (node (lf 11476983971) (lf 6644392003) (lf 131407143297191) (lf 3457387)) (node (lf 12685025453) (lf 14832738507) (lf 110621361574202983892762670) (lf 16644087928))) (node (node (node (lf 1679517) (lf 117660227125306) (lf 1679517) (lf 1679517)) (lf 12416639157) (lf 119311441764553) (lf 3195149)) (node (node (lf 120409073868947) (lf 139653412798566) (lf 120409073868947) (lf 120409073868947)) (lf 69823350956091) (lf 17114603743) (lf 3277119)) (node (lf 56628540153895) (lf 918844288368394372) (lf 991273) (lf 3449251)) (node (lf 91277957943850287122169894) (lf 7449731143) (lf 2040021) (lf 917511))) (node (node (node (lf 82814444134824463330082835) (lf 12885819456) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1531963) (lf 9150593986187843240136) (lf 3277077)) (node (lf 1319067) (lf 12819325111) (lf 141302345490653) (lf 3178833)) (node (lf 101716168335525) (lf 126457260597442) (lf 130857723322538) (lf 3441023)) (node (lf 3557187619) (lf 5704933443) (lf 208915598770236) (lf 16643981329)))) (node (node (node (node (lf 1597587) (lf 105565196386356) (lf 1597587) (lf 1597587)) (lf 34638441930775) (lf 1761367) (lf 141304358969569)) (node (node (lf 1499287) (lf 136353669906516) (lf 1499287) (lf 1499287)) (lf 68723570860085) (lf 121510733455517) (lf 3457321)) (node (lf 15101075617) (lf 7121298999747529801888) (lf 811077) (lf 3408225)) (node (lf 128655344099490) (lf 129207314768067) (lf 62129856929895) (lf 14228168788))) (node (node (node (lf 9740205138888510980100) (lf 117659958689846) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 66524279136309) (lf 53332287348821) (lf 3293443)) (node (node (lf 972878685320413320) (lf 138553095848026) (lf 972878685320413320) (lf 972878685320413320)) (lf 103916399665309) (lf 69825498701911) (lf 3424567)) (node (lf 3557072931) (lf 13624729795) (lf 130857387475110) (lf 3457393)) (node (lf 15906349229) (lf 15906513101) (lf 17047609578) (lf 17046741118))) (node (node (node (lf 647185) (lf 128655343566906) (lf 647185) (lf 647185)) (lf 12416639145) (lf 15101272279) (lf 3326221)) (node (node (lf 4093878299) (lf 139653681234026) (lf 4093878299) (lf 4093878299)) (lf 34638576148527) (lf 17114587351) (lf 3408193)) (node (lf 127004935774371) (lf 47833655337027) (lf 7583899689) (lf 3187075)) (node (lf 62125695672361) (lf 62128917192783) (lf 1745077) (lf 11274616849))) (node (node (node (lf 1220629) (lf 116561655005256) (lf 1220629) (lf 1220629)) (lf 34638576115755) (lf 52232909840411) (lf 3277079)) (node (lf 1269911) (lf 1581121) (lf 141302345375905) (lf 3391829)) (node (lf 828755251310133384) (lf 48933166964805) (lf 7584194667) (lf 57349)) (node (lf 3691405331) (lf 5839151123) (lf 2089087) (lf 100066832859176)))) (node (node (node (node (lf 73733) (lf 119858847760436) (lf 73733) (lf 73733)) (lf 11437233557518980268054) (lf 12617996333166656897094) (lf 141304224751809)) (node (node (lf 14429905047) (lf 123159664394326) (lf 14429905047) (lf 14429905047)) (lf 35738221977629) (lf 123709890928797) (lf 3309867)) (node (lf 2886000675) (lf 9445602263833815416992) (lf 6644342821) (lf 3375461)) (node (lf 3288703013) (lf 5436448843) (lf 69826572574823) (lf 14630821978))) (node (node (node (lf 630801) (lf 128655075131446) (lf 630801) (lf 630801)) (lf 35737953542185) (lf 66526963769431) (lf 3449251)) (node (node (lf 1270046982634954770) (lf 15033303136) (lf 1270046982634954770) (lf 1270046982634954770)) (lf 106115557138589) (lf 69825364451407) (lf 3211577)) (node (lf 95119098552483) (lf 46734412128323) (lf 843817) (lf 3424627)) (node (lf 4228259887) (lf 8707854109071898132676) (lf 7584210993) (lf 12482723847))) (node (node (node (lf 401425) (lf 139650460008506) (lf 401425) (lf 401425)) (lf 12953526453) (lf 123709622493385) (lf 3260687)) (node (node (lf 10537361557) (lf 138555109113976) (lf 10537361557) (lf 10537361557)) (lf 11732417495893935570990) (lf 53332690018337) (lf 3457347)) (node (lf 126455112851618) (lf 56630687948871) (lf 61030076801067) (lf 3416479)) (node (lf 91882494582086001678942224) (lf 101553310987325458780586000) (lf 17249018073) (lf 12885426193))) (node (node (node (lf 10182981046450943836164) (lf 126457259802696) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 11584834533905444192282) (lf 121510733373595) (lf 3244315)) (node (lf 1826967) (lf 35738222010401) (lf 9445746397715736690848) (lf 3359063)) (node (lf 32438613270563) (lf 972888033719779464) (lf 68726792478765) (lf 11275378728)) (node (lf 33538661834773) (lf 48933972369429) (lf 210015244501054) (lf 116559507521576)))) (node (node (node (node (lf 1122437) (lf 12080513076) (lf 1122437) (lf 1122437)) (lf 104465954168998) (lf 12617996332616565440534) (lf 1157564759124213952)) (node (node (lf 12416360585) (lf 136353804124246) (lf 12416360585) (lf 12416360585)) (lf 68723570810925) (lf 8265136760400524181660) (lf 3244337)) (node (lf 6644129827) (lf 6644342851) (lf 7449927751) (lf 3457383)) (node (lf 11611234469) (lf 7315529805) (lf 61030076833871) (lf 15436128358))) (node (node (node (lf 1286277) (lf 139650191573046) (lf 1286277) (lf 1286277)) (lf 11511308769138242404404) (lf 66526426865737) (lf 3383707)) (node (node (lf 120409073885339) (lf 128658296356966) (lf 120409073885339) (lf 120409073885339)) (lf 9298010295745849426076) (lf 140202833862875) (lf 3522875)) (node (lf 810742502202318980) (lf 5704884293) (lf 991345) (lf 3252619)) (node (lf 7449468971) (lf 7449747535) (lf 811059) (lf 14362001415))) (node (node (node (lf 1812111379) (lf 119859653066816) (lf 1812111379) (lf 1812111379)) (lf 136902151184553) (lf 136904298930377) (lf 3522835)) (node (lf 12684861589) (lf 140200686117051) (lf 1585320401457315872) (lf 3342663)) (node (lf 3288670247) (lf 127007083520195) (lf 13355938164705535279146) (lf 3539325)) (node (lf 11879678120) (lf 14027423944) (lf 2072701) (lf 14630469649))) (node (node (node (lf 14295474325) (lf 138551887888456) (lf 14295474325) (lf 14295474325)) (lf 103366643761306) (lf 120960977551514) (lf 3277089)) (node (lf 53330676293661) (lf 11806208974138999439392) (lf 811075) (lf 3211609)) (node (lf 10994520702001000833058) (lf 58829040083011) (lf 8389501005) (lf 12214902838)) (node (lf 31339638464533) (lf 12544182333624451366932) (lf 140754603065566) (lf 126455112319016))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x223c44f842f1171 0x10f4219889691bb 0x220c21b888691bf 0x230246ec8dd11be) (w 0x234246fc5330a7e 0x237c470c8c30a62 0x8bc119880e91c7 0x10dc21c887491cb)) (q (w 0x225c220887091cf 0x14e444648e791ce 0x8f43f748e99112 0x23b611c882891d7) (w 0x1752477c5391069 0x14fc45b48f191ba 0x23d6049842691e7 0x2b247bc14f0a59))) (q (q (w 0x8cc43348f9849e 0x22e247dc5d50a72 0x18dc3ac48fd8a7e 0x142480c5e111ff) (w 0x1d4432949038ca6 0x241600280510c4e 0x21d20a4c1490296 0xd842114907867a)) (q (w 0x242e14c85e29213 0xb442fa490d8af2 0x2446152827a921f 0x160e2c285830095) (w 0x18022c2c8fd116d 0x18242ff48fd8c12 0x24563b186aa9227 0xf4311874f0c89)))) (q (q (q (w 0x1248cc005122f 0x18a432346238c46 0x246e3298647807a 0x15ac0d783a90095) (w 0x1244025491d8ace 0x1409a8916923f 0x248631f86ec922f 0x248e45b85311165)) (q (w 0x18a403886270009 0x18d43518202924b 0x241e4838886924f 0x21d2494c9210ded) (w 0x31c23d492b8a82 0xbac2678606925b 0x1c7e398871e925f 0x22da498c0850291))) (q (q (w 0xea423f49338a62 0x1d4c3b18720926b 0x13f42b9855a926f 0x13f42b7855c9273) (w 0x24f60d9817e9277 0x18a431384ff0009 0x79414782008c53 0x1a563948694927f)) (q (w 0x111c21349418cf2 0x25161f283fe9287 0x1d9a36ec73f0db9 0x252637d89478e8e) (w 0x8124a1c3611285 0x1ae24a5c01b0032 0x1cfc34446b98c7e 0x2536264842a8d13))))) (q (q (q (q (w 0x1d044a7c7630ec1 0x254e3ab86ee92a3 0x1bcc4aac7150d4d 0x256631d86f292af) (w 0x12a4adc9510ba9 0x1d0c2ea42b98572 0x1aa24aec6ef0c6a 0x120c23d46a98c7a)) (q (w 0x25861c7848092bf 0x258e31f87610be9 0x8824b2c4cb0855 0x129421249678486) (w 0x25ae25585f692d3 0x1a824b6c2df1221 0x814109896f922a 0x25c600d801903c6))) (q (q (w 0x25ce2fa85970f41 0x251600e80191289 0x1d0c4bac7570ea9 0x171c201878c92ef) (w 0x1cca4bcc01d0032 0x25ee2e186a10ec6 0x179231cc6390d1d 0xf8c1ff468f8512)) (q (w 0xbe42d985e292fb 0x1d8436787590bea 0x16ce31f86350c6e 0x25f600e801912f9) (w 0x1a8435185b30d49 0x6c00c82990412 0x18fc3b085f68b67 0x26062cc85f292ff)))) (q (q (q (w 0x260e20b83c70be5 0x19d24bfc97f0d41 0x2e432986758ea2 0xf242fa465380a2) (w 0x1d1c36849858bee 0x1d3c33949878e8a 0x1d124c4c69d0ce7 0x1d8c366498b8c6e)) (q (w 0xd8421446ab8d56 0x251e4a385f48853 0x109238cc7570e31 0x1d5c351498d897a) (w 0x26461df85f2931f 0x1d824c9c98f0d9d 0x18ec3ae49219242 0x8824cac6f30bca))) (q (q (w 0x2666212899781f2 0x17cc4cdc94f0e19 0x267e1b08528933b 0x9ea4d0c4af0bed) (w 0x54429549a385d2 0x269e16d8220934b 0x1bc24d4c97d0f19 0x26544be49ab91fe)) (q (w 0x23fe47f86a4932b 0x17924b3c2e312cd 0x26be10489ad91fe 0x17ca4d8c94f0e2d) (w 0x15e42f049b38b42 0xb2c110877c936b 0x1bbc3ab870e936f 0x26e614782728ddf)))))) (q (q (q (q (q (w 0x196a4ddc2c31341 0x1c2c319c0510c66 0x7400c84028cb7 0xef61de89908e17) (w 0x2646334874f0cf5 0x178a4dec2990f51 0x1ca436349bf8af2 0x1b1e02882d70cae)) (q (w 0x1bda4e0c9210be5 0x24a420b49c38ec6 0x1bee3a386fa938b 0x26844a4c949082d) (w 0x272616585f6938f 0x1ea44e5c2990bc9 0x12944e487ad0c12 0x18dc3b08759084a))) (q (q (w 0x81435086a50c7e 0x9843be878503c6 0x20c00d801904a6 0x273622a85c90ef2) (w 0x26be00d8019135d 0x15e42f989b10a35 0x18443d687a10b2e 0x13ec4d782990f0a)) (q (w 0x10ec3c483610f3a 0x26ba4d8c01d0036 0x186c3c289cf8532 0x1ea425289b10f32) (w 0x171421284270f1a 0x17243bc80830b8e 0x26c63d2879108aa 0x8144d381e30ef9)))) (q (q (q (w 0x18ec14786a70f02 0x273c37989af0f0a 0x642e287a90e16 0x26c42e3878d0036) (w 0x1de40418791139a 0x27224d7c7a50b92 0x26f417c49b1895e 0x74c0b182110c12)) (q (w 0x26f600d80170f42 0x51c2c6852b0f39 0xb2c4b885f50282 0x1a3436789bd0f5a) (w 0x1a8c31f86350ec2 0x1dd40f182050d42 0x984131877d0f0a 0x1de400d801904a6))) (q (q (w 0x171c3c6468d8b92 0x17143d446a3885e 0x17243bc8761939e 0x1bc42bc890092e3) (w 0x1a8e351897992f2 0x1e1430b87a90f42 0xb0c4db497192e2 0x1ea43d087ad0b66)) (q (w 0x186c30a860f0f0a 0x26bc34689710f32 0x1e942e487790106 0x9843b087848b67) (w 0x17742e487790d1b 0x11744d4497188aa 0x269c3be49a9885a 0x81449f81e30f02))))) (q (q (q (q (w 0x1ea4379863b0d4e 0x642ee85c51352 0x1d843c280830036 0x1de44b887910d1a) (w 0x16ce3d285b30b92 0x18ee3bc85c90f49 0x1a3604184551331 0x1d4a353c42f1329)) (q (w 0x24344b98761929e 0x1e6430787a10f5a 0x54414c879d0d4e 0x88c3c687a90586) (w 0x1e442e385c50442 0x8dc3be87750d1a 0x1a9e11480830456 0x17dc4b8c7610bc1))) (q (q (w 0x109425289738af2 0x1154346877d041e 0x1e42346c2290106 0x1eb43d0868d0d46) (w 0x185c30887990f52 0x18ec35387850c36 0x1e8231dc5b30f4a 0x171421687a912f2)) (q (w 0x105a346c2290bba 0x1a32351c63f0dee 0x16ce3d285b30c76 0x268231dc1b905f9) (w 0x504109468d85a2 0x1752353c52b058a 0x8e42ea46f78466 0x25e617186028efb)))) (q (q (q (w 0x1ccc2ad846b0b85 0x179c3a9863f0e42 0x18fe249891e88d7 0x1c8643d85491005) (w 0x226248fc5490f15 0x150c3fa49958a62 0xd22390c7210a82 0xb9430149998762)) (q (w 0x26be124821e9353 0x5c215cc2bb0571 0x26de12482bb82a2 0x26f619683a50691) (w 0x2d41c283811231 0x5f423984710166 0x1c2439549cd82f2 0x273e02885a50cb2))) (q (q (w 0x188a4e8c5730bc1 0x24043a246238c4a 0x1916322803c8c4b 0x8e40f282850401) (w 0x240614282fa8e8b 0x1424e9c1e30429 0x1d44313491b9236 0x251e4a386ae8c4f)) (q (w 0x15cc2f149d58426 0x2766162821493af 0x179a121c243062d 0x276e1f183fd1356) (w 0x1b4a4eec4af0be5 0xb1c4b5463d8c7a 0x25ae1c984808da7 0xff24efc58d0be5))))))) (q (q (q (q (q (q (w 0x16442f949e187c6 0x279625384da93c7 0xfea4f3c3e307f5 0x27144f049e9867a) (w 0x105c49483fa938b 0xd4e1f18353067a 0x24a637c87570e69 0xff24f5c0930159)) (q (w 0x1d1c38e495d92ba 0x1abe3a386ae8e3b 0xb2c4e482130ece 0x27be1ea84da93db) (w 0xbcc26f49f18876 0x27d60f1820093e7 0x2b24fbc1330401 0x25d438749f984a6))) (q (q (w 0x27f626f85e513f7 0x17844ffc7610be5 0x280e3b085e49403 0x802502c5b10ac9) (w 0x1794099875f0d52 0x18d43aa89ca940f 0x1792504c7430c6b 0x1a944fb4a0b851e)) (q (w 0x31c4b546378c6e 0x15c42f04a0d801e 0x1c4e38a8712941f 0x137a508c60d12f1) (w 0x1954028499b9336 0x85449882128cab 0x284e4a485f29263 0x80a50ac2c70be9)))) (q (q (q (w 0x1cba379c6f312aa 0x53c295472f8e62 0x27be21a89ee92ab 0x1aca50bc25d061d) (w 0x1abc10a46b38daa 0x24c2124a198eb2 0x111e22389089437 0x78c4e5822b1431)) (q (w 0x287613187209433 0x17fa38dc7470e35 0x28863078a1f8b52 0xfea378c7470de1) (w 0xcf4511c5e11356 0x1d642f34a258af2 0x28a60f28200944f 0x21c32b87290cdd))) (q (q (w 0x24a420b466f80a2 0xcb41c949298b86 0x19463a786509457 0x28b627d84fd117d) (w 0x209a517c53510e1 0x180a518c1e503c6 0xf944f44a3385da 0x212451ac43b13d3)) (q (w 0x28de42288431096 0xdbe1b7836d09b5 0x84a39ac7350b85 0x28ee0f58a39858a) (w 0xa244324a3d8462 0x23c1104a3f909e 0x279a170c2e11483 0xc0c10f4a43885e))))) (q (q (q (q (w 0xeec20b43038612 0x12a522c4ad09c6 0xbe2523c4990936 0x22f442581d3058e) (w 0x137a524c7fd116e 0x1d6438885e501a6 0x29360a982269497 0x17d4527c2c71051)) (q (w 0xb441394a51921e 0x5444d74a5383d6 0x295e0a8821e94ab 0x162236dc74f0db5) (w 0x24722c3c5870092 0x366140827901b2 0x22322c4c3eb1109 0x186c2ee4a598af2))) (q (q (w 0x2976298888c94b7 0x11442ee4a5f9112 0x298e1ed84f294c3 0xd8422880f70845) (w 0x299e228842694cb 0x9e2534c58d0c0d 0x48c09e81ab033e 0xc40b981710b92)) (q (w 0x1d5c3aa85e294d7 0x29be018837a94db 0x2b2535c78f14d5 0x9e2538c03108ca) (w 0xc40524a73824e 0x29de092813c94eb 0x1ae03580d70101 0x84a06bc4650bb9)))) (q (q (q (w 0x120dac1b7036a 0x11542ee46278c4e 0x29ee3b08a0e94f3 0x25d437c4a7d93c6) (w 0x2a062b885e294ff 0x26fa541c0c10025 0x105a542c7570eaa 0x2a2625a8a8787d6)) (q (w 0x193601e87090c99 0x84a541ca8304f5 0x1792545c1c50386 0x130c3014a8d8542) (w 0x19463288050951f 0x9ea548c3eb1105 0x14fc4474a9381e6 0x9ea54bc611152b))) (q (q (w 0x15044374a9981ce 0x97c54c830e9537 0x29b43a14a99952a 0x223c535886e94db) (w 0x14fc54c83090a82 0x2a6c1af8a8294d7 0x1e3c295852914e6 0x2a5c44985971112)) (q (w 0x22342c68a6b0616 0x2a5412f80d694d7 0x2a6c5358a73911a 0xd845334a6b911a) (w 0x1d5c3914a6594ca 0x299e29f888c8e47 0x1d1c3524a83911e 0x223254bc2010d4b)))))) (q (q (q (q (q (w 0x2ba54cc86f0a82 0x26d44464a9d8062 0x2a7e3b287570eaa 0x297c532888313ba) (w 0x22444498a6b110e 0x29ae30886170c36 0x2a863ac898b0ba9 0x29ae5398a6b1505)) (q (w 0x1c9a536ca6d0ba9 0x29ac54c47278e62 0x1d5c3aa85e094d7 0x220c4b889a08eab) (w 0x15e454d82c314ca 0x223430b889114be 0x221c53582df1126 0x29ae4468a950c36))) (q (q (w 0x2a6a539c4630bb9 0x29ac2ee888d08ca 0x2b2535c25d1506 0x1241604a838062) (w 0x2a6e07184a3152b 0x26f2551c19d03c1 0xe9451549bd804a 0x1ae010806a9457)) (q (w 0xd2a09ec0230279 0x941a3434b804a 0xd260128348868f 0x24f209fc023027d) (w 0x84040493d8326 0x266601289988103 0x1d253bc19f14ed 0x1641ec40758032)))) (q (q (q (w 0x5e00b802e87b3 0xd02017c05907ad 0xb41ad4341803a 0xd66016835886b7) (w 0x21a0a6c02b0299 0x15c0ea40878052 0x1de00c807683ab 0x402081c0550205)) (q (w 0x15c0eb410180aa 0x76602b81d883af 0x1df2044c0290111 0x92c17043d7886e) (w 0x1df61318a7085c3 0x22e2538c26301ad 0xac0a448f191e2 0x18ae31580048293))) (q (q (w 0x12316c62d0009 0x18c4002462f8c5e 0x18c6325803c800b 0xf2324c6490079) (w 0x195c028403d8c9e 0x14632c80508c97 0x19a327c65d00cd 0x1a1409040678cbe)) (q (w 0x66e34c819a8243 0xca20e3c69b038d 0x1ce42e143298dae 0x196639985c28caf) (w 0x170a32ec7370b85 0x1cf42e1465f8e76 0x71e39881c68b87 0x1bf2194c7310651))))) (q (q (q (q (w 0x1c5438346858e2a 0x1a6e36a86be8d33 0x1c02033c6d500cd 0x1d8c32746bf8ec6) (w 0x4863b181208c9f 0x1aea32cc7630cb1 0x1d5c38146bb8eae 0x1b5e3ab87348dab)) (q (w 0x19a232ec7470cb9 0x1d3c36246698e9e 0x198e3a886628d8b 0x1b82348c7510d21) (w 0x1cfc32146e18ea2 0x199639f86648c87 0x18aa336c73f0cd9 0x1ca4371462b8e7e))) (q (q (w 0x18b6394862c8dc7 0x192a318c7290c61 0x1c24340464b8e52 0x18be384862e8d03) (w 0x19c2028c70900a1 0x1b2c34146718d96 0x1636580048d07 0x5a01ec6cb0079)) (q (w 0x29da00bc053004e 0x1e5c00940278046 0x1b2e3c1801280a7 0x4a37ec7770025) (w 0x1e2c00947018f3e 0x1c1e3d380128e07 0x4a384c7ab0025 0x1e4c00947158f1e)))) (q (q (q (w 0x1cc63d180128e53 0x276a1a9c43106a5 0x1aac17c4733885e 0x8c40a382130d57) (w 0x15aa39ac1eb058a 0xbe239bc5650346 0x27da39cc2c50462 0x24fa39dc1e5046e)) (q (w 0x1cdc2c5473d8266 0x6742b3473f8aca 0x8823a3c1df0352 0xb442fb474f812a) (w 0x15e42b988c88ea3 0x20e44f188368eaf 0x15cc46747638ea2 0x17dc3a88a4e8f2f))) (q (q (w 0xb1c16888288f47 0x214c3a888d88f57 0x151c40449db9076 0xf4c1e7891a93ef) (w 0x1ff421b87f8949f 0x36253bc5d50a8e 0x150c4334aa5830e 0x7ac1094aa78fe6)) (q (w 0x228c25388b09553 0x12bc44a4aab917a 0x12d444b4aad8956 0x2aae5558aad114a) (w 0x1fba39dc2850e75 0x202a556c7ed045e 0x2ab655682350476 0x2abe3f9823b101d)))))))) (q (q (q (q (q (q (q (w 0x2abc11e82390fd9 0x240c3318074955f 0x2ace28089049563 0x151c55ac53f1005) (w 0x2ae633a8902956f 0x25fe163897f0e75 0x11cc1fe86f10e09 0x19fc08080cb01a2)) (q (w 0x136c26f83bd0c96 0xf1c4824abb87ca 0x13fc280847300be 0x197436a83fd082e) (w 0x1c4438786f10df6 0x17dc2f982d31576 0x2aee4bf81e507ca 0x188c55ec67b0201))) (q (q (w 0x11cc26f805f019a 0x1c4c1fe84ff0a02 0x1dac378865d0daa 0x25fc55d87670eca) (w 0x227c41083e503ca 0x1f243f388ad10a6 0x223c3d288b9100a 0x246255dc8dd156e)) (q (w 0x27dc46c4abf8516 0x2ace27f8ab293ef 0x2aee4fb8aab1575 0x2b0645985a91169) (w 0x221c44284a71105 0x205c25388149587 0x1fe2563c819158b 0x13ec36b4ac98a8e)))) (q (q (q (w 0x2b362a387ec9597 0x2aea567c4fb1111 0xcfc1fd4abb8c06 0xa2c311864515a3) (w 0x13fc280807300e2 0x263c36b82051452 0x22ba569c1e512a6 0x17144504ad58b8a)) (q (w 0xd6c00286de95af 0x2b6e01683c115b3 0x4041c486e30cfd 0x136c26f83b90dc7) (w 0x2b6c20b89c30e1a 0xcf419f807300e2 0x13ec27f850109fa 0xfec4f0873b08e2))) (q (q (w 0x263c36a86d7128a 0x2b761f281e512a6 0x40456fc6310cfd 0x2cc1cb828b15c3) (w 0x11cc238873b1452 0x19742e187050d52 0x16409983e503ca 0xcf40388ad895c7)) (q (w 0x13ec01683fb13c2 0x2afa56cc50109fe 0x28a405980b5072e 0x1afc354847308e2) (w 0x140456c86ed0dea 0x4cc1f28ae309fe 0x2afe02c83bb005a 0x2d40808991010d))))) (q (q (q (q (w 0x2b6432e49918166 0x264423987050de2 0x16cc55f822d046e 0x106c26d84df0776) (w 0x2b7437c870f082e 0x22ea55fc3e503ca 0x2b5c55f8add8b8a 0x1d92571caab0ba6)) (q (w 0x2b9e3a88ae58dae 0x2b5c574c42f15b9 0x201a571cae315d7 0x2b545718aed8b8a) (w 0x19b6336865495c7 0xd6a577c2d30cdd 0x17144484af18a0e 0x2b6a571cae315e7))) (q (q (w 0x2b6a57ac4fb0a02 0x2bd436b81f10a6e 0x2be62e2882295ef 0xce41ad4ae395c6) (w 0xf9451b83fb06d6 0x2da57dc8451092 0xf6257ec0630196 0x2bec1b5833f0b2e)) (q (w 0x1c143788a3707f6 0x1bac33c8afd08e6 0x714319864b0dbe 0x137c2fb85f30776) (w 0x1d9420b841b09b6 0x1f543db86f90e1e 0x212c217884907ca 0x18ac33b4afb908a)))) (q (q (q (w 0x2bd436b80b703ce 0x2ae405b4afd882e 0x17dc2f983c3038a 0x1c457e86850ed6) (w 0x11c41b5833900e6 0x28dc1fd89e108e6 0x10bc57d89530daa 0x2034424884707ca)) (q (w 0x215c3c087b70faa 0x2aac571884b108a 0x2b6255ccabb0c06 0x251420b84710782) (w 0x1bc437d865d0daa 0x7941f187670eca 0x22f455f88089577 0x2aee2e98abb0bee))) (q (q (w 0xcf419c805d15ed 0x278420b841b08e2 0x1bc437d86d507f6 0x1de42fb87670eca) (w 0xf8c55d88250fda 0x2aac56b8ad515d2 0x1c457e4abb95e6 0x11c41b5833900e6)) (q (w 0x28dc52189e108e6 0x1d9c4a986d50df6 0x10bc2fb8afb07ca 0x1edc4068849108e) (w 0x212c42288570f02 0x151c45c48499556 0x22b2571c7fd146f 0x1b5a574c7fb0a8e)))))) (q (q (q (q (q (w 0x2bd43f68afb83ca 0x2b2444f4af795ee 0xc8419e8af69593 0xff423883fb00ba) (w 0x223a4a2c6d5128a 0x2bf63fb8af78a8e 0xfac20b841b128a 0x1bc437d8ae91592)) (q (w 0x27dc2fb87670eca 0x2aac4248abb11ba 0x13ec27e8ac09093 0x1ffc2d48800928b) (w 0x2bb24fbc4fb09fa 0x1d255dc5d3157e 0x2be2560c6230cc2 0x2b5c56a8add1576))) (q (q (w 0x22242d4888a9577 0x2bca564c4fb09fa 0x74c39a4abb9576 0x2aec5758af28e6b) (w 0x1b5c4a285fe9577 0x8ec0f285d50e86 0x25163fe88b91032 0x2afa574c5470ffd)) (q (w 0x27dc2ff4abf8a8e 0x8bc4c849f7957e 0xf5c53b841b08e6 0x1d04342869909be) (w 0x27dc32c865f0e1a 0x7941f18abf100a 0x1754569874293ef 0x2bae099823b157f)))) (q (q (q (w 0x1f043ef87fb115a 0xf8c4fb87958f2a 0x2bce2a3882093ef 0x25144fb8af98fda) (w 0xf9455f49f787c6 0x225440a823b0266 0x1fe43c887dd0f7e 0x17fa4fbc9f7113e)) (q (w 0x17543a186d71592 0x223c1f581e50476 0x1fdc44288831026 0x27de55d88dd13ee) (w 0x2b5c56e84a715a9 0x1f743df8aea9577 0x129c44f87f90f22 0x1e523c8c3e5128a))) (q (q (w 0x2b1c3c8889507c6 0x27dc5618abb11ba 0x17142a388528f23 0x21243c887f110aa) (w 0x138a3c8cab90586 0x402271c05900aa 0x19fc23984df0166 0xb4c2f983c70c96)) (q (w 0x19223cac4e3005a 0x150c40f48498cca 0x13f436b49458fda 0x105c3ca85f693ef) (w 0x1b544e1894f0e26 0x1e563a187410e96 0x14a253bc23b14ed 0x25fc3ca4ab9869a))))) (q (q (q (q (w 0x236c1f5843714ee 0x208c46b88a1100e 0x171c2e588af1176 0x134413387911556) (w 0x1e463b285f289a3 0x140c2ce87958dae 0x2aee168821494ef 0x2e403b86650ced)) (q (w 0xbec065866580be 0x21ba55fc20304e6 0x21d2561c42f086a 0x2b0e56188870862) (w 0x1af438289cd04e1 0x1a8e3518740958f 0x21e2564c6ef07f5 0x80256ac8c907aa))) (q (q (w 0x2bfe1458aeb8262 0x1752580c0930441 0x3dc4a14b038476 0xf4426d4b05888e) (w 0x2c261e584da960f 0x286a585c10109c9 0x1f1448d4b0d8892 0x150c4684b0f8fc6)) (q (w 0x151c2e388d69623 0x172c4034b138b96 0xfcc3154b139626 0x2c5e280862a962b) (w 0x171458ccab51009 0xee41c44b1b900e 0x1b9408084e1072e 0x140431380050cfa)))) (q (q (q (w 0x2d4193897f09fa 0x1623984710166 0x22b41f284ab0cba 0x171444787a50f92) (w 0x1d943b586d50e26 0x8824bfc1e50ece 0x276c43480930496 0xb1c16182670b8a)) (q (w 0x171445649db8bee 0x2c7e29888aa963b 0x2c724b7c96f0e75 0x25fe4bf89db0956) (w 0x197436a87130009 0x7943b387650ed6 0x12ac1f287a90f96 0x21ac1268b00800b))) (q (q (w 0x1d4416182c7107a 0x235c25580050bee 0x164bf8891115e 0x2bfa4bfc5471635) (w 0x25fc00249db83ca 0x1658984d11636 0x1d0c268c13315a5 0x236411d843d0baa)) (q (w 0x224c45883e50b8a 0x1f343f5880911b6 0x1658980050f5a 0x25fe4598597116d) (w 0x2b72569c69b0ed9 0x143fe8a37000a 0x208c2e28af2800b 0x160028a378fda))))))) (q (q (q (q (q (q (w 0x194a56ec5431119 0x2b743fb4653837e 0xb1c1428abe95bb 0x1aec3b386a503ca) (w 0x2afe3b6863d0eca 0x1714579c5c71121 0x2c4e08084e095ff 0x235a57ec5cb15f9)) (q (w 0x17c05c4b1b8a8e 0x19d4348818104ea 0x2c6e58d8806963b 0x2c8610180cd04e5) (w 0x2bf657f8afd1635 0xa3457fc0730405 0xf8c20d4b1b83ca 0xf9c284865c9647))) (q (q (w 0x2e44a08180964b 0x2c9e2cb88629283 0x602594c42f13c1 0x10f42ea4b2b964a) (w 0xef61de84da965b 0x137c080867b0ca2 0x2cc650d883a965f 0x854545866d0111)) (q (w 0xf9c19b83fa8cdb 0xfa4038895c866f 0x191419b862b1667 0x1d0c4a986510caa) (w 0x11ea59ac43d0baa 0x13f44654b378162 0x19dc32180169673 0x58c13b80b90aa2)))) (q (q (q (w 0x15460dc81bf0386 0x45c00b81d902c5 0x139413b83d107a6 0x191433a81010172) (w 0x240c320867b0d3a 0x12c42a88b350ca2 0x18e435d85f50bee 0x1c4c3a0894f0e92)) (q (w 0x276c58d894b0e96 0x1d0c4c7820500e2 0x7660f2843d0baa 0x2c421e8c43d165d) (w 0x190e58c85518a8e 0x2c0446e469d8b8a 0xd842134b1187ea 0x15143fa4b3b88a6))) (q (q (w 0x1fe4049842508a6 0x2cea59ec4a5095e 0x150c46a4b3f8126 0x1bce37989e09683) (w 0x2d0e43682c5107d 0x4825a2c3e31145 0x24c59a82250282 0xf4441e84b10496)) (q (w 0xb0c16882d304d2 0x1fa43e581e503b2 0x1c4c3a0894f0f52 0x263c4ed8b1b0e96) (w 0xbbc21e85d50e86 0x4861f188a10b7a 0x58c1fd833b002d 0x1b5c188811b0392))))) (q (q (q (q (w 0x254c0f282830242 0x92c16187490c72 0x190459a82d1107a 0xf4425886510c8a) (w 0x253c3a587131636 0x4cc0ec82d30e82 0x263c4ed82ef0f96 0x1fa421e85d50e86)) (q (w 0x263c0998a290f52 0x5e21e85d50e86 0x5c43581330e89 0x10f42ea8743131e) (w 0x4862688764802f 0xb0c1688b011079 0x76653c88a082c7 0x5c46b826107c6))) (q (q (w 0x106a134c469100e 0x10bc04184d10df2 0x20f44508221095e 0x1f2c16182d102c6) (w 0x29e20b1c7a90fd2 0x4844d043d184c2 0x20c4b44121885e 0x1ab43b282150bee)) (q (w 0x58c09081d889a3 0x1ea43f487cb04d2 0x201c00b88d704c2 0x24c41e412188d2) (w 0x129422a842509a2 0x253c4d085f71142 0xb1c39d86a1131e 0x5c46b812110d6)))) (q (q (q (w 0x5e40381e508d2 0x8dc41e82e110d5 0x5e4038017045a 0x189a090c1270311) (w 0x236a0b1c3e707d2 0x1457e869d002e 0x22dc2c888b4800b 0x1ff42a188b6802f)) (q (w 0x12bc5914005800a 0x9a6280862883b3 0x189a1f3c3610855 0x207a19bc645066e) (w 0x165c40d46298b22 0x1451b4639903e 0x194419b8902800b 0xef625883bc866f))) (q (q (w 0x92c5884337866e 0x1f9c41d833710d2 0x4b40388b2d0f92 0x2c6c4ed894b0406) (w 0xb0c0f2828f1452 0x1bc416382d305a2 0x253c3ac898b0d4a 0x282c3ae87130ea6)) (q (w 0x12bc580889e8c83 0x324080469d8586 0x19440d3867b057e 0x3f41df8313062a) (w 0x69e26f85f309b6 0x21a441d8b110d3a 0x8a411d87c90fce 0x1d744a787130c82)))))) (q (q (q (q (q (w 0x177c1338a0b0ea6 0xb1c16982d10586 0x1a764ba8a0a8c83 0x2cfc459494b8e86) (w 0x23c421f853d10ea 0x22e411d894b0baa 0xb441fa86411066 0x23c658087f88c83)) (q (w 0x175411481a7095e 0x1d744c5894f0e26 0x10f450587590ea6 0x1ec440287ef0fe6) (w 0x99c32087fd0f9e 0xb4c16882c30bbe 0x1f7419b4641858e 0x1a9439e49698f7e))) (q (q (w 0x2bf65058759146f 0x2c4653c80d710e1 0x106c271802915dd 0x1c458884af07c6) (w 0x7940998549040e 0x1d6437d86a505a2 0x253c3ae8713077a 0x8a4505828f0ea6)) (q (w 0x10b42ee4b1195fa 0x2bf41148b11168f 0x4bc09a83369623 0xf443fc4b49929e) (w 0x1c45a48b4b885e 0x7945148b1b0406 0x1ec43ba87cf05a6 0x9025a4c2c70fe6)))) (q (q (q (w 0xef4120c6510d6a 0x2d2c3d887cf0ba6 0x1c4c58887f31692 0x1d7437886a5129e) (w 0xa3c50587590ea6 0x1ad616382d305a2 0x252625c89491365 0x260a588c3c7082d)) (q (w 0x35c43a49838972 0x2184419824d0a92 0xb1c32086b50ffa 0xcda320c00505a2) (w 0x1f243f3812d00e2 0x28a458d89db0406 0x1a940f2828f165a 0x1c4c3a9894f1316))) (q (q (w 0x1d64378870b0eba 0x1c41fe43379416 0x4b40b146b587d2 0x1cc5a4c20707fa) (w 0x19d435a8b4b8172 0x8ec3e487e71206 0x794147870b066e 0x282c3ac86a50de2)) (q (w 0x80c03880b8866f 0x2cc25a6c1e51636 0x240c33a8b4d045a 0x237421e87c90fce) (w 0x11a41478337085a 0x282c3ac86a507ea 0x2cb459e8aac866f 0x1d644c58337100a))))) (q (q (q (q (w 0xcde25884a51416 0x2c9404987b50c55 0x11540c084d1084a 0x19dc33c89690d2a) (w 0x2c6c4ed8b4d025a 0x1a9423481e51452 0x12942fa81bf1342 0x25a637886b50bee)) (q (w 0x2c6e3dc83d10f7d 0x2d2a598c4551435 0x1f7432589030cf2 0x1ad42348b1b1662) (w 0x2cf603982069637 0x19e405c8b4b8266 0x2c6c3da87d30c96 0x8b411b86b508d2))) (q (q (w 0x268435281e512d2 0x12c425285f5037e 0x58a4b4c6f10bee 0x1cc10383fd0226) (w 0x192c48186790172 0x1ad44b487cf0f62 0x1bc44ba84690e16 0x1d7438987590d4a)) (q (w 0x1ae413881bf04e6 0x12c42fa828f03ca 0x282c3a9894f0bee 0x1a542ab818092d3) (w 0x4b41fb86790cba 0x28a44ed8203169a 0x1a560df86a503ca 0x177258dcb3110b9)))) (q (q (q (w 0xa3c34a8b4f8452 0x1a56216875908d2 0x192c33c8b4f1699 0x10b434a87cf0f62) (w 0x6fc258833712d2 0x9cc13885f50bee 0x1d4c35286b9129e 0x7941478a0b0eb2)) (q (w 0x2d34139433788d2 0x1d643a986a50d72 0x192c33c8a0b03ca 0x19cc3224695851e) (w 0x2d3634e876492d3 0x81a34ac695130a 0x4c405c8b4f80e2 0x47c2ab81810072))) (q (q (w 0x197435c827304e2 0x7943ac87530d4a 0x19e434b8a0b0aaf 0x17d44c2864b00a2) (w 0x2d343e187e1051e 0x21841e8889707c6 0x1f0c2348695046e 0x1a5657187fd0fc2)) (q (w 0x22da571cb4d0be9 0x1a5634a8ae30b36 0x17da51bca370ecd 0xcdc34a4ae3969a) (w 0x291219bc0050c82 0x1b2434080510202 0x2c5c33b42d985b2 0xb640de82750172))))))))) (q (q (q (q (q (q (q (q (w 0xc7c35a83e303ca 0x10bc4f080731486 0x18ac33b80b885b3 0xb641398271023e) (w 0x1ad432e831f00e6 0x10bc1f18a4313c2 0x236443683d11146 0x2bf4116823b046e)) (q (w 0x1bc437d86b90e26 0x282c3ac87530eba 0x1eb43e687eb1012 0x141478337117a) (w 0x106a16cc46903ca 0x220a19bc3ef00c6 0x1ef2320c82d1662 0x14242ad46818b8e))) (q (q (w 0x191c58e837f0aea 0x17c432a89030c56 0xb4c0f2828f0962 0x12bc586889e86ff) (w 0x4c41034695894a 0x253c38981a68263 0x1b2650587530eba 0x20ea58bc133040d)) (q (w 0xb1c168886905c2 0x2c760028afd0476 0x2d4632383bd1205 0x2d4e02e83ef0835) (w 0xb0c2ef82670d91 0x1f6c34086c985a6 0x2d1c25782c710b6 0xb1c42d83d11106)))) (q (q (q (w 0x2c742e38afd0452 0x1752340c2d9000a 0x10dc4784b1d9296 0x1fcc1258b1d11e3) (w 0x1fbc16382c3163b 0x2c343fc4b5585a2 0x1b22586c4a5095e 0xb1c3f987b10f9e)) (q (w 0x1fdc16887ef161a 0xb0c5aa822911e2 0x137a364c2d10fde 0x20125aac75d0e26) (w 0x1fdc3648b578b8e 0x1a0616c80050d02 0xf442fb8abf10b5 0x11a43208883094a))) (q (q (w 0x1b2651b89a1041a 0x220c4ba845509a1 0x2b8c0f284af1416 0x1a9435c8b20946f) (w 0x2afe54687590ea6 0x1b263648a371059 0xf444418b4d1341 0x2bdc364823710b6)) (q (w 0x80c33282728d93 0x1d643a986a50d72 0x11a40f2828f1416 0x7941478abe8ccb) (w 0x20ea332c665157f 0x2b8c34ac5c70d2a 0x1b24332822d0476 0x17d402f86528ccb))))) (q (q (q (q (w 0x253c101827304e2 0x1d643a986a50d72 0x79414784b11416 0x2b8c55f87b10f9e) (w 0x2d5c5868aac8ca7 0x19943fb865315c6 0xb6423480050d02 0x151c2e388b88ca7)) (q (w 0xb6432987fd110e 0x199625689028ca7 0x151c46c85c71125 0xb6616c86531012) (w 0x2362329c0630171 0x2412340c23b0b8e 0x17da364c3c3064e 0x12ac5714abf8ec2))) (q (q (w 0x19440688abc95ef 0x2af627183bd09be 0x221a586cafd0009 0x2c743fe4b218b8e) (w 0x11c408a86c8963b 0x1b261f280710cba 0x201436485c70fed 0x28a410185f3163a)) (q (w 0x1fbc35286bf129e 0xb4c16387590ea6 0x2bdc50582c305a2 0x1dd43d887fb0956) (w 0xa3c58687fd0f9e 0x1b2616c81e5000a 0xe24080839709c1 0x18cc32586e50cfe)))) (q (q (q (w 0xf0c2aa83270166 0x1c4c23884730be6 0x1d7432e86bf129e 0x12ac50587590ea6) (w 0x22b43e487e707ca 0x2c3616981e5111e 0x2c762528b311555 0x69c2178b011129)) (q (w 0x2214418885f163a 0x1b8a5acc7c10fbe 0xfec26f84db073a 0xc9c0598b470dc7) (w 0x11c423983c30aaa 0x1bc40f283e50cba 0x2d1c0d34b5b8956 0x2d6c3ed87bd10b6))) (q (q (w 0x1c4c5ac84ab0be6 0x1d4c3ae86bf129e 0x177c5868a0b0eb2 0x2c3616982c304ce) (w 0x189c36e8af1083d 0x2d4481865515de 0x11c423983c3064e 0x227c1f584350cba)) (q (w 0x1c4c2f981a71602 0x1d7437d86bf129e 0x21a450587590ea6 0x1e943e487e71076) (w 0x79413385df115a 0x2c3434a82d30586 0x8b411d800505b2 0x171c3648229046e)))))) (q (q (q (q (q (w 0x8a416c8005161a 0x1b2411b823b045a 0xf0c05a8ab28d2b 0x253c23884730be6) (w 0x1d643a9865d0d7e 0x2c7444383e51416 0x229441988b90b8e 0x1a543e187990fc2)) (q (w 0xb640f2800505a6 0x1a56364823b045a 0x22b4559cb1d15c5 0x22e2578caf71062) (w 0x1a5457888331566 0xb64002822d0476 0x10f412046958d92 0xf9423881a70786))) (q (q (w 0x90625585f30452 0x1f3c11488f1034d 0x1ff43fd84ab0f62 0x9043fb8b570fe6) (w 0x1fcc35f894f0e26 0xb1c3a9875d0fde 0x282c16182d105a6 0x1f3c3d887fb15ee)) (q (w 0x177c36486950ffa 0x90616c8267000a 0x19ec371850b0c45 0x137c26d81010772) (w 0x2c0445143b9864e 0x2cc05a83b9085e 0x236458e847108e6 0x8ec11b865d107e)))) (q (q (q (w 0x2bf41f28229045a 0x1f343d688bd03ca 0x1afc3ac86f11162 0x282c3ae87130ea6) (w 0x1a0457e88088d2b 0xb0c34a86819126 0x2d1c1dc46959012 0x20fc46c8b1d08e2)) (q (w 0x8b411d82370cba 0x79457e83e50452 0x22c43e687ad117a 0x1d4c35f87590de2) (w 0x1a04505875d0e26 0x1a5413980b3016a 0x22c450587530d72 0x79416c82411012))) (q (q (w 0x191a120c005051e 0x1de416989030afe 0x206a16cc7d10f66 0x204448185a3133e) (w 0x1de42bf85490c8e 0x20542c687d10f66 0xa4c16c89a10bea 0x17942f083bd0522)) (q (w 0x1d2c4ba894f0e26 0x2cb421e87430e82 0xf1c57742d99032 0x106c20b89dd16a6) (w 0x1bc437d894f13c2 0xf8c26f87110e1a 0xf4440a84af085e 0x203c16887d10f66))))) (q (q (q (q (w 0xa0c18980fd058e 0x202c12682c30bca 0xee6163880f05a2 0x2054257842f034d) (w 0x9343e887b307a2 0x1d744a78713101e 0x202c0d3c3b90ea6 0xb0c16882d3058e)) (q (w 0x203a1dcc5df04ce 0x2b821e8c68f07a2 0x1a0652184df0742 0x1d9c3b586f10e26) (w 0xf4440a84af1342 0x17841dc87d10ef2 0x179414982910d1e 0x1a3c4078261168e))) (q (q (w 0x20643f682d91042 0x202c0f584d087a3 0x20542528b3108aa 0x25d44a789a10bee) (w 0x20841dc83d10ea6 0xb6640c87ed05b2 0xb0c16982c7034d 0x2cc20d3c5df04ce)) (q (w 0x26842fb8815094a 0x15fc32386b68773 0x1a3c1488293047e 0x1d944ba85e50bc2) (w 0x1de410681a70772 0x20520d3c8210fa2 0x208411489a114f2 0x2b340d3880b05a2)))) (q (q (q (w 0x1a0211fc2d91032 0x29e440a84af085e 0x17942f082910526 0x1dac37889750e26) (w 0x8c411f87670eca 0x1de43f681a71016 0xb6411488190fa2 0x178a0d3cacd1042)) (q (w 0xe7c48d423f8b02 0x178426d83bd0522 0xb662fb82d30bca 0x2aea1cfc24115f1) (w 0x171c1cf43b983d6 0x1441281a71026 0xb4c48140058482 0x9065278b0a834f))) (q (q (w 0x6021cfc1750acd 0x286c41943d18d22 0x192c33f468185a2 0x293c58946958202) (w 0x1b26079847e8d6f 0xc02e835b083d 0x2cc23946e380ee 0x4041e98ade8167)) (q (w 0x2cb2478c4df09b6 0x1b2423c494b9296 0x293e2e386428d93 0x4c60f2828b0261) (w 0x1972145c2c70bed 0x11444844ab389f6 0xc96192835a9577 0x27e6049845513f1))))))) (q (q (q (q (q (q (w 0x105a566c5311189 0xd342178adf87c6 0x17142a188d295df 0x2bb63218aed0c86) (w 0x602578c5371181 0x32c1038275025a 0x32e01c81e501a2 0x2be650589fb09b5)) (q (w 0x2bf602c805509c1 0x2c2e00c801b040d 0x105a586c97509a1 0x16d42704b1387da) (w 0x1a4433f86b70196 0x278c2cc81a70c96 0x2c2c16382d3111a 0x1382065c5f303ca))) (q (q (w 0x19f40d38101077e 0x1c41fb865d04d2 0xb4c5978133040e 0xa3c3528b0b058e) (w 0x32c5a585f303ca 0xa3c3ac86a50d72 0x2bf43a9894f03ca 0x32e505875d0e26)) (q (w 0xf5444183ef0dc5 0x1b7c2708b0100ee 0x69c31986950cc6 0x20b444685990b2e) (w 0xb1c16982d10586 0x227459f88c0877f 0x16642d0883910f6 0x13842da83d88b43)))) (q (q (q (w 0x168431986950dd6 0x2af41df842f0876 0x32c01c803b0262 0x1a9416382d305a2) (w 0x253c2f987590df6 0x1d743898afd0ea6 0x150c3e340399416 0x80a01cc2610072)) (q (w 0x2cc444e403b91fe 0xfdc32e40cb9072 0xb1c1bf8241023e 0x1d74389875b0e4e) (w 0x19fc3ac86a51616 0x2e413a82d30c96 0x69c33a84ab00e2 0x1ae414780730962))) (q (q (w 0x4c60f28a0b0ea6 0x135432e831f07f5 0x5dc2dd81630c56 0x9d4098857d039e) (w 0x2c5c03880730172 0xb4c0d386550cea 0x1cbc37885f10962 0x2c2c3a986b90eb6)) (q (w 0xa3c50587590d4a 0x12ac25780cb03ca 0x1f72065c2d1094a 0x1efa098c7d31662) (w 0x4c406587b51662 0xe425284af0c82 0x2c0442e403985a2 0x2c6a065c253085e))))) (q (q (q (q (w 0x2d2455e84a5095e 0x1c4c06583bd034e 0x1d7437886a5129e 0x1ee450587590ea6) (w 0x216c3d587850fae 0xb0c16982c70072 0x282a01cc28f03ca 0x8b451b40cb91fe)) (q (w 0x2b8c25784a50c82 0x2e40968b3c82ef 0x19e42ab83e902c6 0x14432589030d2e) (w 0x9cc3ac86a51616 0x1d4c35c8271037e 0x2cc43da416383ca 0xa401587bf0436))) (q (q (w 0x115411684d0839f 0x73c0b187dd0262 0x25d4357894f0bea 0x5dc50587590ea6) (w 0x2b8c25284b1095e 0xe457b828f03ca 0xe65768643149e 0x4c61478a850ec9)) (q (w 0x14a20bbc9750d59 0x1ffc4cf87f915de 0x27c42c685970fea 0x2cc43fc41cf8be6) (w 0x200c0e784a5095e 0x2e20e7c2d10fde 0x128c21d80c90d6a 0x11ec24087f5074e)))) (q (q (q (w 0x1fdc2cb87ff133e 0x200c3fd858d0162 0x12943fc89030cea 0x26844c285f5037e) (w 0x2bdc13982710bee 0x1ae44a78713039e 0x1d4c3ae86f10df6 0x293c3fb8a0b0eb2)) (q (w 0xa3c01c87cf0f62 0x190c0f28aed0bbe 0x240c2c883d08073 0x26142fa812d037e) (w 0x253c4ed8a2904e2 0x1b3c36686a50d76 0xa1411b8a490da2 0x185c43088b7058e))) (q (q (w 0x1f843e181e504ce 0x1bc05540c98ffa 0x90614789be839f 0xdfe0998b4f04d1) (w 0xf461f183bf8cba 0xfde44387990f86 0x69c1fb8b01112d 0x1d4c4a785f30b32)) (q (w 0x79406582410eb2 0xa3c3fe87e10f86 0xb0c00280c91176 0xe432182d11066) (w 0x2cc425c889687ef 0x7941e844d5894a 0x1f8444381a7051e 0x1a020d3c7c30f32)))))) (q (q (q (q (q (w 0x69c44b43d188aa 0x1d6426a83d10d4a 0x293c1fb84a51416 0x1ff41688833049a) (w 0x32430f88b71176 0x69e00286430072 0x240c0b183e5077d 0x166c12087590d4a)) (q (w 0x221c09889850bea 0x79445b81a70b8e 0x1ff43f087990f86 0x190c06488bb051e) (w 0x222002c039000a 0x1424315403980ba 0x58e1f283fa8193 0x140d3cb411011))) (q (q (w 0xefe5aa8a0a800b 0xcb619683a5068d 0x206a1e8c5430fd9 0x144a243f78a62) (w 0x13564fd85e0800b 0x178a284c3331485 0x15f614885578afa 0x23422d0c44b1211)) (q (w 0x8dc43446418a8e 0xfac4fb467f8476 0x7941468b3c8d03 0x1ade01e86ea851b) (w 0x1072371c5030dad 0x17d247fc02d0052 0xb4e16989458b36 0x234a4dfc4fd0cb9)))) (q (q (q (w 0x196c25d49f78b8a 0x196e218887e8977 0x186c51bc2610bb9 0x293e08784f49493) (w 0x1d7a542c9590cbd 0x1afc238469b8d36 0x142c4924abd8ea6 0x93452d450b964a)) (q (w 0xb1c41c8867124b 0x223252dc46305a2 0x1a5c5954ae38b8e 0x6fc32a80510c56) (w 0x17d44c2812d00e2 0x24fc10189db04e2 0x1d4c35286b9129e 0xa3c0f28a0b0eb2))) (q (q (w 0x8dc5248866825b 0x1e843e38ae3025a 0x150c52d84630fca 0xdfe1bf8902825b) (w 0x15424b1c9630ea5 0x4b65768005025a 0x15462cc83511425 0x1fcc58c84631249)) (q (w 0x276e16882c70fde 0x44e08981950301 0x81c02f80cd00ed 0x14433386970226) (w 0x1ae413882730c96 0x9043ac87530d4a 0xb4c2fa89850b22 0xa3c0f2869d0eca))))) (q (q (q (q (w 0x2c8a509c7b10f9e 0x9a432e4a5b8866 0xa3403880b907ca 0x19e434b8113040e) (w 0x9cc32580511206 0x1d4c35286b904e2 0x26142c882410eb2 0x284c09882d30bea)) (q (w 0x1dd43e7828f03ca 0x4b440189db0f62 0x11ca089c00515da 0x12dc4d9413187ca) (w 0x12de08780ae851b 0x1a5e0a8825102dd 0x1dd61f6834f0839 0x70610a81c1042d))) (q (q (w 0xff23d8c3c51205 0x1ec24abc20312ae 0x1b5a3d8c02d0c8e 0x8fa4d9c50103ce) (w 0x4bc48b423f853e 0x14040f3865c922f 0x38c1d3804a93b7 0x802509c47b0902)) (q (w 0x14c44634aed8b7e 0x9ec0d0828095df 0x85449386ac95fb 0x231c29b8808924f) (w 0x2c5e29888d49617 0x85458cc6b30b85 0xd541ab89049637 0x2cae0758602963b)))) (q (q (q (w 0x1194131891f0df9 0x2400380a7014a 0x2cbe010801f0016 0x1bf259ec6590ea5) (w 0x28c5974b4183a6 0xce448c409d813a 0x13544f740a3867e 0x2d1e29a8700965f)) (q (w 0x1c0a5a4c5410e61 0xf841bd470386ea 0x2d2e012801f0086 0x1c025a7c4b51391) (w 0x74c39c4b558a62 0x18de31b86d08e73 0x1cc25abc5430df9 0x7840b94b5996aa))) (q (q (w 0x2d6e020801f0046 0x2d7627f85010c45 0x8400f80910155 0x20c07e80a496bf) (w 0x2cae0768b2a96c3 0xfea5b1c5450f15 0x2d964a986d70a26 0x17825b3c5470df9)) (q (w 0x1c1a5b2c97516ca 0xb2c1094b698a8e 0x7c21680a696d7 0x2db607e80830042) (w 0x17d25b7ca090ba9 0x8025b8c2d51516 0x27ba5b9c135052a 0x12fc3014b75894e)))))))) (q (q (q (q (q (q (q (w 0x154625c855096ef 0x7845bcc16d0eed 0x10400f8023028a 0x114c2124b7b8282) (w 0x2dfe06a89e096fb 0x2dfc17d80d113c1 0x2e061ce89e696ff 0x2e0e17e80d305f1)) (q (w 0x137a5c2c43313c1 0xa9413c4b87895e 0x1c29d87029713 0x9400f800b0012) (w 0x2e2e32c87408e07 0x31424085630501 0x18c436082a2971b 0x2e3e29f87308d83))) (q (q (w 0xc741c34b918e0e 0x252e117894a870f 0x12de010801f096d 0x12da524c4631491) (w 0x13ec49444b784c2 0x2e562e587149727 0x2e5e003800b0012 0x17521a7c34f1209)) (q (w 0x1c5c74b998866 0x9ea5c7c00b0012 0x17dc23982c30162 0x14441024b9b8956) (w 0xffc28c8204973b 0x197c2e189590d52 0x155e14f85568a33 0x2d2a5cfc03b0bc5)))) (q (q (q (w 0x1e2a25bc465096e 0x2e3c3d384b71692 0x2d2600480070016 0x1bda3d8c2950f61) (w 0x261425d497792ee 0x189a5a5c5f70977 0x8420647758eea 0x14441004ba1804a)) (q (w 0x272c3ac86a50cba 0x3a40574ba38532 0x3a6010801f0156 0x1dfc0f1822b1745) (w 0x14c1f58b490f0e 0x2e5c3848ba10906 0x2400383f508b2 0x2e3c3834b978016))) (q (q (w 0x2e8e0058009000e 0xb145d2c27b0d95 0x20c077821501ea 0x8ac0058009000e) (w 0x1dfc0f18b490f0e 0x2ea62c885f4974f 0x240611582c51201 0x105a5d5c0fd014d)) (q (w 0xbea1a8c4b906a2 0x2de24c3c5d5130e 0x50400f802302be 0x4443ba415f8392) (w 0x1dd63b880150422 0x1c2257fc29715fd 0xa6417c4bad8b8a 0x2ec625a89ec975f))))) (q (q (q (q (w 0x1abc3688baf1759 0xb240e581450426 0x78c5a487870456 0x3a413186fd0efe) (w 0x240038ba308c6 0x17145d141cb8016 0x12d455f89ca9767 0x2ebe0ae8bae957f)) (q (w 0x1abc31e82010426 0x8ac3b3876d0d4a 0x2ed614c82cb03c6 0x2c944ba890d0b49) (w 0x3f417d86d10d9e 0x2e9c04280a70c4e 0x8400f8015042a 0x17d414c81e30456))) (q (q (w 0x2614028872b1206 0x2d243c382cb176a 0x51c0a187730ee2 0x3a413186fd0efe) (w 0x1460058009000e 0x1ab44c7837f0dad 0x1dcc3b88299002a 0xdfc028821286ff)) (q (w 0x1c241608bb5130a 0x10401f82cb1766 0x2d243c3822b03e6 0x1e3c1f1877f03c6) (w 0x3a413186fd172e 0x240038ba308c6 0x18da028c1cb0016 0x20c50c41cb8532)))) (q (q (q (w 0x72c17d80fd014e 0x78c1158021003e 0x3a413186fd0efe 0x2c004800708c6) (w 0x2d243c382991746 0x1b2c549860286ff 0x2400382c3058a 0x2d243c3877f0016)) (q (w 0x1c38482c106fe 0x10401f800b0012 0x1ebc30781f31692 0x2e8c2e28ba300a2) (w 0xdfe344814c80a3 0x29a31bc6350d59 0x8400f81070122 0x240288729089e))) (q (q (w 0x1bda028c0070016 0x57c10947299412 0x1c1c2ea8741122a 0x20c5b680a708aa) (w 0x7c0058009000e 0xbec17c81e30042 0x2d243c3877f0456 0x1cc41318b408e57)) (q (w 0x24003845516be 0x2e52504c7870016 0x282438385d5087a 0x1acc368874d05f2) (w 0x2c00480070d5e 0x1caa504c79b0f0e 0x1c1c2ea874d0c7a 0x20c053842d08aa)))))) (q (q (q (q (q (w 0x240038a09042a 0x8ac010801f0016 0x1dfc0f18b490f0e 0x17143d34a0980a2) (w 0x2d7e29c87069683 0xb0258dc2c51635 0x19b25b6c27b0c12 0x253c48a85f5130a)) (q (w 0x1c1c2ea8b330e82 0x24003842d08aa 0x78c3b987710016 0x1dfc165822b081e) (w 0x1092599cb490f0e 0x11245cac0a701da 0x2e525cbc021003e 0x2e56048801f0042))) (q (q (w 0xbec48082831749 0x8ac0058009000e 0x2e8e5a487870efe 0x18243988b5f0e01) (w 0x9ec0c582c10b52 0x2c00480070502 0x1c0a5afc041007e 0x16a4398870106ce)) (q (w 0x114c1ee84cf0c0e 0x240038b950086 0x1caa021c0510016 0x24545d1821501fa) (w 0x17543a6863d0e82 0x2e5422a8707085a 0x78c0058009000e 0x2d243c3877f0456)))) (q (q (q (w 0xb2c02187ae87bb 0x9ec0c5828307ba 0x1dfc02080090502 0x1eba021cb490f0e) (w 0x2e5402182eb1666 0x10e0488b970f1e 0x10c06289e900a5 0x1d0c4a984530f16)) (q (w 0x2e5c3c7822b0baa 0x10b45a487870122 0x1c5ca84550e0e 0x10e3bf800b0012) (w 0x252c07e8a090e11 0x1e0c16282851202 0x17543a6863d0086 0x2e5421684550e0e))) (q (q (w 0x1c0488b970f1e 0x1dfc115800b0012 0x1443cd8b490f0e 0x7240ae8b788087) (w 0x18f400f802305f2 0x245455481410e9a 0x263c51482c50e82 0x1dfc11582850e86)) (q (w 0x24620aecb490f0e 0x9c419d8335032a 0x2dfc4f38a290236 0x1a9432e86b90c7a) (w 0x1d643a9875f0de2 0x1dcc3b880151416 0x65621783e3050a 0x2eb219ac5490df9))))) (q (q (q (q (w 0x2aa410a8085032a 0x8ac0058009000e 0x1e2c3bf82c503c6 0x5741eb87a708ca) (w 0x2d243c380510f36 0x2eb20cac0430f26 0x65435689751416 0x1c0ae83d70f4e)) (q (w 0x2d243c3800b0012 0x1443cd80430f26 0x24545d380a682bb 0x17544c3874101fa) (w 0xb141158021003e 0xaf43c382850efe 0x7cc020803f04ce 0x10bc5a081959692))) (q (q (w 0x574028879b0f26 0x2eac48042bd8086 0x1c2450c81cb0106 0x1e9c13186fd057a) (w 0x10bc0ae80e9032a 0x7c0058009000e 0x1e6c0f1822b0042 0xb14021879300a2)) (q (w 0x3a63bf8b490f0e 0x171c38384370329 0x10c3c980510f36 0x2c00480e90e2a) (w 0x57c17c415d800e 0x245431e8aa902bf 0x1c1c2ea87410e9a 0x1c540ae842d08ba)))) (q (q (q (w 0x1c162828501d2 0x1e1c115800b0012 0x57a074c77f1692 0x2454109874d0c7a) (w 0x1e6c21b85d50e82 0x2d243c3822b00a2 0x10c3c9877f03c6 0xa642e5870882bb)) (q (w 0x2c004800702ba 0x2e8a0aecb490f0e 0x3f4075815f81ce 0x1c0ae8706832b) (w 0xb020aec00b0012 0x116c5b141cb8b96 0x2c00480070e0e 0x19e0388066857b))) (q (q (w 0xd6a1eec43713c1 0x19c4f3831b0292 0x19d432a80bb0dba 0x10742538665095a) (w 0x1dc400a82171646 0x1d344e189530ee6 0x2bfc1f18741122a 0x10dc2ea8743131e)) (q (w 0x10c3c980510f36 0x1e1c3bf822b03c6 0x29a429240679692 0x141c18f86268a93) (w 0xc7e3b880150a92 0x16a4062818b0501 0x279c18f879f0c0e 0x129c20a866500a6))))))) (q (q (q (q (w 0x2c0048007094a 0x254c3b987710082 0x17543a4871f0e86 0xdd2029c2c3086e) (w 0x1e6c012801f1612 0x8440298417069a 0x3a43658067010a 0x1d043a587131386)) (q (w 0x10dc2ea878f07c6 0x2c00480070e0e 0x1dfc11587930f36 0x119c1b58b490f0e) (w 0x960218051057a 0xa54100819705f1 0x5040f0816c832f 0x7c01180250426))) (q (q (w 0x17543a089150082 0x240038707086e 0x1e4c028879b0016 0x1dfc11581e30086) (w 0x963bb8b490f0e 0x941648b7b0425 0x17543a0891503c6 0x10dc5a487870456)) (q (w 0x2c00480070e0e 0x1443bf87930f36 0xa5457540258086 0x29145b08a5a863f) (w 0x10dc010801f095a 0x14c26d441587c6 0x50c5c08213042e 0x240c59a86470002)))) (q (q (q (w 0x1b2c3b98771002a 0x1c005800901d2 0x24543a5871312a6 0x263c18f8aff0e82) (w 0x1e6c21b85d50e86 0x78c021879300a2 0x2d243c3877f0456 0xb240a282128003)) (q (w 0x56c13284150002 0x7cc15e878f004a 0x1d044e1891503c6 0x8ac2ea874b0e26) (w 0x1c1c21b8b490f0e 0x1e6c0058009000e 0x1dfc021879300a2 0xbf40418baa8003))) (q (q (w 0x7c16481b50382 0x2d243c3822b0042 0x29a012c77f03c6 0x7c10a8083032a) (w 0x2d243c3822b0042 0x137a0a1c77f03c6 0x844053805301fa 0x8400f8083010a)) (q (w 0x50c012874b0e26 0x24543a6863d0002 0x10dc11585d50e82 0x1443cd87070efe) (w 0x3a43658b490f0e 0x1e4c003800b0012 0x538086 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,9408956489608685723701),(2,1144037462735388731),(11,1053965466630742112),(18,96725503523373617894563887),(19,12080996517),(23,12396644407632502292552),(28,152837887811605),(29,14056689230934203318292),(30,15089778950057228369924),(33,118209714888757),(40,123707273027637),(41,77078171405221425234485271),(51,3691727876488196242437648624762902),(53,116560313409685),(58,1243022086335799314),(59,1243039678521843730),(64,954862087519248530),(67,152835740327954),(68,152837887811602),(78,136903761797253),(81,1724175665335251888982071854546948),(89,12765570287405265018909),(100,119989835645858775448993796),(101,169882935582773),(107,140754200109240),(108,8781708629464334024836),(116,100064484089909),(128,158333969637404),(129,158336117121052),(137,9371756729744878952501),(144,102266125508775),(150,76773431130070048378888233),(152,1558297154224300058),(158,98967590576290),(159,98967590600869),(161,96725503523373617894637621),(164,255039224581488759048977383428),(166,10847144907794660253730),(174,9150544427345051631669),(175,792339055834415066313205915680),(177,1531273906991308868),(187,3121463),(203,792374714829109685930913316909),(205,124523344187269095199424548),(211,17047027838),(224,11437233557518980341782),(227,128452426897000134244384806),(229,7859177770444653953180),(231,972878684649226261),(234,11215908654132681343016),(235,11216124826914795126824),(236,103367843486943064869216278),(287,208915598319661),(288,1711436585461309493),(289,77378373745326066475860128),(308,1769969080590188548),(325,1720444882952659003),(326,1720444883556851791),(348,1139522868864327812),(349,8523224525002375504008),(361,1720444884227678255),(364,34897589212001704645165698500570675879250696912900),(368,1581239),(385,1157531219791372454),(402,12027736557651680100423),(404,128451984265228652957433923),(406,13624737989),(410,873790697559441481),(411,12617996333166656446483),(416,11953868503918762827842),(419,112163609419970),(420,116561924366530),(421,116561924391109),(423,14456936662870750814339236534560014340),(424,103367843446410118131474505),(425,463922444504834121),(428,12027664488512367419458),(429,12027736546106405347394),(439,12986944728737325310021),(447,14647174186978827886626),(451,12175256455500821782597),(463,130857723322411),(476,11437553315291949621270),(478,14094897809208430493775),(479,37782510954694208806887456),(488,98967321714740),(491,13872496532316647596085),(492,12396716465226540220488),(494,12544330959009560043540),(499,1040453574143320214),(507,126455917715508),(532,8523395679932774949014),(547,1040453574143418569),(565,2535573579910046760885642171220018),(603,136902688120965),(605,63473212902462599545110765576451653638),(616,1030031402612367521627907743794),(618,23690453100),(625,1585320401457315857),(644,1531332181711577173),(645,69958594530104525375331509517569540100),(652,242662847204281874212022796308),(680,38387564133289736123572297),(683,1711436585461260333),(702,1711436585461309485),(705,1139541013624488068),(706,16644833376),(707,16913375466),(708,981901272838471763),(720,1040455223880638665),(729,8053252101),(737,237501088940082),(785,14351864145614343290884),(786,25301065836),(787,14499438098204019703812),(788,810717759365013556),(789,14647012050793696116740),(790,14794586003383372529668),(791,14942159955973048942596),(792,14794631044877875544068),(793,1842015131635154950),(794,229256563531829),(795,170982447259701),(796,1035926878865449012),(797,96718161039122761894977568),(798,3547457),(799,1139532216457855108),(800,16643915817),(801,2031784),(802,14315015698961427202052),(803,14499483139698522718212),(804,14610163604140780027908),(805,1805986334616190982),(806,14942204997467551956996),(807,124824616366432827151122451),(808,1751943139087745030),(809,1270064574820999191),(810,1783468336479338502),(811,233103042428978),(812,227055728476210),(813,9298059801250782437461),(814,231453774987314),(815,235302065684530),(817,3219733),(818,118478309418473755217362950),(820,3186967),(822,421968579764885573702909716409178027851782),(823,23576045938023457989197830),(824,3350807),(825,3186971),(826,3219739),(831,1116998264529788969),(832,1878059874593202226),(833,3350817),(834,3514711),(836,3252519),(838,14093884482798926389303),(839,208915598417979),(840,3219755),(842,23576414872910430409457670),(843,9187518980837935972488),(844,3514715),(845,3121467),(846,229256563482677),(849,13909268418326325510214),(850,3449141),(851,767594763965891369342295531570),(852,3547445),(853,11474167581912007639088),(855,3449143),(857,3547447),(858,1531272257522278419),(859,12433447803443052937220),(860,3383611),(861,3416379),(863,3383643),(864,1541621604640814286542195166150660),(866,3187007),(867,193137991266184148706750758918),(868,14765744330),(869,873800593164091450),(873,14093884482799194873915),(874,3416411),(875,229254751731762),(877,3187015),(878,3252551),(880,3219787),(881,1878059875398467634),(887,2892117),(888,3449173),(889,217903744187020285864944484372),(891,1693419986250899511),(893,3449175),(894,873790697559441448),(899,1116999371088609400),(901,186922882998277),(905,3514721),(906,954869784503271508),(908,3416421),(909,3449189),(910,3449191),(912,1638568),(913,3416427),(915,3481963),(916,4612231002365173882933),(919,3481969),(920,106663500726384),(921,37782916796574081288208404),(922,34155954726159423440871465),(923,130857655943341),(924,96718234826097957422948393),(925,1387144423317872681),(926,11363757331797856657449),(927,1135037963753324746),(930,11363739320698083385380),(931,130857655738536),(935,968378385838825619),(936,1720444882952609847),(938,27985420396),(939,15704498285),(944,3137917),(945,14094366414690983854139),(954,534980707994313450747407998957895136092178),(958,1121506819476553878),(968,228706942304350),(970,4685968444563615531058),(971,1144042956669296749),(977,14094177263506634293307),(981,864791192536604731),(984,15786124088882886391519158655153995780),(1060,10219838514597906743300),(1134,1117015867253227609),(1135,1884281),(1136,16644882552),(1137,2031846),(1138,864790092622274615),(1139,1008923977697927257),(1140,126458065264724),(1141,6715371514092491055158),(1142,7084369445960928378933),(1143,1035927977974439990),(1144,58488323967010291671565345347933962244),(1145,15033376864),(1146,118761685827767),(1147,127006881947811),(1148,7969817691493806293128),(1149,13872816301085404364855),(1150,1148557009912447166),(1151,1540279456911474695),(1152,11806208973589176557600),(1153,1765453937969856518),(1154,193138595101796551330933817348),(1155,1008922878186094661),(1156,1040453574210543817),(1157,1711436585125814325),(1158,1711436585461358645),(1159,1720444884026351671),(1160,869299194237984922),(1161,1148557009912447198),(1162,3383607),(1163,1541626553982344917482255098626052),(1165,193141617416390629397702426628),(1166,8781708628913437245572),(1167,13422862377),(1168,3137877),(1169,15436873824),(1170,1121520016770474167),(1171,153522700824964436900500914196),(1172,29622150964808873643917362),(1173,123158725009504),(1174,999920078253678739),(1175,140203706212539),(1176,3456755716564354659121853792878012350811127812),(1177,15033229408),(1178,1067474072664383642),(1179,3121515),(1180,1630371791967707210),(1181,1630365194897940522),(1182,1342104578082299938),(1183,11363757331797856657444),(1184,2150158261098418866108089982214162),(1185,1040449725718405270),(1186,1720444884227702831),(1187,170982581846078),(1188,38387195198408261932539974),(1190,1148538315932745878),(1191,3383679),(1192,3137913),(1193,3416405),(1194,130857387237539),(1195,217903139613430014108099821588),(1196,3514709),(1197,210564597612600),(1198,4464508429339667660820),(1199,1013431976647631002),(1200,1058467972921188506),(1201,209465488818238),(1202,120410953269398),(1203,1148524020133961878),(1204,10441199443482421362692),(1205,8634076146023561445530),(1206,1148524020402397338),(1207,1400655222199984169),(1208,25703719020),(1209,572025879736860734),(1210,3416445),(1211,1715937984387751991),(1212,1153061707239137463),(1213,169881123831858),(1214,1531272257656758277),(1215,1035951068121260128),(1216,1720444884227965007),(1217,115465033918149040544563279),(1218,210015244378174),(1220,2498843),(1221,3449209),(1222,1013430327178879126),(1223,3416373),(1224,27505423845216315590795287),(1225,2629941),(1226,126458199416918),(1227,122607896027286),(1228,121510263562434),(1229,1724931989905801248),(1230,194072326029406),(1231,130857387614409),(1232,1720444883154165822),(1233,1148521271623344282),(1234,130857387352233),(1235,869297544769233046),(1236,140754602934465),(1237,3121493),(1238,20737663036),(1239,869299193969451174),(1240,14093884482798926438455),(1241,229253677752355),(1242,25502392433),(1243,8523265057399021838472),(1244,94905288805022433649508378),(1245,1720480069539602519),(1246,14228742341),(1247,231454378967090),(1248,187475256262750),(1249,3383639),(1250,28413003779760660815593492),(1251,314466089897996495040727793726),(1252,1720444882952658999),(1253,208915598417973),(1254,57491281268285435705404506314727538692),(1255,277332120402588641209459277830),(1256,25502392427),(1257,11437260579666835972118),(1258,38387453335714659312222246),(1259,208915598762044),(1260,93694149362606511313272854),(1261,231452701007907),(1262,1720444884026662999),(1263,210022760964190),(1264,1531272257656758292),(1265,1720444884228071518),(1266,12986944727089064632400),(1267,1531272257656758340),(1269,7969961814929762943112),(1270,38386863053415099488682022),(1271,12987016787982040096841),(1272,12987016787982040080457),(1273,106389051217824414874198077),(1274,11363464596172743024676),(1275,16711123056),(1276,1121514516997472392),(1277,3121505),(1278,4612122919274195419168),(1279,209465488818270),(1280,572025879535648862),(1281,25703718972),(1282,1144044063496650954),(1283,4611956265194912890921),(1285,208915598368821),(1286,8634076146023561388179),(1287,208915598811243),(1288,1148557008100139191),(1289,8191340760960827867268),(1290,1720444884026400827),(1291,7121298999746992873632),(1293,122060287959223),(1294,16711745721),(1295,1153061708111864030),(1296,9408961003107206832350),(1297,4612172455571360464964),(1298,4612194973569497317449),(1299,230905831325756),(1300,11363464597822077575204),(1301,15705137349),(1302,15705358435),(1303,117661166788694),(1304,102266795630643),(1305,140754602934455),(1306,1531277205727518793),(1307,140754200232129),(1308,93694149362606511313272870),(1309,11437274092115052650534),(1310,11437274092114985426982),(1311,8633941019887496151101),(1312,12752191671),(1313,1531277205459083332),(1315,1139534415615328388),(1316,16711950529),(1317,15495828025202067570717),(1318,1040435979809480854),(1319,9445746397716005191873),(1320,14094177263506634424379),(1321,11585127268431583174682),(1322,1040437629546848425),(1323,1040435979876753577),(1324,116556622045268),(1326,14227923028),(1327,15436775508),(1328,1153058408234557624),(1329,68010268698602297154412704),(1330,136904701567177),(1331,14228070484),(1333,954869236425367636),(1334,4612231013361833705528),(1335,972891882211803305),(1336,140754200109225),(1337,140754200305848),(1338,7416419872882147115156),(1339,4685954936513512489010),(1340,140754200223928),(1341,210564866252907),(1342,572025879736967262),(1343,3121495),(1344,1711436585461702716),(1345,7969898764534040232086),(1346,187473309876274),(1347,12617996334815991488582),(1348,12618144953603694714950),(1349,11437481256048577101871),(1350,208915598319645),(1351,1153061707440644286),(1352,963886874597425235),(1353,122608298721467),(1354,9298082356639026282652),(1355,15532428756830967447588),(1356,14228717652),(1357,76170591772478738653487284),(1358,7969898764534040232084),(1359,210570704822356),(1360,209465085984824),(1361,12886352043),(1362,8781708629464333967492),(1363,12886278208),(1364,11437260581316170539046),(1365,1144037465285902431),(1366,819754099503210553),(1367,864790095776915513),(1368,193134363861400880180459864070),(1369,231454110531634),(1370,11275280424),(1371,1376377),(1372,15973802055),(1373,1121523315708190921),(1374,1715923141182242890),(1375,38388006868658302893932597),(1376,163423802475829895813851561988),(1377,1008922878186037335),(1378,8043744285420178628660),(1379,4683302148164747874172463977097869418901323780),(1380,1589819052678332484),(1381,229255087276082),(1382,138553901154417),(1383,126458065084500),(1384,1531272257522516045),(1385,3137851),(1386,1053952271081807953),(1387,136903559970902),(1388,56494197997313430300903147992374484996),(1389,252562438029986288850331385860),(1390,14228455508),(1391,12617996333166656921670),(1392,22971951954095916567363588),(1393,16711024724),(1394,210563054059570),(1395,38387010757986372278476850),(1396,126455112474726),(1398,11363640238757300838436),(1399,139653412798577),(1400,15435956265),(1401,138555176222804),(1402,29923681371371338769514500),(1403,38388006895682099480059957),(1404,37782510954694210216222773),(1405,1878054926186668085),(1406,104466155413658),(1407,93090424349583742737989661),(1408,118210252177591),(1409,1693419986250801193),(1410,127008023158985),(1411,12986944728738331992137),(1413,139653413142654),(1414,943375599862390902384969048114),(1415,569483248557709473859642818564),(1416,103367253177621907281428559),(1417,12617996333166656798787),(1418,119989245278008415965200388),(1419,17046683751),(1420,170980635459634),(1421,242661033077579106528583368726),(1422,2089303612203088261581132468895748),(1423,14630576218),(1424,136904230830164),(1425,12617996333166656921622),(1426,1896074272699867186),(1427,8486367034861421453376),(1428,1531277205459083284),(1429,17181958305),(1430,1693419986855043128),(1431,37783101313559912447139913),(1432,136904097587383),(1435,122060556427291),(1436,136355146301539),(1437,127008023060630),(1438,209463542431794),(1439,127008023060663),(1441,9371810780636921716795),(1442,1144031961552691283),(1443,1035934577795940425),(1444,1581189),(1445,7748194934382457060565698182512646),(1446,210564865810485),(1447,14093884479500391555127),(1448,4259921471595435746107390518000395838294114308),(1449,12617996333166656397331),(1450,1035934577795940465),(1451,873790697559441521),(1452,126456857641106),(1453,105565465682053),(1454,1751954682080706564),(1455,5213210689798916970379785408823429),(1457,13422862457),(1458,15385147555811403907122),(1459,873790697559441529),(1460,1116999371088609321),(1461,93696436785893249061896230),(1462,42706621995591528607058807568272162970),(1463,4612231002365173891125),(1464,115463853326510728799469615),(1465,11363487114170745634861),(1466,12987016787981838770249),(1467,1153061707440677054),(1470,122060220735638),(1471,6896811573466288735350374797869085),(1472,12544182334724164427853),(1473,11806208975238511067165),(1474,1531290399598616596),(1475,12987079838376420630560),(1476,869299194237984938),(1477,207264519176242),(1478,8818602135206086820027),(1479,1089657),(1480,136352462291090),(1481,31133308239327160112300082),(1484,1693419986183954488),(1485,945890769034245210117151350866),(1486,11363640236558076231700),(1487,37782916629923850497703956),(1488,120960776315013),(1489,792339055834383541115814322208),(1491,11437828102495560310837),(1492,1720444884228071486),(1495,6490680577825688097965428208623653),(1496,314464276250909056229360156710)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2476082,get4 s2476082 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2476082 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dd419d87b10401 0x19941ee807113ce 0x85c591841d00ce 0x541f18aff00a6) (w 0x254c0f187730ee2 0x944e18743131e 0x1d3431e80010286 0x8ac2ea8741122a)) (q (w 0x1dfc0218793086e 0x1e1c028879b0e0e 0x2c00480e91692 0x17a43014025800e) (w 0xfc07b8ba70582 0x50c16181f30082 0x1d0448a874d0c7a 0x1e4c21b822b0baa))) (q (q (w 0x1e6c383877f0086 0x2e845a4878700a2 0x2c00480250e2a 0x9ea029c001000e) (w 0x14c05380e70396 0x50c16180250e2a 0x1d3448a863d0002 0x1c1c21b85d50e82)) (q (w 0x10401f8021003e 0x2d243c3822b03e6 0x10c3c980510f36 0x2407486cb0efe) (w 0x2caa000c0070016 0xfc07580e716da 0x2d7c30340258082 0x7cc07b80ef0c06)))) (q (q (q (w 0x2407486cb1692 0x29201fc0070016 0x7c01f80a70bb6 0x1b2c00080250042) (w 0x1c005800901d2 0x1b2c1758b4903e6 0x2c004800701d2 0x961b5891e8003)) (q (w 0x1ddc131815d08cd 0x10c028836b004a 0x1dfc00087af0596 0x992012cb490f0e) (w 0x7c011846502da 0x1e2a01fcb4903e6 0x29c052803f004a 0x3ac00f802101ea))) (q (q (w 0x1d044a789b0804b 0x98c01fc7070baa 0x24003802503ba 0x1e6c11580410016) (w 0x1e4c3bf80010f5e 0x2d243c380510086 0x3d4053842d014a 0x96075801f0042)) (q (w 0x1acc383874d0ba9 0x5040aa821304c6 0x29c052842d004a 0x2400380f501d6) (w 0x8ac010801f0016 0x43d782cb03c6 0x965a487870efe 0x1abc020c7671361))))) (q (q (q (q (w 0x1c04e803e80a7 0x1dfc115800b0012 0x43d78b490f0e 0x10c3c980510f36) (w 0x3f40af403f885a 0x18f410a8083014a 0x7c3a0874d122a 0xb2c0f1822b0042)) (q (w 0x1e1c3bf80010f5e 0xd3a033c0251692 0x8041a884170222 0xa0c36886a50df6) (w 0x1b2c545827b1746 0x54003868d0bf2 0x1dcc3b8800b0012 0x1e2c2168025095e))) (q (q (w 0x11743c783e308ca 0x1e6c03383d70f4e 0x39c07e80850426 0xb2c10a8083014a) (w 0x1e1c11580010f5e 0x1dfc0f180430f26 0x14401f8021003e 0x18f45d1409d9692)) (q (w 0x3f4073809d0eda 0x7c10a8083014a 0x94165822b0042 0x1e1c01f80010f5e) (w 0x963bf81e31692 0x29448180fd0c75 0x65c2fc80830c8e 0x2dfc5918351160e)))) (q (q (q (w 0x1a1438986d10ece 0x1ac43578953131e 0x1e2c1f180250d5a 0x1e9c22e84650f1e) (w 0x10b401f806707ae 0x1dc4010801f002a 0xb2c0f1822b0ee6 0x12bc5a487870efe)) (q (w 0x1443cd80010f5e 0x1dfa00ac0430f26 0x1ebc5a4878700a6 0x1e4c028879b0002) (w 0x26c43cd40218086 0x1e1c00087af00a2 0x1dfc02187931692 0x1db431e8142804b))) (q (q (w 0xb2c00a8021004a 0x1e1c3bf80010f5e 0xf941fe40019692 0x2e3c2e487a6802b) (w 0x1c1a000c0010ef6 0x444100402196ce 0x25d436740258232 0x10e227898c807f)) (q (w 0x400f80230d2d 0xfac253841a80a3 0x19e25a85f680a7 0x2c3988b5b16ad) (w 0x159a04ec009000e 0x12d420d40e98b1a 0x1c0288b468287 0x1e9c19a800b0012)))))) (q (q (q (q (q (w 0x2c004800716c6 0xfac0a140518f16 0x1cc40a88b548287 0x24003802302de) (w 0x7e000801f0016 0x2400384b716d1 0x1bf4028809d0016 0x7c0058009000e)) (q (w 0x8e25a89e2803f 0x82028c5a90c01 0x1c00f8253049e 0x6000800b0012) (w 0x892003c0cb127d 0xb6c52b40098492 0xf1420d400b8492 0xce448b401f883a))) (q (q (w 0x12bc26d4021867e 0x32e0cf8188813b 0x160a0a2c4b50be5 0x448e415d8002) (w 0x12e000804a82bf 0xae20b6c0010c7d 0x406c41958002 0x67e0008a4681b3)) (q (w 0x2a92009c0010025 0x450941b58002 0x72e2d485288003 0x246a0eec31b1625) (w 0x1cd4406421183a2 0x206c405881f101e 0x3fc26f42658fda 0xaf61e9809c8573)))) (q (q (q (w 0xc6e0f1822b0425 0x2bb218fc1e31725 0x135c17d43358a2a 0x1d7c4c5863d0baa) (w 0x246a19dc5e50eb2 0x136c26f83cd01a6 0x1b14322434f960e 0xb5e147829f05ae)) (q (w 0x9a405b81f10dad 0x195448186790c56 0x17c06681c50c96 0x11c409885f70786) (w 0xfc458a43cd8daa 0xed4071804a87af 0x105634c876a87bb 0x17942bd82930c89))) (q (q (w 0x6dc4a242938bc2 0x119e319872c889f 0xabe15682af0095 0x156a25bc1870ad1) (w 0x50429644d78ade 0xb542cd85f88a0f 0x15262b88a228a2b 0x9fa2bdc6b707b1)) (q (w 0xe3c23c4583818e 0x18ee14485e28bd3 0x18fe4e1894f1305 0x8421e4c3c91621) (w 0x1bec0204211839a 0x199619783668083 0x4f234bc4ab1391 0x48e0b981710246))))) (q (q (q (q (w 0x762358c9710d2d 0x29fc2f041d9885e 0x1ade25783e3082e 0x26ba362ca030be9) (w 0x119c2d346cb85c6 0x85e0f1821688cf 0x75a2d3c2df0c01 0x6de17d82ff036e)) (q (w 0x14a37ec1870acd 0xb2c18d4701886e 0x1c1e14785e28e07 0x1ce2384c36511ed) (w 0xa3c5cf47158512 0x87e174821e8e3f 0x136a395c4af13c5 0x8ac4fa47318956))) (q (q (w 0x2aa239cc2990e6b 0x544461474985a2 0x171441d4771900a 0x28944154773907a) (w 0x32e09280ca8eeb 0x2b6a092c32715e9 0x10ec58343218642 0x135e27e84d68eef)) (q (w 0x1a523bdc79d161d 0x7cc089469580aa 0x1dfe0168b1c8227 0x4b200dc01b0041) (w 0xa8416b40218bde 0xb5e27188f0825b 0x82089c5ef0225 0xa64096402182b6)))) (q (q (q (w 0x1e0e1f18ad8825b 0x5ca3c3c5430ffd 0x14dc3fc478b8062 0x1e4e19983768f1f) (w 0x10923cdc60f0bfd 0x1e7e22684c301ea 0x1e9e43b85411181 0x1e7e307879f151d)) (q (w 0xddc1bc83ab0691 0x1ec629b88068f5f 0x2314478c53111a5 0x1cea48bc5c511ef) (w 0x49c0ab491992f6 0xb020abc2510502 0x24421240df81be 0x36c1d884a28583))) (q (q (w 0x24764de848108f2 0x128a48fc3a307c1 0x120423c80db075a 0x7240b5493f923e) (w 0x14c42a088769297 0x261e29a887a9307 0x12024f4c9831182 0x14c440149f581de)) (q (w 0x1e1c4604a098a6e 0xfdc40f4a099412 0x14d4298887a9427 0x207c4e588669433) (w 0x181a511c5e10af2 0x15e44284a4581ea 0xa240188264948f 0x128a132c80f101a))))))) (q (q (q (q (q (q (w 0x14c44264a5b808a 0x2cf42f04a6990a2 0x2762552c3e314ff 0x17245094ad98456) (w 0x1ccc03780a895b7 0x3ac175880d0512 0x208c1b0881501ea 0x171c2e488130b8a)) (q (w 0x2bd62e483f695d7 0x27ec4f2c42f13c9 0xf2c49f88170bc2 0x171c40984d30af2) (w 0x17242e28823103e 0x2ac01883d09613 0xf8c1fe806f08ca 0x10bc521833d1022))) (q (q (w 0x20c2e485c71026 0x2c3e1d383928157 0x120423d835f0b52 0xbac07882ed04ca) (w 0xdec30185ff1352 0x107405585db0bb2 0x12942538b09102e 0x2044199868507c6)) (q (w 0x20944ac8a43067a 0x171441185790d6e 0x171c409842f069a 0xd3420b881f0b92) (w 0x205421783e30d0a 0x2ae2e485c71026 0x99640681eb1015 0x20342edc1eb14fd)))) (q (q (q (w 0x202c40e82eb09fa 0x17fc56d82ed0b52 0x207c2bc83e30c06 0x171441185c71026) (w 0x72c40e4adb8b92 0xcf429a85491036 0x2b6c2eb83731022 0x208c1f1881f1612)) (q (w 0x1724409842f0b8a 0x205c48e81cb8b8e 0x134c25784a7104a 0x12942e485c50b8e) (w 0x2c26298881e95b7 0x1784588c579103d 0x20942f9876512ea 0x1714411858d098e))) (q (q (w 0x278a589c4a50b92 0x208c2bc84a512e2 0x1d258ac5c90b8a 0xc19c8401019a) (w 0xe5433386e10712 0xdf439f864b1206 0x11c423981c50b32 0x253c35f85f70be6)) (q (w 0x17843ac87530de2 0x2c5440e84c1102e 0x1f443d9881f0af2 0x12942e3881307c6) (w 0x17242e288231626 0x7141e189ce8c97 0x1afc2fb85f308e2 0x1d8414543c3929e))))) (q (q (q (q (w 0x209258ac63b1627 0x192e2e4864b098e 0x17d408e826f02fd 0x18a4412417f8aba) (w 0x18a62e4864b0bfe 0x12140bf81910095 0x240c23c86910912 0x12d41be81bd102e)) (q (w 0x17d449c855d0972 0x1d6c39386290be6 0x1f443d989d114fe 0x20942e3881307c6) (w 0x15cc27e864b0bfe 0x25c42e485c51046 0x17242e288230ae6 0xb2c4d2880a82ff))) (q (q (w 0x20620dec5430fda 0x6f4055880f0c36 0x14a42e485910bea 0x2ac0bf8818837b) (w 0x267c2948815037a 0x1d744a785411022 0x171441189d10ea6 0x2bac408417f8b92)) (q (w 0x206440785290a82 0x6f630885d90bae 0x20942ff86070c1e 0x1714411857302fe) (w 0x267c05546298b92 0x15044e888110eba 0x208c30788190a52 0x1802575c5c90b8a)))) (q (q (q (w 0x18a45758b1d81f2 0x1ade21786b68c53 0x17240bf86291049 0x1e7c325881482ff) (w 0x5fc1fb46298b92 0x1144160417f8b92 0x2ac28481ca95d7 0x15044088aeb102a)) (q (w 0x27443ae87590de2 0x208c40c85c71026 0x20520e5c5c90b8a 0x20942d5872b1576) (w 0x20443a9894f0396 0x154c40c854113a2 0x5fc2e485c51046 0x154c2d7817e8397))) (q (q (w 0x16ae1be89388a13 0x992595c5411021 0x29fc2e482ed05d6 0x183c40a860307c6) (w 0x204c0e585090f3e 0x208c2b984fd0b8e 0x20320e5c5c90b8a 0x5d41f189cd0502)) (q (w 0x3cc49d8815102e 0x1c9c35f84cf099a 0x17f44e8875b0ea6 0x1de42e388130f66) (w 0x17242e288230fa2 0x5fc0e584a50b1a 0x5fe2a9817f0b5e 0x172432584c51029)))))) (q (q (q (q (q (w 0x14264ff89d08397 0x5fe2e4817f103d 0x18ea2fec14f02dd 0xdca599ca150ec2) (w 0x25d45114b3588ca 0xf8c21784170df2 0x267c2948815069a 0x129441185c71026)) (q (w 0x180430886291032 0x207c1fb85c50b92 0x207c59580f90b92 0x34455846018b92) (w 0x268426f8b53038a 0x18fc38989e113ba 0x1d7437886fb129e 0x178421787590ea6))) (q (q (w 0x1ecc1f1864b1032 0x12943e885c71026 0x17144118601104a 0xfdc1ec46298b92) (w 0x194440886e7133e 0xef41fd839d067a 0x171c40987b309b6 0x17cc2fb81c50fa2)) (q (w 0x17243008825094a 0x20444cf86388c97 0x171c409864b0876 0x1d643788629102a) (w 0x253c2f9875d0e26 0x171441185e10ea6 0x17243008825094a 0xf9426588168c03)))) (q (q (q (w 0x20542e388130c02 0x2062300c5c90c52 0x2c442e486010396 0x72e2e485c51046) (w 0xfda300c0f7132d 0x18e641286298b52 0x163440f85791402 0x171441184a50396)) (q (w 0x72e2e4817f103a 0x2802325c25114ad 0x1714411858d0af2 0x5fc40e86390b92) (w 0x28840de46398b92 0x72c0bf881d0bfe 0x17242e288230af2 0x25ca0decaf50c72))) (q (q (w 0x208c0de88250586 0xafa0dec5c90b8a 0xc44086815f0342 0x1430d8747062a) (w 0x2c54407824d14aa 0x202c57a817f103a 0x1d4c4a7880d0ea2 0x181c41285790bc2)) (q (w 0x208c31c81cb037a 0x4a086c5c90b8a 0x267c59543118116 0x1b9e31c85c915ea) (w 0x1d1e1f184311449 0x20c060810701f5 0xd7c20f88190026 0x2044294834d0156))))) (q (q (q (q (w 0x1b9c40a83e30e8e 0x1d7437d810d036a 0x2bd40de85e10eb2 0x20742e388130c72) (w 0x208c2bc81cb02fe 0xf42086c5c90b8a 0x2064083877d0b92 0x7ac10d41bd8b92)) (q (w 0x6d4406863985a2 0x22c04780131016 0x5fc40e81bd01ea 0x15e42f087590d5e) (w 0x14a41af852b0282 0x171441185311036 0xb8440746e78b92 0x203416882c71016))) (q (q (w 0x16342fa82c3171a 0x207425a88170dce 0x1d4c4a781cb02fe 0x171441185790bc2) (w 0x204c0868411085e 0xfda170c5c90b8e 0x206417088251442 0x20742e38813085e)) (q (w 0xb862e481cb02fe 0x17240bf86291039 0x103c0558ada8c53 0x72c314879a8157) (w 0x17843ae80ab1032 0x4342e288230af2 0x18431346298b92 0x29fc481880d03e2)))) (q (q (q (w 0xb0c287844f171a 0x16341e585f50b76 0x1de43d9852906e6 0x72c0bf881d0fa2) (w 0x1d4c4a7875b0e5e 0xce419985790bc2 0x14c440d85c71026 0x5fe2e485c51046)) (q (w 0xd3420e80830379 0x12e425a881702fe 0x18a441286fb07f6 0x1bc41f182e107fa) (w 0x117c2e388130eb2 0x17843ae80ab1032 0x4342e288230af2 0x204c3a388110b92))) (q (q (w 0x17242e288230b8e 0x20542288b2a8157 0x2caa086c5c90156 0x20540e5810d1212) (w 0x17241fb85c90156 0x4361318a9c8157 0x3541ab85810af5 0x17842f2809d067e)) (q (w 0x1c4c4f389e1082e 0x1dac37886fb12ea 0x10bc1f187670eca 0x1b20bfc4af06a6) (w 0x2ac40f41bd81ea 0x25d434740ab8b92 0x207a170c7430397 0x113e410841d8a7e)))))))) (q (q (q (q (q (q (q (w 0x43c27b457b8156 0xa6c0e882f88b03 0x189e2bc863a83a3 0x11ea314c3e3138d) (w 0x1de607c86e781e2 0x11ea3cdc095044d 0xe340258489017a 0x202e19783908fa3)) (q (w 0x19aa40bc5430ff5 0x125c02549098cc6 0x12409e4497892a 0x36007800d0692) (w 0x88a1a4c0f91525 0x5742b3497381ea 0x271e01f863a932f 0x13d427b83ad07bd))) (q (q (w 0x2354165886689ef 0x288e1278b009443 0x12a549c1ab0279 0x27aa247c48f0916) (w 0x2fc02549eb849e 0x2ac613c827b030a 0x2b6e1f18b8b1731 0x2ba2360c1990d81)) (q (w 0x26144e74ae98a66 0x14fc44e49cf8bea 0x246e1c0891a95eb 0xac615982b10095) (w 0xaa615482a70095 0x2262588c2c50635 0x9ac2ae4b2b8a72 0x1d9c3b287230cba)))) (q (q (q (w 0x2d062a187f884d7 0x25ee39d84fb12f5 0x2792365c1510d95 0x802564c33d1592) (w 0x24c24c9c2f91326 0x1416357865d0a0a 0x12a498c7591395 0x11ec23c80bf071a)) (q (w 0xadc15a804a968f 0x268417a84de856b 0x262c4a787131732 0x12bc3ac87530eba) (w 0xbdc4cd89a0856f 0x2682178c4af05e2 0x253c38982f593e6 0xbc45cc87410e96))) (q (q (w 0x10dc25782b70bca 0x88e0a88222856f 0x1f42178c99d09c1 0xba430342f78982) (w 0x266e31085fe8fa3 0x7824cec1a503bd 0x5c40d2c16f034a 0x2d261228a5693e7)) (q (w 0x133c04b85270855 0x25604a842a96ab 0x544124897314a9 0x2d6e14c82fa96af) (w 0x8925afc3630025 0x93c5b0c2ed011e 0x19ce33980b696c7 0x1c1c5b3c69b04e5))))) (q (q (q (q (w 0x2d7c2154b69851e 0x2db61768097149a 0x25430385270f35 0x2562678b6d05da) (w 0x2db617684c70c0d 0xdd25bcc4cf088d 0x4ec1054b7b937a 0x2e3603780ae9717)) (q (w 0x2ba5c7c5a90c0d 0x105a057c03108c2 0x2e4e1f584a7086e 0xcc22fec1390bf9) (w 0xe8e1a183750746 0x279c1fd83e51129 0x3d40778280972b 0x2e860a48212972f))) (q (q (w 0x235a5d1c53f11a5 0x200a5d2c8d30a7e 0x12bc45c4ba78c82 0x290c4494bab913e) (w 0x228a5d6c8a3117a 0x2ece45e8893085e 0x235444e84af116d 0x22cc2578898976b)) (q (w 0x228425788ba976f 0x1ec44624bb991b6 0x2eee3b385f68f63 0x2ef642383e31089) (w 0x22724cdc2e31335 0x26e25dfc88d07c6 0x10d445c49b983ca 0x239e473887d113e)))) (q (q (q (w 0x29a25e0c53110a1 0x844104bc3800a 0x2f1e29f88d4978b 0x1d5c466856f11a5) (w 0x2f2e3ab85e29793 0x23625e6cbc711b1 0x150446a4bcf8a7e 0x23944764bd19102)) (q (w 0x20ec115886891cb 0x10ec44b48e591ca 0x2f4e29f885091db 0x8bc4124bd590a6) (w 0x15bc3834bd7907e 0x232c46b88d11042 0xa141394bd990a6 0x7941394bdb83ca))) (q (q (w 0x208a5eec8531042 0x215446d88070042 0x7942b88b6897bf 0x214c46588d11042) (w 0x23645e2880497c3 0x11542114bc590a6 0x2da60f28b6897c7 0x12025f2caef11a9)) (q (w 0x12025f3c0f11456 0xad41054be981e2 0xcb45f44beb8276 0xa3c144880e97db) (w 0x1a6e34d827097df 0x16025f8c4af1401 0x283c42745818c26 0x207c507881c97e7)))))) (q (q (q (q (q (w 0x44c4094bf59416 0x22825fbc8451126 0x12a5fcc89107c6 0xe3c5f44bfb8912) (w 0x2fbc34d8a0a97d3 0x2ff62d885668d37 0x3e45f34bff830a 0x30060c2856897cf)) (q (w 0x1676460859d1191 0x16742cb8591117d 0x17944e88a3e8b3b 0x301624189989807) (w 0x11e2603c1331045 0xd1e19683470762 0x20f2222c4451319 0x992604c85505a2))) (q (q (w 0xa3c13a42659462 0x2104165882684eb 0x303638388189817 0x219a227c8e5089d) (w 0x20e2607c8630a62 0x14cc4624c118a62 0x2144505881e9827 0x305e0828a9c982b)) (q (w 0x306642687511069 0x165c41c875110a1 0x14fc41c4c199832 0x216a60ec83b1837) (w 0x1a40094c1f858a 0x30860f5883a80d3 0x1f8260fcc1f1059 0xa644204c2389c6)))) (q (q (q (w 0x148629085f2984b 0x2142593cb2710cd 0x30642f94c2793c6 0x2d165a288929833) (w 0x21025d5cbab11b1 0xb1c4314c298596 0x2d0c42b4c2b909a 0x2144089881e9687)) (q (w 0x1d8c613884e985b 0xa2c59385f28ec7 0x2fbc612880c909f 0x20344e58840964f) (w 0x28f2612c5e517de 0x2c4c3474a3d828e 0x309e4a989e69627 0x220a5bbc60f16ed))) (q (q (w 0x23b6561887111da 0x1ffc431873b1035 0x314260847c985f 0x30ce0c382809863) (w 0x20d261ac2991501 0x20e261bc8630596 0x301c4034a219442 0x20e42a187ee980f)) (q (w 0x30ee06282809873 0x20da61ec59d0be5 0x230a61fc8651392 0x21d2620c87d0a6a) (w 0xb2c4344875887e 0x278c5104c439076 0x1fda622c5f7187e 0x221a623c8130266))))) (q (q (q (q (w 0x2332624c86f0882 0x14c45104c4b89fa 0x313e2a0887e989b 0x150c4034c5191a6) (w 0x9f6154827c98a7 0x21ba1a5c3b10695 0x2d0a62ac88707aa 0xa6441047ab8f56)) (q (w 0x3142404c5790d2 0x4ec15a81b098b3 0x312421e887498b7 0x296e0248a5a90eb) (w 0x9ea5fdc48517f5 0x25d454040018002 0x657e80009893 0x2fec07183a70945))) (q (q (w 0x2bf413d8481091e 0x17d2071c0c7125a 0x61c5fe4c5d92e2 0x317e1c78a0497fb) (w 0x9e2621cc4311b1 0x17d20d1c2a70346 0x165c61b42a78b3a 0x31862fb85f31442)) (q (w 0x3a2631c6750ca5 0x1d9c13885f502ea 0x8bc41640e98d7a 0x8bc41546bd9026) (w 0x9ac6244c659022 0xc8c1ac426b8eca 0x1792191c3c50826 0xa763a18975053a)))) (q (q (q (w 0xbf21acc1850095 0x38a1e2c05500ae 0x6f407144138996 0x9740878316837b) (w 0x4dc0c181b09893 0x60e2bf85e0826f 0x1392558c2a91561 0xbe2272c05900aa)) (q (w 0x20b2633c2850472 0x79432c4c6987c6 0x31b6298889c98d7 0x13c624283db09e1) (w 0xc3a637c1870251 0x42c54e4c71856a 0x42e230825900fa 0xb1c14281e501d1))) (q (q (w 0x218c11c881a81d3 0x1e4657d879098e7 0x21422c1c1850b05 0x3a6433881f01d2) (w 0x6a63ac3e30f21 0x2340094c7780e2 0x21743478846811b 0x13343024c799142)) (q (w 0x26240eb460585ca 0x2fbc2f141d78172 0xc5612e83149313 0x18ec138856d073d) (w 0xe7e14489750d76 0x51e3f681471035 0x4a63dc3a70901 0xc3a63ec2eb01c6))))))) (q (q (q (q (q (q (w 0x26d44604c7f83b6 0x15e414488669903 0x320e2f085e5148e 0x321607580f50159) (w 0x30524cdc99b0c0d 0x11e25f9cbf517e6 0x26a217bcbfb05ee 0x18342ff4bf58c26)) (q (w 0xbe40d98940990f 0x32264b486529283 0x322e4328233106d 0x200a646c53f10cd) (w 0x28f64338839147a 0x2d9a5b6cb6d1335 0x7ac144863b058a 0x2db4610865c96cf))) (q (q (w 0x214038892696db 0x31de0398c76924f 0x1812647c22d1041 0x10cc44646058b5a) (w 0x108c33289f49923 0x2ed41a94c93884a 0x31b452e853110f6 0x18444d44c958bde)) (q (w 0x224c19e8880992f 0x16742c788ce9933 0x326e1da858a8b1f 0x235264ec531177d) (w 0x19945f14c9f985a 0x15044404be388f2 0x219c0f289189943 0x21445df8803103e)))) (q (q (q (w 0x1aac18d491989f6 0x22243a388c48d57 0x74e0e989929947 0x1ff24c9ca8507f5) (w 0x144264a858a86 0x25ae007896a994b 0x207c433896f1479 0x25be40188511182)) (q (w 0x28f627d833d1325 0x1d923bfc77f082d 0x32a61458ca795f6 0x8ac2684cab87c6) (w 0x24c43578ad8995b 0x247449f837a995f 0x1194659c0311963 0x2a9264acc95196b))) (q (q (w 0x20942bc84fb03ca 0x325444988d51146 0x32d46494c959782 0x2f0c64a8cb788aa) (w 0x2ee463a4bc38b92 0x23c263ac8db1142 0xef43c148f19786 0x10bc1f18aa5082e)) (q (w 0x231c3ce8899176e 0x2edc65b8ca4976f 0x172440d884d03ca 0x1d4c4a7875d0e26) (w 0x32043ac86f10df6 0x231444488c10af2 0x28ba478c92311e2 0x19741f1878f196a))))) (q (q (q (q (w 0x2c223c7cc250eb2 0x29743c78bc103ca 0x32d4617478f89f6 0x1d6465186a510ee) (w 0x21344608c811132 0x2cf4486478f8f1e 0x2bac22a8c92945f 0x325c47b85c90f1e)) (q (w 0x14d4415478f91e2 0xde41958c048a6b 0xf2c1b948f186f6 0x265444e4b09869a) (w 0x94429889189787 0x235248cc5dd0b92 0x26242b6857901d2 0x79432e87591796))) (q (q (w 0x32742e480ab17de 0x17241288c2e81d3 0x14c44b74bef8bba 0x117c2ee826304b6) (w 0x13b4478496f8f1e 0x3a630780e891e3 0x25be27d878f12de 0x13ec4b780e91231)) (q (w 0x11ea074c78f08be 0x98c01885dd11e2 0x2d9c38a80b10ffe 0x1d7c31e845f106a) (w 0x2cda48cc5790c76 0x30ac018827311e2 0x2ac4638c2f03ca 0x24645f7860f0b92)))) (q (q (q (w 0x1d643a986a50d72 0x218c2bc82890c76 0x1e3c22f80e91182 0x23c650e85dc81d3) (w 0x3a43d380e91431 0x117c51b40e994d2 0x1e3c07489198c36 0x24643d3496f9432)) (q (w 0x3a64b7878f01d2 0x32ba3d3c5371005 0x219c41c80ab03d6 0x10940418b310a62) (w 0x2466074878f089a 0x2ac41a826515b1 0x218c2268bef0b92 0x318416984ba92df))) (q (q (w 0x30ac46087e30f8a 0x25bc3078b31118e 0x1d4c35286af129e 0x218c2bc863b0eb2) (w 0x134c23489191182 0x11342128083081e 0x292453480e90f1e 0x15a2074c8f70f1e)) (q (w 0x98c2ee44bb8196 0x1194086478f88c6 0x3a62e280e8821b 0x1f8e1018c6b0d41) (w 0x265248cc5411085 0x150442c496f87c6 0x287648c88509433 0xb1c50a8ad317b5)))))) (q (q (q (q (q (w 0x2b4e1288720946f 0x17e256ccb3d1849 0x238a2d1c2cd0b46 0x13643bf4b3181d2) (w 0x15402b82fe8eff 0x1e2e12e878a80af 0x2fbe0f28b3d1415 0xe1a1eec1af07b9)) (q (w 0x7cc47243878732 0x1eae13387aa8733 0x163a13ac1e504e9 0x131c5fa458f8a3a) (w 0x1c7e0f2871e91cb 0xaf2010c1f30041 0xd5c4a442bd885e 0x1a6e0f2869a9293))) (q (q (w 0x2b22355c22b0d55 0x31c0de4ac987c6 0x2fd62f78c44837b 0x1dfa1a7c4e3069d) (w 0x10bc16b477f80aa 0xf3600c83cc85af 0x2e8216cc4e305b1 0x17fa271c215010a)) (q (w 0x16a43078b1d963a 0x1a6e0f9869a9743 0xa4a564c42f1591 0x15c413542938afa) (w 0xf361f283cc84d7 0x13d2602c07307f9 0x2efa612c461020e 0x2f0452e8bef12de)))) (q (q (q (w 0x228465588da92df 0x25bc48b4a5d90d6 0x30ae653884e92df 0x311607b80ed0ef9) (w 0x21da640c7610ea1 0x150c3ff854114e2 0x2fbc46286091927 0x2224460884d07c6)) (q (w 0x32a44634c959132 0x21342528863192a 0x325644c888907c6 0x1844649cc931181) (w 0xb644624c95992a 0x1d644ac8c050b8a 0x197432f870f0eca 0x79464a88c715f6))) (q (q (w 0x2264426842f07c6 0x1f1445988890f3a 0xb6659884a512de 0x1bec521836d082d) (w 0x31143ac88770de2 0x13346528af91416 0x16f425281f3118a 0x2224459842f109a)) (q (w 0xb642e284fb1132 0x2c4c44842d99662 0x23523cec85b1126 0x1d4c4c48c2b0af2) (w 0x7940f98a5d0cb2 0x2c4c450496f87c6 0x1e744b788a310ba 0xb6425f84a51492))))) (q (q (q (q (w 0x1e765e085c51662 0x1d94524828b10c5 0x213446383e315f6 0x12943ce88891132) (w 0x1e7659882d9097e 0x231c4318b131189 0x171425f84a509f6 0x262612f85dc92df)) (q (w 0x21324b7ca4912dd 0xb643ce896f09f6 0x2ac47182d99662 0x1d9c37d81d88f3b) (w 0x1e763ce88e292df 0x137252ec15902dd 0x13761ba80fd0796 0x13ec573c1eb15cd))) (q (q (w 0xe3c0c380129627 0xe4c008818a9663 0x9fc07081bd1662 0xe9c54d8a5b0946) (w 0x2cc6062847b0902 0x20fc3cb81e314fd 0x802615cb4511b6 0x1dfc26f4c9598ee)) (q (w 0x1c2c35a85a309b6 0x1bec4ed894f0e26 0x1d643a9875d0de2 0x12bc21783e31396) (w 0x10bc28f831e8b47 0x6d23bfc4af07c6 0x17dc2f982c30b1a 0x7143bf86c6993b)))) (q (q (q (w 0x1f5c0bf89a113ba 0x168c4a487850f72 0x89a2d1c3e3085e 0x1b20abc22102ae) (w 0x37e1a48afd01be 0x326a4a4c4cd1661 0x78c59e4ca594b6 0x25264a4879c994f)) (q (w 0x168e29885a318d9 0x328c43b8a710f0d 0x297c2d188991182 0x2524491861f17ca) (w 0x168e47b879d04ce 0x31f44a4c38f18b1 0x31b60628c33099a 0x168c5094c7d85d6))) (q (q (w 0x78c32e45a38b8a 0x32a617586029947 0x73417e4cab899a 0x2bf40c54caf8592) (w 0x7140e186aa996f 0x47c0644cb98372 0x1b941c3855f0ab6 0x32625686550c66)) (q (w 0x47e2c58c9b1269 0x1b21c3c5c90b45 0x27122afc07b0116 0x314c46945a387c6) (w 0x1d944ba85e1126b 0x7bc31549c58be6 0x14c43d388c09977 0x29ec39547878f0e))))))))) (q (q (q (q (q (q (q (q (w 0x230446388bf118a 0x12bc61e4a7b9166 0x1b040e2812c997b 0x179461189dd1342) (w 0x1d9c525897d0bc2 0x1bec4a989750e22 0x10bc25781d90df2 0x2ac4041839517ca)) (q (w 0x83416d824d134e 0xb6e49182ef04ce 0x1e840bf877f13b9 0x3044298881f0fca) (w 0x1d643788bb682ff 0x178437c870f0eca 0x20d40f1857916ca 0x10bc0bf881b1182))) (q (q (w 0x1e7416d8be507c6 0x17144918a5f11ee 0x1844655417f870e 0x5fe1c3879d02fe) (w 0x1d4c4a78cbd162d 0x29ec49188f70bc2 0xb6e0bf85c51792 0x5fc16d86110c09)) (q (w 0x17920bfc5c9070e 0x5fc5e142db8076 0x1d4c4a78c6082ff 0x132c21143878bc2) (w 0x12941c3460586ce 0x329412985e917ca 0x245c2ef8c5f0ada 0x187c0bf85dd0c0a)))) (q (q (q (w 0x11ea302c9170bbe 0x1dfe65286c1818a 0x18160bf84550c09 0x114440dc4cb0581) (w 0x274a302c17f0c0a 0x286443348f78456 0x29ee2a0882a93a7 0x16744a34b179072)) (q (w 0x23dc0a38218928f 0xb2c2128083128e 0x96c0d38c39154e 0x11444f441478452) (w 0x2a9e1288a60928f 0x69c5e4859d1389 0x2a9c50d89c5894a 0x171430f817f13d2))) (q (q (w 0x187c5384aa78c0a 0x17725dbc5c513d2 0x2c3c23d4147828e 0xe1c5854b0f8902) (w 0x2edc3d88147094a 0x18140bf8aa71792 0x5fc4a385c50c3e 0xe1e12985dc828f)) (q (w 0xbe43bb82b90421 0xa1421d86d10e22 0x216c47b88128c0b 0x1ec649588b68eef) (w 0x24ae53885c50c3d 0x251e10a83b91851 0xde41bb83ab07c1 0x13444ba85e4954f))))) (q (q (q (q (w 0x78c14c82cb0456 0x78c1158b0c9617 0xb742094bb78596 0x2f8c6528c5f16b2) (w 0x9f20a3c17f028e 0x31462c818b074e 0x51c3bf8bfc8317 0x27a42e28cb4828f)) (q (w 0x51a1d3c17f0996 0x51e0bf84cb0b8a 0x1a600980690379 0xd740348187172d) (w 0x132c2288423084a 0x1a60bf81470b8a 0x27140bf8aeb13d1 0x1a61d385c500d2))) (q (q (w 0x5fc03484cb01d1 0xbac63685ac80d3 0x180a0a3c5c5125e 0x51c074435d85be) (w 0x1a60bf80690992 0x314173808f02ad 0x38c6198012828f 0xb6a071c949018a)) (q (w 0x20d20abc1e30456 0xf7413f417f9822 0x30da1d3cbff030a 0x2fec5a34413989a) (w 0x24be634882e8eff 0x4f229ac5351069 0x1d842f141ad835a 0x130407147618bee)))) (q (q (q (w 0x27a60f18ae4938b 0x31436083a705ed 0x217bc0690982 0x1d9c15343a7818a) (w 0x2f0c1f1865d0826 0x28bc46d42a7945a 0xa9c5a288d510da 0x28b40a3817f03c6)) (q (w 0x171452f80ab05ee 0x20a3c0691492 0x113421280c501ea 0x60348147097a) (w 0x416c84bd01d1 0x2dda000c0690156 0x1a425f80e905d6 0x49c61d40018002))) (q (q (w 0x5c45e40e98a56 0x51e2c8888a802f 0x2cc2153c5af0a51 0xa9a16cc5c50b92) (w 0x2fc446642f796be 0x38a209c8b51136 0x296c0c54a2f8b8a 0x28bc16c85c50d82)) (q (w 0x3a62d780e88317 0x62e517818b0002 0x21ac41e8041082d 0x1065dc88bb1142) (w 0x62e0c582dd05b1 0x30aa16ccc7b1419 0x16be41288cf09fa 0x283645d842f1141)))))) (q (q (q (q (q (w 0x2242023c0471529 0xb644964a2f941a 0xb9c4e242d9818e 0x8ac21886f2925b) (w 0x1dcc435887f03c6 0x242a379c8a11122 0x20fc2bc831b02ee 0x1bcc36288d510da)) (q (w 0x174c0a081550efa 0x8ac0e941778156 0x201c4358c0703c6 0x69a0e9c8d30ee6) (w 0x1df40e9c1d30d8a 0x16340bb852d06ca 0x1bc141815f0156 0xb0c07a80eb0b06))) (q (q (w 0x25244e28013037a 0x11449681850ba6 0x62c2e285c90efe 0x11544c641778002) (w 0x271407a82dd02ee 0x74a0bbc18b0b8a 0x6ac2c68129029e 0x31413f828302be)) (q (w 0x38c16182e705ba 0x1dfc2e480450156 0x62c2e280010ba6 0x21e2071c177030e) (w 0x5aa0bbc87b0b22 0xcbc62c416b84c6 0x415382d90026 0x314587418b81c6)))) (q (q (q (w 0x38e0c580e30022 0x1c6c28d81f90cb9 0x51e0a3888c8317 0xa020dec4c101c5) (w 0x31407c81d3996e 0x3e406f41f981c6 0x2a6c13d40df81ee 0x37c009838f0d92)) (q (w 0x172407180c501f2 0x3a206fc1f9037a 0x37c06280f91866 0x105a06fc0e30002) (w 0x37a0dec89d177e 0x24bc20b40df8b8a 0x28bc02041f9905e 0x407481d28083))) (q (q (w 0x3a607180f9018a 0xd7c19883b11561 0x406f80f90d92 0xb66074838f01c6) (w 0x236c4408579165d 0x160e45188bd11aa 0x1bec4ba89b50379 0x31442f987670eca)) (q (w 0x18022c1c8ed0b06 0x280c2f9424d849a 0x228451785a28d8b 0x2ecc2d146f39122) (w 0x1bcc36288931146 0xeb42c68b35069a 0x47c36485651332 0x2bf40378283071a))))) (q (q (q (q (w 0x4c03683491562 0x130407b84a505b2 0x3140748c330b8a 0x38c26580df01f2) (w 0xcc41a586c8823f 0x1bbc4f742d9871e 0x21fc45d86f393c2 0x22023bfc8d31142)) (q (w 0x228c45e88d50de6 0x1bc141877f0d8a 0xb64009806d0692 0x14b42c6815514d6) (w 0x171407b84a50a52 0x3140748c330002 0x23b406f824d01f2 0x38c26084cb023e))) (q (q (w 0x15942c6858281bf 0xcbc3648a5b1936 0x47c06f834d06ca 0x3a42e284c1094a) (w 0x23da06fc0e30996 0xbac1d340e38d5e 0x47e06f80e9899a 0x164444d874710f1)) (q (w 0xb664b98a56849b 0x26a2128c15104a2 0x21321d3c611099a 0xcac1a34583985e) (w 0x78c115803a8657 0x55a01dc2991216 0xcbc29446c98532 0x181c0788b0f0902)))) (q (q (q (w 0x1dfe07f82fa8de7 0xdca496c0ef161d 0x1884655494986be 0x150446849738b8e) (w 0x41450b49c590fa 0x285e0628afc9407 0x25cc36082df091e 0x257a360c5cb099a)) (q (w 0x1334360c6c1018a 0x2a561758b8e92e7 0x2a6e42a8bdb10d5 0x2a6c4858b691081) (w 0x212a558c9750d76 0x3c43034b2f981a 0x234c26b88cc9663 0x2f2c49c8a3e968f))) (q (q (w 0x28fe4ba8723168e 0x76c18781670361 0x6c62a28c6482cf 0x63c29681670095) (w 0x2d1e008832f0716 0x29b2384c7090025 0xa0c4e28ba30362 0x30c52a8709168e)) (q (w 0x1b9c3018621017a 0x161c5e4847b01ce 0x239c23c85cf0b96 0x1c844b984cd0b8e) (w 0x262c0d885d4968f 0x6c65d18bf30eb2 0xb943104b59938a 0x181c2ff85c7172f))))))) (q (q (q (q (q (q (w 0x2f8e5a3848d099a 0x1d6c64587271271 0x2e8c3a18c030baa 0xbb4240837d147e) (w 0x2714310860301e2 0x95463849398b8e 0xcc429380090362 0x120407380c30e12)) (q (w 0x316c0d84bf193ea 0xcbc0c7852d02a2 0x76c5f883930022 0x24e417287210b0e) (w 0x13345f1858d138a 0x25cc245848f11ce 0x24e62e38b47091a 0x5440b382b50361))) (q (q (w 0x18844e287210b0e 0x4430180e7031e 0xd1c5f684810a5a 0x123449c832d0656) (w 0x239c5a3848f0916 0x59e26689730b8e 0xe2c1ef845909e5 0x30c39084830e12)) (q (w 0x120c4af847901ce 0x2e5a0b3c4cd02ce 0x17fc5c785c7091a 0x63e5c786e70b52) (w 0x2e3a0d8c167099a 0x6c425f895f01e2 0x3bc4af416782ce 0x285a0d8c4c9088a)))) (q (q (q (w 0x1324360432b85d6 0x1124212432d82ce 0x59c264847b01de 0x24b42028424868f) (w 0x9545f543df86c6 0x10b42038b590e42 0xf7c2158423012e 0x122c24786030c42)) (q (w 0x171c0b381b10992 0x6c61968347091a 0x2c3c4b2801116bd 0x95607880f512d6) (w 0x6c2196c0c3161d 0x13241a3848b04aa 0x3d422241b182ce 0x59c2648b8f031e))) (q (q (w 0x8bc55041678362 0x14cc2a288768363 0x59c2e38c4102ce 0x9565e48a6c82cf) (w 0x8821a3c459149d 0xfc0e84247848e 0x2e5c2ff403f8afa 0xf7e22d840c83a3)) (q (w 0x2e9a203c35f0661 0xe7426d44458a7e 0x156c49b8bca8893 0x132629f88c888b3) (w 0x12a2bec38b0025 0x2a0a2bec57d017a 0x149c1b946c184ba 0x1024360813f0252))))) (q (q (q (q (w 0x180c303862107be 0x247c07780e701e2 0x171c2e5857d031a 0x25cc266847908f6) (w 0x133423d80c302ce 0xf7c20483728253 0xe4c1af8479123e 0x4a4024816708f2)) (q (w 0x16b45984129899a 0x171c09488e2827f 0x6360ed878a8253 0x180c31086c10889) (w 0x12342e380f101ce 0x4a420280ef099a 0x25241c943df82ce 0x120448f81670916))) (q (q (w 0x4a420284cd07be 0x10161978b0e87bf 0xf7e2e383df11c5 0x19540ea83cf0b75) (w 0x181c315858d0d3e 0x2d9c16182cf02fa 0x1f243d28be104ea 0x208446888cb0fce)) (q (w 0x116c1b941d590a6 0x2c42408405123e 0x31ac1f783ed03aa 0x2f2424781911076) (w 0x13f442988d71172 0x1d4c35c875b0e5e 0x12344b98bd90a86 0x208446588d10252)))) (q (q (q (w 0x59c2668447113e 0x18820c8c5c707be 0xbb44fa86030012 0x1dc42c6855b06fa) (w 0x133428e81911336 0x1d6c39384fd1792 0x25cc5ec8543100a 0x232c4688129091a)) (q (w 0x171c47185c707be 0x133423c8a2b0253 0x4a62e781290816 0x14b41bb803102a9) (w 0x88404f83768323 0xe4c008835f0322 0x4fc07884f307b6 0x115c20680ef020e))) (q (q (w 0x120c23c816712be 0x11e45158129097e 0x27e0948483097e 0x171c04f818f11c5) (w 0x151c4014129899a 0x3c45c788e282cf 0x4a425f895f0b8e 0x1014240409f813e)) (q (w 0x63e2998c728253 0x21ea0c8cc551119 0xdbc0de41d58a8a 0x13f4635427590f6) (w 0xdbe04f8a66859f 0xdce425842f108d 0x2dba1efc4fd15b5 0x25dc41743ef8472)))))) (q (q (q (q (q (w 0x2312202c85d18f2 0x14e442644098a72 0x137c1dd86948817 0x292c56f88ff09b6) (w 0x1d2c4c589c30e26 0x19ba206c3e30e82 0x8cc1ef44458052 0xf7e0f283de8917)) (q (w 0x1d41ce829b1091 0x290c4eb8b5309b6 0x25d44e187131496 0x1d043a5898b12a6) (w 0xfbc37b895d0e86 0x123621783e30466 0xbe2247c4fd1251 0xf141088647050e))) (q (q (w 0x29d4402428796fe 0x15f648f8b7a878b 0xa1e4be82871205 0x176a373c23311d5) (w 0x7522edc3e309fa 0x322410a47098a7e 0x24542ba857704e6 0x1d0414e8a6d0d76)) (q (w 0x1bdc0f582330e86 0x222c42d882d0512 0x1e343ed8891108a 0x101646e84048aeb) (w 0x180a2bbc54110f9 0x2a9442e48498c42 0x23ae435882903d6 0x23fe4698b671071)))) (q (q (q (w 0x23422bbc53f0aed 0x24e62bb893783aa 0x25262a1853f1009 0xf8c54583c9050d) (w 0x2b7a4afc1eb058a 0xc8414384ad895a 0x15742ad817b02fa 0xb1410a895f010a)) (q (w 0x25642e1863d0d66 0x1974392865f0d0a 0x279a143c1eb07c6 0x2141908adf0192) (w 0x5040bd817d0436 0x16344f9855d0ab6 0x8c440286f30062 0x150443e82870452))) (q (q (w 0x2564342872515a2 0x170c32f865d0d66 0x7ac27e856f058a 0x21a441d885307c6) (w 0x22e4447889f1196 0x14fc3d287c90fce 0x133428e88dd08d2 0x122a064c09f01d2)) (q (w 0x219c464883903d6 0x223444e88d110a2 0x326074809f0192 0x19443118085003d) (w 0x5ee0478246803f 0x150c402815116c5 0x326064853f048f 0x219c40f823907bd))))) (q (q (q (q (w 0x234442888c90b9a 0x3a4064888d113a 0x18344d440c9813e 0x32626680c9050f) (w 0x238a1efc1e315b5 0xd5c25640c98192 0x122e29988c086af 0x8cc144833b0919)) (q (w 0x20e44698851058a 0x1e8445b88671192 0x3a4202888d0fca 0xcee29f809f0192) (w 0x101606282eb04f5 0x12364228c1f0ae9 0xcec26686211465 0xbb40bd433b8192))) (q (q (w 0x3a41678852895b 0xf8c41089cb0ea6 0x21a444788d71196 0x32404f833b113e) (w 0x17c0be8ac08aeb 0x9cc1388b25019a 0x1f243d2883b03d6 0x1bc435c89e105da)) (q (w 0xa2434787590ea6 0x15d40f980e910a6 0x232c44788490586 0xcec44f886911ae) (w 0x133404f88dd0192 0x7c04281c081d3 0x7e32486450c56 0xc0a0bec0c91745)))) (q (q (q (w 0x31420281d302a6 0x8bc1ef415385c6 0x13f40fa8aa48383 0x262c5c285d5083a) (w 0x13242f087590de2 0x8bc40f41f59792 0x6c450743039072 0x20bc44d889d102a)) (q (w 0xa9420241b183ea 0x27c06488dd0362 0x6c60be836f01d2 0x2f240fac4fd1549) (w 0x21440f5833b9192 0x6c429f8839113a 0x6c60be836f0192 0x207a19dc1e50675))) (q (q (w 0x2274428833b02f6 0xb8c4bc81530a7e 0x13341b7817d0362 0x5f647180e90192) (w 0x244441081e303e9 0x15c40a980c51076 0x27c447860311a2 0x5f446b88cb113e)) (q (w 0x32426680e905be 0x176c41d415391c6 0x227c46588d10ae2 0x150c3b841b191ae) (w 0x23440d8824b16c2 0x54c3ce88530a3a 0x324074817d111e 0x2a5447140c9813e)))))))) (q (q (q (q (q (q (q (w 0x237a074c4cd0192 0x54e06484cd171e 0x17543a089150d4d 0x21140f5885b0466) (w 0x2374474809f105a 0x133464380e9013e 0x2aa42e6880c82fb 0x245429581410636)) (q (w 0x32341198b990e82 0xb0c60d84cd190e 0x238c0be815301d2 0x54c2d488e282a7) (w 0xbb45c741538192 0x13340d8c8e302fb 0x54e57a80c902a6 0x7420fac12702a9))) (q (q (w 0x3242668b8f0b52 0x2e3a0a9c8e302a6 0x1bc53a41d185ca 0x263c64a83fa8677) (w 0x1ab4353436f92a6 0x1f241b743df83d6 0xa144c782030fce 0x227c1f1839907be)) (q (w 0x208441d81eb10d2 0x214c04f888f0b9a 0xdbe0e8817d0b52 0x8a4118806f0789) (w 0xd943788a3913c2 0x14ac29487590282 0x235c1cf86ad0d1e 0x20ec43481eb06de)))) (q (q (q (w 0x5f40e880f501d6 0x214c44f888f11ba 0x2e3c5f482c30b52 0x133404f81530f3a) (w 0x2592064c0c901d2 0x1e6c5af40e98122 0x25c5aa894d149a 0x3c4094894c812f)) (q (w 0x15dc0ea415381ea 0x5f41b080e882fb 0x2445be40e98192 0x3a607488e282fb) (w 0x21f20e8c7771059 0x324468854102fa 0x1714064c0e9099a 0x2154512884281d3))) (q (q (w 0x21b7cbbd10a2 0x13341e2c09f0de6 0x2d9c62743df8192 0x2f2447f8bc914f6) (w 0x3ec041821a8aeb 0x128c29680dd0282 0x2c3c1c581eb058a 0x11ec1be8a3f0d5a)) (q (w 0x15d405881290902 0x133454c836f13a6 0x23b41d3811f0002 0xf7c2c68b170bf6) (w 0x37604f80c901d2 0x8921c5c57513a5 0x149c09480ef15a6 0x32404f8001099a))))) (q (q (q (q (w 0x14b40a88720844b 0x27c0648001044a 0x3761ef85fb01ba 0x23aa112c4fd14fd) (w 0xf7e432884109fa 0x216a2bac35f1669 0x1ac05443df87be 0x17242ec85d70b87)) (q (w 0x15d44968b0f01ce 0x24fc48e80dd0002 0x324266809f01d2 0x8ac283821281bb) (w 0xdf451f86ad0156 0x3c416181290902 0xdbc0f583a707be 0x2c5c08f8a9911da))) (q (q (w 0x2f2430182ed0b1a 0x133406e85ff01d2 0xdbe04f80c90002 0x2f9c49f81291669) (w 0x133406e860301e2 0x32404f836f01d2 0x1ab40a0821a81bb 0xdf40418a3f0a5a)) (q (w 0x2c40948481129a 0x274c1c582c503d6 0x2c5c1d3811f143a 0xf140748abb0b1a) (w 0x32400084cd01ba 0x54c1e28097013e 0x32400084cd01ba 0x4842b34097813e)))) (q (q (q (w 0x14ac23d8a5b194a 0x2e3c2d480e901e2 0x47c2668001012e 0x28ca04bc09f0192) (w 0x41418a40c9899a 0x2f4c1448c8c81bb 0x1d644df8c8a81d3 0x86e0748bcb14da)) (q (w 0x2e8c10d81eb17a5 0xc561f18c1b1792 0xdbe533843315e9 0x219a1c5c4fd1679) (w 0xe9e4ba88510d1e 0x1bdc041842d1319 0xe9c356874313b2 0x219c41c81eb0466))) (q (q (w 0x108a1d3c09710a2 0x12fc23d812909d6 0x182c5d143c5812e 0x121c3bc43df812e) (w 0x133604b84bf0c06 0x10121efc3df1746 0x30c2202ca810506 0x2fea283c0970b56)) (q (w 0x1d0c39185070656 0x3232195c0970dee 0x306a283c0970c26 0x181c2c685070656) (w 0x132404b82eb097e 0x150c400432b87be 0x2f241148a6c8a0f 0x74c1418127043e)))))) (q (q (q (q (q (w 0x31419589a30502 0xdbc1ef85df05d6 0x2f242f04127813e 0x14e443141d38bbe) (w 0xa242ef8254843f 0x27c446843310a2 0x238c1768b4884ab 0x8f440f88391006)) (q (w 0x14fc12a82390466 0x29b211ec3df024e 0x10cc433857101d2 0x27c04b861310b6) (w 0x20a40f5821a81d3 0x184c43385711082 0x5445b0421b812e 0x8a4176817b155e))) (q (q (w 0x216c21983e30436 0x8f407480970c26 0x87c1ef809f024e 0x25c309823d10ce) (w 0x10a074c4c915ea 0x10e1e2809701de 0x3a2093c54b10b1 0x2e6459540438086)) (q (w 0x5ee0218caa81d3 0x2b405382590101 0x1fdc018896b0912 0x153427b84f109ea) (w 0x3c407a80eb085a 0x11a4519888d091a 0x180c17785df013e 0xc52053c097097e)))) (q (q (q (w 0x10cc177821b8bbe 0x25c25f860305da 0xf7c021817b014e 0x239442d40a795ea) (w 0x2394219821a847b 0x25c11e83df02f6 0x239442e417b813e 0x29c064809702f6)) (q (w 0x54c54740a78086 0x25c25f80a702f7 0x5d414040438086 0x314303858d1276) (w 0x1d6c39384bf05d6 0x235c46888cb080a 0x29e02180970c16 0xf8c41d81eb137d))) (q (q (w 0x18ec3ac888f113e 0x232c4688571013e 0x184c434860b11ae 0x214c1238043012e) (w 0x86e02188d1014e 0x230c2d6850316d9 0x214c31d87590436 0x12fc44f83e3014e)) (q (w 0x27c3098869111e 0x182c46b88d10ae2 0x29e02188cb012e 0x2d7c5b38a4d1075) (w 0x30c062894d10a6 0x54c058813f01de 0x235c2b880a7078a 0x184c30588d110d2))))) (q (q (q (q (w 0x10c4658097097e 0x15c41c585e2814f 0x239443488d10512 0x133446b88cb012e) (w 0x32ac429883b03d6 0x227c1f180a70192 0x5ec04f8043111e 0x10e04b84bf014e)) (q (w 0xe7c44e87431731 0x219c0f58233074e 0x2144469888d1072 0x2e3c2d482c30a7e) (w 0x182c04f8c7d097e 0x29e02180970c26 0x9cc08b80631281 0x28e44ec829d04e2))) (q (q (w 0x102c14482c5007e 0x1d0448a87430d76 0x8cc074874d0c7a 0x7ac205403f91d2) (w 0x1024477821f007e 0x17a41b3403f8aa6 0x26344a6844b09d6 0x102a061c097097e)) (q (w 0x3a604b860b18fa 0x7ac4ec81cb0d59 0x20c119840901d2 0x182c63e803f0186) (w 0x11a404f80970c26 0x23bc04b8613043e 0x22741708b988187 0x20e44338233074e)))) (q (q (q (w 0x30c42888d3111a 0x184c0218c7d014e 0x6c404f80970c16 0x29e04b8043097e) (w 0x1992061c4cd18f9 0x26344a684810896 0x12fc54780f501e2 0x239401f40e9812e)) (q (w 0x30c26680e90192 0x27c04b84bf143e 0xfe02180a708d2 0x29c50f84cd1825) (w 0x4fe04b84bf0086 0x20e421982e111f5 0x219c44e88c110a2 0x30c074809f111a))) (q (q (w 0x4fc04b84bf143e 0x10c053803f0192 0xfc4728096807f 0x29e63e8042807f) (w 0xc6c009855f1041 0x2fa42958141029e 0x1ab425f8b8f01e2 0x72c3678715100a)) (q (w 0x20ec02182c50b52 0x184c43488d711a2 0x25c30580a710a6 0x12fc0d888e3007e) (w 0x238a01fc0970086 0x25c25f8043143e 0x1e3c0aa403f807e 0x2c3c09480110a5a))))))) (q (q (q (q (w 0x2e845bb860f01e2 0x27c01f84bf0002 0x25c30780c9012e 0x2ebc5b5403f807e) (w 0x1a94357863d0402 0xb2c4e589310ebe 0x2cec65040438532 0x25e00088d50122)) (q (w 0x1ccc64c806f182d 0x15e404b88a3175a 0x1d64378861f11aa 0x177444988bd1416) (w 0x215c2e288db051e 0x25e13180ab01be 0x3f42a0810d1101 0x1d7c037863d1202))) (q (q (w 0x8ac48685790e3e 0x25c30d886d11aa 0x2ac12888db107e 0x406f88570b8a) (w 0x22c204bc2630bba 0x41453a409f87ca 0x119447140a78116 0x22dc029889c8187)) (q (w 0x59429640c99156 0x3d4009830f06be 0x17f404d820b0116 0x264061825d0062) (w 0x4c1af83a28133 0x17f404c82b50116 0x26612e80310186 0xeac15a8c7f0095)))) (q (q (w 0xd7c03e837906ee 0x3d40828013153a 0xc42fe80990116 0x1724471408b84ba) (w 0xf8c44a408b8116 0x26e1fe809987ca 0x632074c1091539 0x414360413f8276)) (w 0x30e06181538116 0x97403e810914e9 0x7d8116 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,136904634491092),(2,1144037462735388731),(3,562982392772861988),(4,7121298996997744017558),(5,1040437629345521833),(6,954871434978828435),(9,13020446866),(10,1531273906991308820),(11,1144042963245850720),(13,210470662604424519479910858758),(15,17176050708345997873207242825979228504721751918122926145060868),(16,69822948220969),(17,14093884491596361850967),(18,11363464596172608692259),(19,12080996517),(23,12396644407632502292552),(28,152837887811605),(29,4612172442924963242004),(30,15089778950057228369924),(31,2089179),(32,345768760017330357363726197819526666141766),(33,314474551308678508387588522025),(35,1135019818925662388),(37,13691617436),(40,1153061708111863998),(41,12618009845614873600022),(43,1441187618913452049),(51,1720444882751512638),(52,1121522766086627540),(53,116560313409685),(58,1243022086335799314),(59,1243039678521843730),(62,905329640121639069),(64,954862087519248530),(67,152835740327954),(68,152837887811602),(70,118210520432791),(74,140203236450487),(75,76775977010484739828949118),(76,119861129420883),(77,12544767872494912315412),(78,12987079838376420630608),(79,1144034160575946835),(81,1724175665335251888982071854546948),(83,7416460413525734621331),(85,2039860),(87,8301940157860812161172),(89,12765570287405265018909),(97,1035938428167299241),(100,103371422700298190344355862),(101,12483649701),(107,140754200109240),(108,1071985916682657962),(110,1153027620231053481),(111,1144051209248342203),(113,15532451278127773425686),(116,65289410719603501168828564),(128,158333969637404),(129,158336117121052),(133,1013420429225042077),(134,1121506819476553876),(137,92367500042293),(143,136903896236219),(144,102266125508775),(145,6789212563826609037448),(146,3652793136153727483908),(147,900825486711464000),(148,1053964373293850778),(150,2535489386385262585726113167835140),(152,1558297154224300058),(155,71335294173751263377039523),(158,98967590576290),(159,905329640121671849),(161,12618144953603694714902),(162,1720444884026613847),(163,1053958869560975444),(164,255039224581488759048977383428),(166,10847144907794660253730),(169,972888033384112297),(171,4611978785392207241236),(174,139104127639708),(175,1071985916615409820),(177,1531273906991308868),(179,11275280496),(181,1121493075581255844),(182,139103053766828),(187,1053952272491208776),(190,14899929289),(191,15436529718),(193,25502392397),(197,127243427452557489923858453),(199,1035933479492067385),(200,1008922878185996369),(202,139101912703165),(203,792374714829109685930913316909),(205,124523344187269095199424548),(207,139103322218668),(209,1067459227311104173),(210,7084378483954025808008),(211,17047027838),(214,130304208838818),(218,1071985916682657955),(219,6491123774564741343056225133461536),(222,103371053738339042088124486),(224,4464553466435654311989),(227,128452426897000134244384806),(231,972878684649226261),(232,767586904509744824182049849366),(233,25503285373),(234,13422764144),(235,2271852719627097044845938371420178),(236,12618144956902162472982),(238,12617996333166656790595),(250,100067035119783),(252,846815672224788684759831724086),(264,2292105426830756147328236197560324),(267,11437233557519181594646),(273,1040432681274646678),(274,563009334230532146),(287,208915598319661),(288,1711436585461309493),(289,77378373745326066475860128),(294,579420623296177006677194563669),(296,136904701305001),(306,102266796671027),(308,1769969080590188548),(309,948299853193923863182257569851),(314,58492968928523164540836919590068617285),(318,7527140881267734954138),(323,140204712902849),(325,1720444882952659003),(326,1720444883556851791),(329,117279824591127128993562628),(339,139653682094278),(340,112163139592379),(343,112162871140533),(344,139101912670395),(347,38388007003771790749769793),(348,12986944728738331893789),(349,8523224525002375504008),(350,106390158108042179646234701),(352,14899937495),(359,1860045475479511093),(361,1720444884227678255),(363,58488323967010291634766443788879757316),(364,1040432681274646694),(365,4611956265194912890900),(376,4685968444013859700768),(378,7748752016769568874162904248098877),(379,9371999958765279658130),(385,819754096349020217),(392,13020446871),(397,11437274093764252966950),(399,255044061096568095639962312757),(400,30830375736082308503060484),(401,1468225710895726663),(402,12027736557651680100423),(404,128451984265228652957433923),(406,1053964373293809811),(410,11363685296194319745077),(411,12617996333166656446483),(413,7416419872882147115029),(416,11953868503918762827842),(419,9445746397716005167297),(420,14966816955),(421,121510263587013),(423,58487999441027179066981026689173209092),(424,103367843446410118131474505),(425,463922444504834121),(427,103366958043227526810738767),(428,1058458075168858268),(429,12027736546106405347394),(430,1153061707239137467),(439,117661972242521),(441,8265105217602691178554),(447,14647174186978827886626),(451,140754200232119),(460,1116998272918429749),(476,11437553315291949621270),(478,14094897809208430493775),(479,37782510954694208806887456),(481,68623971425746554798507029473423130630),(484,12618072894360322195535),(486,567654461237064957555437951453100645679110),(488,98967321714740),(491,14647124667723489001476),(492,12396716465226540220488),(494,15906611389),(499,1040453574143320214),(503,563016479780905013),(507,126455917715508),(515,1040442578087477443),(518,7646777934906420604802055067402286),(521,623992510225384299524386553962),(522,3137883),(526,12080586804),(532,8523395679932774949014),(546,2877935295168879149072),(547,1040453574143418569),(548,12986944728738331992133),(551,1116998272919437369),(556,579393721376191069620806434876),(563,311994441502579288906634756102),(565,2535573579910046760885642171220018),(581,15436030064),(583,32342234058941789287006258),(587,123709890928812),(598,17114259637),(603,1062978718233223331),(605,1062978718233215141),(616,1030031402612367521627907743794),(618,23690453100),(619,1630365194897940554),(622,7139905892230240631855293500473432),(625,421967250557172199599835668075929242042372),(626,193520556769297),(635,9445746397715736625312),(642,4694447075082885402826061706540818800977166340),(643,128654135664746),(644,572025879535640670),(645,69958594530104525375331509517569540100),(650,14093884491595489140783),(652,242662847204281874212022796308),(656,14093884486098266865735),(666,126457260458038),(676,37783101309051364413423684),(680,38387564133289736123572297),(683,1711436585461260333),(699,16644636785),(701,1474612),(702,8265096219756802392200),(704,9408852909568317587649),(705,93095774477393747963609190),(706,16644833376),(707,16913375466),(708,981901272838471763),(711,1144042955796766823),(718,128658296529007),(720,1040455223880638665),(721,3468384250459064942612),(723,1153061708312879291),(727,628949710917649014663536869502),(729,8053252101),(737,65289816507438526505377942),(756,1058467972988494019),(766,8523224523902394065032),(768,14966784183),(770,2574677074154824625813154685754525058365538306248885190660),(785,14351864145614343290884),(786,25301065836),(787,1711436585461358651),(788,314466089897996495040929120318),(789,14647012050793696116740),(790,14794586003383372529668),(791,14942159955973048942596),(792,14794631044877875544068),(793,1842015131635154950),(794,229256563531829),(795,170982447259701),(796,11437553315291882373142),(797,1711436585125814331),(798,3547457),(799,15237582610421116452943),(800,16643915817),(801,2031784),(802,14315015698961427202052),(803,14499483139698522718212),(805,1121523313560445097),(806,14942204997467551956996),(807,124824616366432827151122451),(808,1751943139087745030),(809,1270064574820999191),(810,1783468336479338502),(811,233103042428978),(812,227055728476210),(813,9298059801250782437461),(814,231453774987314),(815,235302065684530),(817,3219733),(820,3186967),(822,421968579764885573702909716409178027851782),(823,23576045938023457989197830),(824,3350807),(825,1751932142763597842),(826,3219739),(831,1116998264529788969),(832,1878059874593202226),(833,3350817),(836,3252519),(838,14093884482798926389303),(839,208915598417979),(840,3219755),(842,2877980331165824024582),(843,14093884482799194873911),(844,3514715),(845,7084112708346709450794),(846,229256563482677),(849,13909268418326325510214),(850,3449141),(852,3547445),(853,19647332235249081842532390),(855,3449143),(856,38388006945224995862224951),(858,1531272257522278419),(859,38388006945224995593953350),(860,3383611),(861,3416379),(862,7822239241349198676025),(863,3383643),(864,7969898769481842557078),(866,572025879535534140),(867,193137991266184148706750758918),(868,562985691240636436),(869,1148544911525994665),(873,14093884482799194873915),(874,3416411),(875,229254751731762),(877,3187015),(878,3252551),(880,3219787),(881,1878059875398467634),(883,819747499278868537),(887,2892117),(888,3449173),(893,3449175),(894,1071986469458370723),(896,12618117935304666701846),(897,11437553318590417379366),(899,1711436585125765173),(900,1638521),(901,186922882998277),(905,3514721),(906,96718677764131257345040425),(908,3416421),(909,3449189),(910,3449191),(912,1638568),(913,3416427),(915,3481963),(916,4612231002365173882933),(917,14093884491596361900119),(919,3481969),(920,12987079838376621965392),(922,11363487116369903132708),(923,130857655943341),(924,11363757335096324431908),(925,1387144423317872681),(926,11363757331797856657449),(927,1135037963753324746),(930,11363739320698083385380),(931,563012081667448905),(932,11437553315291949621286),(935,968378385838825619),(936,1720444882952609847),(938,27985420396),(939,15704498285),(944,4686036004055584063548),(945,14094366416893698367582),(952,9150409311109021220904),(953,100063880609846),(954,495231026451139549156596138038),(956,14765744319),(957,69516998114954769758257180),(958,1121506819476553878),(959,96717644530288698296041501),(961,6896264403968924597276016814497796),(963,15436415089),(965,905329639786094756),(967,140754200305833),(968,38387453497865138430500917),(969,972888033719287877),(970,4685968444563615531058),(971,1144042956669296749),(975,140204444491991),(977,14094177263506634293307),(979,11275206759),(981,1144019870682701883),(983,7969948313477736579208),(984,15034024032),(1000,1148548761762881719),(1009,242661032893111665791353634836),(1029,119860459299015),(1035,119858042642522),(1037,14698610903),(1063,14094348405790032511035),(1082,1008922878186299481),(1134,1117015867253227609),(1136,16644882552),(1137,2031846),(1138,17114603713),(1139,1117015867253129305),(1142,1008923978503880793),(1144,140754200232136),(1145,15033376864),(1146,118761685827767),(1147,11437274093764252966934),(1148,7969817691493806293128),(1150,1148557009912447166),(1153,1765453937969856518),(1154,193138595101796551330933817348),(1155,1008922878186094661),(1156,2285845),(1157,1711436585125814325),(1158,1711436585461358645),(1159,1720444884026351671),(1161,1148557009912447198),(1162,3383607),(1163,16711991420),(1164,109963645952058),(1165,17780270336038497287032724371525386244),(1167,15034097867),(1168,3137877),(1169,15436873824),(1170,1121520016770474167),(1171,1764780104064937907077560326832147),(1172,29622150964808873643917362),(1173,9372067508910460240041),(1174,1053964373293809815),(1175,963886880704323638),(1176,230905830973493),(1177,15033229408),(1178,16912810108),(1179,16644636784),(1180,2031816),(1181,1630365194897940522),(1182,1342104578082299938),(1184,29231214808626033813761762493379106538569716686866),(1185,1040449725718405270),(1186,1720444884227702831),(1187,767580859659038056000489144342),(1188,16644374641),(1189,828755251310133297),(1191,3383679),(1192,3137913),(1193,3416405),(1194,130857387237539),(1195,217903139613430014108099821588),(1196,3514709),(1197,210564597612600),(1198,4464508429339667660820),(1200,1058467972921188506),(1201,209465488818238),(1203,1148524020133961878),(1204,10441199443482421362692),(1206,1148524020402397338),(1207,14130777970946345705494),(1208,25703719020),(1210,3416445),(1213,31132865413871204544430121),(1214,1531272257656758277),(1215,1035951068121260128),(1216,1720444884227965007),(1217,15436677233),(1218,210015244378174),(1219,13422690407),(1220,1153058408301600937),(1221,3449209),(1223,3416373),(1224,27505423845216315590795287),(1225,3615958201949028384818),(1226,126458199416918),(1227,1139541563380416668),(1228,121510263562434),(1230,11879645349),(1231,130857387614409),(1232,1720444883154165822),(1234,130857387352233),(1235,869297544769233046),(1237,3121493),(1238,20737663036),(1239,869299193969451174),(1240,14093884482798926438455),(1241,229253677752355),(1242,25502392433),(1243,8523265057399021838472),(1244,11585118262331840045082),(1245,1720480069539602519),(1246,14228742341),(1248,187475256262750),(1249,3383639),(1251,1445724207110955067),(1252,1720444882952658999),(1253,208915598417973),(1254,57491281268285435705404506314727538692),(1255,7748194939218750706892167624916998),(1256,25502392427),(1257,13423345728),(1258,38387453335714659312222246),(1261,231452701007907),(1262,1720444884026662999),(1263,210022760964190),(1264,1531272257656758292),(1265,1720444884228071518),(1266,12986944727088997507152),(1267,1531272257656758340),(1268,1724932538856038453),(1269,7969961814379067605128),(1270,38386863053415099488682022),(1271,12987016787982040096841),(1272,12987016787982040080457),(1273,864792294867648648),(1275,16711123056),(1276,1121514516997472392),(1277,3121505),(1278,4612122919274195419168),(1279,209465488818270),(1280,572025879535648862),(1281,869299194305052841),(1282,1144044063496650954),(1283,4611956265194912890921),(1284,1884328),(1285,208915598368821),(1286,9298167937122211405909),(1287,208915598811243),(1288,1148557008100139191),(1289,15436513332),(1290,1720444884026400827),(1292,109964048605248),(1293,122060287959223),(1294,13423296570),(1295,1153061708111864030),(1296,1144019870683103295),(1297,118210252169385),(1298,4612194973569497317449),(1299,230905831325756),(1300,11363464597822077575204),(1302,15705358435),(1303,9298167937128117272665),(1304,102266795630643),(1306,1531277205727518793),(1307,4685968426419324624922),(1309,11437274092115052650534),(1310,3800425642686123941938),(1311,126039814907786119481245770),(1312,12752191671),(1313,1531277205459083332),(1314,140203706269847),(1315,102262970884154),(1316,16711950529),(1317,15495828025202067570717),(1318,1040435979809480854),(1320,14094177263506634424379),(1321,11585127268431583174682),(1322,1040437629546848425),(1323,1040435979876753577),(1324,116556622045268),(1325,1135030266232471725),(1326,69520023849408354581758088),(1327,15436775508),(1328,1153058408234557624),(1329,68010268698602297154412704),(1330,136904701567177),(1331,14228070484),(1332,15436562490),(1333,954869236425367636),(1334,4612231013361833705528),(1335,972891882211803305),(1336,140754200109225),(1337,140754200305848),(1338,7416419872882147115156),(1339,4685954936513512489010),(1340,140754200223928),(1341,109963377516598),(1342,572025879736967262),(1343,563009333626552370),(1346,123156577525856),(1347,12617996334815991488582),(1348,12618144953603694714950),(1349,11437481256048577101871),(1350,208915598319645),(1352,963886874597425235),(1353,103915929772194),(1354,1148547113099706555),(1355,15532428756830967447588),(1356,14228717652),(1357,777502514082241996283697340442),(1358,7969898764534040232084),(1359,210570704822356),(1361,12886352043),(1362,4612172461069052846130),(1363,1008925077277294728),(1364,11437260581316170539046),(1365,1144037465285902431),(1366,819754099503210553),(1367,864790095776915513),(1368,1032518162175030324116823908378),(1369,231454110531634),(1370,11275280424),(1371,1376377),(1372,15973802055),(1374,1715923141182242890),(1375,38388006868658302893932597),(1377,1008922878186037335),(1378,8043744285420178628660),(1379,4683302148164747874172463977097869418901323780),(1380,3579078225700204445769),(1381,229255087276082),(1382,138553901154417),(1383,126458065084500),(1384,1531272257522516045),(1386,1053952271081807953),(1387,136903559970902),(1388,58035302341014279319863346),(1389,4464553466435654320178),(1390,14228455508),(1391,12617996333166656921670),(1392,22971951954095916567363588),(1393,16711024724),(1394,210563054059570),(1395,4685914399168258334775),(1396,15436415097),(1397,136904097587401),(1398,11363640238757300838436),(1399,139653412798577),(1400,15435956265),(1401,138555176222804),(1402,14362288214),(1403,38388006895682099480059957),(1404,37782510954694210216222773),(1405,1878054926186668085),(1406,104466155413658),(1407,93090424349583742737989661),(1408,118210252177591),(1409,1693419986250801193),(1410,127008023158985),(1411,12986944728738331992137),(1412,972888033584619591),(1413,65289926931167547056644149),(1414,943375599862390902384969048114),(1416,11437274092114985525286),(1417,4685936917166395187255),(1418,4686036004055584088123),(1419,13423263798),(1420,170980635459634),(1421,242661033077579106528583368726),(1422,17181958382),(1423,14630576218),(1424,136904230830164),(1425,12617996333166656921622),(1427,864793395117137981),(1428,1531277205459083284),(1430,1693419986855043128),(1431,114856217842503288603115616),(1433,4686036005156035239995),(1434,1121510669915046084),(1435,122060556427291),(1436,136355146301539),(1437,127008023060630),(1438,209463542431794),(1439,127008023060663),(1440,117659019386966),(1441,9371810782839703584831),(1442,1144031967324389459),(1445,7748194934382457060565698182512646),(1446,210564865810485),(1447,14093884479500391555127),(1448,4259921471595435746107390518000395838294114308),(1449,12617996333166656397331),(1451,127006546518185),(1453,96718677547956825762471968),(1454,1751954682080706564),(1455,1040449724778561682),(1458,15385147555811403907122),(1459,4612172442925231693850),(1460,4612172441275964235802),(1461,93696436785893249061896230),(1464,115463853326510728799469615),(1465,11363487114170745634861),(1466,12987016787981838770249),(1468,1148544913002635465),(1472,12544182334724164427853),(1473,11806208975238511067165),(1474,1531290399598616596),(1475,12987079838376420630560),(1476,869299194237984938),(1477,6936804533563641110676),(1478,972878685320314901),(1479,1148547113099706558),(1480,136352462291090),(1481,12618117935304666701894),(1482,12544767872494912315460),(1484,1693419986183954488),(1485,945890769034245210117151350866),(1486,11363640236558076231700),(1487,37782916629923850497703956),(1488,1148554809949610209),(1489,16912449657),(1490,16913465468),(1492,1720444884228071486),(1493,9372063005311704694879),(1496,314464276250909056229360156710),(1497,9371954913422955495513),(1498,1144037465016631391),(1499,115158154280077014652608565),(1500,9372081019710214209631),(1501,230905965428798),(1502,963886880972759098),(1503,117661972168787),(1504,12483092538),(1505,15436791894),(1506,9372062984418702459000),(1507,17046683769),(1508,16913350765),(1509,208922913775676),(1510,17047683198),(1511,139654620758129),(1512,17047289982),(1513,12483239994),(1514,16644522042),(1515,9371765743541136859193),(1517,11584848046354197815322),(1518,777501304935034428973220593690),(1519,9372080998817211940988),(1522,17047535742),(1527,563003834994483253),(1530,14094366420192233250910),(1531,9371900854832117121108),(1532,1135024768069632083),(1536,1062978718233223341),(1537,1711496514147663997),(1538,12544182333624451244061),(1540,9297996782744386895935),(1541,7084387493899240202298),(1543,15436611648),(1546,1711470125062791280),(1548,14094348402495188885598),(1549,12214804534),(1550,16644489270),(1551,7822284278442500808763),(1552,1116992771199557683),(1554,1153045214564942025),(1555,1878049428964286532),(1558,837768498012741744),(1562,14020088508102268690485),(1566,1720503715952058462),(1567,115461049714214774791553118),(1569,9372062987717371166783),(1570,136904164581545),(1571,954862088324022309),(1572,9445746381770938777769),(1573,138554169589859),(1575,138551887888497),(1576,16913072252),(1577,138549740404849),(1579,9150449850652828827709),(1582,572025879535648830),(1585,1769964133459124247),(1587,96718529974004236287385648),(1589,1860040527677186101),(1591,1058448727910678691),(1594,42208100588053018892130434807633502261),(1595,25692219556204164505796614),(1599,58337681405931763935813792),(1600,1715941283325239351),(1601,208920095703165),(1602,118760075100296),(1606,12885893184),(1607,9150395774467387613225),(1608,954829648972947543),(1609,140754200346726),(1611,140204444467393),(1613,138554371711148),(1614,14094370921041806483550),(1615,1144016572014461040),(1617,1896069324696117301),(1618,1135037413259452628),(1619,1715925339601297461),(1620,140754602934459),(1622,8438017250200514750689917654179890),(1623,96718234826095758131191840),(1624,623989487837070853589861736584),(1625,623989487837070853589861736617),(1628,4095469951328339796015),(1629,119988322814695694584037380)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2476082 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22e30682e50625 0x116c230857d080d 0x2e440a980310186 0xc42fe815308ca) (w 0x2e420b2c0c304ba 0xd7c5c8417b8686 0x54c232817b02ca 0x30c12e80310bfa)) (q (w 0x1f603e813f0096 0x97403e807b014d 0x97403c80a680fb 0x30e04d888e814f) (w 0x814061822f1835 0x2f3a09fc953131e 0x1be43b281bd0ec6 0x12042bd8aab027e))) (q (q (w 0x149c4cb839304ca 0x3c0068375069a 0x4ac02480450102 0x32c30e813d00de) (w 0x118422d8453014a 0x3e4078842d08ca 0x321407a82dd05ca 0xc1c4db81710f16)) (q (w 0xc412e807d060a 0x23645eb85d4801b 0x32e3a187650bf2 0x4f2053c0a70025) (w 0x4fe0b8816f03b6 0x22144488af71125 0x30c04d8bd31026 0x161455580cb12a6)))) (q (q (q (w 0xecc4cc85ed08fa 0x1634293857d06ea 0x1bec29f81bc82a7 0xf8c24741659776) (w 0x223c44f8bab1196 0x2d1424788ce82f7 0x1de20b2c1651146 0x5ec0b28aab02da)) (q (w 0x14a41a685d1132e 0x12c040800f02a6 0x99407880f90586 0x2d141ff408180de) (w 0x24bc1ff41539126 0x262c2ea822f0d7a 0x254c0a985f90ece 0x254c06541538196))) (q (q (w 0xb0c2bd81530186 0x163423e83331556 0xd7c294857d06ea 0x54404080a701c2) (w 0x3e4172800d14e2 0x414052806f01e2 0x4fc16e818901ea 0x1e2c180803104ba)) (q (w 0xc5a040c07d027a 0x2040ed878b0356 0x1184006825d020a 0x3214216845b08a6) (w 0xd6a006c03104ba 0x2c8c20b866f0006 0xe31986df07c6 0x21ec446833d1729))))) (q (q (q (q (w 0x11a4216846508ba 0x540fb85e48103 0x1be44a989750dae 0x2961f584fb1646) (w 0x21ec04180eb0ef9 0x9444608353014a 0x207c25385c511a6 0x292053c42f0b92)) (q (w 0x171411088d30106 0x98c2e480a7103e 0x1e4a052c4a7085e 0x78c18f8993069a) (w 0x21ec27d83eb0156 0xc4052883906a6 0x23041a9887b08ca 0x286a052c42f094e))) (q (q (w 0xc1c58040a7898a 0x23dc41c40c393f2 0x32e5108867103e 0x4f65288c0b0be9) (w 0x272416580e30ecd 0x1314226842481c7 0x59604c858882a7 0x5b641882cb10bd)) (q (w 0x302a0bdc33d10fd 0x220a0c6cb430f56 0xfc04cc1650132 0x26ac3474165968a) (w 0x6c625786288357 0x129c41f803f1061 0x1845b241cb895e 0x7dc5ae86d68437)))) (q (q (q (w 0x18c4333821b00ea 0x66406a83a10c8a 0xf942f285e107f6 0x26220fbc97512a6) (w 0x156a10dc61b08be 0x22aa10fc3830b3e 0x17ca11ec8730a82 0x3dc2134247879a)) (q (w 0xa761b082558846 0x58e0bd8163115d 0x298a15ac2331659 0x112c21442e1892a) (w 0x1140c289968603 0xc160f2897a808b 0x782183c69509bd 0x11241fd41a98352))) (q (q (w 0x27c43778a34862b 0xc7e2a08872862f 0x200a195c531114d 0x137a1a1c87b14e2) (w 0x7142fb4353886e 0x85c3da43678be6 0x27aa10bc0290056 0xe2e0188a1b01da)) (q (w 0xe4e436803f10bd 0x1d421cfc3e514fd 0x6740ef43a192b6 0x77e25a88ae833b) (w 0xe8e08784610d81 0xe9e2f084b51901 0x23421d5c53f1155 0x172449c43c58b22)))))) (q (q (q (q (q (w 0x64426d43cd80fa 0x1016255888687bf 0x212a204c4ab1901 0x1782205c8330ea2) (w 0x61c13f4427957a 0x22140c88730830f 0x29020c8c893110e 0x11262fb84298586)) (q (w 0x12a225c299181d 0x36e13d81a301b6 0x22720d1c4ab1401 0x3c413c40a5814a) (w 0x28d443d427f84fe 0x230418b8876889b 0x8f61f2823c88bb 0x27221efc3df110d))) (q (q (w 0xea41c8447d93d2 0x2aa21d4c5670ad6 0x532246c1eb1632 0x12fe27d84958a02) (w 0x1caa264c9fb16e9 0xfc41244cd92de 0x13ae40a8ac5095e 0x13c6087846109f1)) (q (w 0x36e1da83dd01b5 0x14c1dac99108e5 0x1d643a986fb0d7e 0xfac25383bf1416) (w 0x13e630885a6877f 0x9943528ab30b05 0x226425a88a68a73 0x27e04f88928a97)))) (q (q (q (w 0x2222036c06d0025 0x22122a6c8a707ca 0xb142464405880a 0x126624c81948abf) (w 0x287a2bac1e50cbd 0x246a2c1c05101f2 0x3ac27b45858706 0x78c11b804289ef)) (q (w 0x162621d8a3c8087 0x236c440843b1449 0x7ac50e459f91aa 0x150444e45a7962e) (w 0x31d441145ab90e2 0x16b6625889110aa 0x132c007c00f0659 0x2a6455285aa865b))) (q (q (w 0x93420945a78b4e 0x169c27e88c91116 0x169e5e88c511792 0xfc2e280df04a2) (w 0x32c22d5ca490002 0x16ac0188465188a 0xbda2d5ca490b8a 0xfc295814f065a)) (q (w 0x24b217bc0010b56 0x1294211842506c6 0x314417b858d1402 0x115404b8bc914ca) (w 0x401f85c50b56 0x187c53c85a685ef 0xcb601f80df0b8a 0x2c424084e708fd))))) (q (q (q (q (w 0x1d9451f8ab106fa 0x17145e480ab027a 0x25c211c03f031a 0x37c19684630f1e) (w 0x94417b8263007e 0x300c2d644e78002 0x16bc09e876512ea 0x16ae22a881a8b4f)) (q (w 0xcb2273c58d09cd 0x170a196c2f704c6 0x1724153812901de 0xcb423181070982) (w 0x26941318001007e 0x3a094c00109ce 0x53c1af8013188a 0x169a007c52b0a52))) (q (q (w 0xbdc06f85c50846 0x25c12885c914e2 0x4a4532803f08ca 0x163400742a78002) (w 0x3e0008129054e 0x72c41741298b8e 0x78c0bf41cb9066 0x15a4405857c854f)) (q (w 0x2a8c0f081a90092 0xe2c05242f782e6 0x1cd441c832d84a2 0xa6401882f70256) (w 0x171c308888d10ce 0x1a9426982630bba 0x21ec2f0875908ca 0x2232211c03f1156)))) (q (q (q (w 0x20e2196c5c7065a 0xf9419684e79946 0x11942e3888d09fa 0x22ac43d85e10eb2) (w 0x108e21188c9007e 0x171446989d10785 0x12ac3f287c70a3a 0xb9c51145a787ca)) (q (w 0x15d40f188511072 0x169c46084fb0cb2 0x1bb437889590eb2 0x22ac1f288d5089a) (w 0x29722d3c88d0b56 0x1a6464e8b9b1526 0x197c464876510a2 0x13ec53b86d715ce))) (q (q (w 0x299441c88c103c6 0x24ac53080310186 0x22ac25583e50b4e 0x235426982630b56) (w 0x2932061c1f3111a 0x286a210cb5f0842 0x16b622a85a781f2 0x23d42d6874f0841)) (q (w 0x108612984551436 0x16b64988299152d 0x234a2d7c13313ee 0x115443385c51616) (w 0x108441c881f11aa 0x30c52488b68b87 0x26b410045d18b8e 0x170c2e887208403))))))) (q (q (q (q (q (q (w 0x22322e1c5c9103e 0x1d6437885c7089a 0x183c43388b71396 0x170c01f88ab0c22) (w 0x172440f88d314ca 0x1714532845511e2 0x108c2898ad88b87 0x171c4468a351486)) (q (w 0x22741f5873b1006 0x1bc40f281f30b86 0x2ac4e587590d4a 0x219c30788b710a2) (w 0x22ac30488d30c22 0xba45204423807e 0x254c0fb809a8a27 0x234c3f287c70f42))) (q (q (w 0x25a204dc88d1156 0x17941cb80b70536 0x1afc3ac847108e6 0x9d20fbc6ed0de2) (w 0x7dc4f38333166a 0x136c042834d0796 0x1c3c02981bd0572 0x2234217809b0df2)) (q (w 0x129c1f587e50f42 0x22ac46988b7113a 0x281a0fbc8390b86 0x9d640f829903c6) (w 0xa6e13385c703ed 0x108c14d82530a25 0x1844304860f10ce 0xe5e1c3829b807e)))) (q (q (q (w 0x1bc4211c931103d 0xe5c232844d0b92 0xfc45585c7111a 0x11340d581f6872f) (w 0x22ac45b85df07ea 0xfc2e3888d01ae 0x6ae45b83970536 0x98c12d82751005)) (q (w 0xe5c41c81ab0452 0xb7c18941ab916e 0x1c10088510506 0x1e0f1822d0266) (w 0x14a427e85a91191 0x1c1a1833d1326 0xd3407e80ab03c6 0x1be438781bd09be))) (q (q (w 0x177c1f588390136 0x98401f88ab094e 0x171c446842f0536 0x170c44e81ab10ce) (w 0x2042ee4007916e 0x23244e887590de2 0x98400382e300a2 0x22ac2e181ab10ce)) (q (w 0x139a003c29b007e 0x219c4858759070e 0x2f2440f84fd1492 0x118c5d085c91192) (w 0x170c44e83eb000e 0xfc45585df0536 0xd9c183400793ee 0x253c31f870f1496))))) (q (q (q (q (w 0x12bc37689530de2 0x22343e388b71486 0x10c419e8a4911a6 0x2efc2e280d710f6) (w 0xbbc13085c7111a 0x1c46a85c3113a 0x26c44908a428103 0x22742ee8463116e)) (q (w 0xcf4433800711aa 0x171c44680d710f6 0x6ae2e188390102 0x200c40f81e30b5d) (w 0x6ac114826304b6 0x20641c808110ce 0xd9c583812d0bc9 0x253c38787590bee))) (q (q (w 0x290c37689530de2 0x22da096c431095e 0x172440f812d14e6 0x21ec19e85c511a6) (w 0x171c446825301ae 0x227400388d5041a 0x2043d087e50b86 0x170c4f3889c8103)) (q (w 0x1bec31f8002825b 0xb2c16687590ea6 0xf8c25a8abf0bca 0x2e3436441ab8532) (w 0x29bc018883909de 0x37c616826304a2 0x234c30f81ab1156 0xcf443d84650b8a)))) (q (q (q (w 0x1f1c1fa812d0666 0x170c44e851d0fca 0x7cc040800711aa 0x2a2096cae310ce) (w 0x6ae0ec8083020a 0x25d404d80df1829 0x21ec23281ab0df2 0x290c4f0806f067a)) (q (w 0x7cc46a889d111a 0x1c30d88b704c2 0x4b430b88d30b86 0x4b605585c70102) (w 0x17240d5c42310cd 0x20430d861511a6 0xc1a0fbc12d0de2 0x292c1b3863f1396))) (q (q (w 0x207c4fb8759129e 0x22743e38bbf0b92 0x1c3c37686f111aa 0x2ed445b812d12a6) (w 0x171c2e1800703ee 0x22dc2178ae2825b 0x170c44e861b03ef 0x1d4a12dc12d0102)) (q (w 0x12d42f285730786 0x2bb445583f90316 0x8dc09980df0412 0x1f943e38803193e) (w 0xa640f9888d11aa 0x10443b040df8d4a 0x139c065822b066a 0x37c12888391442)))))) (q (q (q (q (q (w 0xa640d586a50d5e 0x171c5df80ab03e6 0x23542e1889d0a3a 0x96c433812d000e) (w 0x234c30a81f6800f 0x2274040812d000e 0x131c30140818b86 0x2bc2096c60f01bf)) (q (w 0xc6a099c8030102 0x171c00041ab8c6e 0x7da104c8ab03ef 0x1a7c0db41f78102) (w 0x18f408683d701fa 0x1bc09a812f0cba 0x55c10087590ebe 0xa640f1822b1396))) (q (q (w 0x56c43387c70f42 0x27dc0fb88ab0266 0x2ac04088c109f6 0x12d450d889c825f) (w 0x253c46a8449094a 0x179445b87530c1e 0x414c88ab065a 0x4bc41c85c70156)) (q (w 0x27dc099826314e2 0x4be232808110ce 0x22dc44680c30149 0x29c410d85c70c22) (w 0x23043d3812f0102 0x20410480ab0102 0x4be1df8850814b 0x20446080a5130d)))) (q (q (q (w 0x29601f88aa8103 0xd4a099c081126d 0x66457040d381a6 0x10344a7836682af) (w 0x207a0dbc4370e82 0x8d4117880300fa 0xa0fbc08111a2 0x27741b38adf0a3e)) (q (w 0x8264a789c30c7e 0x90c105807d1339 0x7f414180fd103e 0xff42f2835300de) (w 0x82437687530e1a 0x175411481f71072 0x23545da861d036e 0x10dc17787e50f8e))) (q (q (w 0x22341b5808111a2 0x116c469840f177e 0x207a104c4d30266 0x20e44b389a7025e) (w 0x1754041822903ee 0x129c37c87431646 0x82401f88ab0136 0x10dc20782ef11a6)) (q (w 0x116c446808111a2 0x88c471409b8266 0x20e4114808f0102 0x2c0c40185d503ee) (w 0x4cc04088d1086e 0x1f40b3412f903e 0x204468812f02cf 0x204320412f8266))))) (q (q (q (q (w 0xfc46a42099006 0x134c20781d90192 0x21441da83528193 0x284445589a7094a) (w 0xbbc04088d1007e 0x834041840f177e 0x148457d42358496 0x90c4d388508487)) (q (w 0x2b7c00481511182 0x8d446a8bb51376 0x92c104807d103e 0x26c2078bbf09a6) (w 0x1c4c4a787430daa 0x270c06480830e96 0x116c446812f0e82 0x20446884370266))) (q (q (w 0x138c16a83068013 0x1f1c3d081e3180a 0x134c5da88d50fca 0x14f4401409b881e) (w 0xd5404d881f00fa 0x1d0c4a982ef06ae 0x7dc3a58713122a 0x10dc4e18adf177e)) (q (w 0x116c446808111a2 0x20e409787410266 0x103c2698bb50012 0x2040b388d08013) (w 0x19ec36d835a8137 0x136c0ee81010776 0x10dc56f8a4306a6 0x2404d881f180a)))) (q (q (q (w 0xdac26982ef176a 0x1d2c389874312a6 0x1d044e1840f177e 0x4cc22d888d025e) (w 0x2604088d1086e 0x34408086830dd5 0xd4c5c083bb07b2 0x129c4f28b93170a)) (q (w 0x1c4c004803f1156 0x1d043a589531386 0x10dc177812f0e86 0x22341b5808111a2) (w 0x2ed2004c13308b6 0x103c26984a7014a 0x170421e83fc8137 0x10cc3518b98814b))) (q (q (w 0xb2c42e40c987c6 0x2282097c4b5105e 0x59e45788bb094e 0x4a0fbc03111f1) (w 0x31c009405b80b6 0x1ee03d8012818f 0x4a03cc0790025 0x16a42b240138182)) (q (w 0x25e01f80968183 0x249a10fc503043d 0x10bc0d8423583c6 0x90e4be87828363) (w 0x1162020c5ef0081 0xf54469424b8aa6 0xdc41fd425b9176 0x1a2c0a6427586da)))))))) (q (q (q (q (q (q (q (w 0x7a403882048537 0x816229838a83d3 0x94c22a85a71601 0x213412887f0860f) (w 0x209c4288bc10a86 0x166c16685f4865b 0x2be12e80ae866b 0x4b21a1c5c517a9)) (q (w 0x12e44c0412d85da 0x4045c3885686a7 0x2d7406b867b0c22 0x2a9460286b51086) (w 0x211c5de83730e8e 0x78c42287810f6e 0x1d64378826105de 0x212c2f0875d0e26))) (q (q (w 0x2462080c5c710a2 0x2924080835594ca 0x406523885114d2 0xd56428835514d1) (w 0xd545de85110315 0xec100875918ee 0x2104593822b121a 0x1f543db8a470202)) (q (w 0x7cc42885c7108a 0x171442a403b83c6 0xee19680ab0076 0x88a080c95100cd) (w 0x5120c5c24f0126 0x131c2ff422392a2 0xd1e24b8346865b 0x194322826d0ce5)))) (q (q (q (w 0x34c27286d708e6 0x1b5421b83eb0836 0x270c38985e50332 0x1d0c3a0874b12ea) (w 0x155453f40d3894e 0xf42136c3eb084e 0xd56616803b0226 0x23021abc5ef0009)) (q (w 0xc164338803060a 0x180a1b6c90d0101 0x15e451343718c1e 0x29c459383050a72) (w 0x183c0968ba1122e 0x1e7c2e381650b92 0x4b6055803b0bde 0x1cf427e8a711001))) (q (q (w 0x179c3ac86a50cba 0x17bc3cf81650c1e 0x29c449a430583ca 0x2c9c18243738b8a) (w 0x171c2e4860f06e6 0x17145e480ab0076 0x183c09685dd0452 0x23941b882eb08c6)) (q (w 0xa3c13c803a825b 0x131c09643058506 0x183c27b8602825b 0x4b6263812d08c6) (w 0x78c1658b0d1215 0xea1b8c22b0af2 0x47a1b9c005023e 0x90c20b43878b8e))))) (q (q (q (q (w 0x1d6437c83cf0de2 0xa3c2f28b6515f2 0x10bc253860910d6 0x21a409688610b06) (w 0x16fc2de8867191a 0x219427d886310b6 0xe2e01f885f09fa 0xe4e25384af0725)) (q (w 0x1c4c0c8823d07f9 0x6463ac875d0de2 0x1c3c1cbc9751369 0xefe2c788c6876b) (w 0xf4645585911151 0x30fa0bbc54102ed 0x253c12688b50436 0xd343a984b50d6e))) (q (q (w 0x4a429485e107a2 0x163444d82511792 0x16442e288cd0b3a 0x9344cf8176849b) (w 0x1644283859d0b1a 0x5dc2e3814682ef 0x150404041478102 0x9364e3871482ef)) (q (w 0x1ffc1e8c5430101 0x1f4407b822087af 0x21340f1883505d2 0x15345168bef14fe) (w 0x2ac1eb82630b8e 0x51c1df803f0b1a 0xefe04088bf0ae2 0x245c1df85310101)))) (q (q (q (w 0x9362b8824c877f 0x10921ebc14717a1 0x163426783d9948a 0x16344cf8bd108aa) (w 0x2c721fcc3bf028e 0x16d44f2440d8c22 0x21fc507875d0e26 0x21e4437887110e6)) (q (w 0x201c2648a0e8847 0x11262a787f90ff6 0x11244458a251199 0x1522211c8ed0846) (w 0x22d4224c887120e 0xfc04084231176 0x23b40a3816507ae 0xefc1fc85c704a2))) (q (q (w 0x171c0b244238b8a 0x2dd222cc3f9028e 0x289444243b5876a 0x116421a83b50b8e) (w 0xed604083d7007e 0x7b437d8321082d 0x9b4213875903de 0x23b224bc4a70bc2)) (q (w 0x15c424b84c98b8e 0x21e43c4882b10e6 0x108c01f851d076a 0x2041df83f907ae) (w 0xfe426443b588b2 0x108c2e384488847 0x20422c83b5116a 0x96c5648af2876b)))))) (q (q (q (q (q (w 0xed445d887f115e 0xed61eb85c5007e 0x23b41ebca251105 0xed443888a10b8e) (w 0x2041fc85c508b2 0x21c41eb88a0876b 0xfc0b3892887af 0x236c62581e3069a)) (q (w 0x1dcc2948165145e 0x174c2e385c50156 0x244c07c88fc8847 0x2b7c61386f88893) (w 0xefc1fc842288b3 0x236a211c58d028e 0x94462944c98b8a 0xefc04084230b8a))) (q (q (w 0xbb430086068847 0x125a271cb1d0bb2 0x78c13644e7885e 0x129c2b885c90fda) (w 0x9b427187ee84db 0x20243fe803f0ff6 0x51c2c683d11002 0x216a136c4230102)) (q (w 0x139e1f5878509ce 0x13be458840d10bd 0x272c41984fd194d 0xfac45a80ab04a2) (w 0x16342068861114a 0xbb43254503807e 0xefc28180168a0f 0xdea00bc26d0846)))) (q (q (q (w 0x119401883330796 0x20b421789e713ca 0xf3c4f245039062 0x32e4454888b08ce) (w 0x85c32e805709fa 0x18f428181e30456 0x1d7c37886af0e26 0x272c14c87590eba)) (q (w 0x171c0b285070a3a 0x139c4144057807e 0x51c3ab84ef10ca 0x108c00b836b0a3a) (w 0x141c2c6840d007e 0x85e1df83b504da 0x171c10b80570155 0x108c1fc8081028e))) (q (q (w 0xefc1da826d002e 0x125c09488b080af 0x14742e381651766 0x233c00b836b07f2) (w 0x94441f87970f5a 0xefc1da842304da 0x73a00bc057028e 0x1b240a7835f0622)) (q (w 0xc405589f30a52 0xefc2c6846504c6 0xfe400b885d076a 0x15c1e887f880af) (w 0x20ba02bc3f9002e 0x1634206805709c6 0x5c1fc81471146 0x5e1fc801715ae))))) (q (q (q (q (w 0x51c00b812d0991 0x20fc12881a680af 0x5c0a383bf025a 0x2f4410d81a6839f) (w 0x85e0a38017025a 0x594449850b0cb9 0x240c2e387ad0f9a 0x78c1158759173e)) (q (w 0x1fac3e68c350532 0x2092136c12d0ae2 0x21b413683b58b92 0x164c02b81cf042e) (w 0x2041fc88cf0b2a 0x5e00b812d028e 0x15e16589631869 0x2b7a0e7c7870101))) (q (q (w 0x10bc19984db1612 0x4bc0b642179486 0x22ac25588b6825f 0xff44da889082db) (w 0x1d944ba87670de2 0x12ac195426d8132 0x2c7a0b6c92302da 0x17d21dfc54b096a)) (q (w 0x104a097c5f3025e 0xf460a38bc90a12 0x19621fcc465042d 0xe220f8c50103e2) (w 0x12a426d4413863a 0x11945e843cf879e 0x119e01f87c08847 0x2021b6c97506d9)))) (q (q (q (w 0x241224bc9750482 0xcb2264c7c90f4a 0x85a196c6130b52 0x1bec38988a31556) (w 0x1d643ae8a650de2 0x171446d89b50b3e 0x27c45e889311aa 0x2f940d38423012e)) (q (w 0x1bc08640978b8e 0x94441f81070d92 0x21b42e288db076a 0x25c5e881a70436) (w 0x2f3404bc8d515de 0x22bc54488a0813f 0xed62a187e4834f 0x108e21784d509c9))) (q (q (w 0x1dea26aca490fc1 0x14fc3f244e38a62 0xd1c0ed80dc89cb 0xd1e1d180f701ea) (w 0x139e27285c70fcd 0x108a277c5410fc9 0x1f6453287dd0af2 0x1f8427387db09de)) (q (w 0x13943f387eb025a 0x17143f444238fca 0x108e27287e70846 0x1f9a273c5410fb1) (w 0x139a277c4e50b8a 0x1f9c22a87e5053a 0xdb436744e789ca 0x154165822b16b6))))))) (q (q (q (q (q (q (w 0x13bc3f484e50fce 0x2ae4544436d8846 0xbc4388858d0df6 0x29243f0842f13ca) (w 0x1f9c02a8059096a 0xdb43eb842309ca 0x135202ac4e70fba 0x1f5424b87650d1a)) (q (w 0x1f6c02a87df023e 0x1fa421184e50fce 0x1f5c27387dd09de 0x13943f385c706da) (w 0x15412887d280ab 0x13943f383b50f9e 0x138c27287e70156 0xd40278033006e))) (q (q (w 0xbda019c7e5009a 0x133c16040358062 0x133c22a83d8806f 0x9c06c404d8b52) (w 0x13e0188035190a 0x1be44ba890d13a5 0x129454a4055882e 0x16a4294834d00aa)) (q (w 0x5941eb85ef02ca 0x2b2202cc8ed0bde 0x22ec457889104b6 0x13c02c887f1142) (w 0x2ac2e48b1d0bae 0x1034026812d007e 0x98c04085c70892 0x5ec22c404f8b52)))) (q (q (q (w 0x23b445081671122 0x105c1cb86f880b3 0x72c588838a84b7 0x1d64356865d00aa) (w 0x164641849707ae 0x59401f812d11da 0x156518803b0bde 0x6b601381ad0acd)) (q (w 0x2ac2e48055006a 0x171c1318081009e 0x5040a7804d0892 0x2694294852b069a) (w 0xfc09685a9081a 0x1df4083861e806b 0xd4295814f0622 0x27ca026ca710b8a))) (q (q (w 0xd7c026804f8a4e 0x187a026c2630062 0x115404885dd02a6 0x2fe402040558b8a) (w 0x4bc08f813c8083 0x228432d8890820f 0x2582097c9b5034e 0x10454d84c10162)) (q (w 0x47c01d818d092e 0x1bec4ba86bb025e 0xd9408387670eca 0x25c2c6808100aa) (w 0xd342e285c70156 0x78c1158bb08083 0x22bc435883d1142 0x734481412f936a))))) (q (q (q (q (w 0x1aac11a855104d2 0xa1411584310abe 0x224443f88a117f2 0x1ea43e5886b107a) (w 0xec0c682410066 0x171c055812f023e 0x1c0c50c41538b8a 0x54c3ac86af14f6)) (q (w 0x2ac04b808100aa 0x134020852b0282 0x106128803504c6 0x187c27684e90bd1) (w 0x29c401883790f5e 0x25d40a9812f08ca 0x2ac04b81070eca 0xd42e285c70102))) (q (q (w 0x1634296814104a2 0x952026c0410a52 0x106020804d08aa 0x171c05580c3116d) (w 0x5cc0a78a92809b 0x2a6202ac30b02e2 0x1dd441e40c38b8e 0x10ec1348992825f)) (q (w 0x21fc0bd890303c6 0x1ea43e5883d1176 0x1b941c441538066 0x1eec23886330672) (w 0x1004483843b10e6 0x1d4c0c886f10d7e 0x8f40a985e50eb2 0xafc0258a6b072a)))) (q (q (q (w 0x280c0af82830342 0x53c0b4805b00f2 0x16342cd85990a56 0x16e019806f0aa6) (w 0x270420086c502f5 0xec1478c4e82a7 0x8f40a982830692 0x3e4037805b0186)) (q (w 0x109405680a9094a 0x16ac1b18091020a 0x292422a804d04aa 0x1724055809714ca) (w 0x171401a85c704a2 0xf5a026c04104be 0x1cc2f2829f05ae 0x58c040801d120e))) (q (q (w 0x1c4c1ef8b9507fa 0x1d943b586f112ea 0x26455585f30ece 0x72c2f9405b91da) (w 0x125c62840c3921e 0x47c01d80c30eca 0x17142e380ab00b6 0x22840d888ba80b7)) (q (w 0x30e24b82d11122 0x29ac04c8b6500b1 0x78c061803b070e 0x1d9c3b286fb03f2) (w 0x1042e280ab012e 0x134476803504a2 0x96c1eb40c38b8e 0x26402c800702a7)))))) (q (q (q (q (q (w 0x3022003c8ed070e 0x2ac003803b092e 0x14a41a680c30bee 0x104177805b0b1a) (w 0x25c2e38251009a 0xf5a003c5c5006a 0xe1c535809915be 0x6f40fc87510076)) (q (w 0x23b406180070df2 0x14a41a685c50b8e 0xbbc026805b0b1a 0xd404b82510082) (w 0x2c44b08364800f 0x15e408f803b16d2 0x2ee42f88aab176a 0x16342948007094a))) (q (q (w 0x171401a809700b6 0xbbc12885c70156 0x2282003c04d0082 0x2924003405983be) (w 0x16e53880078082 0x9ec517869d0075 0x434037806b04da 0xc40828c8500aa)) (q (w 0x2aac2f987650102 0x1ae10d825f012e 0x86c0358c451965 0x41418886c080d7) (w 0x14a4295835f029e 0x16c2eb806b0b1a 0x171c020804d000e 0xd42e280ab0b92)))) (q (q (q (w 0x1362758818800f 0x1f1a02dc1ed1975 0x4b43e1406b8a62 0x30e25a84a7012e) (w 0x1f142a0829d0f75 0x43622a87c700d6 0x136a0b1c5410f8d 0x119c3e641698e1e)) (q (w 0x30e20c81d90186 0x1ecc48585790f8d 0x1d4c2e285c90f96 0x6462e487b282f7) (w 0x179426f839d02ad 0x1f2c52186b7013a 0x1c343a9876f005a 0x30143e684af02f6))) (q (q (w 0x4343df83e3085e 0x171401987bd0dda 0x2760c887c30b8e 0x35e308826101ad) (w 0x1ee40b187bb013a 0x5ec3dc8a4902f6 0x1ed41288112813b 0x1ecc3dc87b70e06)) (q (w 0x1f042e48a49023e 0x1ef41f1841f096a 0x24540158029005a 0x1ac3e2809d1386) (w 0x4343df812d0f9a 0x10bc061402b8b8e 0x1f0c2e387bd07c6 0x1efc04e89c30056))))) (q (q (q (q (w 0xa6014802d021a 0xae1b0845304a9 0xa43e4853f0f8d 0xb603e8ab48053) (w 0x1ae0a1820f00cd 0x194a016c5470059 0x2761388277019e 0x20ea061cc911139)) (q (w 0x236442988c31626 0x55e6108852821b 0x17dc3f982cb0fdd 0x2284021882e82c7) (w 0x10e40a87f910ba 0x5ee430839310b9 0x27320a4c0330291 0x19120c8c0290066))) (q (q (w 0xcc32341a18066 0xf6019803c837b 0x18ca0efc0330c99 0x19420fcc0290066) (w 0x195211ec0330052 0x240a120c0290066 0x188a12ac0290066 0xa4315425b8052)) (q (w 0xcc0148ac684bf 0x9b6014862c84c3 0x19b214fc0290c5d 0x1a5215fc0290066) (w 0xcc5a842c18052 0xa413442f18052 0xa4019801a84d3 0xbde014834e8037)))) (q (q (q (w 0xc2e01480330785 0xc4601480330a09 0xd3e0198029139d 0x84601480330421) (w 0x18121b2c0330889 0xa4a1b6c0290066 0xcc00f42938066 0xcc051401f8052)) (q (w 0xcc00140a38052 0xcc12340038052 0xcc36342478052 0xa42c243798052) (w 0xcc5a5438b8066 0xcc26443938052 0xa6014805a8067 0x68202dc3bf1785))) (q (q (w 0x96c0d043b5847a 0x96e14b877e8343 0xc9c136c26d0cf1 0x90e3788242877f) (w 0x20ea1e1c713042d 0xf665568805191e 0x2eac253803f1159 0x232a1efc8b9113e)) (q (w 0x8bc41b43c5878a 0xf12206c8cb103a 0x16342b383c5802e 0x87610e806c8833) (w 0x2272211c6e104a9 0x9645c5409b8136 0xe262118388884b 0x226a211c2ed0b61))))))))) (q (q (q (q (q (q (q (q (w 0x217445087f9049a 0x4740e3424d905e 0xb9402841198232 0x15742ca838a838f) (w 0x1c9c23880b30322 0x20842ba86570d32 0xcbc50241918f4a 0xe2e16a8944865f)) (q (w 0x20c445481e30449 0xf8c12880ab000e 0x8962e288af0af2 0x89444a802b063d) (w 0x2212112c8ab0656 0x22aa112c2250b8e 0x1bec1e1431f902e 0x1d643ae832b8de2))) (q (q (w 0x896112831e8787 0x2b218fc59904a9 0x7da076c0f701da 0x3bc05641f7811e) (w 0x10dc47940e781ce 0x974074443195ea 0x8cc41c407f80fe 0xb9406e40e990ce)) (q (w 0x25c01f822481bb 0x26a21bc4af094e 0x15e445b44458af2 0x226a222c4450893) (w 0x265222cc8b5086e 0x2062233c09b086e 0x132653f81e30b92 0xe1c2528ca91555)))) (q (q (q (w 0x13564dc80aa870f 0x329452d81210831 0x129459b84d48833 0x174c20c85ef1556) (w 0x18ec3a986b9058e 0x16344bf852b0b8e 0x5ec01d85df1666 0x1d6220cc387088a)) (q (w 0x2064597822b0622 0x12cc0e581eb0b92 0xb0c21188b307d6 0x180c2ff8a1f044a) (w 0x225c20c8097007e 0xec22284a50f32 0x1164233817b070e 0x172400383548623))) (q (q (w 0x11641c3803f012e 0x287c55544198622 0x129422c83110832 0x2d9c237824a8623) (w 0xa6a125c28909fa 0x92c0e5429b853e 0x5ec252860305da 0x5c1c3803b088a)) (q (w 0xfc11283110aa6 0x2a1421b8b408497 0x1114599817a853f 0x154c00b83870076) (w 0x2262188c0970622 0xc421c3c8b3086e 0xfc30f424b8496 0x682125c24b0bbe))))) (q (q (q (q (w 0x11aa038c07100e6 0x92c00b822509fa 0x15c414c81e308b2 0x11640bd8081009a) (w 0x2aac12881cb006a 0xe1a0e5c5c90496 0xc4644e81cb0a62 0x89418884a71265)) (q (w 0x72e0e583870496 0xa7a125c09b116d 0xa7a0e5c24b0396 0x92c2f78aab0252) (w 0xc461ab803a853f 0x47c2e48069000e 0x129464b80971556 0xa7c034c5c70396))) (q (q (w 0x594635804c853f 0x13f42e38a0f0ea6 0xec03484590496 0xa7c04b861106ba) (w 0x1362e481cb094a 0x14a41af81f50751 0x72e01f85a90a56 0x1c4437c8959042d)) (q (w 0xfac32e86d70cbe 0x22ec01f81671142 0x20f462581e3053a 0x224449a8507006a) (w 0x172423288230b8e 0x314401f8225025a 0x17c2394167922e 0xd5e1288000853f)))) (q (q (q (w 0x50c239806306c9 0x253c4e186bf06ce 0x50e1f289e70dda 0x1bc41fe80cd08e5) (w 0xd763b286d50ece 0x14a21c3c33f13cd 0x4c13d43a98b1a 0x20f4625847c8833)) (q (w 0x208c49a82510082 0x21ac2e38bf90b92 0x2b340b388db00b2 0xcac3b5404191a6) (w 0xce4123432b8ece 0x254c3b389e707fa 0x17ca123c6f90df6 0xd341d484650656))) (q (q (w 0x14c44628247034e 0x24d410d88bb141a 0x224411280590082 0x171c5fc88d318a2) (w 0x1060b388db1142 0x47c1ab85c906a9 0x4003800e80b3 0x2f7a0d3c5c7001f)) (q (w 0x47c0b381a70b92 0x2b32020c5c70082 0x234c0208451053a 0x5e40d0404198a2) (w 0x1020b3c3850702 0x172459741a78b8a 0x164205876512ea 0x47c45b8579009a)))))) (q (q (q (q (q (w 0x299401f809707ea 0xac3d840598f62 0x72e01a81ca8657 0x72c45a84fd0991) (w 0x22dc2bc87b11066 0xd5602c822507ca 0x22dc1aa85071509 0x8c00388b486ab)) (q (w 0x150c3a987fd129e 0x225c1aa80970bc2 0x89445b85790656 0x20ba011c92300b2) (w 0x1be4026875107f2 0x1bc424b87650e1e 0x2ac04b8a0b0eb2 0xa7460c40598046))) (q (q (w 0x2195c451012e 0xcac255822514ca 0xec24b876500b2 0x2ac011809707ea) (w 0xc40d68a5c80b3 0x17cc2c681f304c6 0x327404b84ab187a 0x89425580ab187a)) (q (w 0x25c1fa8059023e 0x4fa195c02b0046 0x303c131803102b2 0x11c42b6837d096e) (w 0x1b544e585e103a6 0xac195876512ea 0x12ac1f280ab03e6 0xfd402c811f044a)))) (q (q (q (w 0x9fa09fc023012e 0x9e52e8a93004e 0x9c00883690f5d 0x1194131803107ea) (w 0x4fc02c80ab03e6 0x9e2ef83d08023 0x47c11284ab000e 0x8c04b83f500b2)) (q (w 0x202008c011027e 0x1d944ba8059936a 0x16340aa852a827f 0xc4409f85f3193a) (w 0x25c02680270b92 0x440e78a650022 0x28d44da887a8023 0x1d944ba87670de2))) (q (q (w 0xfd408f8c82804f 0x554013822482ab 0x2162013c76512ea 0xbda0acc82b0d2e) (w 0x17dc1b382f30f0a 0x137c2f085e50332 0x254c378870f0eb2 0x12ac0ac843b146a)) (q (w 0x9520acc027012e 0x6fc05cc0b90cea 0xa241398271019a 0x100c2e083e910ce) (w 0xcf41de813d07f6 0xec01385410876 0x1bc41fa811f031a 0x1c4c3a986b90eb2))))) (q (q (q (q (w 0x56411281550eba 0x4f601180970022 0x134411585c91021 0x216443881eb08aa) (w 0x63401d80971056 0x25d44d0813d023e 0x89408f8155031a 0x25c1fa802702b2)) (q (w 0x202013c0110046 0xfd41b9413d8af2 0x554003812882ab 0x4a62e483f50002) (w 0x55600b89ff03a5 0x27c42a180070fe9 0x1d743788713089a 0x25c25581550eb2))) (q (q (w 0x113418586ec82b3 0x5542a98159136a 0x147404b84ab07ca 0x63651a882a82b3) (w 0x4a4112801102b1 0x165c22641598046 0x15920e7c4ab08ba 0x17ca139c37d0ada)) (q (w 0x25c01184ab039e 0x178413981d2839f 0x1bc435f875908e2 0x17cc2c681cf0dda) (w 0x8c04b84ab07ca 0x2b9c0f182a2839f 0x77c27d86c30cba 0x66451a878910ee)))) (q (q (q (w 0x11c4239839b019e 0x25d436a85e10bca 0x73c3b387650de2 0x25c25583e505de) (w 0x8940ac85350046 0x4600880270252 0x9e02f80cd016d 0x25c08f8b9b0449)) (q (w 0xde417780468253 0xd9c2c685990e7e 0x4a40aa85f70be6 0xf94255847106fa) (w 0x99c08f82250102 0xfd42e4813f041a 0x1d4c35f80970bbe 0x11e011801100b2))) (q (q (w 0xb045e1842f13f9 0xa2c05983070b32 0xd5c0b682250be6 0x4fc169800504a2) (w 0x1afc04b83f50b92 0x11c01d828f0ea6 0x2ac00880590102 0xd5c11240598046)) (q (w 0xec02c83e5000a 0x441fa85c9008e 0x11e30086028023 0x94c00882ed1481) (w 0x23b42ef815280b3 0x14a41a680b387ea 0x9340378b288253 0x3d401d80a90efa))))))) (q (q (q (q (q (q (w 0x18442ec82eb01d6 0x119404081cb14ca 0x29c410b8b408153 0x1bc437d87130152) (w 0x2042f087590eba 0x29940e5804d0eae 0x4401185df08ca 0x4fe39080a980b2)) (q (w 0x2a94213855915a9 0xb941eb869b15f2 0x32a4040803b04ca 0x4fc01a80f90eae) (w 0x8941f280230bbe 0xb0c02c8011007e 0x23b402680ab0b92 0x20209fc0a907ea))) (q (q (w 0x13409f85fb0252 0x4401f822507ca 0x115401b40a98152 0x2a600880a9006f) (w 0x90a01bc0370021 0x109c55287590782 0x14a42d4875703a6 0xf5c097834d03c6)) (q (w 0x23b41f285df0166 0xdc026808107ea 0x4401f82250156 0xf0c0e9403780b2) (w 0x20402c81cb1682 0x8c008803708ca 0x149c55340b3809a 0xc4076860713e6)))) (q (q (q (w 0x119405480b304c6 0xa74008803701ae 0xb5a01bc03708ca 0x2a63ac8a4b0aae) (w 0x10bc56f86b50249 0x9c0f3826c8167 0x774059865d17de 0x1ad4238847313de)) (q (w 0x1c4c38583fd1486 0x1d7437886fb0d7e 0xf944da87590ea6 0x2045e183f7085e) (w 0xfc1128023009a 0x284a026c0370022 0xdc64940ed806e 0x442678aea8253))) (q (q (w 0x78c0c6404d809a 0x4be1f286f10cba 0x20e443d81e30b11 0x13ec0978759136a) (w 0x8c094804d07ca 0x164008803f044a 0x4f453f402381da 0x4401f822507ca)) (q (w 0x3b427d82a7009b 0x802094c059006e 0x112c115804d0a22 0x4a441a886303c6) (w 0xdc07680230c22 0x462e4801100b2 0x4422f829d1411 0x78c1658cac8047))))) (q (q (q (q (w 0xdc053817e806f 0x303c4e58975006f 0x8c10d802b1426 0x172422f812d012e) (w 0x150c0b140238022 0x253c2ef8043096a 0x19a021c9b50ea6 0x89409680970852)) (q (w 0x94c1fa8011023e 0x1d4c4a780431682 0x47c1128081136a 0x25c1fa80230b92) (w 0x41a021c011025a 0x25c1288007002e 0x15940d48172802f 0x11c41be89df035a))) (q (q (w 0x5c02d8155193a 0x253c35f82630062 0x10c04089b50ea6 0x47c11283e5012e) (w 0x4409680230b92 0x8e0088a4907ea 0x25a021c45f1249 0x2ac026c03b0226)) (q (w 0x4409680230436 0x402d884e80b3 0x125c0268765002e 0x8c02c80970076) (w 0x2ac1fa8011025a 0xac01b8c0e809b 0x2c9c04b85e512ea 0x134096845f0b92)))) (q (q (q (w 0xde01180ab0022 0xdc10d81130155 0xec008812d012e 0x15c42c40238046) (w 0x29242a088791056 0x8c0038251028e 0x4b404b80810156 0x8c04089830022)) (q (w 0x852003c0230e42 0x1c52f401180ba 0xde16581aa8047 0x245a026c5c70045) (w 0x69a02bc889000e 0xb24109404d809a 0xf9437140598296 0x1974130405b911e))) (q (q (w 0x20b4003877280bb 0x3074053c5c70ba6 0x41e003804081db 0x44e11283ab1159) (w 0x3440d9805f03ad 0xbec0cb82f902c2 0x1d14101827117b6 0x1db435286bb0c7a)) (q (w 0x79411c87670eca 0x33405c40d1850a 0x9c45ed81bf00be 0x1b3c35286bb0406) (w 0x2e614281e50da2 0x1882066c37f0481 0x4140fb4129898e 0x8f4149412f88b6)))))) (q (q (q (q (q (w 0x78c5b8413d85a6 0x2941f482be827f 0x862052c43d12ba 0x19a411e80390386) (w 0x460308010828f 0x4403a80d50efd 0x872030c1470cc2 0x89c52680a10026)) (q (w 0x10ac1b182e71602 0x80a009c0931436 0x8e45b94075852e 0xe141c081a08127) (w 0x35604b88d88143 0x69a0a3c03b10a5 0x54e52f814b800e 0x1c56e415584a2))) (q (q (w 0x171c0aa85c50082 0x9c03a80b682ab 0x18c193825f0cee 0x1a9436a847308e2) (w 0x1d9c3b285b30236 0x2724071847d13da 0xbe203ac1e30456 0x272c05540b79296)) (q (w 0x10144e4876512ea 0x47c0aa80a7012e 0x10400385c710b6 0xefc01341598b8a) (w 0x454239847100be 0x1d4c100865d0d7e 0xa6411586c90eb2 0x172440981e31396)))) (q (q (q (w 0x29c133809900d2 0x1e3408f811302aa 0x10400385c710b6 0xd4623405f8b8a) (w 0x1dc4848088806b 0x8ac0e8825b0022 0x110a034c85b1026 0x8f437f83cf0a76)) (q (w 0xbfa044c6610cc6 0x3fe07f84e10b72 0x8ac07f808900ed 0x1dc1f9829e80ef) (w 0x78c1f98ab280ef 0x454193825e8113 0xc8a07fc65d08ea 0xfc40a485250a76))) (q (q (w 0x9c04480ff0b7a 0x9542c686dd0cea 0x129425486070482 0x16403482c300ee) (w 0x1c4c31e80351112 0x804357871d0d7e 0x1d643a9875d0ebe 0x272c14c822b0d92)) (q (w 0x99c2e9881303c6 0x47c0898155014e 0x103c42d88870f1a 0x1c0ac805f111a) (w 0x17242e385c50082 0x68a02fc2dd006b 0x13e203bc58d14b2 0x7d429540898b52))))) (q (q (q (q (w 0x311c100805f060a 0x78c53587f7045a 0x25c03b85c91026 0x221c44480350112) (w 0x44c2e28041000e 0x55405385c7023e 0xd453587f70a6e 0x171c2e28041000e)) (q (w 0x1c2e38adc806b 0x2a7c2fa405f834e 0x6ac0a0852b0b1a 0x216c16585c91026) (w 0x1c2e3805f14d6 0xd40968097034e 0x171c0118155014e 0x29ac56e4023834e))) (q (q (w 0x299404c8658806b 0x47c27e854110de 0x30d43a980231116 0x216c011888b111a) (w 0x172440981e3006a 0x52c0d38155014e 0x171c0a58a5f0b8e 0x8dc62385ac8047)) (q (w 0x1fdc2e4881303ca 0x69c00385c710b6 0x17e01180358076 0x9440538371002d) (w 0x125c3b2888d08c6 0xec0968097009a 0x1c2e3885b0046 0x5e055805f034e)))) (q (q (q (w 0x5c02080071641 0xfc089404d8b8a 0x8c128803480ef 0x17144868040806b) (w 0x216c567865d0eb2 0x404c80810296 0x171c05581e5006a 0x297a000c0230076)) (q (w 0x222201ac51d0b8e 0x401a85c70842 0x1a410140018296 0x307c409885b0456) (w 0x1a94357863d0b8e 0x2c9c2f287590ebe 0x1342e28041000e 0x17240008265014e))) (q (q (w 0xd6011803b081e 0x504095816b00bd 0x1abc2e4826516d6 0xbe40e486a51452) (w 0xa14346876d0c7a 0x8c01d82c5009a 0x405380ab0456 0x98c31e80b680d3)) (q (w 0xb1402f87510eda 0xa143528a290256 0x1abc5b581410076 0x8ac2e4802304ca) (w 0x20600080a70156 0x28dc3358aff18c5 0x171c15f80391106 0x1a9410180110772)))))))) (q (q (q (q (q (q (w 0x8ac2e48265050a 0xec16286af0156 0x1a400080a70046 0x20402684b10956) (w 0x3c0894011806a 0x443b386d30b8e 0x8c01d805f009a 0x1d642f281a6801f)) (q (w 0x8c055803b050a 0xc456184168023 0x4ac296816f069a 0x5c13185c71452) (w 0x1bec352828500be 0x44c1f5804d086e 0x174c00780d5007e 0x443578aa90282))) (q (q (w 0x29c16280ab0456 0xe6011803b0002 0x10bc32e85c7159d 0x17240118265082e) (w 0x402684370df6 0x148c2e3805680d3 0x172413280690cba 0x35401f811307d6)) (q (w 0x1abc55485d3001e 0xb14055822b0022 0x8c01d8001014e 0x171c441400f8072) (w 0x3c2e28041000e 0x2be4020400f806a 0x172440780230076 0x219c1ea801702f6)))) (q (q (q (w 0xd4007885d086a 0x216a008c5c5009a 0x29c42e38609020e 0x17c007801110b2) (w 0x1d9434e81a68023 0x25c34685c9101e 0x2174011803b0022 0x29c0268035001e)) (q (w 0x29940a940018002 0x1d9434e80aa801f 0x8c01d88870d1a 0x171c0038883012e) (w 0x86c2e48bf68023 0x171402080070022 0x3c0008023014e 0x10c00040118b8e))) (q (q (w 0x1d944dd89ae802f 0x204c002869d02a2 0x220c04b80230076 0x1c00b8887001e) (w 0x172400085c50082 0x162e3801102a6 0x600280d70001 0x171c000814b10dd)) (q (w 0x133c143400182ee 0x1e0f58b1a800b 0x1cb2007c0011749 0x4a45c7401183f2) (w 0x1b200bc00100a2 0x4321402380f2 0xba41278220806b 0x93c01a4039806a))))) (q (q (q (q (w 0x10600088e28077 0x11c201cc08f0071 0x44c44f83eb07be 0x7a01fc001007e) (w 0x2bb200fc4ff0a02 0xfac53f40438a22 0x1461028874809b 0x2d4c4e4836706c9)) (q (w 0x253c31f83fd0836 0x1d643a986f10df6 0x230a02bc3e30bca 0x4410405f8002) (w 0x1b6000888e80d3 0x227a040c00111b9 0x443e40898002 0x25e0008620811f))) (q (q (w 0x234204cc00111ad 0x441d40a78002 0x2de00088ca8157 0x1e9206bc00110d1) (w 0x445c40ff8002 0x4560008804820f 0x1dc208fc0010cfd 0x447341298002)) (q (w 0x5260008bc4825b 0x23820a5c00117b9 0x41cc41538002 0x5660008c5682ab) (w 0x25220b0c0011885 0x42bb41638002 0x5b6000893882d7 0x4320bbc0011671)))) (q (q (q (w 0x4019410d8002 0x55e00081568067 0xf7a0bdc0010321 0x41ec417f8002) (w 0x646000844e831b 0x16a0ccc0010819 0x2d343a840018002 0x8e046802280b7)) (q (w 0x2502046c53100bd 0xbe40318193022e 0x18f40a5827104b6 0x27b43b2876d0d76) (w 0x2ac3d1828501c6 0x51c083806901ae 0xaea031c2650322 0x44a071c151034a))) (q (q (w 0x38c0c741178902 0x8a42a288110062 0x38a0a5caaf0322 0x219c09380e38062) (w 0x52c11c853310c6 0x49e55781910452 0x3520a5cab50229 0x1af4036418f97ae)) (q (w 0x686533806c8327 0xb82074c0e9014d 0x116c03f41a388ae 0x7600e80a280ff) (w 0x1c2051c0f909ed 0x14404040198032 0x1c61f2835c80a3 0x4fa02ac30900a9)))))) (q (q (q (q (w 0xfac12340f9845e 0x50e25a8142827f 0x44a00fc5bf003d 0xe3c08941a5871a) (w 0x6a62418112834f 0x44a0d5c4850225 0x122408941b3890e 0x70e25e8112837f)) (q (w 0x44a0e5c4c10225 0x124408941cf8996 0x316062811283a3 0x44a05fc0bf0225) (w 0x11dc08940bd817a 0x77e249811283af 0x44a063c0c70225 0x11e408941e788f6))) (q (q (w 0x44e23f811283eb 0x127a0fbc4690721 0x11a425041f988d2 0x6de25781b68403) (w 0x4fa101c363065d 0x16f400f413f896a 0x8163a98706803f 0x1232109c1e50fc5)) (q (w 0x2ac0a3817707d6 0x8c408a42158112 0x104a10bc6e70156 0x136412a84710dc2) (w 0xcdc2394219873a 0xd6c36f8671010e 0x160a043c3bb07d6 0x182c06f421b8c16)))) (q (q (q (w 0x2dc2b780a681bf 0x886015808e843b 0x35c39d818b0229 0x89e062827a844b) (w 0x78c0a380390155 0x8b606381128457 0x6fe0d581bf0095 0x29f2063c0c703cd)) (q (w 0x2dc053809902fe 0x8c611d814a845f 0x2ac11bc53f0605 0x39c0e780fa8473) (w 0x39e0488105190a 0x2b605680f709e9 0x3ee0ed81af1891 0x39403c81a70225))) (q (w 0x162a03cc0bf030e 0x13cc02a83db18fe 0x31fc64d40e589ea 0x321407b80e507ba) (w 0xc408784610746 0x1cb 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,126038338654803130382508082),(1,56826565858344053000820325649069031470),(2,140204712845505),(3,29621708139352918277414934),(4,977387229528465495),(5,1040437629345521833),(6,69823140833609138805481634),(7,2064508),(8,24629592110),(9,1040453574143205559),(10,1531273906991308820),(11,9408974513906088673470),(12,25692477869176789232009237),(13,3136257270044453732370),(14,3136257265096450080786),(15,465557787540856938013341818338611957039108),(16,69822948220969),(17,968380583385473178),(18,11363464596172608692259),(19,155035032051733),(20,1787965339641208836),(21,15503909065),(22,110513872085113),(23,12396644407632502292552),(25,4427569894748198289426),(26,168),(27,4686035980413466746918),(28,17114292407),(29,1515703),(30,1842014031989407748),(31,12766295440071653785674),(32,230),(33,1387163115082678325),(34,1139541563380555949),(35,1153061705091580087),(37,13691617436),(38,4612172461069321297970),(39,72241841014058038313951368),(40,8265096208759537999961),(41,12618009845614873600022),(42,77682007175300622300029064),(43,314474552378733797445152022588),(44,93695551342177711003418671),(45,4686035996356653801525),(46,17780412352524641137382975011207659524),(47,15436021862),(48,3568541200344887714536934665632275179015405589),(49,304924906006038552103991813045833863741502),(51,1720444882751512638),(52,12080578612),(53,945889557857490451490035671095),(54,14228062292),(56,14130629348860174704669),(58,2576163153686305072803384912175157),(59,2089050),(60,71032509316531441238253658),(61,106664775925909),(62,110513872085161),(63,959377234501902493),(64,123159665344601),(67,31608786473560550321322430646219211698914661416983),(68,14362280022),(69,9408978994413086113952),(70,15436021873),(71,13422755912),(73,11363739320697680707629),(74,140203236450487),(75,141304157438144),(76,16912449656),(77,117655261159519),(78,777511577262194832877031866391),(79,2080894),(80,264946674236677399775751061508),(81,1153045214162124991),(82,3791548653992012921654987266733872028095799316),(83,983152),(84,4683635630035535127692361046726845192210915332),(85,12214796342),(86,77379554481080114106073224),(87,8301940162808614486164),(89,465562772145863416484598487770645047713796),(91,15704457322),(92,6510928332664616486680814988754997),(94,10537361498),(95,102814874558554),(96,1148547663124029642),(97,963886876610920537),(98,12550627418),(99,8191345267310241005658),(100,4464535452037144952888),(101,93701122830914401585725462),(102,3763487097099135541282),(104,948298644231120665320956059701),(105,62642404902179053321040163937266008068),(106,17046683768),(107,12885884992),(108,1071985916682657962),(109,1067474620675244219),(110,1153061705292841129),(111,140204712927422),(113,8523301091144380113065),(114,5111754073522610239992653969522857),(115,7969961819877632180314),(116,105565330997305),(118,1490998),(124,115463853326546462927396911),(125,9445800442558988787881),(127,983045),(128,1697926884614660158),(129,158336117121052),(131,15033368672),(133,1013420429225042077),(134,76775275885572453290459218),(137,120959836307546),(138,11275272232),(139,122059347935322),(140,128452426897001783578976291),(143,105556941905961),(144,102266125508775),(145,6789212563826609037448),(146,3652793136153727483908),(147,105565196853305),(148,824250549083619368),(150,123159665246297),(151,959377234502017193),(152,1558297154224300058),(153,1638512),(155,71335294173751263377039523),(158,945901042652929926597817360388),(159,12655038441751113818197),(161,314464276287901639513043664950),(162,1720444884026613847),(163,12483231802),(164,1144016572014461048),(165,1376296),(166,10847144907794660253730),(169,1884280),(170,105565330546741),(171,102266796179507),(172,864790092891226173),(174,139104127639708),(175,1071985916615409820),(176,1144019870683168831),(177,1376369),(178,117661972283475),(179,2170443155347414701820859834843140),(180,1873550777609027664),(181,1638513),(182,200),(187,15704457315),(189,2007230422181414338848598707571676564494368812),(190,14899929289),(191,123159664590943),(193,25502392397),(195,1058449279075770522),(197,127008022913193),(198,100067639099449),(199,1144014372990861369),(200,105565331554361),(201,954863188640956473),(202,139101912703165),(203,792374714829109685930913316909),(204,1053942380443287609),(205,124523344187269095199424548),(206,11879669928),(207,139103322218668),(208,1736788),(209,8302034749398321799328),(210,129206375243866),(211,129206240960602),(212,123709890928730),(213,123709890863194),(214,1071985916011389090),(216,4685909891720541683774),(217,139103322218586),(218,1071985916682657955),(219,933445177628180499064689434688),(222,1769956437951479812),(223,123709890592858),(224,4464553466435654311989),(225,123710025162842),(227,1153061708111864001),(229,15101321306),(231,14967038042),(232,139103053652058),(233,25503285373),(234,13422764144),(235,121509659238490),(236,12618144956902162472982),(238,12617996333166656790595),(239,139103053258842),(243,122060555894874),(244,11363577186163292930067),(248,227054654545955),(250,122060556288090),(251,112163810721883),(252,8265136757101452034139),(256,9298154425229186924635),(257,9372008968163557957827),(258,1855551773201621045),(260,1376368),(264,34155032438498081972125700),(265,29621708116834920140546068),(266,4746613741813070789366387751452710),(267,100066832949305),(268,57491260993303472289545462453683732513),(269,1148557008972865761),(270,15704457325),(271,13355929156956256428111),(272,127008022397000),(273,1697926885889761367),(274,762640887598841737609629622325),(275,104466222637146),(277,1148483879569891379),(278,8117477226222110130266),(279,9298212978622083358840),(280,92367097372725),(282,215427258796989490610053750803),(283,100067638714425),(284,100067638190134),(286,26105987118),(287,208915598319661),(288,26575749166),(293,123159664525407),(298,26307313710),(303,1787965338231652356),(306,102266796671027),(308,216060678782980),(309,948299853193923863182257569851),(310,1274554980711415812),(314,12544168821176234745927),(318,7527140881267734954138),(323,140204712902849),(326,1720444883556851791),(333,252559716987521837669936152580),(340,112163139592379),(343,112162871140533),(344,139101912670395),(346,13872496532316513378359),(347,38388007003771790749769793),(348,12986944728738331893789),(350,106390158108042179646234701),(352,351315958394265628),(359,1860045475479511093),(364,1040432681274646694),(365,4611956265194912890900),(376,63477776521376307995727516978985009156),(378,7748752016769568874162904248098877),(384,8523409194030191943830),(389,1022576859977044981695816360018),(394,871612549930666694057675866189),(395,4169401061505367711817),(397,11437274093764252966950),(399,1765480880501809198),(400,30830375736082308503060484),(402,12027736557651680100423),(404,128451984265228652957433923),(406,1148547113099731137),(410,1720444884227727407),(411,12617996333166656446483),(413,7416419872882147115029),(416,11953868503918762827842),(417,16980066362),(419,9445746392766927610025),(420,14966816955),(421,121510263587013),(423,115457101750653247637930030),(424,103367843446410118131474505),(425,1720444884227907663),(428,1058458075168858268),(435,210015244501039),(438,38365678104085097101526777233995870625459228549124),(439,117661972242521),(451,1531272257656758349),(452,3911061066183835402286),(453,1720444884227645487),(457,115457101678586856433238062),(459,27985420401),(463,4612172461069321281586),(464,38387859308217061452742711),(465,1013420430030348438),(467,38388006945221697058857015),(474,2878034374362090668036),(478,14094897809208430493775),(482,128651384258671),(484,12618072894360322195535),(486,12953493673),(487,12987016787981838778447),(499,1040453574143320214),(503,563016479780905013),(515,1040442578087477443),(516,14056990994651775721527),(522,3137883),(524,873802793932513442),(526,12080586804),(530,846776247359185044),(531,4612172458870298001482),(536,123159664599129),(547,1040453574143418569),(548,123153691811936),(574,38387010757986372681130037),(581,15436030064),(582,29621708125842119395303462),(583,32342234058941789287006258),(586,10847144936932121051175),(588,1139534415615500477),(598,17114259637),(605,1062978718233215141),(607,1324112719359836199),(614,38387564218863626937344022),(619,1630365194897940554),(622,7139905892230240631855293500473432),(632,9445746396615688134849),(650,14093884491595489140783),(652,242662847204281874212022796308),(698,1927594522087743541),(701,1474612),(702,8265096219756802392200),(704,9408852909568317587649),(705,140754603040999),(707,16913375466),(720,1040455223880638665),(721,3468384250459064942612),(766,8523224523902394065032),(786,25301065836),(787,1711436585461358651),(794,229256563531829),(796,11437553315291882373142),(798,3547457),(799,15237582610421116452943),(807,124824616366432827151122451),(809,1270064574820999191),(811,233103042428978),(812,227055728476210),(814,231453774987314),(815,235302065684530),(826,3219739),(832,1878059874593202226),(836,3252519),(838,14093884482798926389303),(840,3219755),(846,229256563482677),(850,3449141),(852,3547445),(855,3449143),(856,38388006945224995862224951),(858,1531272257522278419),(860,3383611),(861,3416379),(863,3383643),(864,7969898769481842557078),(869,1148544911525994665),(874,3416411),(875,229254751731762),(878,3252551),(888,3449173),(893,3449175),(894,1071986469458370723),(896,12618117935304666701846),(897,11437553318590417379366),(900,1638521),(905,3514721),(908,3416421),(909,3449189),(913,3416427),(915,3481963),(916,4612231002365173882933),(917,14093884491596361900119),(919,3481969),(922,11363487116369903132708),(923,130857655943341),(924,11363757335096324431908),(927,1135037963753324746),(930,11363739320698083385380),(932,11437553315291949621286),(936,1720444882952609847),(938,27985420396),(939,15704498285),(944,4686036004055584063548),(968,38387453497865138430500917),(970,4685968444563615531058),(983,7969948313477736579208),(1082,1008922878186299481),(1138,17114603713),(1145,15033376864),(1147,11437274093764252966934),(1157,1711436585125814325),(1158,1711436585461358645),(1159,1720444884026351671),(1162,3383607),(1167,15034097867),(1168,3137877),(1172,29622150964808873643917362),(1176,230905830973493),(1181,1630365194897940522),(1182,1342104578082299938),(1185,1040449725718405270),(1187,767580859659038056000489144342),(1191,3383679),(1193,3416405),(1194,130857387237539),(1195,217903139613430014108099821588),(1196,3514709),(1197,210564597612600),(1206,1148524020402397338),(1208,25703719020),(1210,3416445),(1218,210015244378174),(1221,3449209),(1223,3416373),(1225,3615958201949028384818),(1231,130857387614409),(1232,1720444883154165822),(1234,130857387352233),(1241,229253677752355),(1242,25502392433),(1246,14228742341),(1249,3383639),(1252,1720444882952658999),(1253,208915598417973),(1256,25502392427),(1258,38387453335714659312222246),(1261,231452701007907),(1262,1720444884026662999),(1265,1720444884228071518),(1266,12986944727088997507152),(1267,1531272257656758340),(1278,4612122919274195419168),(1280,572025879535648862),(1281,869299194305052841),(1290,1720444884026400827),(1296,1144019870683103295),(1300,11363464597822077575204),(1306,1531277205727518793),(1309,11437274092115052650534),(1313,1531277205459083332),(1317,15495828025202067570717),(1321,11585127268431583174682),(1322,1040437629546848425),(1323,1040435979876753577),(1331,14228070484),(1334,4612231013361833705528),(1338,7416419872882147115156),(1343,563009333626552370),(1347,12617996334815991488582),(1348,12618144953603694714950),(1349,11437481256048577101871),(1350,208915598319645),(1352,963886874597425235),(1358,7969898764534040232084),(1361,12886352043),(1362,4612172461069052846130),(1363,1008925077277294728),(1371,1376377),(1381,229255087276082),(1384,1531272257522516045),(1389,4464553466435654320178),(1391,12617996333166656921670),(1394,210563054059570),(1395,4685914399168258334775),(1396,15436415097),(1402,14362288214),(1405,1878054926186668085),(1406,104466155413658),(1410,127008023158985),(1418,4686036004055584088123),(1425,12617996333166656921622),(1433,4686036005156035239995),(1437,127008023060630),(1438,209463542431794),(1439,127008023060663),(1447,14093884479500391555127),(1451,127006546518185),(1464,115463853326510728799469615),(1466,12987016787981838770249),(1468,1148544913002635465),(1473,11806208975238511067165),(1476,869299194237984938),(1479,1148547113099706558),(1481,12618117935304666701894),(1484,1693419986183954488),(1485,945890769034245210117151350866),(1486,11363640236558076231700),(1489,16912449657),(1492,1720444884228071486),(1499,115158154280077014652608565),(1503,117661972168787),(1507,17046683769),(1508,16913350765),(1509,208922913775676),(1513,12483239994),(1517,11584848046354197815322),(1530,14094366420192233250910),(1536,1062978718233223341),(1538,12544182333624451244061),(1554,1153045214564942025),(1572,9445746381770938777769),(1582,572025879535648830),(1587,96718529974004236287385648),(1591,1058448727910678691),(1599,58337681405931763935813792),(1601,208920095703165),(1602,118760075100296),(1606,12885893184),(1613,138554371711148),(1614,14094370921041806483550),(1623,96718234826095758131191840)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2476082 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x107a0d7c3b306f5 0x90410786dd064a 0x1d941a989a10a2a 0xdac3aa85bd0df2) (w 0x5fc0448531020e 0x1b641a0851a8477 0x2a341f6803d03f6 0x1b5c11f85e30306)) (q (w 0xf6552871912ea 0x76c2c583af035d 0xb0c0da81ad02e6 0x1a344d0858d028e) (w 0x116c01e87650be6 0x5fc11d8aa500da 0x161c0a9802b0112 0x3fc2b682290132))) (q (q (w 0xdac03481e3014e 0x1b20d6c1070062 0x83c0ae81d900fe 0x1d944f189a1016e) (w 0x172c03641af8df2 0x2240fdc3e3036b 0x64c04089e6841f 0x5dc287815d00fe)) (q (w 0x6440d789530dae 0x63c11c806903c6 0xac0bf8089020e 0x1e20d7c18d0082) (w 0x83c0d7407983be 0x6b405380410056 0x63411c8237031e 0x165c3ca41ad8322)))) (q (q (q (w 0x17ac05641af89f6 0x54a107c10f0c32 0x6b4230820f01ca 0xc411b81910452) (w 0x326c05640e5831a 0x184c23080fb041e 0x23207dc031021e 0x6b6053808d8056)) (q (w 0x19645c784fb00bd 0x2241f582e501ee 0x8ee03b86c1035a 0xfc0bf80b31549) (w 0x114c0c980b38112 0x1afc082823b08b6 0x1d643a986f10df6 0x3fc2b68099136a))) (q (q (w 0x8e403481e3014e 0x39407d810706d6 0x8dc1148191031a 0x18340e380408477) (w 0x8ee0c880e50476 0x2c8c1fe80830675 0x6d4121c3eb085e 0x20426f41b580ee)) (q (w 0x1be40da80fd0b96 0x196436b87110dda 0x2240bf83eb0cba 0x41c11c806903c6) (w 0x8a40c8818d01f6 0x8ec11b81770b0e 0x161c00280e500ee 0x3960c880e50476))))) (q (q (q (q (w 0x4b41ea875502d1 0x23c053810702fe 0xe541c440fb8132 0x166427f837d0e7e) (w 0x29fc213858d0b36 0x154c04c80a71402 0xca096c4b507d6 0x3940b64169810a)) (q (w 0x136026808881cb 0xbc20dac1ff0a35 0x9a432e41ff85aa 0x9541c980b508da) (w 0xd1c02a8c7e816b 0x3dc07a81a30096 0x91e0d2804a8477 0x31242f681db033d))) (q (q (w 0x91c2b2419f8c32 0x17cc2cc82c0849b 0xc7c2f942518716 0x166c18f42538716) (w 0xb74154841884b7 0x1bf42b281a7034a 0xaac16e822684c3 0x7d463f8246844f)) (q (w 0x2f607980bd01e2 0x9f2078c541011d 0x61460082dd03ae 0x13c41ed819481e7) (w 0x61630c819f0932 0x8e40c7817715cd 0xac04483e302fe 0x75e0c9823702da)))) (q (q (q (w 0x19640bc81350335 0x3740bb81c902f6 0x66410e81d700ee 0x29c11c806903c6) (w 0x17b415581470506 0x644072818502fe 0x5b4015808907c6 0x3760c98237031a)) (q (w 0x12ec2b4812102dd 0xc411480dd02df 0x61448f85ed0556 0x6440c680e502da) (w 0x37611b804902a6 0x3720bcc23702a5 0x123c0cc40dd8b96 0x8e411b806903c6))) (q (q (w 0x5ec23881a482f7 0xf8c56f86f90daa 0x2240bf8081069a 0xdf40bc802b06ea) (w 0x5b40c28031076e 0x8dc0c880e5031a 0xffa06ec19301ba 0x19644ac8717036a)) (q (w 0x5bc10e81770aea 0xac044808107c6 0x8e403481e30452 0x63407281850062) (w 0x64c11b81470322 0x37419983a50082 0x17b4155804902da 0x3762e5819101ca)))))) (q (q (q (q (q (w 0x63c0a382d10361 0x3dc18982870556 0x4140378a7501ea 0x5fc040834d0b46) (w 0x5e401583750112 0x12741d683b10326 0xc411c822901ba 0x3940b68185020e)) (q (w 0x37611b8191031a 0x12411381a502dd 0x5dc57289e282df 0x8dc03481e30332) (w 0x2484035417b8472 0x64c040813f0486 0xc340bd85cb02de 0x29c11c82290246))) (q (q (w 0x63c02481070062 0x6140bf80dd0c1a 0x2240fd819101ca 0x5b40c681790056) (w 0x4fc0294049846e 0xac21680830112 0x38402f8a9d14ea 0xf940fc81af0212)) (q (w 0x280a029c1070956 0x432006c3e1001a 0x5ec09b800d01e6 0x29c044817f07c6) (w 0x3940b68185046e 0x12c0ed85ef032a 0x6440c6804903be 0x340158178801b)))) (q (q (q (w 0x78c114805302da 0x614053823900d2 0x8dc0c680e502da 0x360c981910092) (w 0x1dc0fc81090115 0x63a029c195030a 0x5b41148053001a 0x1240c8818d01ca)) (q (w 0x14e0158040801b 0x222006c5cb0019 0x5fa045c3e300a6 0x29c045817b00a6) (w 0x6340b68185046e 0x342f6860d031e 0x6440728049032a 0x39a06ec5cb0326))) (q (q (w 0xc4255817f08a6 0x1bc412140e7820e 0x4fc0358767020a 0xd342be406b8452) (w 0x2f416881130362 0xc41138105028e 0x2040358185020e 0x37407381ad0112)) (q (w 0x18340c785cb0326 0x1240ca800d0bda 0x6441148185020e 0x5b411b823901ca) (w 0x1d440a3400d831a 0x1d4c2c6894f04c2 0x15e42f0812d1402 0x1a40f180e50322))))) (q (q (q (q (w 0x3404c80a70472 0x5b40d682370112 0x33c05d4049846e 0x145c3278639040e) (w 0x29fc2008269097e 0x1bc43a981e307c6 0x17843ac86af0d4a 0x6a40f3406b8cea)) (q (w 0x904344806b00da 0x3bc1c5806f04aa 0xe8c4a78a9d0106 0x12d425c810f08c2) (w 0x1784044817f0ea6 0x8a40a985790056 0x8e40c6815b0322 0x29c0b6806901fe))) (q (q (w 0x129411b800d0132 0x22c53f40498092 0x26411c806903c6 0x340248177043a) (w 0xe8a035c23702da 0x1fc018810f0476 0x277401e876480ff 0x1ac036807f020e)) (q (w 0x54c0bb802b0112 0x8a4024821d078a 0x78c07f818d0322 0x5b41b5823900d2) (w 0xf611b800d0132 0x13ec1be80c100bd 0x264026803f02ee 0x1d4c35f805300ee)))) (q (q (q (w 0x78c0728579136a 0x5b4053823900d2 0xf406a800d0132 0x184c1a34049846e) (w 0x5b40c681910092 0x12611b803d01aa 0x80426383db0b01 0x184c54e80ad01c2)) (q (w 0x1dc018810f08c2 0x1bc438780a880d7 0x1be4121408b92a6 0x17944fe897501fa) (w 0x204045801503fa 0x3fc177808902fe 0x2640c980a700d2 0x124035810700ee))) (q (q (w 0x5b411b803d01aa 0x341148191031a 0x8dc053816d011a 0x163413083c4801b) (w 0xf61a28406802b 0x78c08a800b0155 0x1d9c0a3865d0a86 0x3541e2872b0f22)) (q (w 0x1572024c553014e 0x87407f855b02ce 0x150c08a406b8aa6 0x129c25588a28117) (w 0x2a628e8040811b 0x225a046c08d09b5 0x256c0a285f30956 0x2354033889c815b))))))) (q (q (q (q (q (q (w 0x235416388508177 0x33e10d8040817b 0x10406ec24f01c5 0x39605f827a81c3) (w 0x2aa01ec1a70079 0x78c07640e781ba 0x2ac0f1892881df 0xb3c46441098112)) (q (w 0xac43d410d90a2 0x4de27f829a8247 0x4520adc94302d9 0x3740b64167934a) (w 0x2b621880ac82df 0x932008c0110b49 0xf94568417982ba 0x63606281e682f7))) (q (q (w 0x72c0c6418f8366 0x63e0e5818e8323 0x261419a80cd0e05 0x20e2066c94f122a) (w 0x207c27e81c101ba 0x14fc464888d0412 0x3740b0419395ea 0x45406a80a71752)) (q (w 0x19740f180e6832b 0x1d9c0ca40e787c6 0x1a42a1811501ce 0x29c03681770112) (w 0x5b40208193016e 0x16820c9c5cd0b96 0x6660208195898a 0x3a20cdc16d0326)))) (q (q (q (w 0x3b20d6c22901c6 0xb3405d41af81ba 0x154c28e818f0022 0x4060808b988177) (w 0x1020dac1ad1731 0x270c4a783c90176 0x227421985d50e82 0x2ec0a2818e8177)) (q (w 0x49c2ea8741129e 0x22745df84330b9a 0x14fc0cd85cb111a 0x269401a40bb991a) (w 0x72e06e81148393 0x59e0aa811f02cd 0x5560aa811f0395 0x150c23e8085026d))) (q (q (w 0x58405588f70636 0x4de1f180d701fe 0xd406e80750155 0x99c0b6818f096a) (w 0x172c03683e301ae 0x2ec04485cd00d2 0x24545b840758082 0x20e41a7874103d6)) (q (w 0x269442880bd0baa 0xd429f8433035a 0x154c0b685cb0342 0x2ee0cd851d0b1a) (w 0x68401a853f0369 0x2ec0c7c7671316 0x1d457a816d0b96 0x2f4a05dcc8d0082))))) (q (q (q (q (w 0x10457a818f142a 0x5b405d8c8d0b96 0x13fc0b440bb80ea 0x24540f88659128e) (w 0x5a60558157028e 0x17c4d285cd0291 0x40e5c181028293 0x5a436685b705fa)) (q (w 0x1b41f184d30292 0xb1c2cb858d0b96 0x35c11e867b028e 0x526053859b0b32) (w 0x1a20b4c10b042d 0x16340a481670b9a 0x1d4053859700be 0x32ba0a4c0bb0112))) (q (q (w 0xa6a081c1cd0206 0x9a433e81030a86 0x46c27d84ff010a 0x2ac4ea865d128e) (w 0x1abc16380ff02ae 0x28543b6863d0ece 0xd2081c0d7028e 0x5b4269810301c2)) (q (w 0x2242e5806d07c6 0x2ec05380750292 0x5cc09d81208207 0xdda08dcaa302e2) (w 0x159c2b489bd009e 0x13ec0ae805f0236 0x19740b484610062 0x172c0ab800d042e)))) (q (q (q (w 0xb62027c22901ae 0xd4020811b82a2 0x1d9c0818229009e 0x51c1f18149142a) (w 0x2ec06b806d0112 0x66c0b685cb00ea 0x267c020404f813e 0x2ee1b0852e80eb)) (q (w 0x13a081c1e904d1 0x2e62027c16d0332 0x486446889d0446 0x319a09dc3e51809) (w 0xac09941498372 0x59e0c981518a7e 0x17543848b3f01d1 0x59e0b3804082d3))) (q (q (w 0x23a0b8c1610be9 0x5c42a0818f967e 0x2dc3958089078a 0x13c08380a7013e) (w 0x474190417182ce 0x133420b86d700ca 0x204044817f07c6 0xac036810701fe)) (q (w 0x1bec391855b0aba 0x23c0b887670eca 0x172c05381770a82 0x59c05b83c5043a) (w 0x10428e804f013e 0x47602788f280cb 0x92c0e48a210bed 0x59e2c6804f013e)))))) (q (q (q (q (q (w 0x27c38185cd103d 0x2ec0ea41719072 0x24542c681710282 0x223421e81690e82) (w 0x59c0e485cb023a 0x92c2f940bb8b1a 0xf9c43d4167813e 0x17e40418545094a)) (q (w 0x5b20b8ca210196 0x24540b88193967e 0x59c0b485cd0e82 0x10f4027809f0176) (w 0x2ee08e85cb111a 0xad438481af0069 0x223405d87671316 0x2ee29f811d0b96))) (q (q (w 0x77c05f81cf03cd 0x137a08ec04502f2 0x2ec646416784a2 0x16dc17c40bb8082) (w 0x4740a382850172 0x41c0bf84ab0be2 0x1a405385990b1a 0x2cfc1b6808e8173)) (q (w 0x4740a382250d4a 0x41c06b80ff00ca 0x2ec03680a7009e 0x17dc04f41698b96) (w 0x5e415980e482e3 0xcf40a140e5808a 0x204044813f0006 0xc5c047400380da)))) (q (q (q (w 0x51c0728003167e 0x2ac0b882c3058e 0x1b408380d71392 0x166c2cc858d0b96) (w 0x13c04f859700be 0x2e403280bb014e 0x27c03280bb01ae 0x724006413f809e)) (q (w 0x150c094414380be 0x276c1a681370a5e 0x17c04483e30362 0x47403141298d5e) (w 0x154c027809f02d2 0x18e05d806900ca 0x18c51a899f011d 0x1b405381070252))) (q (q (w 0x2ec02f80690b96 0x18e378804f013e 0x3940018a35031d 0x58416382cb028e) (w 0x1d9c37880630586 0x17340a180b9027e 0x165c2cc859b00be 0x35c032809f0b1a)) (q (w 0x1b4053804f020e 0x462001c0bb0b96 0x864190865d059a 0xf3c19b8211024a) (w 0x23454484df07f6 0x204044807102f6 0x1c4c37d876901fe 0x1d9c3788a350ed6))))) (q (q (q (q (w 0x1d9436a84710262 0x1b41f281070956 0x18e51a808f0056 0x5841638013028d) (w 0x27c0bf84a501ae 0x27c2fa804f0176 0x74408940138006 0x9ec14082b10ac6)) (q (w 0x27c00985f280e3 0x5f407840138006 0x13c252817f011b 0x5e205cc0bb014e) (w 0x3f40a3804500f2 0xbe417e8283050a 0x35c04f8129039a 0x1d9c03480a7020e))) (q (q (w 0x2e4009876d0c7a 0x1b42e6851d0286 0x13c03280bb0b96 0xb1c0728146808b) (w 0x35c04f80450586 0x7a022c0650176 0x340f1847d032e 0x1e603480ff0156)) (q (w 0x1c606282e700e1 0xcdc32984ff04d9 0x1c40a38bdb15f6 0x1aec03480ff00f2) (w 0x1c40a3407987c6 0x11403c8161058e 0xf8c0ec82bd13b6 0x27c04080890572)))) (q (q (q (w 0x13c08380d700ca 0x1a42e5806d014e 0x1a943b280bb0b9a 0x1c4c3b386fb0d5e) (w 0x4c3b6863d0ed6 0x73c04640458172 0x18c05d80a7008a 0x35c0328553013e)) (q (w 0x1b4053804f020e 0x2ec28e80030b96 0x10400987670de2 0xff401381308007) (w 0x4e1f289530daa 0xd9c146831d0711 0x1c4c18a83fb08e2 0x254c36a894f0616))) (q (q (w 0xf943a187410e96 0x14fc07440278956 0x13e17680de808b 0x27940ee8275010d) (w 0xfec2538b930e02 0x1962e5836e80c7 0x5b2038c43d11e5 0xbac06f40798602)) (q (w 0x23621d8220810f 0x1eba05cc5cb14cd 0x28418c8329069a 0x6423080310036) (w 0xe1c3a28093004a 0x195c09988030276 0x1a8411a8519091a 0x227427e85470dda)))))))) (q (q (q (q (q (q (q (w 0x1e844648839021a 0x99429f828507ca 0x3234093857b00ee 0x173406f82c30b96) (w 0x2e410d80870686 0x3d403c401b8006 0x37c00d80798986 0x196032801b8006)) (q (w 0x130c07a83010145 0x6c21680650143 0x104001860b01be 0xed200dc003009e) (w 0x1ac09a8a8b0792 0x1cc0bd8a29004a 0x1be437686a10e4e 0x196432b82130d5a))) (q (q (w 0x22410a82350dae 0x2ac0f183e501fe 0x1e40a380b702ee 0x21c1618147050a) (w 0x1b406b857b01be 0x3400180770b96 0x1cd2012c01b0b9a 0xed4032c135052a)) (q (w 0x16409d817b043e 0x1ab437686a10e4e 0x17c00086590cae 0xf9406b80ff004a) (w 0x78c00685cb00da 0x8742e6857b0156 0x1dc00d80b702ee 0x104402e40018006)))) (q (q (q (w 0xf9407f8089000e 0x28414280ab03c6 0x37c04382c3028e 0xc305857b00ee) (w 0x342e5806d01ae 0x40a9842d0b9a 0x33c00d80b702ee 0x6001804f0006)) (q (w 0x13fc003c0191739 0x254c0bd80931366 0x16fc2ea8743131e 0x6407786d68033) (w 0x49c64685d50e86 0x662bd80770342 0x1dc00c83e50341 0x6403881a08033))) (q (q (w 0x173400080030b96 0x17bc04a81648033 0x254031889c8037 0x14741068077116e) (w 0x1d0436a853f1386 0x1d0c4a9874b0e26 0x72200dc01b0baa 0x49c00d40258b52)) (q (w 0xc00c85cd0002 0x6e02080b90b96 0x204028809515d1 0xc2e580190036) (w 0x26cc00e40198002 0x1dc1f280ab00ca 0x37401a401b931e 0xfec047801b003b))))) (q (q (q (q (w 0x254c09d8a350d6a 0x1dc08383e501ae 0x1cc14b89568037 0x19400f8992809f) (w 0xccc52186f50d52 0xf4c1a6803106ea 0x5fc4f284170796 0x78c02780ff0112)) (q (w 0x7e1f281070156 0x35c0b580350056 0x13e053807700da 0x2245ba801d011d) (w 0x1be4387804f012a 0x1b4053801b0d5a 0x17342bd8077020e 0xc00080190b96))) (q (q (w 0x47c0b7814a8007 0x17342bd8003001a 0x23402040038082 0xc083806d0102) (w 0x62e580010032 0x2001cb570069 0x2ba00cc16d005a 0x200c28c806f021e)) (q (w 0x309200dc54709fa 0x186401a83a301ee 0x2a4200ec16d0002 0x6c0ea404f87ca) (w 0x223440f88c903c6 0x6e027800d0a7e 0x574000819f0069 0x6407680010036)))) (q (q (q (w 0x6cc24d80010932 0x4200cc5cb003a 0x40406481c5078e 0x227425a888d0242) (w 0x45ab8ab68037 0x200a00cc0410032 0x5b200ec547079a 0x12543a4404f8332)) (q (w 0x78c56540218042 0x14641c881f1182 0x48a00cc04f0031 0x30c02cc88d087e) (w 0x10400c853f0b96 0xc410781848033 0x214202ec00104ba 0x17e41c824b0742))) (q (q (w 0x7440ae80f30095 0xcc2025c00103be 0x632031c1a70406 0x4a025c04b0692) (w 0x12ac009c2530cea 0x1963a0894f0e86 0x12a035c1cf0319 0x192025c0010556)) (q (w 0xb43844065887a 0x147407c8010805b 0x1444a789150c7e 0x17541f587430e82) (w 0x20e4218889d015a 0x1752028c81f001a 0x172c446843d004e 0x342a98019116e)))))) (q (q (q (q (q (w 0x4016853f0096 0x1c6015816c804f 0x2b6c44e80798916 0x207c0f185cb111a) (w 0x232427e8839001a 0x14fc00e853f004e 0x10c402f401d8002 0x7400c800d00f2)) (q (w 0x66000802d0a7e 0x10400c8b570001 0x1f401a4019806a 0x6600c8bc6803b) (w 0x9e000860d0b05 0x5b40188009154d 0xfac27e8929069a 0x10c404d889d1192))) (q (q (w 0x23940028027116e 0x20e40f1800100ee 0x10400c857b0a7e 0x9241718046800b) (w 0x6400280010c1a 0x102002c5cd006a 0x14c047400980e2 0x1400cc0a70a82)) (q (w 0x5b4230805c805b 0x51c009804a808f 0x1be437d87670d1a 0x5fc0838089014e) (w 0xb4040800500da 0x11c420a82528027 0x2e6a02ec12504d2 0x1c143b381470556)))) (q (q (q (w 0x402e865d15ce 0x17600280ff014e 0x19dc01081bb0139 0x1aec12f86870e92) (w 0x140427f82690d5e 0xb4457387670eca 0x17402581470d1a 0x1f4034800d03c6)) (q (w 0x4c0ec8417010a 0x4036808107c6 0x41c28e808901fe 0xdac055802d02fe) (w 0x9c00280d502da 0x1a2009c5cb008e 0x41c2f7804900fa 0x90a010c06d07c6))) (q (q (w 0xccc12e803109ba 0xd3437c870f12b2 0x42436b865f1326 0x1dc1e6857b03c6) (w 0x2041f1802101aa 0x41c044800100da 0x14055802d02fe 0x4c05b81770b96)) (q (w 0x2d5c002804702da 0x601a80410002 0x1682002cafd037d 0x69c06340138386) (w 0x1cc16d402183ea 0x79411540278542 0x13fc5688006805b 0x1e2df85bd0a02))))) (q (q (q (q (w 0x2640bf80570111 0x2e8a023c00101aa 0x2c42840498002 0x12434e80350a7e) (w 0x2272025c5d50e86 0x3b429f80070382 0x254c0258049047e 0x17543a1898f12ea)) (q (w 0x3e000800e800f 0x1262bd8199000d 0x14fc02c404b86de 0x8c2024c0490096) (w 0x124025c00d16ae 0x126020816d0af6 0xac41c80c30e51 0x5b429f886701ba))) (q (q (w 0x1242bd800f006a 0x21d2024c1a10082 0x1a02bc0810056 0x107402b816d0056) (w 0x18d443340078092 0x15c2ea853f0e86 0x3c024841d000e 0x1c0258126800f)) (q (w 0x1e02081a1083a 0x12600083970131 0x15e00089b50131 0x5dc027812d0111) (w 0x2d5c05581e3073e 0xd404c80a70af2 0x144408140598002 0x78c1c5865d04aa)))) (q (q (q (w 0xf8c1a98b570156 0x3fc02c80130112 0x1d9402b87590d4a 0x29c01a816d0092) (w 0x2ac0b080cc8093 0x29c1f289db01ba 0x16606b80d50a3a 0x4c044804301cd)) (q (w 0x1a94024815900b2 0x26402b87590ea6 0xd406a806d00d2 0x1c053854302da) (w 0xb432c40438002 0x1444073402d82ee 0xac05580890e72 0x5b447280d701ba))) (q (q (w 0x17843ac86a5006a 0x15e403680690086 0x40038099014e 0x5b45ab81548087) (w 0x340038069006a 0x2040b340438086 0x9c015810702fe 0xd45ab80ab03c6)) (q (w 0x1504047806905de 0x1d743898753129e 0x15e4021806d0bc2 0x1c06a8099014e) (w 0x20402340278002 0x35c0ac802b008f 0x10c2a0808f004e 0x1c0368099014e))))))) (q (q (q (q (q (q (w 0x1b2c01a40278002 0xac0594049804e 0x3fc02480ab03c6 0x1afc37d8541011e) (w 0x1bc403480270ea6 0x29c2bc85e10eb2 0x10c083806d0132 0x7a024c001000e)) (q (w 0x45401580dd0102 0x1dc02480d70a86 0x15040478069004e 0x1c4c3ac86fb0d5e) (w 0x10c03685e10eba 0x1c04c80a70af2 0xc006401f8002 0x23c034801f02aa))) (q (q (w 0x54c00380a70a82 0x7140084003800e 0xfac033814506a2 0x1e4e1894f0872) (w 0x234a00fc0d30ba9 0x97403f40278002 0x2274003887b0087 0x2274340851d0006)) (q (w 0x78c0cc87410e86 0x21440b6800b01da 0xef2003c7430d3a 0x2c1412a887b0882) (w 0x60c0288367037a 0x22dc00584ab13a2 0xc00387a110a2 0x1d044a7869d006a)))) (q (q (q (w 0x8fc546874b0e26 0x9c20e874312ea 0x1261278a56800f 0x262c003893110cd) (w 0xa003c027083a 0x10c2021c16d0086 0x175401a804300e2 0x143423e4051800e)) (q (w 0x37451088390ec2 0xa6444e83eb096a 0x10740b6804f10ce 0x13e0288027006a) (w 0x62c4e58bb71055 0x10c4015842d10b2 0x17542a28051009e 0xd420e8027000e))) (q (q (w 0x69c2b5400791aa 0x2c0ff8838809f 0x8fc0c188510bee 0x1a744a787131496) (w 0x1d043a5898b12ea 0x92c21885d50e86 0x9c03888b70f42 0x14601a841d0086)) (q (w 0x3745fa84110195 0x1d643a986af129e 0xd45e48bcb14da 0x107402888670532) (w 0x15e000889d11a6 0x261436781490021 0x2f434e80d1142a 0x64400088d310a2))))) (q (q (q (q (w 0x147400980570aa6 0x6a40288867083a 0x1e0b68003000e 0x219c582843107dd) (w 0x1c0b6800111a6 0x23540288003083a 0x68c0fb40078a7e 0x14a426380eb06be)) (q (w 0x30419685a9002e 0x403b856d0eae 0x4e26184468023 0x146428810d0409) (w 0x219c0f18b3d1215 0x14401c88e51072 0x1cfa028c8c909fa 0x3ac1af81a303ee))) (q (q (w 0x16a400b8529098e 0x22741f58051065a 0xc0b680110026 0x9c003857b00ee) (w 0x10c400f40118002 0x14342d48075113a 0x1e8403b87570afe 0x10c2009c16d116e)) (q (w 0x1d644c585d50056 0x440b680130bc2 0x5a003c007004e 0x1a008c00105d6) (w 0x162a003c0410a7e 0x425140138002 0x9e0008096803f 0x2f22028c0010131)))) (q (q (q (w 0x400b40578002 0x16600080fa802f 0x8ba02ec0010259 0x1c00c40018002) (w 0x2ac1618a548033 0x144147805b0ec2 0x158406d822c80b7 0x163406c8015007a)) (q (w 0x29c2bc805c802b 0xb0c00a403d80a2 0x25c42fb85f3193a 0x2240bf80d5007a) (w 0x54c02880a70af2 0x2c05581e30002 0x5b42bc805b028e 0x5fc0538153006a))) (q (q (w 0x1a402880030032 0x2692000c00701aa 0x27242f980ab0b1a 0xc0b68b0502fe) (w 0x150c08a815301aa 0x29c4868753129e 0x406b806900a2 0xc402a4001800e)) (q (w 0x255417281890832 0x16a408a852906be 0x9c39b856b038e 0xdf401685830b52) (w 0x2de4044803f07d6 0x1afc0b685430082 0xc05389b50ea6 0x1dc003806900a2)))))) (q (q (q (q (q (w 0x6dc42e40158002 0xf6023806c8033 0x17843a986bf08e5 0x1c0258040807f) (w 0x4440a640478af6 0x10c02381528097 0x11c05381630002 0x447280148003)) (q (w 0x29c097808a8003 0x11c0018001001a 0x49c003400182da 0x64c02040078002) (w 0x1040ad8002801b 0x24c435788f70106 0x14400680ab02c2 0x400380d700d2))) (q (q (w 0x407040158bde 0xdc02587388087 0x90434480430156 0x1a944a78353066a) (w 0x243401a87590ea6 0x10428e816d0a86 0x406b806900a2 0x1c00a8089014e)) (q (w 0xfac012802c802b 0x35403b800d0112 0x24343a98041002a 0x35c053806900a2) (w 0x132012c001000e 0x1040b6851116f2 0x78c00a80d500ee 0x1a9439c85790006)))) (q (q (q (w 0x1a4053890d0eb2 0x94055800101ae 0x7cc000c00700a2 0x1e2e780008007) (w 0x200ac6250ba9 0x6c46a401d803a 0x9625680008037 0xb600082450235)) (q (w 0x743a189751905 0xde1b785d4803b 0x5b40038053003a 0xf34000401d801e) (w 0x5bc0204043806a 0x10c02280478086 0xc3a00ec035003a 0xb7c5c4819d020a))) (q (q (w 0x12e0008257054a 0x200cc01910c1 0x4e4000405184b2 0x156156800080a7) (w 0x202dc20b0001 0x17f4000405d855e 0x19e085800080bf 0x2034c07d0001)) (q (w 0x25b4000407180f6 0x6212800080e7 0x17d4052800300c1 0x1c22001c2330596) (w 0xd4020804301ba 0xef4001882e80c3 0x2454389863d056e 0x1d3400c8953129e))))) (q (q (q (q (w 0x10c3a187410e96 0xda001c43100c2 0x6840018019808a 0xe00380610086) (w 0x17400f81870045 0xd2c08b8063034a 0x1ac0e780911676 0x15c22480c50006)) (q (w 0x7400380410ada 0x62001c077013e 0x1d644c587090056 0x10402180030bc2) (w 0x102001c00700c2 0x19404f401982a2 0x1142c180370036 0x15c224855301da))) (q (q (w 0x10c013801d04ce 0x68403080410a3a 0xe00380030032 0x10c400180450029) (w 0xe03080430032 0x6440628c850009 0x5b4018800308c2 0xe01a801d00a2)) (q (w 0xec01a80e302d9 0x6a002c0410086 0x1142a980110a7e 0x64021801d00ae) (w 0x1c00180410a3a 0x189401b4003800a 0x1c00c8043008a 0xe00780050006)))) (q (q (q (w 0x16029814f18dd 0x9ec13c80bf06b1 0xc07f401580ba 0xf404082f48033) (w 0x41c06a808902fe 0xc053401b8006 0x1340258156803b 0x3c001857900ee)) (q (w 0xc02c8069003a 0x742bc800e803f 0x1c400080128047 0x57c2b3805f034a) (w 0x144033856b009e 0x1ae413881750062 0x2c543a9858d02fe 0x55c31382891666))) (q (q (w 0xb40158023028e 0xc020806901ae 0x1782000c01d001e 0x52009c00f0046) (w 0x118401081ab190a 0x1c4c4e4801b094a 0x4c3a9875d129e 0x2ac06a803100a2)) (q (w 0x1400380d70056 0x40208003005a 0xb406a806902c2 0x122000c0410006) (w 0x5b2002c04105ce 0x10244da40018002 0x602009c01d001e 0x1a4452982770522))))))))) (q (q (q (q (q (w 0x7c44c2825b016a 0xe9c1c5890f0ea2 0x2ac0ab82d10026 0x1d4c4a786b9008e) (w 0x1b41f285e10eb2 0x8c2a98147000e 0x64007800101aa 0x222009c003003a)) (q (w 0x1ac45a78107032a 0x14055806901ae 0x17843a9894f0026 0x10406a80010046) (w 0x60b6800f0006 0x8a401884611909 0x35c00b80271476 0x160c295814100d2))) (q (q (w 0x42d489a50156 0x1abc0b680410006 0x8c0a385e10eb2 0x42002c00f0006) (w 0x104000800500d2 0xd400e800301e2 0x400180b68003 0x1c9c137855c800b)) (q (w 0x4f43ac875b0cba 0xf8c13583531752 0x8c06a83c50112 0x740078019000a) (w 0x1b400680010006 0xc0a38177000e 0x2c045400d8002 0x740018041001a)))) (q (q (q (w 0x150406e808e8017 0x7402080030016 0x58462e400b806a 0x2c06a83c50086) (w 0xc000800f0046 0xfa006c0770017 0xb7c0588607094a 0x8c00783e500e6)) (q (w 0x782008c00b001a 0xc402d817300aa 0x1004095806f00a2 0x23c1f281770a36) (w 0x8c006806d0a82 0x4e000801d0006 0x4400983390065 0x1340ab81ed03de))) (q (q (w 0xd401280ab00ea 0x1c6c3788541011e 0x1c03681d30eb2 0x5dc2c685930b2a) (w 0x8c0078003001a 0x400e80050016 0x5dc472801e8023 0x4011800b0072)) (q (w 0x10bc54340158006 0x24f42dd802f094e 0xc8401486930dd2 0x135c19c833f0706) (w 0x1cbc39380131276 0x5438d86f10df6 0x7b40f787590eb6 0xe7c0e9815703d6))))) (q (w 0x94055800700da 0x440bb836b006a 0x8c00680090112 0x140548019003a) (w 0x2c000800f0006 0x2da 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1398 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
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
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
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
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h46 h50 h52 h58 h59 h61 h64 h76 h79 h114 h120 h122 h123 h125
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u72 := (R u79 (R u71 Z301 71) 79)
  have u67 := (R u79 (R u71 Z308 71) 79)
  have u87 := (R u79 (R u71 Z311 71) 79)
  have u103 := (R u79 (R u71 Z312 71) 79)
  have u12 := (R u76 Z527 76)
  have u15 := (R u79 Z686 79)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2476082 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4043,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1291 u58 58),(R (R Z2142 u46 46) u58 58),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z472,Z4112,Z472,Z472⟩,(R (R Z1480 u89 89) u125 125),(R (R Z2328 u105 105) u125 125),Z3473⟩,⟨(R (R Z760 u12 12) u15 15),Z1615,(R u57 (R u50 Z2497 50) 57),Z3733⟩,⟨(R Z1027 u5 5),Z1860,(R u50 Z2771 50),Z3911⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4060,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R (R Z1371 u89 89) u123 123),Z2214,(R Z3316 u120 120)⟩,⟨⟨(R u76 Z569 76),Z4130,(R u76 Z569 76),(R u76 Z569 76)⟩,Z1500,Z2380,Z3563⟩,⟨Z814,(R u1 Z1653 1),Z2606,Z3801⟩,⟨(R u70 Z1091 70),(R u6 Z1924 6),Z2823,(R Z3931 u120 120)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4077,(R u70 Z275 70),(R u70 Z275 70)⟩,(R Z1400 u12 12),Z2240,Z3351⟩,⟨⟨(R u79 Z618 79),(R Z4154 u120 120),(R u79 Z618 79),(R u79 Z618 79)⟩,Z1533,(R u79 Z2412 79),Z3602⟩,⟨Z898,Z1715,(R u52 (R u50 Z2659 50) 52),Z3858⟩,⟨(R u7 Z1127 7),(R u7 Z1971 7),(R u57 Z2928 57),Z3961⟩⟩,⟨⟨⟨(R u1 Z376 1),Z4094,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u76 Z1420 76),(R u76 Z2267 76),Z3412⟩,⟨(R u70 Z677 70),(R u79 Z1566 79),(R (R Z2459 u46 46) u64 64),Z3663⟩,⟨(R u52 Z964 52),Z1780,Z2736,Z3880⟩,⟨(R (R (R Z1213 u72 72) u87 87) u120 120),(R (R (R Z2061 u72 72) u103 103) u120 120),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64),Z3999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4047,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1295 u58 58),(R u122 Z2159 122),Z3291⟩,⟨⟨(R (R Z496 u12 12) u15 15),Z4117,(R (R Z496 u12 12) u15 15),(R (R Z496 u12 12) u15 15)⟩,Z1485,Z2359,Z3501⟩,⟨(R u76 Z777 76),Z1626,(R u57 Z2505 57),Z3756⟩,⟨(R (R Z1051 u69 69) u87 87),(R Z1875 u5 5),(R (R Z2801 u114 114) u120 120),Z3915⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4064,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1375,(R Z2221 u123 123),Z3320⟩,⟨⟨(R u76 Z576 76),Z4135,(R u76 Z576 76),(R u76 Z576 76)⟩,Z1510,Z2384,Z3570⟩,⟨(R (R Z840 u89 89) u113 113),Z1661,(R (R (R Z2641 u113 113) u116 116) u123 123),Z3823⟩,⟨(R u70 Z1099 70),(R u70 Z1941 70),Z2843,Z3935⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4081,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1406,(R u76 Z2253 76),Z3375⟩,⟨⟨Z633,(R Z4158 u120 120),Z633,Z633⟩,Z1539,Z2420,Z3611⟩,⟨Z913,(R Z1744 u114 114),(R u52 (R u50 Z2663 50) 52),Z3862⟩,⟨Z1163,(R u7 Z1978 7),(R u122 (R u121 Z2976 121) 122),Z3973⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4099,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1430,Z2276,Z3422⟩,⟨(R u79 (R u71 Z717 71) 79),Z1573,Z2469,Z3691⟩,⟨Z983,(R (R Z1798 u67 67) u103 103),(R (R Z2751 u113 113) u125 125),Z3884⟩,⟨(R u57 Z1226 57),(R u57 Z2074 57),Z3200,Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4051,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1339,Z2177,Z3297⟩,⟨⟨(R u79 (R u76 Z507 76) 79),Z4121,(R u79 (R u76 Z507 76) 79),(R u79 (R u76 Z507 76) 79)⟩,Z1490,Z2363,Z3519⟩,⟨(R u1 Z795 1),Z1635,(R u52 (R u50 Z2545 50) 52),Z3760⟩,⟨Z1057,(R (R Z1900 u69 69) u103 103),Z2808,Z3919⟩⟩,⟨⟨⟨(R u76 Z187 76),Z4068,(R u76 Z187 76),(R u76 Z187 76)⟩,Z1380,Z2225,Z3327⟩,⟨⟨Z580,Z4139,Z580,Z580⟩,Z1516,Z2390,Z3578⟩,⟨Z856,(R (R Z1687 u105 105) u113 113),(R u52 (R u50 Z2648 50) 52),Z3830⟩,⟨Z1105,(R u70 Z1949 70),(R (R (R Z2857 u87 87) u103 103) u120 120),Z3945⟩⟩,⟨⟨⟨(R (R u7 (R Z298 u5 5) 7) u15 15),(R Z4086 u120 120),(R (R u7 (R Z298 u5 5) 7) u15 15),(R (R u7 (R Z298 u5 5) 7) u15 15)⟩,Z1410,Z2257,Z3382⟩,⟨⟨(R u6 Z644 6),(R Z4162 u120 120),(R u6 Z644 6),(R u6 Z644 6)⟩,Z1547,(R Z2429 u103 103),Z3616⟩,⟨Z933,Z1751,(R u52 Z2667 52),Z3868⟩,⟨Z1178,Z2022,(R u122 (R Z2998 u114 114) 122),Z3983⟩⟩,⟨⟨⟨Z431,Z4103,Z431,Z431⟩,(R Z1450 u61 61),(R (R Z2297 u46 46) u61 61),Z3430⟩,⟨(R u79 (R u71 Z726 71) 79),Z1588,Z2482,Z3710⟩,⟨(R Z1002 u116 116),Z1804,Z2755,Z3897⟩,⟨(R u57 Z1234 57),(R u57 Z2081 57),Z3231,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4055,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R Z1347 u59 59),Z2192,Z3306⟩,⟨⟨(R u76 Z557 76),Z4126,(R u76 Z557 76),(R u76 Z557 76)⟩,Z1494,Z2369,Z3527⟩,⟨(R u1 Z806 1),Z1640,(R u52 (R u50 Z2557 50) 52),Z3776⟩,⟨(R u6 Z1077 6),(R u6 Z1912 6),Z2814,Z3923⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z4073 u120 120),(R u6 Z261 6),(R u6 Z261 6)⟩,Z1388,Z2231,Z3335⟩,⟨⟨(R (R Z602 u5 5) u15 15),Z4144,(R (R Z602 u5 5) u15 15),(R (R Z602 u5 5) u15 15)⟩,Z1522,Z2399,Z3589⟩,⟨Z873,(R u50 Z1701 50),(R u52 Z2652 52),Z3839⟩,⟨(R u7 Z1120 7),(R u7 Z1962 7),(R u52 Z2878 52),Z3953⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z4090,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u76 Z1415 76),(R u76 Z2262 76),Z3388⟩,⟨⟨(R u70 Z667 70),Z4166,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1559 u15 15),Z2444,Z3641⟩,⟨(R (R Z950 u67 67) u87 87),Z1768,Z2719,Z3876⟩,⟨Z1187,Z2034,(R u122 Z3091 122),Z3991⟩⟩,⟨⟨⟨(R u76 Z448 76),Z4108,(R u76 Z448 76),(R u76 Z448 76)⟩,(R (R Z1476 u89 89) u125 125),(R (R Z2323 u105 105) u125 125),Z3446⟩,⟨(R u79 (R u71 Z732 71) 79),(R Z1609 u64 64),Z2487,Z3718⟩,⟨Z1013,(R Z1850 u116 116),(R u50 Z2764 50),Z3907⟩,⟨Z1277,Z2132,(R (R Z3236 u59 59) u64 64),Z4038⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4044 u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z1292 u58 58),(R (R Z2143 u46 46) u58 58),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z474,Z4113,Z474,Z474⟩,Z1481,Z2356,Z3475⟩,⟨(R (R Z761 u12 12) u15 15),Z1617,(R u57 Z2499 57),Z3735⟩,⟨Z1037,Z1866,Z2787,Z3912⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4061,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R (R Z1372 u89 89) u123 123),(R (R Z2217 u105 105) u123 123),Z3317⟩,⟨⟨(R u76 Z572 76),Z4131,(R u76 Z572 76),(R u76 Z572 76)⟩,Z1502,Z2381,Z3564⟩,⟨(R u65 Z821 65),(R u1 Z1655 1),Z2610,Z3803⟩,⟨(R u70 Z1093 70),(R u70 Z1935 70),Z2824,(R Z3932 u120 120)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4078,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1402,(R Z2247 u12 12),Z3353⟩,⟨⟨(R u79 Z619 79),Z4155,(R u79 Z619 79),(R u79 Z619 79)⟩,Z1534,Z2414,Z3603⟩,⟨Z900,Z1720,(R u52 (R u50 Z2660 50) 52),Z3859⟩,⟨(R u7 Z1129 7),(R u7 Z1974 7),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z3963⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4096,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u76 Z1421 76),(R u76 Z2268 76),Z3413⟩,⟨(R u70 Z679 70),Z1567,(R Z2460 u64 64),Z3666⟩,⟨Z972,Z1786,Z2742,Z3881⟩,⟨(R u57 Z1220 57),(R u57 Z2067 57),(R (R (R Z3180 u58 58) u61 61) u64 64),Z4003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4048,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1316 u89 89),(R u122 Z2160 122),Z3293⟩,⟨⟨(R u79 (R u76 Z501 76) 79),Z4118,(R u79 (R u76 Z501 76) 79),(R u79 (R u76 Z501 76) 79)⟩,Z1486,Z2360,Z3505⟩,⟨(R u76 Z778 76),Z1628,(R u57 Z2506 57),Z3757⟩,⟨(R (R Z1053 u69 69) u87 87),Z1883,(R (R Z2805 u114 114) u120 120),Z3916⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4065,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1376,(R (R Z2222 u105 105) u123 123),Z3321⟩,⟨⟨(R u76 Z577 76),(R Z4136 u120 120),(R u76 Z577 76),(R u76 Z577 76)⟩,Z1511,Z2385,Z3572⟩,⟨Z845,(R u65 Z1670 65),(R (R (R Z2642 u113 113) u116 116) u123 123),Z3824⟩,⟨(R u70 Z1100 70),(R u70 Z1944 70),(R (R Z2853 u103 103) u120 120),Z3936⟩⟩,⟨⟨⟨(R (R u70 (R Z280 u69 69) 70) u72 72),Z4082,(R (R u70 (R Z280 u69 69) 70) u72 72),(R (R u70 (R Z280 u69 69) 70) u72 72)⟩,(R u76 Z1407 76),Z2254,Z3376⟩,⟨⟨(R u6 Z635 6),Z4159,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1541,(R u79 Z2421 79),Z3613⟩,⟨Z916,(R Z1745 u114 114),(R u52 Z2664 52),Z3863⟩,⟨Z1168,Z2011,(R u122 (R u121 Z2978 121) 122),Z3975⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4100,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1433,Z2287,Z3424⟩,⟨(R u79 (R u71 Z720 71) 79),(R u79 Z1576 79),Z2473,Z3696⟩,⟨(R Z999 u116 116),Z1799,(R (R Z2752 u113 113) u125 125),Z3885⟩,⟨(R u57 Z1229 57),(R u57 Z2076 57),(R u122 Z3201 122),Z4013⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4052,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,(R Z1344 u59 59),Z2181,Z3300⟩,⟨⟨(R u76 Z510 76),Z4122,(R u76 Z510 76),(R u76 Z510 76)⟩,Z1491,Z2365,Z3521⟩,⟨(R u1 Z798 1),Z1636,(R u50 Z2547 50),Z3762⟩,⟨(R u6 Z1060 6),(R (R Z1901 u69 69) u103 103),Z2809,Z3920⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4069,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1382,Z2226,Z3328⟩,⟨⟨Z590,Z4141,Z590,Z590⟩,Z1517,Z2393,Z3579⟩,⟨(R u50 Z860 50),Z1693,(R u52 (R u50 Z2649 50) 52),Z3833⟩,⟨(R u7 Z1113 7),(R u70 Z1950 70),Z2863,Z3947⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4087,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u76 Z1411 76),(R u76 Z2258 76),Z3384⟩,⟨⟨(R u6 Z647 6),(R Z4163 u120 120),(R u6 Z647 6),(R u6 Z647 6)⟩,Z1549,Z2435,Z3619⟩,⟨Z939,Z1754,Z2700,Z3873⟩,⟨Z1181,Z2025,Z3052,Z3985⟩⟩,⟨⟨⟨Z440,Z4104,Z440,Z440⟩,(R Z1451 u61 61),(R (R Z2299 u46 46) u61 61),Z3441⟩,⟨(R u79 (R u71 Z727 71) 79),Z1590,Z2483,Z3713⟩,⟨(R Z1003 u116 116),(R Z1846 u116 116),(R u50 Z2758 50),Z3901⟩,⟨Z1269,(R u57 Z2083 57),(R (R (R Z3232 u59 59) u61 61) u64 64),Z4035⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4057,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R Z1348 u59 59),(R Z2193 u59 59),Z3309⟩,⟨⟨(R u76 Z560 76),Z4127,(R u76 Z560 76),(R u76 Z560 76)⟩,Z1496,Z2371,Z3540⟩,⟨(R u1 Z808 1),(R u1 Z1644 1),(R (R u50 Z2566 50) u58 58),Z3778⟩,⟨Z1079,(R u6 Z1915 6),Z2815,Z3924⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4074,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1390,Z2234,Z3337⟩,⟨⟨(R (R Z604 u5 5) u15 15),Z4145,(R (R Z604 u5 5) u15 15),(R (R Z604 u5 5) u15 15)⟩,Z1523,(R Z2404 u15 15),Z3591⟩,⟨Z882,Z1704,(R u52 Z2653 52),Z3840⟩,⟨(R u7 Z1122 7),(R u7 Z1965 7),(R Z2883 u64 64),Z3955⟩⟩,⟨⟨⟨Z368,Z4091,Z368,Z368⟩,(R u76 Z1417 76),(R u76 Z2264 76),Z3390⟩,⟨⟨(R u70 Z668 70),Z4167,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1561,(R (R Z2456 u46 46) u64 64),Z3642⟩,⟨Z951,Z1769,(R Z2721 u61 61),Z3877⟩,⟨Z1200,Z2048,(R u122 Z3094 122),Z3993⟩⟩,⟨⟨⟨(R u76 Z450 76),(R Z4109 u120 120),(R u76 Z450 76),(R u76 Z450 76)⟩,(R (R Z1477 u89 89) u125 125),(R (R Z2325 u105 105) u125 125),Z3469⟩,⟨(R u79 Z735 79),(R Z1610 u64 64),(R u57 (R u50 Z2490 50) 57),Z3719⟩,⟨Z1019,(R Z1851 u116 116),Z2767,Z3908⟩,⟨Z1280,(R (R Z2138 u46 46) u58 58),Z3246,Z4039⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4045,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1293 u58 58),(R u122 Z2155 122),(R Z3262 u123 123)⟩,⟨⟨Z490,Z4114,Z490,Z490⟩,Z1482,Z2357,Z3477⟩,⟨(R u79 (R u76 Z771 76) 79),Z1622,(R u57 Z2502 57),Z3737⟩,⟨Z1039,Z1869,Z2788,Z3913⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4062,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R Z1373 u123 123),(R (R Z2219 u105 105) u123 123),Z3318⟩,⟨⟨(R u76 Z574 76),Z4132,(R u76 Z574 76),(R u76 Z574 76)⟩,Z1508,Z2382,Z3566⟩,⟨(R u65 Z824 65),(R u1 Z1656 1),(R Z2620 u59 59),Z3805⟩,⟨(R u70 Z1095 70),(R u70 Z1938 70),Z2829,Z3933⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4079,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1403,Z2250,Z3372⟩,⟨⟨(R u79 Z622 79),Z4156,(R u79 Z622 79),(R u79 Z622 79)⟩,Z1535,(R u79 Z2415 79),Z3606⟩,⟨Z903,Z1721,(R u52 (R u50 Z2661 50) 52),Z3860⟩,⟨(R u7 Z1130 7),(R u7 Z1976 7),(R u122 (R u121 Z2973 121) 122),Z3967⟩⟩,⟨⟨⟨(R u1 Z382 1),Z4097,(R u1 Z382 1),(R u1 Z382 1)⟩,Z1423,(R u76 Z2269 76),Z3415⟩,⟨Z682,(R u79 Z1570 79),(R (R Z2461 u46 46) u64 64),Z3670⟩,⟨Z978,(R (R Z1794 u67 67) u103 103),(R (R Z2747 u113 113) u125 125),Z3882⟩,⟨(R u57 Z1223 57),(R u57 Z2070 57),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64),(R Z4007 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4049,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1322,(R Z2165 u105 105),Z3294⟩,⟨⟨(R u76 Z504 76),(R Z4119 u120 120),(R u76 Z504 76),(R u76 Z504 76)⟩,Z1487,Z2361,Z3509⟩,⟨Z781,Z1633,(R u52 (R u50 Z2542 50) 52),Z3758⟩,⟨(R (R Z1054 u69 69) u87 87),Z1886,Z2806,Z3917⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4066,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1377,Z2223,Z3323⟩,⟨⟨(R u76 Z578 76),Z4137,(R u76 Z578 76),(R u76 Z578 76)⟩,Z1512,Z2387,Z3574⟩,⟨Z847,(R u65 Z1673 65),(R (R (R Z2644 u113 113) u116 116) u123 123),Z3825⟩,⟨(R u70 Z1102 70),(R u70 Z1946 70),(R (R (R Z2855 u87 87) u103 103) u120 120),Z3937⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4084,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1408,Z2255,Z3378⟩,⟨⟨(R u6 Z638 6),Z4160,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1543,(R u79 Z2424 79),Z3614⟩,⟨Z921,Z1746,(R u52 Z2665 52),Z3864⟩,⟨Z1172,Z2016,(R u122 (R u121 Z2979 121) 122),Z3977⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z4101,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1434,Z2289,Z3425⟩,⟨(R u79 (R u71 Z721 71) 79),(R u79 Z1579 79),Z2475,Z3707⟩,⟨(R Z1000 u116 116),Z1800,Z2753,Z3886⟩,⟨(R u57 Z1231 57),(R u57 Z2078 57),(R Z3208 u125 125),Z4032⟩⟩⟩,⟨⟨⟨⟨Z35,Z4053,Z35,Z35⟩,(R Z1345 u59 59),Z2188,Z3302⟩,⟨⟨Z516,Z4123,Z516,Z516⟩,Z1492,Z2366,Z3522⟩,⟨(R u1 Z802 1),Z1638,(R u50 Z2548 50),Z3763⟩,⟨(R u6 Z1063 6),Z1905,Z2810,Z3921⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4071,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1384,Z2228,Z3331⟩,⟨⟨Z599,Z4142,Z599,Z599⟩,Z1518,Z2394,Z3581⟩,⟨(R u50 Z863 50),Z1695,(R u52 (R u50 Z2650 50) 52),Z3835⟩,⟨(R u7 Z1116 7),(R u70 Z1951 70),(R u52 Z2865 52),Z3949⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4088,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1412,(R u76 Z2259 76),Z3385⟩,⟨⟨(R u6 Z650 6),(R Z4164 u120 120),(R u6 Z650 6),(R u6 Z650 6)⟩,Z1552,Z2440,Z3620⟩,⟨(R (R Z945 u67 67) u87 87),Z1760,Z2712,Z3874⟩,⟨Z1184,Z2028,(R (R (R Z3075 u58 58) u59 59) u64 64),Z3987⟩⟩,⟨⟨⟨(R Z442 u12 12),Z4105,(R Z442 u12 12),(R Z442 u12 12)⟩,(R Z1453 u61 61),(R (R Z2301 u46 46) u61 61),Z3443⟩,⟨(R u79 (R u71 Z729 71) 79),Z1593,Z2484,Z3715⟩,⟨Z1004,(R Z1848 u116 116),Z2761,Z3905⟩,⟨Z1272,Z2117,(R (R (R Z3233 u59 59) u61 61) u64 64),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4058,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1356,(R Z2194 u59 59),(R Z3311 u120 120)⟩,⟨⟨(R u76 Z563 76),(R Z4128 u120 120),(R u76 Z563 76),(R u76 Z563 76)⟩,Z1497,Z2372,Z3545⟩,⟨(R u1 Z809 1),(R u1 Z1647 1),Z2594,Z3787⟩,⟨(R u70 Z1086 70),(R u6 Z1918 6),Z2817,Z3927⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4075,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1393,Z2235,Z3339⟩,⟨⟨(R u79 Z610 79),Z4146,(R u79 Z610 79),(R u79 Z610 79)⟩,Z1528,Z2409,Z3593⟩,⟨(R Z896 u114 114),(R u50 Z1707 50),(R u52 Z2656 52),Z3841⟩,⟨(R u7 Z1124 7),(R u7 Z1967 7),(R u57 Z2926 57),Z3957⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4092,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u76 Z1418 76),(R u76 Z2265 76),Z3401⟩,⟨(R u70 Z674 70),(R u79 Z1563 79),(R Z2457 u46 46),Z3645⟩,⟨Z952,Z1774,(R Z2722 u61 61),Z3878⟩,⟨(R (R Z1210 u72 72) u87 87),(R (R Z2059 u72 72) u103 103),(R (R Z3103 u116 116) u123 123),Z3995⟩⟩,⟨⟨⟨(R u76 Z459 76),Z4110,(R u76 Z459 76),(R u76 Z459 76)⟩,(R Z1478 u125 125),(R Z2326 u125 125),Z3470⟩,⟨Z739,(R Z1612 u64 64),(R u57 (R u50 Z2493 50) 57),Z3722⟩,⟨Z1022,Z1852,Z2768,Z3909⟩,⟨Z1281,(R (R Z2140 u46 46) u58 58),Z3257,Z4040⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4046,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1294 u58 58),Z2156,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R (R Z495 u12 12) u15 15),Z4115,(R (R Z495 u12 12) u15 15),(R (R Z495 u12 12) u15 15)⟩,Z1483,Z2358,Z3500⟩,⟨(R u79 (R u76 Z772 76) 79),Z1623,(R u57 Z2503 57),Z3739⟩,⟨Z1048,(R Z1874 u5 5),(R (R Z2800 u114 114) u120 120),Z3914⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4063,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R Z1374 u89 89) u123 123),(R (R Z2220 u105 105) u123 123),Z3319⟩,⟨⟨(R u76 Z575 76),Z4134,(R u76 Z575 76),(R u76 Z575 76)⟩,Z1509,Z2383,Z3569⟩,⟨(R u65 Z830 65),(R u1 Z1659 1),Z2639,Z3806⟩,⟨(R u70 Z1097 70),(R u70 Z1940 70),Z2832,Z3934⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4080,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u76 Z1404 76),Z2251,Z3373⟩,⟨⟨Z625,Z4157,Z625,Z625⟩,Z1538,(R u79 Z2418 79),Z3610⟩,⟨Z907,(R Z1742 u114 114),(R u52 (R u50 Z2662 50) 52),Z3861⟩,⟨Z1132,(R u7 Z1977 7),(R u122 (R u121 Z2975 121) 122),(R Z3971 u120 120)⟩⟩,⟨⟨⟨Z391,(R Z4098 u120 120),Z391,Z391⟩,Z1428,Z2270,Z3417⟩,⟨(R u79 (R u71 Z714 71) 79),(R u79 Z1572 79),Z2464,Z3689⟩,⟨Z979,(R (R Z1795 u67 67) u103 103),(R (R Z2748 u113 113) u125 125),Z3883⟩,⟨(R u57 Z1225 57),(R u57 Z2072 57),(R (R (R Z3183 u46 46) u58 58) u61 61),Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4050,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1328,Z2170,Z3296⟩,⟨⟨(R u79 (R u76 Z506 76) 79),Z4120,(R u79 (R u76 Z506 76) 79),(R u79 (R u76 Z506 76) 79)⟩,Z1488,Z2362,Z3512⟩,⟨(R u76 Z784 76),Z1634,(R u52 (R u50 Z2544 50) 52),Z3759⟩,⟨(R (R Z1056 u69 69) u87 87),Z1895,Z2807,Z3918⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4067,(R Z163 u12 12),(R Z163 u12 12)⟩,Z1379,Z2224,Z3325⟩,⟨⟨(R u76 Z579 76),Z4138,(R u76 Z579 76),(R u76 Z579 76)⟩,Z1513,Z2388,Z3575⟩,⟨(R u50 Z854 50),(R u65 Z1679 65),(R (R Z2646 u113 113) u123 123),Z3829⟩,⟨(R u70 Z1103 70),(R u70 Z1947 70),(R (R (R Z2856 u87 87) u103 103) u120 120),Z3938⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4085,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u76 Z1409 76),(R u76 Z2256 76),Z3380⟩,⟨⟨(R u6 Z641 6),Z4161,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1545,(R u79 Z2427 79),Z3615⟩,⟨Z928,Z1748,(R u52 Z2666 52),Z3866⟩,⟨Z1176,Z2019,(R u122 (R u121 Z2982 121) 122),Z3981⟩⟩,⟨⟨⟨Z421,Z4102,Z421,Z421⟩,Z1439,Z2291,Z3427⟩,⟨(R u79 (R u71 Z723 71) 79),Z1587,Z2481,Z3708⟩,⟨(R Z1001 u116 116),Z1801,(R u50 Z2754 50),Z3895⟩,⟨(R u57 Z1232 57),(R u57 Z2080 57),Z3211,Z4033⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4054,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R Z1346 u59 59),(R Z2191 u59 59),Z3303⟩,⟨⟨(R u79 Z519 79),Z4124,(R u79 Z519 79),(R u79 Z519 79)⟩,Z1493,Z2368,Z3524⟩,⟨(R u1 Z804 1),Z1639,(R u50 Z2551 50),Z3775⟩,⟨(R u6 Z1069 6),(R u6 Z1909 6),Z2811,Z3922⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4072,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1386,Z2229,Z3333⟩,⟨⟨(R (R Z601 u5 5) u15 15),(R Z4143 u120 120),(R (R Z601 u5 5) u15 15),(R (R Z601 u5 5) u15 15)⟩,Z1519,Z2396,Z3582⟩,⟨Z872,Z1698,(R u52 (R u50 Z2651 50) 52),Z3837⟩,⟨(R u7 Z1118 7),Z1952,(R u52 Z2866 52),Z3951⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4089,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u76 Z1413 76),Z2260,Z3386⟩,⟨⟨(R u70 Z664 70),Z4165,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1555 u15 15),Z2442,Z3627⟩,⟨(R (R Z947 u67 67) u87 87),Z1763,Z2713,Z3875⟩,⟨Z1186,Z2033,(R u122 Z3090 122),Z3989⟩⟩,⟨⟨⟨(R Z443 u12 12),Z4107,(R Z443 u12 12),(R Z443 u12 12)⟩,(R Z1454 u61 61),Z2311,Z3445⟩,⟨(R u79 (R u71 Z730 71) 79),Z1599,Z2486,Z3716⟩,⟨Z1009,(R Z1849 u116 116),Z2762,Z3906⟩,⟨Z1275,Z2121,(R (R (R Z3234 u59 59) u61 61) u64 64),Z4037⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z4059 u120 120),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R (R Z1370 u89 89) u123 123),(R Z2196 u59 59),(R Z3314 u120 120)⟩,⟨⟨(R u76 Z567 76),Z4129,(R u76 Z567 76),(R u76 Z567 76)⟩,Z1499,Z2377,Z3547⟩,⟨(R u1 Z811 1),(R u1 Z1650 1),(R u52 Z2600 52),Z3789⟩,⟨(R u70 Z1089 70),(R u6 Z1921 6),Z2818,Z3928⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4076,(R u70 Z274 70),(R u70 Z274 70)⟩,(R Z1398 u12 12),Z2237,Z3341⟩,⟨⟨Z616,Z4153,Z616,Z616⟩,Z1532,Z2411,Z3596⟩,⟨(R Z897 u114 114),(R u50 Z1710 50),(R u52 (R u50 Z2658 50) 52),Z3854⟩,⟨(R u7 Z1126 7),(R u7 Z1968 7),(R u57 Z2927 57),Z3959⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4093,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1419,Z2266,Z3410⟩,⟨(R u70 Z676 70),Z1564,(R (R Z2458 u46 46) u64 64),Z3651⟩,⟨(R u52 Z958 52),Z1775,(R Z2724 u61 61),Z3879⟩,⟨(R (R (R Z1212 u72 72) u87 87) u120 120),(R (R (R Z2060 u72 72) u103 103) u120 120),Z3158,Z3997⟩⟩,⟨⟨⟨(R u76 Z460 76),Z4111,(R u76 Z460 76),(R u76 Z460 76)⟩,(R (R Z1479 u89 89) u125 125),(R (R Z2327 u105 105) u125 125),Z3472⟩,⟨Z755,(R Z1613 u64 64),(R u57 (R u50 Z2496 50) 57),Z3726⟩,⟨(R Z1025 u5 5),Z1858,(R u50 Z2770 50),Z3910⟩,⟨Z1283,(R Z2141 u58 58),(R (R Z3258 u123 123) u125 125),Z4042⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
