import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s2458785 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 128654135607336) (lf 548883) (lf 548883)) (lf 3959840803) (lf 14027448519) (lf 59930564976683)) (node (node (lf 117659959222418) (lf 1753174) (lf 117659959222418) (lf 117659959222418)) (lf 34638576115739) (lf 122609976533143) (lf 17181909208)) (node (lf 12819095703) (lf 140200551833759) (lf 68725987057755) (lf 3482023)) (node (lf 58827831877675) (lf 1035945575865450695) (lf 8265145767599913156766) (lf 3490133))) (node (node (node (lf 148439304618014) (lf 138550545711156) (lf 148439304618014) (lf 148439304618014)) (lf 11363446580124630417428) (lf 123709085556937) (lf 1062978719843958954)) (node (node (lf 102815008792731) (lf 139653010145376) (lf 102815008792731) (lf 102815008792731)) (lf 855786745484361882) (lf 8120901719) (lf 1711436586065690716)) (node (lf 11476983971) (lf 1153025970829394080) (lf 139103322218715) (lf 3277079)) (node (lf 1053944579064422562) (lf 58829979623499) (lf 8302034753247350751392) (lf 3408225))) (node (node (node (lf 14161207443) (lf 117660227125306) (lf 14161207443) (lf 14161207443)) (lf 11437260579116744491030) (lf 14295916739) (lf 138554371571884)) (node (lf 4093878293) (lf 139100906021045) (lf 136903762043081) (lf 1720444884832075838)) (node (lf 98967322140834) (lf 1613893) (lf 9298167940976811344028) (lf 3424565)) (node (lf 15906349229) (lf 1053962173398221003) (lf 15772442787) (lf 3506547))) (node (node (node (lf 116558702747794) (lf 136352864600136) (lf 116558702747794) (lf 116558702747794)) (lf 8120639541) (lf 119311307415701) (lf 1144045712696983726)) (node (lf 2214846487) (lf 69823216672799) (lf 104576584825607806998102042) (lf 17249067257)) (node (lf 127005875364007) (lf 56630687899719) (lf 123710025195727) (lf 3350935)) (node (lf 16040583343) (lf 14832771277) (lf 130857387704518) (lf 3539325)))) (node (node (node (node (lf 1597603) (lf 139649252048936) (lf 1597603) (lf 1597603)) (lf 12148170915) (lf 14966972619) (lf 131407546245347)) (node (node (lf 3825475607) (lf 123159932829786) (lf 3825475607) (lf 3825475607)) (lf 94905178115550791936065562) (lf 999917878962077846) (lf 140754200232120)) (node (lf 1318945) (lf 17248542909) (lf 68725718605853) (lf 3178765)) (node (lf 102816082665643) (lf 48933166964805) (lf 1843297) (lf 3424599))) (node (node (node (lf 13825851550) (lf 116560447045686) (lf 13825851550) (lf 13825851550)) (lf 99517816152213) (lf 1728595) (lf 7315742765)) (node (node (lf 120409073885339) (lf 138553901154406) (lf 120409073885339) (lf 120409073885339)) (lf 68723570860085) (lf 66526426865737) (lf 141304224653533)) (node (lf 15235113123) (lf 5033746499) (lf 121510733455517) (lf 3162395)) (node (lf 4094009381) (lf 113813212455107) (lf 9445746396616225063072) (lf 3375461))) (node (node (node (lf 1220629) (lf 128655343566906) (lf 1220629) (lf 1220629)) (lf 828762948696850582) (lf 14430134419) (lf 69826438324271)) (node (lf 10537361557) (lf 12685058205) (lf 136904298930377) (lf 141304358887647)) (node (lf 25841275035683) (lf 5704884293) (lf 53332690034775) (lf 3359031)) (node (lf 7449468967) (lf 7315497035) (lf 7315677253) (lf 3408249))) (node (node (node (lf 5838659603) (lf 119860995244116) (lf 5838659603) (lf 5838659603)) (lf 136901614297269) (lf 990910679573217428) (lf 1007699)) (node (lf 4228112411) (lf 12819325087) (lf 121510733373595) (lf 17249050849)) (node (lf 97318121824421) (lf 118210990497987) (lf 140202833862871) (lf 3342663)) (node (lf 11879702701) (lf 15906611405) (lf 1071983720075411622) (lf 3441023)))) (node (node (node (node (lf 1638537) (lf 116560312827956) (lf 1638537) (lf 1638537)) (lf 12282388627) (lf 16040845519) (lf 130307900334251)) (node (node (lf 10330573028833030750216) (lf 136354072559706) (lf 10330573028833030750216) (lf 10330573028833030750216)) (lf 105015911276715) (lf 48934106603593) (lf 8389615675)) (node (lf 10805829789) (lf 12685090977) (lf 68725987057741) (lf 3293453)) (node (lf 102816082649251) (lf 114912455614601) (lf 12986944728738600517712) (lf 3391835))) (node (node (node (lf 3422740499) (lf 126456051843126) (lf 3422740499) (lf 3422740499)) (lf 828761849185206420) (lf 5704933395) (lf 8389500973)) (node (node (lf 120409073868947) (lf 138554169589866) (lf 120409073868947) (lf 120409073868947)) (lf 68723570810909) (lf 6510288969) (lf 140754468831420)) (node (lf 3557072931) (lf 13624713411) (lf 139103322218709) (lf 3211553)) (node (lf 11879686315) (lf 129206375243971) (lf 811075) (lf 3457387))) (node (node (node (lf 3557007381) (lf 139650460008506) (lf 3557007381) (lf 3557007381)) (lf 31339772813353) (lf 51132995624981) (lf 140203773485287)) (node (lf 12684894365) (lf 139100905971885) (lf 1117015867454554312) (lf 140754603065534)) (node (lf 56628540203047) (lf 117111747322053) (lf 69825498701903) (lf 3522871)) (node (lf 11879702695) (lf 6241755205) (lf 565285) (lf 3539321))) (node (node (node (lf 47832447049751) (lf 1736788) (lf 47832447049751) (lf 47832447049751)) (lf 12416622761) (lf 12617996333166656897094) (lf 679987)) (node (lf 6375858207) (lf 17114325175) (lf 999920078253867210) (lf 3187075)) (node (lf 101716168335497) (lf 127008023060679) (lf 122610245099727) (lf 3244363)) (node (lf 1466419) (lf 5436465223) (lf 6912811049) (lf 100066832859176)))) (node (node (node (node (lf 1679533) (lf 126455917625396) (lf 1679533) (lf 1679533)) (lf 1482805) (lf 53331750395977) (lf 129207851638955)) (node (node (lf 50031738740763) (lf 128657893703776) (lf 50031738740763) (lf 50031738740763)) (lf 855787295844221098) (lf 66526963769431) (lf 8255266907)) (node (lf 6644080675) (lf 17248428193) (lf 105180088500219139439820828) (lf 3244303)) (node (lf 837765199746654370) (lf 972888033719779464) (lf 123710025179297) (lf 3342685))) (node (node (node (lf 12013707411) (lf 138550679928886) (lf 12013707411) (lf 12013707411)) (lf 11437260579666835947558) (lf 6107586627) (lf 138554371817644)) (node (node (lf 1946378261) (lf 2080894) (lf 1946378261) (lf 1946378261)) (lf 12685107357) (lf 119311441764553) (lf 2089087)) (node (lf 95119098552483) (lf 14161600707) (lf 139103053717709) (lf 3457325)) (node (lf 11879686309) (lf 129207314800843) (lf 15772475619) (lf 3359091))) (node (node (node (lf 117108525670547) (lf 123158724870216) (lf 117108525670547) (lf 117108525670547)) (lf 66524279136297) (lf 12544182333624451366932) (lf 140203773485231)) (node (lf 14832607389) (lf 69823216705591) (lf 51133398278171) (lf 141304359002361)) (node (lf 127005338443943) (lf 116561924391109) (lf 69825364418639) (lf 3277117)) (node (lf 12819226795) (lf 13758980293) (lf 61029808365639) (lf 3391869))) (node (node (node (lf 118209782145171) (lf 119861129461846) (lf 118209782145171) (lf 118209782145171)) (lf 1116994424628740264) (lf 119311441748167) (lf 1728691)) (node (lf 14966595743) (lf 140200551866551) (lf 999919527894007962) (lf 3326211)) (node (lf 828755251310133384) (lf 127008023109831) (lf 140202699612319) (lf 3375445)) (node (lf 3557187603) (lf 7449731147) (lf 1925227) (lf 117659019165736))))) (node (node (node (node (node (lf 141841429446674) (lf 1376296) (lf 141841429446674) (lf 141841429446674)) (lf 3959840787) (lf 14966989007) (lf 109412288176133265261609034)) (node (node (lf 117659959279767) (lf 136353804124246) (lf 117659959279767) (lf 117659959279767)) (lf 32439015923739) (lf 999917878962176198) (lf 17181909176)) (node (lf 14966579351) (lf 9371806279240076607646) (lf 53332555816989) (lf 3514795)) (node (lf 58827831861283) (lf 1035945575865442498) (lf 9371954918371161194654) (lf 3539285))) (node (node (node (lf 1433759) (lf 139650057355316) (lf 1433759) (lf 1433759)) (lf 11363464594523139899412) (lf 114912791199944) (lf 1071985919098699946)) (node (node (lf 120407194837147) (lf 128658296356966) (lf 120407194837147) (lf 120407194837147)) (lf 1548349) (lf 53332287332425) (lf 1711436586065690684)) (node (lf 12013854883) (lf 1153025970560958624) (lf 123709890977949) (lf 3408153)) (node (lf 1417261) (lf 58829979639883) (lf 9445746397716005191840) (lf 3440993))) (node (node (node (lf 12013756563) (lf 119859250413626) (lf 12013756563) (lf 12013756563)) (lf 105015642742935) (lf 14295916691) (lf 1957999)) (node (lf 6241361941) (lf 139100906021037) (lf 123709622493385) (lf 1720444884831944766)) (node (lf 98967590576290) (lf 46734412128323) (lf 9298167940976811278492) (lf 3473717)) (node (lf 8707709976289488486564) (lf 1679437) (lf 1053968771877191842) (lf 3539315))) (node (node (node (lf 116560313417877) (lf 138551887888456) (lf 116560313417877) (lf 116560313417877)) (lf 8120639529) (lf 121510330671253) (lf 1076488969238724782)) (node (lf 4228128799) (lf 11732412989545260630046) (lf 122610379350219) (lf 17249067233)) (node (lf 819750800968704162) (lf 56630687883331) (lf 140202833862875) (lf 3547567)) (node (lf 8781505959783715651750) (lf 15906513101) (lf 130857387704486) (lf 3359103)))) (node (node (node (node (lf 13020446866) (lf 100067638165556) (lf 13020446866) (lf 13020446866)) (lf 12148170899) (lf 16040714443) (lf 131407546245323)) (node (node (lf 3825475605) (lf 126458467762266) (lf 3825475605) (lf 3825475605)) (lf 105016045559963) (lf 999917328870719638) (lf 8523849851)) (node (lf 6509830175) (lf 12819308705) (lf 53332555767885) (lf 3195149)) (node (lf 102815948431523) (lf 99135164195684672269221896) (lf 53332690051161) (lf 3490135))) (node (node (node (lf 1543675923) (lf 117659958689846) (lf 1543675923) (lf 1543675923)) (lf 103915996881045) (lf 5839167571) (lf 68726792478797)) (node (node (lf 102815008776339) (lf 139653412798566) (lf 102815008776339) (lf 102815008776339)) (lf 68723570860077) (lf 5973385289) (lf 141304224522429)) (node (lf 8338730055520019054755) (lf 6644392003) (lf 139103053766861) (lf 3195163)) (node (lf 7315234853) (lf 120410416455883) (lf 1859683) (lf 3391845))) (node (node (node (lf 3556941843) (lf 1523770) (lf 3556941843) (lf 3556941843)) (lf 855785096552431766) (lf 14698569923) (lf 69826438291535)) (node (lf 12684861595) (lf 16980091061) (lf 1008925627905638600) (lf 141304358887615)) (node (lf 30239321546787) (lf 112713432342723) (lf 69825498701915) (lf 3408183)) (node (lf 7449600047) (lf 5436448837) (lf 7315677221) (lf 3424633))) (node (node (node (lf 3691241495) (lf 123159530176596) (lf 3691241495) (lf 3691241495)) (lf 12416639145) (lf 972894631594852500) (lf 1007667)) (node (lf 6375596059) (lf 17114325179) (lf 122610245066907) (lf 17249018081)) (node (lf 101716168335525) (lf 127007083520195) (lf 123710025162911) (lf 3424585)) (node (lf 11879702697) (lf 8707854109071898132676) (lf 991335) (lf 3473791)))) (node (node (node (node (lf 147339658756124) (lf 117659824472116) (lf 147339658756124) (lf 147339658756124)) (lf 12550824099) (lf 8781650092566125297862) (lf 130307900137643)) (node (node (lf 10330573028833030733832) (lf 138553095848026) (lf 10330573028833030733832) (lf 10330573028833030733832)) (lf 105015911276699) (lf 66526426882133) (lf 8523833451)) (node (lf 15100813471) (lf 17248526521) (lf 68725987057693) (lf 3326221)) (node (lf 129204361715875) (lf 119310502125705) (lf 12986944728738600517664) (lf 3440987))) (node (node (node (lf 5570256915) (lf 128655075131446) (lf 5570256915) (lf 5570256915)) (lf 846776247694688404) (lf 6107619411) (lf 139104127639757)) (node (node (lf 837756402579759250) (lf 139653681234026) (lf 837756402579759250) (lf 837756402579759250)) (lf 11658617006051033448476) (lf 8120967257) (lf 140754468700348)) (node (lf 29140078370853) (lf 14161584323) (lf 123709890928797) (lf 3162411)) (node (lf 11611234469) (lf 129207314784459) (lf 811043) (lf 3285391))) (node (node (node (lf 5704687637) (lf 116561655005256) (lf 5704687637) (lf 5704687637)) (lf 3825655861) (lf 51132995510293) (lf 131407411994831)) (node (lf 14832378013) (lf 139100905971869) (lf 1794139) (lf 140754602934462)) (node (lf 100616656707747) (lf 112163609419970) (lf 69825498701855) (lf 3359035)) (node (lf 12819243183) (lf 7315497029) (lf 1603340847549022244) (lf 3187075))) (node (node (node (lf 10256777044239291965458) (lf 136353669906516) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 16711622837) (lf 12617996333166656897046) (lf 1666398938913718322)) (node (lf 10805829787) (lf 17114325167) (lf 999920078253867162) (lf 3195139)) (node (lf 97318121808009) (lf 118211393151171) (lf 140202699612375) (lf 3178833)) (node (lf 3691421747) (lf 6376005711) (lf 991305) (lf 102265856147496)))) (node (node (node (node (lf 13691617436) (lf 128654940913716) (lf 13691617436) (lf 13691617436)) (lf 31339638579221) (lf 1513254010252525640) (lf 1071986469458690250)) (node (node (lf 50031738707987) (lf 1835104) (lf 50031738707987) (lf 50031738707987)) (lf 855787295844221082) (lf 6510288983) (lf 8255266875)) (node (lf 11208532131) (lf 855787295642878112) (lf 105181121517887267174711324) (lf 3260687)) (node (lf 1053937981860438178) (lf 972891882211819656) (lf 141302345490641) (lf 3318163))) (node (node (node (lf 14161191059) (lf 139650191573046) (lf 14161191059) (lf 14161191059)) (lf 11437260579666835947542) (lf 6107586579) (lf 130307833036972)) (node (node (lf 4093878299) (lf 138555109113976) (lf 4093878299) (lf 4093878299)) (lf 16980091067) (lf 136903762043093) (lf 69827243532351)) (node (lf 99517145063587) (lf 15235342531) (lf 139103053717661) (lf 3440943)) (node (lf 15906250925) (lf 129207314768067) (lf 15504007363) (lf 3391859))) (node (node (node (lf 117110136283283) (lf 126457259802696) (lf 117110136283283) (lf 117110136283283)) (lf 8120639543) (lf 12544200349672429617172) (lf 140203773452495)) (node (lf 8117414157133615939732) (lf 69823216705583) (lf 104576584825608357357961290) (lf 141304359002337)) (node (lf 127005875314855) (lf 1630279) (lf 69825364418591) (lf 3309885)) (node (lf 16040452267) (lf 14832738507) (lf 131407143526599) (lf 3416479))) (node (node (node (lf 118209782210711) (lf 123159664394326) (lf 118209782210711) (lf 118209782210711)) (lf 1531963) (lf 122610110881991) (lf 15168323762)) (node (lf 10671579287) (lf 140200551866543) (lf 1810525) (lf 3350935)) (node (lf 828759099802173576) (lf 963883583378350274) (lf 140202699579599) (lf 3391829)) (node (lf 3959873587) (lf 7449731143) (lf 61030211084387) (lf 119858042454056))))) (node (node (node (node (node (lf 1335443) (lf 136350717116456) (lf 1335443) (lf 1335443)) (lf 12282405043) (lf 16040730831) (lf 109412288167125515646877738)) (node (node (lf 2214780949) (lf 138552827412566) (lf 2214780949) (lf 2214780949)) (lf 94905178124558541550665770) (lf 999917878962176150) (lf 140754200232120)) (node (lf 14966841503) (lf 12819341497) (lf 51133398294605) (lf 3547567)) (node (lf 10994520702001000833058) (lf 1646665) (lf 9371954918371161129118) (lf 3359063))) (node (node (node (lf 1695903) (lf 102266795671606) (lf 1695903) (lf 1695903)) (lf 101716973740181) (lf 123159329751244) (lf 1941613)) (node (node (lf 102814874558611) (lf 1884262) (lf 102814874558611) (lf 102814874558611)) (lf 33539064504365) (lf 66526963769429) (lf 1711436586065559612)) (node (lf 15235080355) (lf 1153024871049330848) (lf 121510733455565) (lf 3424537)) (node (lf 3020251173) (lf 58829979607107) (lf 9445746397716005126304) (lf 3490145))) (node (node (node (lf 14161240211) (lf 123157785346106) (lf 14161240211) (lf 14161240211)) (lf 855785096552530086) (lf 14698602707) (lf 69826438324327)) (node (lf 6241624093) (lf 139100906021021) (lf 136904298930389) (lf 1720444884026638398)) (node (lf 98967590600869) (lf 5704818755) (lf 9298167940976408625308) (lf 3506485)) (node (lf 4228243499) (lf 5436448843) (lf 893027) (lf 3252619))) (node (node (node (lf 1237015) (lf 139651399532616) (lf 1237015) (lf 1237015)) (lf 12416639157) (lf 990910679573217476) (lf 1144045712696787118)) (node (lf 6375612447) (lf 12819325111) (lf 122610379350171) (lf 141304224751841)) (node (lf 1035923583082487970) (lf 56630687948871) (lf 123710025195679) (lf 3490115)) (node (lf 1450033) (lf 14832738501) (lf 127008761233574) (lf 3383707)))) (node (node (node (node (lf 4899282953) (lf 102266661453876) (lf 4899282953) (lf 4899282953)) (lf 12550856883) (lf 14966972615) (lf 131407546245291)) (node (node (lf 10330573028833030750228) (lf 128657491050586) (lf 10330573028833030750228) (lf 10330573028833030750228)) (lf 103916399648939) (lf 1777753) (lf 8389615723)) (node (lf 6509830173) (lf 17248542905) (lf 68725987057749) (lf 3244301)) (node (lf 129204227498147) (lf 119310502125765) (lf 53332690051153) (lf 3539287))) (node (node (node (lf 1812111379) (lf 119858981978166) (lf 1812111379) (lf 1812111379)) (lf 846777897163571364) (lf 6107603027) (lf 68726792478765)) (node (node (lf 120407194820755) (lf 1917034) (lf 120407194820755) (lf 120407194820755)) (lf 68723570860061) (lf 8120901717) (lf 139104127525053)) (node (lf 1351717) (lf 97322144410151951708749891) (lf 139103053766813) (lf 3244315)) (node (lf 7315365933) (lf 129206509478091) (lf 843875) (lf 3457381))) (node (node (node (lf 5704425491) (lf 136351925076026) (lf 5704425491) (lf 5704425491)) (lf 855784546461073558) (lf 14698569875) (lf 69826438291503)) (node (lf 14832345243) (lf 16980091053) (lf 1117015867454570708) (lf 141304358756543)) (node (lf 56628540153895) (lf 117111478853827) (lf 69825498701911) (lf 3424567)) (node (lf 91277957943850287122169894) (lf 6241787981) (lf 6644342821) (lf 3449251))) (node (node (node (lf 5838921751) (lf 126458065109076) (lf 5838921751) (lf 5838921751)) (lf 16711622839) (lf 990909030104334484) (lf 811091)) (node (lf 4228112407) (lf 12819292335) (lf 122610245001371) (lf 1157564759124410592)) (node (lf 92919941079177) (lf 118211393167559) (lf 140202833862863) (lf 3457353)) (node (lf 11879686313) (lf 1695823) (lf 843849) (lf 3506559)))) (node (node (node (node (lf 1417373) (lf 119858847760436) (lf 1417373) (lf 1417373)) (lf 12550824083) (lf 1712209) (lf 131407411962027)) (node (node (lf 1269787) (lf 139652607492186) (lf 1269787) (lf 1269787)) (lf 105015911211163) (lf 5973401685) (lf 8523833435)) (node (lf 123156108132508) (lf 17248526513) (lf 68725718556749) (lf 3162383)) (node (lf 129205167055019) (lf 972891882211819716) (lf 12986944728738332016672) (lf 3490139))) (node (node (node (lf 10134659219) (lf 1490998) (lf 10134659219) (lf 10134659219)) (lf 846777897163456660) (lf 5839151171) (lf 139104127639725)) (node (node (lf 981871590655615122) (lf 2031736) (lf 981871590655615122) (lf 981871590655615122)) (lf 12685107381) (lf 8120901705) (lf 1153060608667254972)) (node (lf 3020234789) (lf 15235326147) (lf 139103322218701) (lf 3195179)) (node (lf 12684992683) (lf 120410416439491) (lf 6913024067) (lf 3309935))) (node (node (node (lf 46732801187861) (lf 117661166649416) (lf 46732801187861) (lf 46732801187861)) (lf 66524279136309) (lf 12544200349672429731908) (lf 131407411994799)) (node (lf 12684861589) (lf 1564735) (lf 52233044189267) (lf 1153061708313116862)) (node (lf 127004935774371) (lf 116561655931074) (lf 69825364451415) (lf 3391803)) (node (lf 16040468655) (lf 7315628109) (lf 1892455) (lf 3219847))) (node (node (node (lf 100615985488019) (lf 138552693194836) (lf 100615985488019) (lf 100615985488019)) (lf 136901614280873) (lf 12617969311018801217558) (lf 1859795)) (node (lf 10805829783) (lf 17114325151) (lf 999920078253801626) (lf 3219847)) (node (lf 828759099802173604) (lf 127007486173379) (lf 122610245099679) (lf 3211601)) (node (lf 3959857203) (lf 7449747535) (lf 991273) (lf 109962437656616)))) (node (node (node (node (lf 385055) (lf 1474612) (lf 385055) (lf 385055)) (lf 11363464596172608782372) (lf 114912858317001) (lf 1071986469458690218)) (node (node (lf 10404224882845128286226) (lf 136354475212896) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 855787295844155546) (lf 66526426882121) (lf 8255135803)) (node (lf 11476967587) (lf 1153025970829459632) (lf 123709890978005) (lf 3293455)) (node (lf 1053944579064430763) (lf 972891882211803272) (lf 141302345474265) (lf 3342687))) (node (node (node (lf 10403111059) (lf 109963645616186) (lf 10403111059) (lf 10403111059)) (lf 11437233557518980268054) (lf 14430150867) (lf 1135037413930401964)) (node (node (lf 6241361947) (lf 139654620758136) (lf 6241361947) (lf 6241361947)) (lf 103916399665325) (lf 123709622509769) (lf 69826438225983)) (node (lf 99517413531813) (lf 15235375299) (lf 9298167940976811344076) (lf 3375413)) (node (lf 12684992677) (lf 981897982156300482) (lf 15504007331) (lf 3424627))) (node (node (node (lf 117110136348821) (lf 128656283091016) (lf 117110136348821) (lf 117110136348821)) (lf 3825639465) (lf 121510599237829) (lf 140203773452463)) (node (lf 1302559) (lf 69823216705567) (lf 104576584825608357357961242) (lf 17249067261)) (node (lf 127005338427555) (lf 47833655337027) (lf 105784551419033653416149022) (lf 3162431)) (node (lf 12819226791) (lf 15906480331) (lf 131407143526567) (lf 3441021))) (node (node (node (lf 100066162565266) (lf 126458199326806) (lf 100066162565266) (lf 100066162565266)) (lf 34638710399003) (lf 122610110881943) (lf 206716306915384)) (node (lf 12819095707) (lf 140200551866527) (lf 53332555817045) (lf 3416479)) (node (lf 828759099802157192) (lf 1035941177416278210) (lf 140202699579551) (lf 3424597)) (node (lf 3691405347) (lf 7449862223) (lf 61030211084331) (lf 123156577386536))))) (node (node (node (node (node (lf 1597587) (lf 138549740404776) (lf 1597587) (lf 1597587)) (lf 12550840499) (lf 13893198023) (lf 109412288176132714901618730)) (node (node (lf 5972877333) (lf 139652339056726) (lf 5972877333) (lf 5972877333)) (lf 94905178124558541550665754) (lf 972895731106496662) (lf 16711876792)) (node (lf 8191210140627843104918) (lf 12819341473) (lf 68725718605909) (lf 3383707)) (node (lf 10994736874783114616866) (lf 44535120453701) (lf 9371954918370892693662) (lf 3408215))) (node (node (node (lf 1695919) (lf 109963377180726) (lf 1695919) (lf 1695919)) (lf 103915996995733) (lf 123159329751240) (lf 8389501035)) (node (node (lf 120407060603027) (lf 136354877866086) (lf 120407060603027) (lf 120407060603027)) (lf 33539064504349) (lf 6510288981) (lf 14020088513050138345532)) (node (lf 12013887651) (lf 5033730115) (lf 139103053766869) (lf 3490073)) (node (lf 7315234859) (lf 12175328513094859710530) (lf 9445746397715736690848) (lf 3514795))) (node (node (node (lf 7748434236364146507923) (lf 126456320278586) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 855785096552530070) (lf 14430134467) (lf 69826438324303)) (node (lf 10805813403) (lf 12685058221) (lf 136903762026697) (lf 14093884496544365527102)) (node (lf 1368103) (lf 5704851525) (lf 1826911) (lf 3522869)) (node (lf 7449468971) (lf 6241755211) (lf 811045) (lf 3375481))) (node (node (node (lf 3691175955) (lf 117661971955796) (lf 3691175955) (lf 3691175955)) (lf 101717107974313) (lf 8117540287063797563540) (lf 1144045712428351662)) (node (lf 2080595991) (lf 12819325103) (lf 121510733439131) (lf 17249050873)) (node (lf 1035927981531652258) (lf 12027736546106405347394) (lf 123710025162959) (lf 3227975)) (node (lf 26941189365801) (lf 15906480325) (lf 130857387475110) (lf 3408255)))) (node (node (node (node (lf 1376393) (lf 109963242962996) (lf 1376393) (lf 1376393)) (lf 12282388643) (lf 16040714439) (lf 130307900334283)) (node (node (lf 10330573028832359645192) (lf 1785946) (lf 10330573028832359645192) (lf 10330573028832359645192)) (lf 103916399648923) (lf 53332287348821) (lf 8389615707)) (node (lf 1297089471455674396) (lf 17248542897) (lf 53332555767837) (lf 3260685)) (node (lf 129205167038635) (lf 110514274869385) (lf 53332690051105) (lf 3359067))) (node (node (node (lf 1812127763) (lf 123157516910646) (lf 1812127763) (lf 1812127763)) (lf 846777897163571348) (lf 5704933443) (lf 8389501005)) (node (node (lf 120409073901723) (lf 136355146301546) (lf 120409073901723) (lf 120409073901723)) (lf 68723570810925) (lf 66526963769417) (lf 140754468831452)) (node (lf 29139809902627) (lf 13356277955) (lf 123709890928845) (lf 3277083)) (node (lf 90673421238059478307651620) (lf 120410282221763) (lf 876643) (lf 3391851))) (node (node (node (lf 46732801122323) (lf 138550948364346) (lf 46732801122323) (lf 46732801122323)) (lf 1515577) (lf 1744981) (lf 13503516619794991923246)) (node (lf 10805813397) (lf 16980091037) (lf 1117015867454570696) (lf 140754603065566)) (node (lf 56628540137507) (lf 117111747289283) (lf 53332690001951) (lf 3506487)) (node (lf 11879702699) (lf 7315529805) (lf 892997) (lf 3506553))) (node (node (node (lf 47832446984211) (lf 128657088397396) (lf 47832446984211) (lf 47832446984211)) (lf 136901614297257) (lf 1761367) (lf 811059)) (node (lf 6375596055) (lf 12819292319) (lf 120410684874907) (lf 3162371)) (node (lf 97318121824393) (lf 127007486189767) (lf 140202833862815) (lf 3195211)) (node (lf 97318457409704) (lf 5436465227) (lf 843817) (lf 98967321215016)))) (node (node (node (node (lf 1679517) (lf 123157382692916) (lf 1679517) (lf 1679517)) (lf 6863008549520194945170) (lf 53331750412361) (lf 131407411765419)) (node (node (lf 50031738724379) (lf 126458870415456) (lf 50031738724379) (lf 50031738724379)) (lf 102816351084699) (lf 53332287348809) (lf 8523833403)) (node (lf 2885984291) (lf 17248526497) (lf 68725718556701) (lf 3211535)) (node (lf 129205167022243) (lf 936859236700815496) (lf 141302345490649) (lf 3277149))) (node (node (node (lf 10403094675) (lf 136351656640566) (lf 10403094675) (lf 10403094675)) (lf 1499191) (lf 5839151123) (lf 138554371817676)) (node (node (lf 2214830107) (lf 2064508) (lf 2214830107) (lf 2214830107)) (lf 12685107373) (lf 123709622509781) (lf 139104060407996)) (node (lf 3557105701) (lf 13624729795) (lf 139103322218653) (lf 3309867)) (node (lf 15906218155) (lf 129206509461699) (lf 7181459523) (lf 3482023))) (node (node (node (lf 99516339626131) (lf 119860189937736) (lf 99516339626131) (lf 99516339626131)) (lf 3825655849) (lf 12544200349672429731860) (lf 140203773485263)) (node (lf 14832345237) (lf 34638576148527) (lf 52233044189211) (lf 140203706269886)) (node (lf 100617059377319) (lf 116561924366530) (lf 69825364451407) (lf 3440955)) (node (lf 11745452199) (lf 14027432139) (lf 7449927751) (lf 3375485))) (node (node (node (lf 118208171532435) (lf 139652204838996) (lf 118208171532435) (lf 118208171532435)) (lf 16711622825) (lf 12617996333166656798742) (lf 1859763)) (node (lf 12819112095) (lf 105015911309487) (lf 990912328639266970) (lf 3227907)) (node (lf 792726454291169416) (lf 127008023044291) (lf 140202699612367) (lf 3342673)) (node (lf 3557187619) (lf 5302214727) (lf 598057) (lf 116559507521576)))) (node (node (node (node (lf 647199) (lf 136351522422836) (lf 647199) (lf 647199)) (lf 11363464596172608782356) (lf 123709085573321) (lf 1071986469458493610)) (node (node (lf 10404368998033204142098) (lf 138553498501216) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 846779546229620890) (lf 5973401673) (lf 2072701)) (node (lf 15235063971) (lf 1153025970829459616) (lf 123709890977997) (lf 3326223)) (node (lf 1053944578930204834) (lf 1663051) (lf 9445746397716005191888) (lf 3375457))) (node (node (node (lf 12013723795) (lf 116560715481146) (lf 12013723795) (lf 12013723795)) (lf 11437260579666835849238) (lf 14698586323) (lf 1135037413930401964)) (node (node (lf 4093911069) (lf 139654889193596) (lf 4093911069) (lf 4093911069)) (lf 103916399665309) (lf 136904298930391) (lf 1720444884832075870)) (node (lf 94569275629730) (lf 8338874188302428700867) (lf 8265136760400524181660) (lf 3391797)) (node (lf 15906218149) (lf 1053955576194228418) (lf 15772442819) (lf 3473779))) (node (node (node (lf 98966516703378) (lf 1638472) (lf 98966516703378) (lf 98966516703378)) (lf 66524279119913) (lf 121510599237781) (lf 1144045712696983758)) (node (lf 2214846491) (lf 69823216672815) (lf 104576584825608357357895706) (lf 141304358969569)) (node (lf 127005875298467) (lf 47834058006599) (lf 123710025195735) (lf 3277119)) (node (lf 16040452263) (lf 14027432133) (lf 131407143297191) (lf 3506557))) (node (node (node (lf 117658348609682) (lf 128657222615126) (lf 117658348609682) (lf 117658348609682)) (lf 33539064487963) (lf 122609976631447) (lf 141303956054201)) (node (lf 14966579355) (lf 140200551833775) (lf 53332555817037) (lf 3449251)) (node (lf 1400875) (lf 1035945575462789314) (lf 9371954918371161194702) (lf 3473749)) (node (lf 3691405331) (lf 14027448523) (lf 59930565173291) (lf 126455112319016))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x21cc441848f1139 0x1294249887a9183 0x219c24c886a9187 0x2292460c8c11186) (w 0x231645a88c38bd6 0x127624c849d10b1 0x127443d84af10a9 0x231e09d8230893b)) (q (w 0xdc4464c15b0bc9 0x23360aa85e49197 0x233e19a83310c35 0x82468c6ff0fb9) (w 0x1f5438b48d38e2e 0x235600180210de6 0xcfa0a7c14f02a2 0xdc42414151876a))) (q (q (w 0x236616c86c091af 0xa6a464c6771191 0x13c246dc207056a 0x6a46ec3b90aee) (w 0x1b4246fc6350c66 0x197446248e18db2 0x239636c86ce91c7 0x1f1c473c7e50e91)) (q (w 0x1bbc3e9870891d3 0x2a475c0030026 0xeec31048ed8b82 0x1bbc00148ef8b7e) (w 0x4c37a870a8ddf 0xa2479c71711e3 0x23de32c88f58cae 0x6a47cc3b30035)))) (q (q (q (w 0x187431181c107ba 0x84c10a800a91f7 0xb14161801a91fb 0x240616288de91ff) (w 0x2a481c52b0035 0x241e22689058896 0x1c1c3bc490989ee 0x24362dc867a9217)) (q (w 0x15e4487c5770051 0x244e48587849223 0x1eb248ac06d0475 0x2c427947018e02) (w 0x245e221867a8f5b 0x246617e857d0dad 0x1be038806f029d 0xa248dc7db0f91))) (q (q (w 0xa7248ec2fd05f6 0xf74357491f8312 0x248e1ee84f69243 0x24961ee81b70035) (w 0x180a493c1e10051 0x188a301c5af0c4e 0x103c0144929832e 0x103c493492b8cba)) (q (w 0x10f425d8484925b 0x1bcc2d88002925f 0xf6c49046f58dea 0x7d4154821c9243) (w 0x24ce16586b09263 0x9a412449358dba 0x246c39f4937840a 0x10f425c84869237))))) (q (q (q (q (w 0x1d9e3e287669273 0x1fa249dc3710bc9 0x24e249ec7890f9a 0x9b4342493f86e2) (w 0x250e36e86ae9283 0xa143a9c7070ea5 0x251e1368682928b 0x140435249498dce)) (q (w 0x25362b9848a9297 0x1f1c4a7c7e50fc5 0x254e13a868692a3 0x1d124aac7db0ef5) (w 0x8844abc7810f4e 0x1c0e381878092b3 0x99c124478188b2 0x254433e495b840a))) (q (q (w 0x257e166801a92bb 0x1bf44b0c7c90cf9 0x1c143a346fd8ef6 0x1d1e28e84f28e0b) (w 0x1d1a4b1c6e70d05 0x1f1c33e4747887e 0x122a4b2c7490e0e 0x99412349678aea)) (q (w 0x151c2424969840a 0x25b62a586c292d7 0x236a4b7c6df0d01 0x1b84341497185d6) (w 0x25d6260868092e7 0x1b844bbc2730d05 0x25ee25d868092f3 0x1a124bec2690d0d)))) (q (q (q (w 0x12ec343497f8976 0x260e37586809303 0x1f6c3ec4985897e 0x262613b8682930f) (w 0xd3c232498b8dc2 0x263e1dc84f8931b 0x9a412349918ae2 0x10ac22c4993840a)) (q (w 0x265e1348682932b 0xa6a4ccc20d048d 0xfec35f499b8582 0x131c343499d88e2) (w 0x1cae3ea872a933f 0x2686010809f0e2e 0x1aca4d1c2070535 0x1b024d2c4fb0546))) (q (q (w 0x1a021fec6c307fa 0x1f4c39449a7891a 0x26a637f87ca8e53 0x1c9a4d5c35108c9) (w 0x9dc34347278f4e 0x1eae3ed87aa935b 0x1a1239fc7db0e7d 0xfd435f49af84e6)) (q (w 0x1f8e48587e29363 0x1a0a37fc6ff0f45 0x774014490b849e 0x26d64a7879e9367) (w 0x17824adc15b12b5 0x196c36749b786e2 0x1b0a4ddc57b1373 0x56c2f149bd8a9a)))))) (q (q (q (q (q (w 0x26661728998937f 0x1d024e0c8d10ef9 0xbc44b448d191a2 0x271613786869387) (w 0x1a1a325c64b0d7d 0xb2c35949c784da 0x272e05882a09393 0x1e824e6c32f06f9)) (q (w 0x1a123bdc77b0fb6 0x19dc30e49cf849e 0x8437d871e93a3 0x8b238fc79d0df7) (w 0x26c23cec207056a 0x1ecc3af43f387e6 0x1d7e01082e30e36 0x1e224d8c7e50f09))) (q (q (w 0x253c3eb47898f9a 0x11c24eac6a113a7 0x17824ebc7070f0a 0xb644de49d98b72) (w 0x159c1b6848893b7 0x1db63db876c93bb 0x4f44efc1ed02f9 0x278e32d802893c3)) (q (w 0x8ba4f2c36f0bc1 0xbc436949e78596 0x240e296890293d3 0x27ae2f685ef0fe9) (w 0x27ac42d85f70ffd 0x27b62fb880293d7 0x12ec43b49ef90be 0x3404949f1910e)))) (q (q (q (w 0xb34481409384ba 0x1aca4f9c6af0d62 0x278c45249f5859e 0x17c6401885f0be2) (w 0x21ea4f1c3e506ad 0x21524fbc4c10992 0x27de4fb8859097e 0xfa400d85370c7d)) (q (w 0x1b4c17a892c8c7f 0x9ac12249f98d9e 0x27f60ae85e293f7 0x5ea4afc2cf12bd) (w 0xfc03e49ff82b6 0x280e21f84f29403 0x281619883d906ad 0x26c1d283a111d5))) (q (q (w 0x60c26e84db012e 0x1e6c3da41818302 0x60e010864f0e3a 0x87a1d2c4451321) (w 0x189c350464f80a6 0x1ed61b084708e3b 0x115a377c6f10ddd 0x264621586f180a6)) (q (w 0x4a503c2610cf9 0x14c4ca47098e12 0x28261ad8474932b 0x1bca479c8f30041) (w 0x7ec33946f38faa 0x189c3514a0b8d36 0x8141164a0d8d1a 0x27043534a0f84d2))))) (q (q (q (q (w 0x10ac28684571423 0x28562a686be9427 0x1aca50bc3bf09f1 0x57c2f24a198a42) (w 0x28760af85e89437 0x1a0a50fc42b08ad 0xb543614a2184ea 0x289622680b29447)) (q (w 0x1152513c9b10e79 0xd1c22a4a298856 0x289e513821e9457 0x1b4383878508e5) (w 0x1b423947078ef2 0x28be4d887c6945b 0x1f2a518c1370441 0x244c22a46ff8dfe))) (q (q (w 0x10ac1b0834708e2 0x1e1c3ed87ba8f97 0x1400385c29467 0x1e2c3d3874e8b87) (w 0x28d62dc861a8e9f 0x1d3237ec6fd08ad 0x28de3f4874d8f9a 0x1a1a51cc0530441)) (q (w 0x13041cd4a3b8982 0x18541504a3d86e2 0x29062e1867a947f 0x1372521c05b0465) (w 0x261c3d04a45812a 0x292625d89c6948f 0x1a84525c9d30d7d 0x293e4e986a4949b)))) (q (q (q (w 0x294630d86770535 0x1a92529c065008d 0x28b252ac6910552 0x2c450b4a578866) (w 0x1a3438e4a17800e 0x296621e88d68e3b 0x27a23d2c7a70f49 0x28dc11d4a5b8dba)) (q (w 0x26d42c94a5d8d86 0x1c6638c8020936b 0x1be11d806f0471 0x19ea52fc43d0905) (w 0x5542f14a618416 0xddc03e848a94c7 0x10c0594a65800e 0x29a630c82a094cf))) (q (q (w 0x8ba3a8c7630ea1 0x12e452c476380b6 0x1dae3e6876a94b3 0x1b4a535c6e10d09) (w 0x1b9c3404a6d8dc2 0x1c963e6872494df 0x1e2c3d387ed0d7d 0x29ce106867a94e3)) (q (w 0x1df253ac6510d9d 0x1a2c350477d8f9a 0x28563458a1494ef 0x87253cc085143d) (w 0xbac36b4a7b83ea 0x19cc519847094fb 0x2a0619883be94ff 0x28b238ac7d30e29))))))) (q (q (q (q (q (q (w 0x13da505ca0b1466 0x16bc4514a338196 0x40424548a38b5a 0xc042be86d29507) (w 0x10f425d8468950b 0x7d40f98824950f 0x128c2168a2a9513 0x20f442288431517)) (q (w 0x17b44364a8d907e 0xe241c38590951f 0xe263dd8672870f 0x8c411680d500c1) (w 0x2a462478a288f77 0x2a4e18983090489 0x14d629a85370035 0x2a5629d85390035))) (q (q (w 0x2a5e036849f08e9 0x1b0a50dc5bd1435 0x164a54cc2e10ab6 0x1e8c28986a5017e) (w 0x248400d4a9b8fba 0x2a7627881c10196 0x10fc29386b31406 0x5c00a863a953f)) (q (w 0x2a8e0af824c9543 0x2a960fd82d9050d 0x2902553c15b0489 0x6431c4045808a) (w 0x189430e46378c6e 0xa6406588fa8c73 0x1941254a418542 0x2aae21988689553)))) (q (q (q (w 0x219a556c6eb0d11 0x31c08a4aaf8942 0x111433d4ab181e6 0x2ad62b986d69567) (w 0xa6255bc3690905 0x1f643514ab9832e 0xdac2f047d98fb6 0x2af649e8a2c9577)) (q (w 0x2afe34785010d41 0x2b0609181210531 0x1ac2561c11d0285 0xdc44ec4ac58576) (w 0x27464e8829893b3 0x1a8a379c6f30005 0x261c3c34ac78d16 0x8f43a784769593))) (q (q (w 0x2b2e0f9806d04a6 0x11c2566c50110d1 0x1c42567c5550866 0x87a388c0130f36) (w 0x1b0a028c0510562 0x2b46170879b8aa6 0x7260e581c90471 0xac415785110025)) (q (w 0x1a92569c6a30d42 0x2b5e2898ad58562 0x66a56cc5690da5 0x1c540104adb836e) (w 0x2b76025808c8e2b 0xa6a56fc0ff0535 0x1f643e44ae1819a 0x18b431580128fb3))))) (q (q (q (q (w 0x1c5c3ea870b15a6 0x1a2c56b86470042 0x18b62a68aca8c57 0x1eba063c0c7063d) (w 0x1f343a0470b8fb6 0x1d0630984f68e2f 0x14fa3d7c95d1429 0x1f6433e4acb81a6)) (q (w 0x1ec63db87b08fb3 0x120a569c2531229 0x16e42f44ae3888a 0x16e4329861a95cb) (w 0xde42f44ae78772 0x2bae1068aa695d3 0x66a576c4a11459 0x179a577c13b027a))) (q (q (w 0x8ec0a386711412 0x1f943a48785047e 0x1284036867d0f8e 0x1d261ec8a80847f) (w 0x2b123c2c2730f39 0x6cc5614a098dce 0x180e34686029503 0x2362561c5bd1199)) (q (w 0x81c4cd48d98d2e 0x2a8e1078aa29337 0x285a4edc69713b5 0x10c0224a17889a) (w 0x60634d8180808b 0x24a211fc25b047d 0x1bdc00149298b82 0xe37c80028def)))) (q (q (q (w 0x4a37cc70f0025 0x1c4c009470d8e1a 0x8638d80208027 0x7320d7c739035d) (w 0x1d9419641cd8e76 0x1c3e3df8672865b 0x19ca389c7b90ce5 0x1f04339471b8f7a)) (q (w 0x19ce3e186728e73 0x1e2a0d7c7b7035d 0x1e9c3ca473b8f4e 0xcb63d3832c8ecb) (w 0x1c4a3c5c7e50f1d 0x1f6c3aa47138fca 0x1e3e3ed87908eab 0x1c6a1c4c7db0711))) (q (q (w 0x1f4c399471b8f9a 0x1d763e9875c8e67 0x1dba39ac7d50e69 0x1f1437b476f8faa) (w 0x1be63d986f88def 0xa010c7b30041 0x1d8400940038ec2 0x1d8624887ca8027)) (q (w 0x284a3c8c44714c9 0x6dc3114795891e 0xeec19f47a78c36 0x138c1a984648f67) (w 0x1ede21f83bb0766 0x8c411781bd027d 0x6a3dec05b0f73 0x1efe27185290f4e)))))) (q (q (q (q (q (w 0x19023e0c1371261 0x2ca3e1c61b0f4e 0x126440f47c5802e 0x220a3e5c8171026) (w 0x1ef23e6c89d0936 0x1f0a3dec0050416 0x210a3e9c331069e 0x91a3eac68f0d22)) (q (w 0x14943df47db80f2 0x1f9610589168f7f 0x245e23580d708c9 0x284e25984a110f5) (w 0x27ba532c06d1059 0x47c1164ac5933e 0x1782578c2090cf6 0x284c3e64af38b76))) (q (q (w 0x227425888608f9b 0x12d4259885895eb 0x40c03f4af595ea 0x11042df867a95ef) (w 0x1a44345885095f3 0x160c012857e95f7 0x1704104867a8aff 0x2bf601185868b07)) (q (w 0x1b0a57fc4110cce 0x189c4564b0185b2 0x2c1607f80b29607 0x22ca583cb011069) (w 0x14044464b098c4e 0x1a344464b0b9132 0x127c5164b0d8d1e 0x2c460818082961f)))) (q (q (q (w 0x2c4e348868d1091 0x2c5631187a70331 0x22ba58bc0270812 0x5742f44b19941a) (w 0x76c0ef812a9637 0x2c7e07c8114963b 0x2252590c5f51011 0x1fc2591c8a10a02)) (q (w 0x11da592c25b04c6 0xb241174b2780da 0x12643fc4b2980ba 0x2cae33e85f50ffa) (w 0xe6a520c1971481 0xa2596c403081a 0x2cc62bd8b2f8afa 0x2252599c1fb0471))) (q (q (w 0x2cd645088870a92 0x2cde2a5854d10f1 0x2cdc444855510f5 0x1a544214b35966a) (w 0x9f426e4b378d2e 0x1fbc12a87f09673 0x96412f880a9677 0x10cc23942599676)) (q (w 0x164c04284729677 0x204c27e842d08ae 0x2cf64088817102a 0x235259fc5b311a9) (w 0x16cc2c8802d07de 0x115c26e84db0b62 0x25543c783890f4a 0x2d0627e87c90f9e))))) (q (q (q (q (w 0x234a5a1c5f51005 0x17d43f94b458e56 0x16c42d783a6968f 0x1cf43c5871309b6) (w 0xa8c4af8a7b0786 0x424469831f0ede 0x7d42c8859307e6 0x2d2636182db05ba)) (q (w 0x1c5c3c78b3914f5 0x1b0c5a487a30f42 0x115c3be87929673 0x2ce612e8b389693) (w 0x2d2e21684fd026e 0x2d2c3f4877d0de1 0x22ec40f84fd085a 0x22744028891109a))) (q (q (w 0x230459b8b4310e6 0x2d3e15288ea969b 0x28c2590cb211179 0x16c459f4a3180a6) (w 0x8841c483fb0096 0x219c09b843308e2 0x1afc39f8a3110d2 0x1fec2198b409463)) (q (w 0x28c43fe87f70ff2 0xb7416d8b3d03ea 0x26c44a787a50d86 0x1f243e387cf12aa) (w 0x23045a6824f0cfa 0x2d1c5908b37166a 0x8844ab8a1e9463 0x4dc5a5824f00a6)))) (q (q (q (w 0x2cf642681f509fa 0x2cf43f4877d1321 0x22ec441881f09fa 0x21cc44e88051122) (w 0x2cd45908b371462 0x194443e4a319182 0x194444c4b3d90fe 0x2cf42a48b41912e)) (q (w 0x219a5a3c5ad0b5e 0x2d2e43588690a92 0x2d3640a85491025 0x16b443e4b51902e) (w 0x2d562fa87f896a7 0x1dc25abc5ad0711 0x21b25acc3a70dee 0x1b4c5184b5b8b5a))) (q (q (w 0x2d761a484549463 0xa9437787090a16 0x16c42d98055009e 0x1cfc1c4822114f6) (w 0x20b25afc1f512aa 0x2d8e5808b61928e 0x4dc2478b5f0fce 0x1fec43c890b0856)) (q (w 0x2d9659a88951112 0x2ce25b3c90b16bd 0x1f9c580882b04da 0x221443d84fd16ce) (w 0x2ce609b842d110e 0xe1b380030ed1 0x25544c8476987ee 0x1c0c4c84b6989fa)))))))) (q (q (q (q (q (q (q (w 0x10b40fa8b6b8e72 0xd1c027800296db 0x16c42d68455143e 0xf145a740038b66) (w 0x136c53d80970136 0x1e0c3c5870509ba 0x16c42d980030ef2 0xfc409b842d16da)) (q (w 0x1e84238859104ba 0x10b427e8b690f0e 0x1c3427d8b5c96d3 0xa8c15286f70d66) (w 0x88453d8055009e 0x16cc4858b6d83ea 0x255439f83890b62 0xf943574b6f83ea))) (q (q (w 0x2dc6490833f07ce 0x257c3598acb063d 0x83c108800b16e2 0x9b412386770cf2) (w 0xd6c032882f1597 0x1f9c23884731602 0x228444f8b6f0f0e 0x10b459a8b3916d2)) (q (w 0xe243f34b39826e 0x21ea5b9cb0116e3 0x2ce659c8495094e 0x1fc25bac20f02c9) (w 0x1f9c5808b77928e 0x11542e68b6696f3 0x123c5bc89550712 0x1ff440487f909fa)))) (q (q (q (w 0x2cd45b2842d1672 0x2b2c41445cd83ea 0x11cc580835b00ca 0x10cc3c387e708e2) (w 0xb3c46f4acb90d2 0x2d9635786b31673 0x234a5bcc5f70ed1 0x1b0c35f82db07f2)) (q (w 0x2de4238873b0fda 0x136c04c809b0de6 0x21bc5b284fb09ba 0x16b42d885b30b5e) (w 0x10cc565878f0712 0x219c43a849b10d2 0x173443b87f710d6 0x22522e6c1f5166a))) (q (q (w 0x202a565c6970d3a 0x1f9c5bdcb01128e 0x16b42d9876896fb 0x8042f7876896ff) (w 0x1bca3b4cb7f0712 0xfe446983890b66 0x1b0c35f82db0502 0x1da4238873b0fda)) (q (w 0xd1c1a280990136 0x1e3c22a84dd09b6 0x10b42478b7d12aa 0x205c40a881309fa) (w 0x173441188110fde 0x6ba2e6cacb166a 0x2dc04e41af8c52 0x106a05bc0e1005e))))) (q (q (q (q (w 0x2a3422a83850692 0x2dc26e87930efa 0x1bec01087770e5e 0x1afc1f880e10396) (w 0x11cc2c885930d86 0x1e1c3d087e708e2 0x210c2168b3709fa 0x2de41f8845091e)) (q (w 0x2740fb86f70e59 0x11cc5bf80e70712 0x2d1404e462988e2 0x38c1fc81cb0df7) (w 0x1e7c36186bf0b26 0x18a439d89b10fda 0xe141a28055009e 0x115450f84dd09b6))) (q (q (w 0x2dc4aa878f151a 0x13f459b842d091e 0x214440688431082 0x2cd42e68845107e) (w 0x2dba2e6ca310da6 0x1cb644f87fd026e 0x13f426d83f70005 0x1c6c3c784710e5a)) (q (w 0x1fa43f3877d0f12 0x2022001c1f50856 0xc36188a116d2 0xd1401587688007) (w 0x11c423984db068e 0x1e243c78455143e 0x13f43f487e70efa 0x208c3f788170d86)))) (q (q (q (w 0xe24a842b0006 0x4dc3f3825d16bd 0x1fec40a86c3091e 0x10ac00188951112) (w 0x129c5b340039596 0x1b0c09b842d0fce 0x1fe443c881310f6 0x2b2c59a8003110e)) (q (w 0x2de424d84708007 0x13ec26e84db0136 0x16cc2d7886f16ca 0x1c6c3c785ad0b62) (w 0x7d43f487e70f12 0x204443a86c30866 0x1fdc435886910ce 0x2cd4565800310ee))) (q (q (w 0x15402786288007 0x137426d8385068a 0x1e245468a91143e 0x10b43f489550f1e) (w 0x123c59b86c3016e 0x2034421884109fa 0x2cd4422883f10a2 0xfde2fa889c816f)) (q (w 0x17d444846298ffa 0xe22546c7fb1463 0x2dfc3f78b4583ea 0x2d5444147698ed2) (w 0xca41a3876896ab 0x115c26d84550056 0x21ca015c78f09fa 0xac3b4c7f70bea)))))) (q (q (q (q (q (w 0x2d54219847108e6 0x1df43c48629151a 0x2c8436187e90fce 0x2dc56580031182) (w 0x16bc5a04003966a 0x114c111402b8b5a 0x1acc31282a30ba6 0x2db205bc4fb0d5e)) (q (w 0x20bc12882390296 0x136c178832908a7 0x1d943808705016e 0x1ce438786730e06) (w 0x1d2c3c384710056 0x239409b81f50e5a 0xb5444f87fd102e 0x194440046298856))) (q (q (w 0x1c062d685af0ffe 0x2da440388e516d6 0x1c3e27e842b03ea 0x206a590c08508ad) (w 0x16b42d788190ca2 0x79c09a81ae9683 0x234c3b8870d074e 0x9fc14186f30dee)) (q (w 0xca41e287390402 0x137426d80970136 0x1de43bf87030f16 0x164c1f880e11642) (w 0x1e8423884730b22 0x4d627e842b0f0e 0xe240fd8a5b1015 0x20844728b41026a)))) (q (q (q (w 0x10ac314870f0fde 0x222c328888c826b 0x8e20d7c5ad0b5e 0x9445b6814b0ea2) (w 0x11541788345105a 0x1ea43bc873d016e 0x23940d787130ce6 0x224c09b81f5035f)) (q (w 0x10ac09a87fb102a 0x16bc59e413585aa 0x1bc43bc87130b5a 0x239421681f509fa) (w 0x221443c881310f6 0x19444374135826a 0x79e2d685af10da 0x1cec1788a2d1051))) (q (q (w 0x7d447281e70e72 0x219c40888750866 0x4d64d3813510d2 0x1f241c4802b0d9d) (w 0x205c12f81f50cfa 0x1b3a141c7fd113a 0x281a314cb690e02 0x201431487130f8e)) (q (w 0x18a60fa842b16d2 0x1c0633e8b5f0f91 0x2244387c13704be 0x10ac31487718ff6) (w 0x1dfe2fa881e8c53 0xa0c3148b218fde 0x10b438046298856 0x204c43d825f026e))))) (q (q (q (q (w 0x18a444187f910f2 0xe240f386ce8c53 0x7d412f867d0f92 0x219c40888730866) (w 0x230431487f710d2 0xbd40144135826a 0x784314c65703cf 0x2234518870191ca)) (q (w 0x1a7434d87fb1126 0xd142294135826a 0x1cf405b845505e2 0xac38987a90ef2) (w 0x1cb447281370e96 0x7d416a889f0ffa 0x224c09b81ae8057 0x10ac01585490ff6))) (q (q (w 0x1bc2015c1f505aa 0x13f45a387130ef2 0x21e443d88e5085a 0x7d44d3802b110a) (w 0x1c04446402b96a2 0xac34e869b1126 0x220c38787f88057 0x2de21682830a92)) (q (w 0x222443c842b0ee1 0x2a3205bcb51016e 0xac46080b70d3a 0xc42581351696) (w 0x1ac2001c5cd05aa 0x14e4015c8df12be 0x20ba05bcb650a76 0xe243f389471602)))) (q (q (q (w 0x7d405b88990b5e 0x4d6450889f102e 0x29ea0d7c4c70d01 0x114e13e828384ba) (w 0x251c16c80b71065 0x2dc45945cd8b5e 0x17362d785cd0e03 0xb64387c9471071)) (q (w 0x17362e688bf0e5b 0x13fc38482a50505 0x114c26e47718a06 0x1afc1fd87150ee2) (w 0x20ea229c0ed05b6 0x1ea64a38771945a 0x11cc2298b3d8866 0x1cf439d87650fce))) (q (q (w 0x1c4c39c838914fe 0x7d42198acb0b9a 0xa8c14145cd826e 0x26f43f487170d66) (w 0xa0e2d78701026e 0x9740348b4f14f5 0x1e245a0c47300d3 0x22fc4de87e90e2e)) (q (w 0x10cc2d885b30506 0x13fc28184fb026e 0x1f9c3618b3c8507 0xa0c39c83890e76) (w 0x2de2141c1f50866 0x11c426e84db0136 0x1fa43f387890f1e 0x16cc2d885ad0866))))))) (q (q (q (q (q (q (w 0x2cf43618700967b 0x5240e64b478b5e 0x1c54377883b0392 0x1c24127826d03ca) (w 0xa8c152831f0642 0xca43808181050a 0x42407080970136 0x136c36183f1078a)) (q (w 0x16442c9847309ba 0x1d943a587e70eae 0x1c6c53f879f0e76 0x2d1c38987390712) (w 0x1c6a04bc1f50866 0x22fc4de87e9167a 0x2b2c2e68283012e 0x87a04bc1f50866))) (q (q (w 0x2dc4004149849e 0x200a0e6c5af0303 0x2d0204bc81d012e 0x1c5c3c4850309fe) (w 0x10cc4de87e9167a 0x4dc2d985b105aa 0x7360e685af0e02 0x1ea20f2c9471075)) (q (w 0xe2439d87e70d86 0x10cc0fa81cd0e72 0x1a20e6c81d05aa 0x16cc59e850309fe) (w 0x1e2438d84730b62 0x4dc4de87e90e2e 0x208440388bf03ea 0x4d404b82d5039a)))) (q (q (q (w 0x1a64d384331596 0x20b416c82511229 0x2d8c3f4874d128e 0x22543fd881503ea) (w 0x20aa034cacb00d2 0x164a04bcb01128e 0x1c3427f8085010e 0x52c15382a50dee)) (q (w 0x8e411d8a7b0442 0x251c41582d904a2 0x1c6c3d2843b0872 0x1fa43f687170e9a) (w 0x2dc43f85af012e 0x204c43d813703ea 0x221c44287f910f2 0x1a659a8acb00d2))) (q (q (w 0x2264043c5af0711 0x97c59580b70f92 0x1ff4444889d0866 0x11ca04bc1f51596) (w 0x1e3c4d8847108a6 0x2cac3e487c70e7e 0x2dc36188af04be 0x4d609b85af0cda)) (q (w 0x4d20e6c0b7115d 0x97c24c8b2b12a2 0x1b0a09ac5af039a 0x253c238847308a6) (w 0x1f1c39f878f1362 0x4d40c041cd8f92 0x2dc44641358b5e 0x2b2c2d78701026a))))) (q (q (q (q (w 0x2caa09ac097166a 0x1f1c45a818184be 0xa0e0fa84330e26 0x1942f08677048d) (w 0x11cc3ff824f06b6 0x12642f58b2b14fe 0x190c14188050fe2 0x1b0c58086bf05aa)) (q (w 0x1ce439d87130f8e 0x7d421983890fce 0x22f40c088088507 0x10cc38987c70506) (w 0xb6c479428383ea 0xa0c54643f185ba 0x2cd45658097026a 0x73204bcb551642))) (q (q (w 0x10cc24c8181026e 0x22ec4428807117e 0x25c449889f1042 0xc59a8acb00d2) (w 0x20d2001c57f04f6 0x103c1bd4069945a 0x4d63f386be812f 0x214a0c0c2d90475)) (q (w 0x21620e6c48f092e 0x7360e6886b0922 0x1c3a141c9d70f8d 0x4cc10e44539602) (w 0x19f210ec2a50267 0x124645387ff04be 0x26dc20881030b09 0x164227fca59127e)))) (q (q (q (w 0x3c59645038832 0x17d44bd88b48b9b 0x17342c247018006 0x12e452c893f0206) (w 0x17cc2f587f50ffe 0xc380897b100a 0x10ee21d86f68b9b 0x2cfa378c4a70de1)) (q (w 0xcac16d870187f2 0x1b0c35f809b0132 0x253c38984dd09b6 0x7d437887790f16) (w 0x152c3fb84fd085a 0x26a450340998ff6 0x13042fb88528f3f 0x1ea61c4842d0d02))) (q (q (w 0x1fd63f381f50b5e 0x1bdc2c884190e19 0x214c5b2804b09f6 0x1234260805310de) (w 0x1e942d985b10d02 0xa9c0fa82210fda 0x1fa438b8a7b054a 0x4dc3f381f50f52)) (q (w 0x215a3d4c7f504ba 0x1fd634084c10bee 0x1fd23ffc50b0a05 0x152c3fa47a98f52) (w 0x13f437847a98f52 0x21cc44887f5885a 0x1ea63f4877d0f52 0x275e58089471051)))))) (q (q (q (q (q (w 0x256602989590de1 0x2c8609b8a8d84ba 0x1c1426e827d043d 0x1bc43bc87830f16) (w 0x10b40fa825d00a6 0x13f4590427d89fa 0x2b2c0fa89d7085a 0x1e0c13e88728f07)) (q (w 0x22423c1cacb0d86 0x1e0e565878316c6 0x24c4ebc97510ad 0x8843a287271657) (w 0x163c228813704ba 0xd1c4eb4b3d8b16 0x8843a2870308b6 0x4dc253825d00a6))) (q (q (w 0x275e2a581f5167a 0x14c5af87231655 0x162c2c7813704ba 0x275c54689d70a96) (w 0x21a444881f5026e 0x2b2c3d487830a96 0x1fa43be86f08e47 0x1b0a3c1c4fd085a)) (q (w 0x224c2a5878304fa 0x9f6565872310ea 0x872391c5f50131 0x1e0e12f821d83ea) (w 0x1ea6287850b11e1 0x2b2c04c872304f9 0x2c8204cc5cd0006 0x13f4216880903ea)))) (q (q (q (w 0x173404c889510ee 0x9f60fa8a388133 0x115a391c13704ba 0x2d9427d8053134e) (w 0x1c4c38185af1132 0x7d4391873d0e8a 0x10b444f8acb0ffa 0x173404c886b1112)) (q (w 0x26604c87fd07ee 0xd2404d83ef16b1 0x16bc26e84db0b22 0x1e9422a85b10b66) (w 0x1fb43be871b0f1e 0x13f421687e90fce 0x136c2d887008137 0x11543bc878b0e26))) (q (q (w 0x1304407804d068e 0xb6c405826d0d0a 0x1b0c58086bf05ba 0x13f4216854b0136) (w 0x26e3b9841a809b 0xd241a383ef0dde 0x115426d8591068a 0x1fb43be878f0f4a)) (q (w 0x13f421687e90fce 0x203a101c2030402 0x1df42608455068e 0x137413687930d0a) (w 0x202c10186c30502 0x10b42a5804d03f6 0x253c5bd404d89fa 0x152c02684570ef2))))) (q (q (q (q (w 0x205c40a84fd085a 0x1fbc3bf89a71022 0xc2e680991046 0xcc451940039596) (w 0x131c1f383530036 0x10fc293846908da 0xdc582404d8382 0x6c49084f70133)) (q (w 0x10fc54f804d01aa 0x149c35986af0382 0x80e2048748809b 0x1ac2140c27b0099) (w 0x14b401543ef91be 0x13ca015cb650a56 0xfde35986af153a 0x21c22e6c1c71341))) (q (q (w 0x8ec38742818502 0x146a377c1f5010a 0x16541e680130f32 0x9b441c43cd8b26) (w 0x1bbc16a82d9063e 0xa9c15283cd0212 0x1e9453d82210546 0x1fa43f687170e9a)) (q (w 0x201c4d3813703ea 0xf36403825d08a6 0xf342a6897b1109 0x134c1408875117e) (w 0x26423642818006 0x257c49083e709ee 0x9ec04cc3f7059e 0x149c35986af087e)))) (q (q (q (w 0x114e2fa88b4879b 0x1da228dc25f1169 0x17d445e43cd879a 0x1c062fa88ba8ddf) (w 0x201a387c02d013d 0x2e414347018e02 0x3e41904723843e 0xa041e687008ed3)) (q (w 0x13437742818006 0x1a5c40488bf10ee 0xa06001827b0502 0x7d41538055043d) (w 0x1bbe2158472879b 0x27d2380c4c10739 0x1c5c13e47738a5a 0x251c583427d8fd2))) (q (q (w 0x25d4440427d84fa 0x4dc13e854d13de 0x19f213ec90b1006 0xfcc2c8477f894a) (w 0x10bc1a184548f33 0x1ea41a4845a8687 0x21a638a88d30e12 0x22ba485c1c711e5)) (q (w 0x114c40149a78b5e 0x221a13ec27d08a7 0x9f445c49d78856 0x1a6c01588b284fb) (w 0xa04001827d0d2e 0x1b0c032896a84fb 0x25ae3a587e70476 0xd0a4fac1210331))))))))) (q (q (q (q (q (q (q (q (w 0x1c6437b87090f52 0x19c0a5871511a6 0x20e411d82390392 0x1b042a98551128e) (w 0x129c34b872d0d86 0x253c47382a5054e 0x8843a287030e7a 0x4dc12e805303ea)) (q (w 0x1ce017807280cf 0x163c04f84311519 0x12120a5c0eb021a 0x23443180650982) (w 0x234c395814b0126 0x22142a38551088a 0x1b0c36080eb038e 0x1cb41438285137a))) (q (q (w 0x253c3a984a70d2e 0x87c3a287270e7a 0x134c2fa88bb00ce 0x19e02981f504ba) (w 0x23621784310de5 0x201c45f813700cd 0x226c001828104fa 0x19e2a686ee8007)) (q (w 0x206a0a5c5b30de9 0x10fc04c42398b5e 0x26629386af0d66 0x1e62001c0031039) (w 0xaa4327427d8aa2 0x29543ee871703ea 0xa22140c51b0a1a 0x1ccc2db809f030e)))) (q (q (q (w 0x1c3437b87130e52 0x4bc02784510e12 0x29ec1e6821f07aa 0x1d5452a86a30f06) (w 0x1f243e389870e7e 0xa9612f81f50552 0x97c15284ad0cf9 0xb742698281113a)) (q (w 0x1e7c3ee425f85b6 0x14342528a550503 0x97e12f87fd100a 0x1f74152c7170f81) (w 0x14341a1ca55054f 0x1234344445184ba 0x88c098808c8a37 0x9f446980530de2))) (q (q (w 0x253c3d284a703ea 0x1f5c3ef877d0e2e 0xaa42868a550fba 0x26722dbc2db05ba) (w 0x27dc34445598ab2 0x23c4398810f0126 0x1d14393826d0c62 0x24e15481f5043e)) (q (w 0x10ac38985c908b1 0x1a8c28a85170126 0x1c1438187e114aa 0x14c10f873d0e8a) (w 0x146c3fe81f50552 0x1ff4417825d04da 0xb7416c825f0b6e 0x24e13d800315f6))))) (q (q (q (q (w 0x43e218804f08ad 0x88c22b812f0119 0x1cac087809f00aa 0x1df40fa82a911a6) (w 0x143452a87dd0e2e 0x87c027809e84bf 0x97a28dc1f5079a 0x1dfa12fc4d3094e)) (q (w 0x26a412f880504c2 0x154c2868a550fba 0x45c046425f8aa2 0x27c02a822308ae) (w 0x43c01088d30e5e 0x1f7438b877d09a6 0x1d4c14281c7050e 0x154c36082a903ea))) (q (q (w 0x1f5c4a786c30aa2 0x146a087c50d14aa 0x1234010872f139e 0x154c2a8825f021e) (w 0xa1436086c3038e 0x1c5c3a9894f050e 0x143452a87dd0fae 0x43e26981f50552)) (q (w 0x1c5c3a9851b050d 0x97e0fa87dd0fae 0x8740d389450e79 0x145428b87090b6f) (w 0x1cbc12f8a550d46 0x7d415480210e2a 0x146c394870884bf 0x87452a82870a2a)))) (q (q (q (w 0x1c5c4c38755079a 0xff41e6c7e90fce 0x9740fa82a904be 0x1d5a12fc7fd09a6) (w 0x71c142851b854a 0x1b020e3c1f50552 0x7d415481c7079a 0x1ff4269825f04ba)) (q (w 0x3ac28d828684bf 0x1fa21e6c1f50552 0xf34361851b854a 0x43c3fe825f04ba) (w 0xc13d8afb0126 0x228422888088127 0x27a049c0030126 0x87c37c802d0e5e))) (q (q (w 0x23aa087c1f5043a 0x97e53d821d025e 0x15440c3862b0d7d 0x1c4414488d30e6e) (w 0x874087812f11e2 0xb740fa82a914f6 0x29542888ad705b6 0x280a1e6c7e90eae)) (q (w 0x23c40d38289012a 0xaa42a3855111a6 0x114616d82dd03ea 0x27c2e280330e25) (w 0x16e430e817f0512 0x234c397864b0922 0x134c0fa88f10df2 0x1d5c31282db05ba)))))) (q (q (q (q (q (w 0x18c43f486bf0c86 0x114435f862b115e 0xb6c16e867d10e6 0x295428884fb15ae) (w 0x1fa43ab82a90d46 0xf3438287d10e7a 0x2764453403389a6 0x18c447888d30c96)) (q (w 0x2bd435f86431632 0x1a8c259858b0f9a 0xb6c16e80330a22 0x1fa41548a5515ae) (w 0x2b72019c2a7054a 0x69c144809f00e6 0x234c397872111e2 0x15442a6858f0042))) (q (q (w 0xb6c16c82dd03ea 0xb644a3883480e7 0xf362ff8186854b 0x2bec12e82a50065) (w 0xce049827b0006 0x27c1448131030d 0x1afc39787330c56 0x12c03986f90e12)) (q (w 0x29ec10f85110356 0x1c9c52a8ad70d46 0x261c39f8755129e 0x19f43e487c70f9e) (w 0xb740fa82a90966 0x1ce269826105b6 0x164a152c5110a05 0x2012228c7df0f4a)))) (q (q (q (w 0xcc3f88073128e 0x9ec0018afb05b2 0x1ce0fa85b68067 0x1c5c3aa810f050d) (w 0x71c36087e90fce 0x144403988f111a6 0x7d41548a550d46 0x1732248c5510aa6)) (q (w 0xa1c14286c10096 0x1c5c3a9894f043e 0x1244281c7dd0fae 0x15442a981f50552) (w 0x2b5c46880508b1f 0x146c361858f0b6f 0x1c8a28dc4d303ea 0x1f743eb87170ea6))) (q (q (w 0x97428d45cd95ae 0x244006841a8a37 0x12cc50345958b2a 0x7d415485cc8bff) (w 0x165237ac4910b9b 0x1dd400f80e701be 0x11a424688f1021e 0x1e9410f82870092)) (q (w 0x1fb439287170eaa 0x1bd436187e90fce 0x1a8c27d851100e6 0x17340fa82a914aa) (w 0x9ec57d851a803f 0x1b040d5890a81bf 0x1d544a78a7b050a 0x7d43e487c70e7e))))) (q (q (q (q (w 0x19f44bd88048a37 0x1a8c288858b0a36 0x154c2e682a914aa 0x140c2a687f90aa2) (w 0x7d415485530aa2 0x740c345038b9a 0x1cdc397809f141a 0xb428887110df2)) (q (w 0xa1c14281a5022e 0x1d5453d821f14aa 0x1fa43f38717130e 0xaa42e685030d86) (w 0x94c5bb450383ea 0x1fdc2818261100a 0x9ec57d803301be 0xce04984d30006))) (q (q (w 0x37e28c86f90f2d 0x20bc2fa89471139 0x1c5c3ab450385b2 0x2f40618287043e) (w 0x1a8c1ea807301be 0x1ce0fa82a914aa 0xb40e380eb1341 0x1b0436183fd0172)) (q (w 0x1d4c4a7821f050e 0x1cc3ee87d70e2e 0x140c12e81f50552 0xc57d80330ffa) (w 0xce04984d304f6 0xf34300832d0e71 0x43a039c1c5030e 0x163423840c381d2)))) (q (q (q (w 0x1d5c3b587890716 0xd7403980c30512 0x12c006825f086a 0x1234263834110ca) (w 0x2a1c234846d110e 0x4bc38880490e6e 0x7d453d821d043e 0xd7c1c5407389f6)) (q (w 0x38c04840c3882e 0x173c06140eb81da 0xb5c0f240c391a6 0x219400680eb0186) (w 0x1a0424689f1098e 0x1c9c318887711e2 0x1cc3a187450eda 0x295456b86a30a22))) (q (q (w 0x134c154827b15f6 0x202421f85f5117a 0x228400182a710ee 0x1ce04980331012) (w 0xbe073802f013d 0x244047810b0e1d 0x12342638865001a 0x1be4397802f0d02)) (q (w 0x295435181a70a22 0x1c9c3f08287050a 0x1cf43a287050ea6 0x17342fa88bd0f82) (w 0xaa413d8afb00e6 0x228426981f50006 0x24c01988771012 0x36019880904ba))))))) (q (q (q (q (q (q (w 0xbe1fc832b11a9 0x1b0a019c5010685 0x14042a58a5513a6 0xf1421c84da80e7) (w 0x164446988f10de6 0x28c2047c54b04fa 0x14045b040338066 0x1f0438287e114aa)) (q (w 0x1b0a019c2d90066 0x1c144a787e10922 0x173403987c10e7a 0x9ec0018afb0066) (w 0x135c52a4033801a 0x253c3f082870d86 0x1f0439e87050ea6 0x2bec01988890a06))) (q (q (w 0x7d400182a904f6 0x12cc33e4033801a 0x46401740918ffa 0x10b4027871b09b6) (w 0x1fe40428b3a805f 0x1a1424684bb0b26 0x2014136802f0fee 0x29ec10f86bf0122)) (q (w 0x26a43c5894f0f4a 0x1f7c3f887170f12 0xb6416d87dd0fae 0x152c0398a5505ba) (w 0xcc3fe87fb0a02 0xc154827b15f6 0x2b32017c00d03ea 0x97401740338a1a)))) (q (q (q (w 0x24e21686f08123 0x164c3fc80891675 0x2014342848d0976 0x1e9404987f704c2) (w 0x1f743ef877d0f12 0x1fec280854b14aa 0xbc12780910ffa 0xd0a017c00d0006)) (q (w 0x202412e88091646 0x21604285928113 0xc006802f0111 0x3631886a28007) (w 0x9f415583cf11e5 0xb7435286a10b22 0x602017c6c305b6 0xc40e408983f6))) (q (q (w 0x246064846c8007 0x24e064803700bd 0x13da061c1610bc5 0x17d440340e781fe) (w 0x4661bb8af281d7 0x83c0c0c5c10cf5 0x71e16c8914834f 0x79622682110cf5)) (q (w 0x2a1a073c0e709e1 0x9b456242d78126 0xcb620084248657 0x11c21aec4c111ad) (w 0x1b9c45b435f8856 0x20d2001c4530006 0x114c34b8b010656 0x220421a825e8717))))) (q (q (q (q (w 0xa2439983cd0712 0xb6c543810f0e12 0x12c27d851105ba 0x7c351812f0092) (w 0x24c410f821d14aa 0x1f9c38b89870eaa 0x9742db838b0fd2 0xc154869703ea)) (q (w 0x7e21f84d308a6 0x4bc42f84b1011d 0x24c410e899f0096 0x253c3d2826d043e) (w 0x1f7c41a87170f16 0xb6416d87dd0fae 0x14040398a5505ba 0x9742db82a9111e))) (q (q (w 0x2952039c69703ea 0x291c2c8408f8a02 0x7c039410f94aa 0x20d200fc4530006) (w 0x163c25d82d9138e 0x16dc2a6854b1102 0x7c34b81f504ba 0x21c200fc4530006)) (q (w 0x9741538a550a1a 0x4be468821e80e7 0x295210ec25d0c9d 0x7c039425f91a2) (w 0xe44d88030006 0x7e21e84b908c9 0x22e2039c42d08a9 0x114452a40038006)))) (q (q (q (w 0xb6e049846c854f 0xe2e19883d906a5 0x20720a6c14d1665 0x21437740038006) (w 0x1df43c487a5143e 0x1bba1e2c7e90fda 0xf363c4877d14f2 0x1e8c54d82a50e11)) (q (w 0x144c15686a4886b 0x114625e88d6855b 0x1dda043c433010d 0x14c435940138026) (w 0xfbc16685348923 0x10f423444d796ca 0xa228cc5310a07 0x135a28dc56b0ace))) (q (q (w 0x1a0226bcb650a6e 0x1636375858b8992 0x163e229800313de 0x11a22aec71f0ab9) (w 0x1a022cac43f0a3a 0x1c0c39c45b78dca 0xa142fe86c08b9b 0x17f61368aac8b9f)) (q (w 0x1a5c3ab87e90b9d 0x45c0d281868b9f 0x180624986ee834b 0x193e503891b043d) (w 0x17a379c4ad00a6 0x10b426e46f5806a 0x1c7e26289408e1f 0x1c86243840d1399)))))) (q (q (q (q (q (w 0x7a2abc5570c95 0x19dc58a401f86a2 0x12c0fc821e8e47 0x56c13781788097) (w 0x1c9e07d807c8e4b 0x1b5a395c6e315b1 0x115a396c57b0cb6 0x141c398c21f12ae)) (q (w 0x9a412247338552 0x16cc0fb83888e7b 0x36157800c8e87 0x24c27987b709ed) (w 0x1d1621f85950a3a 0x268c14f81d915b5 0xa6c0da82a08eaf 0x1db60db829e8ed7))) (q (q (w 0x20223bac4951321 0x6a3bbc8ab0bde 0xb0c162877f87ce 0x13429386b30d5e) (w 0x1e0e3a88672858b 0xb4616882d30035 0xd8e1b1836511a9 0x19f2281c4b70a05)) (q (w 0x102427b479784c6 0x1e7e32987228f33 0x10ac51689130de1 0x1c4c3eb47a9891e) (w 0x1f461758a6c8f6f 0xcb61cc832d0739 0x12540298a271459 0x1bac4d747e18856)))) (q (q (q (w 0xa72455c4bf0ff7 0x1152468c10501fe 0x1a844aa83890b92 0x65430e45c9930e) (w 0xb7c0e486c091ab 0x55c176824a91af 0x246e37486b29217 0x78a4a2c5630da5)) (q (w 0x26760ac895783d6 0x1b3a4d0c28d0331 0x124c50f49cf8db6 0x289e216845693ef) (w 0x1e6a379c2610de5 0xa6216ec69705ba 0x1c4c3e3479b856a 0x1cce02987329463))) (q (q (w 0x1d6637c87590565 0x168a038c07108e5 0x10b43994a338616 0x8c418282328e67) (w 0x29b62d68a7e948f 0x11b253cc4930cf9 0x2a762938a8d887e 0x8822e3c5c70441)) (q (w 0x1c0c38284590ba2 0x8ea2e8c7390ce6 0x1b0a035c2e100d6 0x3be170823b01de) (w 0x260a170c12f0d45 0x15543834703898a 0x1c1e21684951322 0xa824c1c4bf14dd))))) (q (q (q (q (w 0xd1437b499183b6 0x65417d82a094df 0x2ab60ca82a0953f 0x179a562c50d14a9) (w 0x141c22b4acb82b2 0x1a3c3524acd885a 0x12545164ad98a0e 0x2bd617886d095bb)) (q (w 0x1b0a0b2c1dd02c9 0x1b5a071c0e301ca 0x186a072c6570aee 0x28a20eec4f10822) (w 0x15242394b058a1a 0x15543614b158866 0x1b7c3424b198d2a 0x15542394b21898a))) (q (q (w 0x1ec1264b238866 0x10cc2a484709657 0x1b942c54b3b86c2 0x2cfe07d807e967b) (w 0x23525a0c6510da1 0x24c246ac5b90caa 0x1bac38f425f84be 0x1cae178872a8e3f)) (q (w 0x8825a3c26b0495 0x2baa0fbc13103ee 0x135a110c26b05ca 0x15342c844d78dd2) (w 0x8cc13a813e95d7 0x33405a4b4b845e 0x2d460698114969f 0x2ca5aac1b30331)))) (q (q (q (w 0x6d44d04b598196 0x1a542aa86be836b 0x2d7e1f383529343 0x2d8606c80cd0539) (w 0x2d8e118803b0f75 0x53643e814d1081 0x1fa5b3c0d500bd 0x19e412282490202)) (q (w 0x29b60f98a6c96d3 0x280a57bc04115ed 0x17823ccc43f0f32 0x2c1038723066e) (w 0x1c8e10585b90412 0x2dae32e82f30da1 0xbd43694b6d8dba 0x23ca5bbc57d16df))) (q (q (w 0x16442c98417017e 0x1d743844417854a 0xb8e15482af05c6 0x1aca3aec1590bc5) (w 0x1bea5bcc8df05a6 0x138426d80e9017a 0x2741008388817b 0x234c39786f70296)) (q (w 0x2e40e580210e32 0x1b0c1fc80e9005a 0x1e3c34a84db0e1e 0xb621c843a8043) (w 0x2e61f480d90035 0x13ca0a5c4bb08c9 0x8062268575015a 0x19920a5c43d0295)))))))) (q (q (q (q (q (q (q (w 0x10e60f08303004a 0xe5a21dc7650fd9 0x1bee26586f7801e 0xd9a387c5cb0711) (w 0x153435f847107f6 0xaf415f801a86cf 0x1d96103822d057f 0x1825bdc1970c41)) (q (w 0x5941234b7d800e 0x81c14c41658492 0x9bc3414b7f8582 0x2e0e0a385e49703) (w 0xfe020803f0cf5 0x1062198b711631 0x24525b8c27702f5 0x2d7a5c2c3890e96))) (q (q (w 0xcd41a94b87866a 0x2e2e05884f69713 0x106a045c08b0b25 0x9ac12340138026) (w 0x2c414f441b8cee 0x2e3e19d8382971b 0x1eea5c8c10b0b25 0x13c25c9c231006a)) (q (w 0x1841194b958776 0x1eb622687ac972f 0x15664d8894f0ab1 0x19ea5ccc26b154d) (w 0x2dd41254b9b8896 0x145c3524b75848e 0x2e7607684728a2f 0x15543da4b9f8d86)))) (q (q (q (w 0xcdc1be4ba18866 0x2e9608d813e9747 0x19a5d3c5010e39 0x81439e4067891e) (w 0x11c45648a768e7b 0x2ea62a6842b0a1a 0x17a5d5c50d14ed 0x7cc5694bad800e)) (q (w 0x2ebe17889fa95a7 0x8f24b2c9650479 0x46c3dd4bb183e6 0x2ed636e89c89767) (w 0x1b425d9c0051765 0x54c1224bb785d6 0x2536222894c82a7 0x4fa5dcc1970c39))) (q (q (w 0xaa43514bbb823a 0x2efe2a8864a977b 0x2f060298253043d 0xb8634882a905c1) (w 0x1eec5c9800502c9 0x1402f4bc3840a 0x2f1e49e89bc978b 0x2f2610682f90489)) (q (w 0x2a425e5c43d0cf5 0xaec3594a918a1a 0x2cfe01e8b3e979b 0x1c9a4f2c9e50051) (w 0x4745aa4727807a 0x49e09381b496ab 0x27d20dac4071745 0x12dc28c49f583ae))))) (q (q (q (q (w 0x242e135890a8a33 0x2dea572c65115c9 0x1a5c5524b7b8b82 0x2c0634b8b00954b) (w 0x155a58dc5bd1635 0x1a445de45578d2a 0x2c5e2088b169747 0x1e5a3ffc4a30ffd)) (q (w 0x1a4415647978942 0x1f4e19a87d2855b 0x1cca3f0c2530fc1 0x1a5c583473383ea) (w 0x163e10c858e960f 0xb8a1e6c4950799 0x5c2a042e38562 0x9c330453d8a7a))) (q (q (w 0x32400d45418cbe 0x198610887da8cbf 0x163a3edc1f30fc1 0xcc350458f8d72) (w 0x2ef60ef80288fc3 0xd5a5e7c1011259 0xd5e1cc839b07be 0x198a403c5ef100d)) (q (w 0x19643684bd183c2 0x15ec32b86ce97a7 0x2f5e17f8bd297ab 0x9125ecc1031779) (w 0xf942a24bdb82ae 0x281427c84f1019a 0xffc1eb842497bb 0x3341f0854487ff)))) (q (q (q (w 0x2f7e1ff84f909e2 0x22945f0c5ed10bd 0xe3c1c883ea97c7 0x21ac2838888871f) (w 0x17bc40140338066 0x2f3c3674391914a 0xf405948898da6 0x2f9e00a854497cb)) (q (w 0x13e427880cd0165 0x2fae3db86a097d3 0xf6c1df4bed8856 0x20340fd880a97df) (w 0x2fce2f6881897e3 0x136c0e583f90305 0x253c3c586c30d7e 0x2fde2f787ee97eb))) (q (q (w 0x255e08d89570289 0x2ea25fbcbf71031 0x292c38e4bf9891e 0x1f9c363471d8d1a) (w 0x12fc2414bfb8712 0x1dc056804697fb 0x30060aa817897ff 0x2932601c105048d)) (q (w 0x7ec1204c058d16 0x18c4009424185b2 0x2bac1a480c106ca 0x287c2388a770d4a) (w 0x1e244c387a51452 0x1fa43f387ed0efa 0x1d84247842b0d16 0x11a009c50d0a9a)))))) (q (q (q (q (q (w 0x1dc00543498202 0x1d8608285a486cb 0x2bae17a82f30051 0x301e08280fd09e5) (w 0x29da604c0a9053d 0x101c2f04c0b8a0e 0x2f9607d8be4981b 0x1fa607c65d0dad)) (q (w 0x1e41264c11800e 0x241db819a9827 0x101c19b83bc982b 0xae373802a982f) (w 0xfbc35980d7045d 0x2de43574c198582 0x14b416883ee96f3 0x1a744474c1b8a56))) (q (q (w 0x7640cc4c1d9096 0x2de460d8c1c983f 0x308635882c11837 0x188430d81db0331) (w 0x5ac2f188c49847 0x18340cb813f1696 0x306414f82330c22 0x33406b8c1b040e)) (q (w 0x308435688df0c6a 0x1a2c45c4b7996f2 0x1a544494c19916e 0x1a3c44a4c1b8d16) (w 0x13da610cc1b117e 0x14cc00d4c258a4a 0x77c0b14c278a5e 0x19dc2f28af31853)))) (q (q (q (w 0x2b7e0828ade9857 0x2f92616c03500f9 0x25342788c2f819a 0x102c618c44509f2) (w 0x17945e785e29867 0x6fc11a4bcf8492 0x112403e4c358382 0xf9c1f4846c986f)) (q (w 0x18f261dc6751873 0x6fc119463d952a 0x30fe16886b1187b 0x6a620c1bd0285) (w 0x179a621c5290a4a 0x10c40a74c4586de 0x28c453c414f885e 0x3f45a7442f8856))) (q (q (w 0x1d62218c29f0532 0x13f44484759835a 0x1f544a54a31913a 0xa5460f44d389a6) (w 0x1b041fe81829297 0x307e1728244969f 0x23ca623c2c31529 0xadc00d4c498742)) (q (w 0x3f405a4c4b8572 0x19743684c4d853e 0x64e0c98028989f 0x1792628c43d1101) (w 0x8b204bc5e3012e 0x1b9c05b4c538276 0x1a6c34c884298ab 0x315e26389c49087))))) (q (q (q (q (w 0x1ba52fc4bb14bd 0x1be3a6871b0b6a 0x16d627880a911f1 0x13ca47cc43f1406) (w 0x3543bf45b58b6a 0x6a3bfca870296 0x92262cc2c9058e 0x34c00d4c5b82b6)) (q (w 0x9dc18e831f03da 0x2d840e781ee98bb 0x317e1f481bb0036 0x3cc10a85210169) (w 0x6dc14e82991562 0x317c19080d30036 0x1b5a62fc3e90dce 0x111c2454c6185f2))) (q (q (w 0x19740144c639662 0xbfc1224c658cb6 0x261c55f4c6782c2 0x31ae00a813e98d3) (w 0x2a636c7bb00c2 0x1682637c5bd0b76 0x31c600b80cf0846 0x31ce102826717b5)) (q (w 0x2ba263ac0d700c1 0x57c2de80290cb6 0x31e61bc802898ef 0x31ee1028267154d) (w 0xa263ec3bb1845 0xa263fc6550ca6 0x320e1778c8185da 0x321603c84490915)))) (q (q (q (w 0x249e2088105124d 0x31ba643cbcf1731 0x322e49f8c8980f2 0x316a646c2e50535) (w 0xddc2f44c8f84d6 0x324e5de85e49923 0x2a595c3011655 0x31946378c919922)) (q (w 0x3192595cb2b1826 0xddc0054c9580f6 0x311632d8c44992f 0x3266014837318c5) (w 0x17a64dc36b1191 0xa264ec46b122e 0x27264fc2ff0602 0x83c005409d8e52))) (q (q (w 0x26ec64f86d28e53 0x326412185e89377 0x31dc63c800b0b76 0x90e17f83010d96) (w 0x2a8c64b8c630015 0x90c36b8c0f192a 0x1b5c2ef8c128487 0x31e2631cc850422)) (q (w 0x321463182ff0602 0x318c12189ba98c7 0x15ec32e8b2e8487 0xbfc01449bb8486) (w 0x15ec2be89bb0da2 0x58460949bb8486 0x2c6a609c2110052 0x5841268b2b0902))))))) (q (q (q (q (q (q (w 0x19dc1078c909657 0x15ec60981611656 0x1b343648b2f0afa 0x90e121857b1376) (w 0xe5a4ddcb3114b1 0xdc42f34a05940a 0x2cbe09e82349657 0x304e2dc8651136d)) (q (w 0x1de22480770915 0x3002631c6510dad 0xf5c19f4c018276 0x193a1a5c34b072e) (w 0x11b42328049091a 0x1e643a484f687af 0xbb4191464f887e 0xf942d44c7783d6))) (q (q (w 0x112c5ca4c9187be 0x22a4283888a972b 0x327e2948a869933 0x24a604c2bf1811) (w 0x129c4334ca1840e 0x126c4354ca390f6 0x1ada651cca3092a 0x153444e4ca58576)) (q (w 0x1a344594ca79106 0xd8442f4ca98d16 0x16f433d4cab914a 0x22042a6889a995b) (w 0x153444f4caf9172 0x22a2658c8bf110a 0x9d41164807900e 0x32d613a8c529967)))) (q (q (q (w 0x32de34586931161 0x20fa65cc7e90d85 0x8b265dc8410856 0x10ac4404cbd84ca) (w 0x19ea660c871197f 0x2272661c5e90246 0x12744308883092e 0x331606480b2893b)) (q (w 0x22fa663c0031095 0x76430e4cb7996e 0x32bc3614cc983c2 0x32a66548cb69997) (w 0xa265bcb03116d 0x6440954ccd85fa 0x41407e8a02999f 0xd6400387c499a3))) (q (q (w 0x2c0c35147c586aa 0x1a1418585a899a7 0x213c34d88b099ab 0xdc6624b139626) (w 0x214434d88b2998b 0x1a5c349884899af 0x9943dc4cd799ae 0x15dc48384f099b3)) (q (w 0x337610289e699b7 0x70a66fc4a310f5 0xcbc1bd4ce18282 0x212c170881c99c7) (w 0x33962b8802885c3 0x2a673c2050461 0x31641194ce98662 0x20ac0a687f899d7))))) (q (q (q (q (w 0x28ce1868a32829b 0x212a676c7270915 0x290a5fbcbf70b1e 0x11345c54a438416) (w 0x33be01484091717 0x33c63d68ce909e1 0x3f4005844d09e5 0x33d607e80b299e7)) (q (w 0xc2c3424cf7819a 0x7ec2174cf98b4e 0x33f667b84f899f7 0x8d267fc0270605) (w 0x8ba680c13d18b2 0x1c67a4d0398b2 0xd4c21f852909f2 0x33d61f283590716))) (q (q (w 0x301266cc20519b1 0x82c5234d058a9a 0xc2c18685a6948f 0x169e104800a8617) (w 0x8ca67fc02519fd 0x2072683c0d701b2 0x163c4084d0994aa 0x2a685c83f10ee)) (q (w 0x2212686c2090416 0x6a687c8750856 0xeec67e4d118a46 0x18267ec44b000e) (w 0x344e11682350416 0x50268ac57315c5 0x84c0054d178426 0x346e47e867a9a33)))) (q (q (q (w 0x345a68ec18f0c41 0x9cc1174d17840e 0x229432288ac9a3f 0x348e29389e29a43) (w 0xe2c1a983e509e1 0x213c16c88389a4b 0x227425388729a4f 0x34ae07f8cc49a53)) (q (w 0x13da544ca8917e1 0x23b25f8c4f11a56 0x23b6243867b00f2 0x121c696c0350015) (w 0x34c615482889a5f 0xc72699c40b0e91 0x4f41164d3583d6 0x1b5c69984f09a6f))) (q (q (w 0x1ca610887289a73 0x2082684cd091095 0x34ee4428875132a 0x34f641a8b011095) (w 0x34fe30d81db0c41 0x225a6a0c2710461 0x2c6c0054d438a1a 0xaa44084d458052)) (q (w 0x21ec28688669a8f 0x19e458e89069a93 0x351e6a3883e9a97 0x1ed641387b51061) (w 0x34c2063c0cb018d 0x7140c34d318d22 0x2aba0c3c289050e 0x12544394287895a)))))) (q (q (q (q (q (w 0x205a143c2871106 0xa26435887b132a 0x217c41a8cab152d 0x2a5e516887e932b) (w 0x2abe10282670459 0x32ae422854d1081 0x7720f4c1e90385 0x3cc2d241dd8772)) (q (w 0x21da6a6c56509ea 0x3ec27a49d793ae 0x329e65388bc9a9f 0x20fa6a7c1031a9d) (w 0x354642788450a1a 0x2a4b3c44512cd 0x163c40e4d53807a 0x8b26abc84b1aab))) (q (q (w 0xdf26accc5904e2 0x157c2784d5b881a 0x1b7c4a24d5d888a 0x13dc0738a66928b) (w 0x350c4544d5f8cf2 0x22dc286889a9a87 0x358e6a488849ac3 0x219a6a1cd4310d9)) (q (w 0x7360e6885519be 0x339c33d811f0f71 0x331208fc20504d2 0x193c3a48cdf804a) (w 0x912673c43f17e2 0x66430f4d6582c2 0x2bf60138afc8333 0x199a6a7cd4f00fd)))) (q (q (q (w 0xa26b3c61b1a7e 0x13ac1504ccf999e 0x35a6286886e89d7 0x21c26b5c1970541) (w 0x34845254d619ac2 0x35be0f988349adb 0x16f4667815d0051 0x2bc1504ccf8426)) (q (w 0x35ce69086be9ae3 0x2ae26b5c2131ad5 0x13b45344ab98426 0xa5c3104a698cee) (w 0x35843d488349aeb 0x207444d888110e2 0x77469f80289aef 0x229a0eec44b01ce))) (q (q (w 0x2162453c8610bda 0x6240f444a98952 0x4dc3fb41e9856e 0x12bc4354d799022) (w 0x16bc4584d7b90a6 0x21742fb88009afb 0xa640e7831c9003 0x22043ed88349aff)) (q (w 0x35a444c4d8190e2 0x20bc28688289ad3 0x3616103867a9b07 0x15846c3c5650051) (w 0x362e20886649b13 0xa26acc13d1ab1 0xa826c6c5710aea 0x247a6c7c2130316))))) (q (q (q (q (w 0x75c2f4491f8586 0x1b9c4f94d9183b6 0x364e625829c93e7 0x207409b825d04bd) (w 0x97e40188b71096 0x8c26cac3e506b1 0x2bc27c4d97827a 0x70a6ccc44b0052)) (q (w 0x1ee26cdc13d18b2 0x7640cd4d9d84e6 0x12a26cfc9a3053e 0x2f9a254cd7b094a) (w 0xed40144be78032 0x36861da800a9af7 0x11926d1c76b1885 0x14742324da5899e))) (q (q (w 0x36a60da848a9b4f 0xa82688c51f1a21 0x17c2364dab8cf2 0x15126d6c43f1886) (w 0x310c68880d907b6 0x1eb43b5829b09f2 0xebc00d4daf8162 0x112c27984f10152)) (q (w 0x27564ea86c09b63 0xcfc30d840f1acd 0x2e326b3c44b0776 0xed427c4b8d842a) (w 0x368466d4db38526 0x36d66218a029b43 0xa62646c20d1919 0x1b026dbc2b7036e)))) (q (q (q (w 0x312c6464db99a42 0xaa40fa82849b77 0x203c12a8826850b 0x36d462182da9b7b) (w 0x1ec63d887ea85b7 0x1fae42588d91069 0x214a6dfc05b1519 0x2a3225ac4ad096a)) (q (w 0x6cc5dd4dc18126 0x10fc2618da69777 0xac615885169b4f 0x1eca28bc18f0035) (w 0x2a428b47b38b7e 0xfc228bc29b0532 0xfc43614dc3855a 0xb4435b43f18c96))) (q (q (w 0x23e662188f88c97 0x29026e2c2151b5d 0xa2520c5c10426 0xa842ba8dc7832a) (w 0x2c410a8daf074a 0x1dac6da4dc9888a 0x4f40e14dcb815e 0x81c604801a9b9b)) (q (w 0x36bc1a480289813 0xeec3d34349842a 0x6340e14daf8b7e 0x16fc63e418d8272) (w 0xaac5634c7d8012 0xaa442442ab8c62 0x81c11646319036 0x29da15ec2bd027a)))))))))) (q (q (q (q (w 0x370a288c5110c5e 0x312c28b4dc38556 0x373e10682e50a2f 0x11920a9c20f02a5) (w 0x85433d4dd1887e 0x1822e1c5c31ba7 0x10ac4144dd5800a 0x13c451284f49baf)) (q (w 0x37660ec829a944b 0xa7a3b4c1050ed1 0x2adc6864ddb8426 0x37760cb812a956f) (w 0x9ac33081530015 0xc6a571cae306d2 0x1e9c47c4ddf98b2 0x14b409e8d129bc3))) (q (q (w 0x9c416585271206 0x2a43a08c089a27 0x30261dd800a8e83 0x18d43a0805717e2) (w 0xb2c35b863311be 0xb2c11682350412 0x2d1634b8b448e83 0x4d26f1c0b10015)) (q (w 0x59a5a2c697168a 0xc720b3c1d70242 0x379648186a903da 0x379e25984ad10d5) (w 0x11a46e880930c9d 0x2d162158b449ba3 0x2a326f4c9010d65 0xb441f383dd17e2)))) (q (q (q (w 0x10fc35986af0582 0x252c27c4deb8a4e 0x112c3d946cd8d9a 0xbd42bc86d48f67) (w 0x16fc1dd81dc8dab 0x252e520800a83bb 0x35a44584ded85f6 0x368e2728da29ad3)) (q (w 0x37826f7c1fb0711 0x8546d14de18772 0x280c6628a8c9be3 0x2a3407e8cc49be7) (w 0x1a441424df59406 0x37de1ed84f8850b 0x37126fcc0f30051 0xbf40058dc5889a))) (q (q (w 0x5c1f48a249bf7 0x33046f788349bfb 0x340e1388d029bdf 0x37fe138813b0469) (w 0x1b5a700c3b90f85 0xee43d34e0385e2 0x381e5f384f29c0b 0x30ca704c6170255)) (q (w 0x1b8c5b74c33881e 0x383637189e89c17 0x383e01280230cc5 0x103c205833f0015) (w 0x1c23 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1144037462735388731),(6,1711436586065240109),(9,115759333264102050484641877),(15,990910129817362633),(16,567654461237064957555474871973295283519509),(21,139104932946139),(22,218259165700130),(23,4259959620605676836575634327325539451248533532),(25,1008926177526521949),(31,15167840403),(32,38387896219721258527866930),(34,128658296758419),(37,1387141674337476627),(38,9445872513348911407290),(40,11363757330148387864605),(51,12618144956902162472982),(52,12618392653232467533906),(53,11437553313642615029791),(55,69953097987194788570336865873599848498),(56,103366625961301253300871199),(57,12544200351321898524740),(59,999917328065093779),(66,106389051217826615440629781),(67,15385134055458284953650),(68,11437553315291949621270),(69,106389051217826615440908309),(70,216059739791394),(71,14020088499305101877301),(72,8117526774614708166811),(73,12080865429),(75,8523413693230766112934),(76,1153060607526346938),(77,1747441190875791432),(78,14351828114618972332050),(91,140754468823253),(92,130306960498860),(94,470971068452286386016636526280717447315474),(97,1071983720075288751),(99,1153025970560802971),(111,29017651170518961221894172),(113,1720444884831445023),(114,1148547112294277310),(115,990912328639266975),(117,138549740404857),(119,945879886451073128450752921631),(135,309514329740872988889262284853),(140,130857387614403),(143,9187424405246566531220),(147,103915862737067),(151,14056689230934203318292),(153,93089501971846011145265193),(154,1873567272162672734),(164,11364027548325053349908),(165,1121517267924459716),(166,6288116494234483464275679225823288),(167,31132976175410885589000222),(168,68312389428000567644946627),(169,855785096552456355),(178,69520023853916902279889046),(179,126456052408487),(192,129206710583459),(193,4095654622004349616158),(195,52178243294709244542988366859307597850),(198,71335294173751263377039523),(201,1058459173606678686),(204,589330793994077818007768629410),(210,1342130966160039973),(211,129206710624419),(215,140754200207561),(218,126457461932231),(227,93696436884974090198638642),(228,11437481256048577101871),(230,1008923978503880793),(238,1062978719441445059),(242,124259512279187),(243,140201558532270),(244,1062952328142102692),(251,1387139475112747028),(256,990912328974459027),(257,128657827389637),(270,11363577188362316300329),(272,127006143865001),(284,128654940856372),(287,8781690577125961613367),(288,11437553315291882373142),(289,140203236450487),(300,819754099503210553),(303,1135009372759720028),(318,945892580172179104599559045199),(320,209465085984821),(321,13909268418326325510214),(322,11585118262331840045098),(323,136353804877913),(324,841866934456118331796368326724),(338,106390084249006641569701961),(339,309514329740872988887852949536),(341,1711437685778243629),(342,1711436584387567645),(344,14020088513048594522141),(350,842274297536159913),(351,112162871140533),(354,9445872513348911407301),(360,139101912670389),(363,9187469458837173862555),(365,67103463621898386485444780),(366,1720444883153936415),(368,56221692002956122870136852),(369,309507981736482249234144673822),(389,8302034751047790485689),(405,136903493345448),(406,8265114234705067671688),(417,4612100382032457539625),(420,41875185104438074080731194292605976723),(421,68312057364085944201273480),(427,7969948313477736579208),(430,9187519002281500098761),(431,12617996333166656921670),(433,31133049908326391303356434),(434,968380583385489559),(435,4259907893365913860194526442610457734355157058),(451,106389051217826614434390085),(452,1878068121400131634),(453,13624737989),(455,71334740848004541286244489),(456,1884328),(466,1058466323385409690),(482,115758226319839991545126997),(486,15532581899011789332513),(491,4462657538735940263678972145344562),(503,1153060608599883932),(504,7748194942240954539443198739447836),(505,1720444884831838287),(507,9445872498505571590354),(510,1720444884831821886),(511,15034097867),(523,479138343779741987957084058753565821599774),(525,1022421581300048022),(535,36876702051712625482858546),(536,66801195160903945496641682),(538,8519572712787620338563160908308524),(540,9372022478411073536182),(541,3137883),(552,8523409194030192017609),(553,2031784),(584,1153060607929000124),(590,1117015867253129305),(596,1008922878186299481),(602,116561655308377),(617,14020363234275937181756),(619,16980467937),(629,67405695067783848804106410),(639,628943363761993171978040287433),(641,1013430876867567764),(648,1711437685778554957),(651,8670956115124821647538),(652,1139534415213011092),(653,123710025162926),(666,139103322218668),(670,1135030266232520916),(672,139654017663206),(683,1720444883556851791),(684,124826276897692723404488783),(686,29017724957496355705962526),(703,1144037465621479638),(705,129206710608035),(709,140754200305865),(710,16711950537),(711,92367500042293),(714,1013430327178862740),(723,106664776065170),(730,71032583247640519694049452),(731,139104932864216),(737,1053968770736283795),(739,11363640236558076231700),(740,1032479776197290039962644398130),(742,1535794549719973938),(743,1039908020416364322709259640882),(744,2474696634492708073595776679690260),(760,9408915947865653969054),(766,136904298922167),(767,206716306989109),(768,12618117933655130808342),(769,1630371791967707210),(788,1148549312391143598),(789,7707630123940640769769795096002590),(790,314466089676631053208924889126),(792,8633913994991197044797),(795,16913375466),(796,1071985919098437741),(798,8744810654761462890668),(799,1067481769648562348),(805,1139540462862434485),(807,8634067138824910708890),(815,112161730027669),(816,968378385838825619),(825,1945622115810689074),(870,5213210683754952009138687094120610),(874,1153061708313092255),(887,12617996333166656921622),(888,12544222869869589839925),(889,544982288182976562),(890,98966516719765),(891,936859236700815528),(892,220457182003228),(893,554662729721725797818724548776),(894,36573400640615597048528916),(895,3088737),(896,9187446936989941137544),(897,16711950549),(898,3547445),(899,38386789383549439405645877),(900,213310356422684),(901,3416427),(902,217708402933788),(903,15385134056557192298533),(904,222656205258780),(905,1860053722890649650),(906,213860246470686),(907,3449141),(908,217708537167902),(909,1896082519909613618),(910,4686036005155968368732),(911,136904298897591),(912,569519823655680271254642270358),(913,8781708652003919814830),(914,9187518980837935972488),(915,12215083159),(916,13020618931),(917,140202833797303),(918,1148544913002586302),(920,1866199586675567109017255218135060),(921,37782289566742077260628021),(922,3219755),(924,1927607717301207090),(925,3514711),(926,1121500773102297254),(927,3416373),(928,626468692387858574774638125220),(929,1878068120326152227),(930,71032693923599713257980084),(931,1013431976647631002),(932,128656686538949),(934,3449143),(935,2810167),(936,3547447),(937,3383611),(938,3416379),(939,586854307718535750471763902618),(940,4021732515179359797276),(942,1071983720075223209),(943,2877975834164675854366),(944,77379554481075716529324191),(945,7859159753297432559763),(946,918837140670292132),(947,3252551),(948,1153044112771252383),(949,855786745484386458),(950,8744603470484557111450),(951,3219787),(952,846827760375927985049873080402),(953,140754468692125),(954,1531274456680013877),(955,139653413142654),(957,2892117),(958,3449173),(959,75264377018611734270156972),(960,15827702778744751554580),(961,1400686560898859058),(962,136901748498596),(964,3449175),(965,3383643),(967,3416411),(968,8523395679381676802206),(970,309521886043776931834188234772),(971,206716306907177),(972,990912328840634522),(973,855786745685754026),(974,102816686710948),(975,581901641568073349944506171554),(978,3514721),(979,1071985919098699949),(980,29319919527919615060926517),(981,3416421),(982,999920078253678739),(983,314474553374957062115029606456),(984,3137899),(985,1058466322244468931),(986,6937153597319948578877451872649270),(987,1715938534814793778),(988,6789217068525479542932),(989,7822248249102035091602),(990,959367887847751827),(991,71939757254721205549359317),(992,11363757331797856657449),(993,9298230999068712730826),(994,7822320315492702863515),(997,9150593984536293089332),(998,136354475982937),(1000,140204444467387),(1001,9298230999067840258243),(1002,119859250700411),(1004,37783433413506081285963832),(1005,3468379745758248099893),(1008,114855996598637757629038689),(1009,3137877),(1010,124259109609619),(1013,1720477324451766382),(1018,1531277205727518773),(1021,136904298922165),(1023,12986944728738130665545),(1024,128656283598954),(1027,138553901514876),(1057,119859250684011),(1076,56494157432493618276235927470316158996),(1092,1153061707239186583),(1105,15705358435),(1107,136354878521464),(1109,136904298913973),(1120,1117015867253227609),(1121,1884281),(1122,2031846),(1123,6789217068525546659988),(1124,1040440377856123049),(1125,8523413693780588945577),(1126,1040455772025462947),(1127,1071986469458452675),(1128,1004406083547381919),(1129,215509513912350),(1130,1062978720179380399),(1131,945879886451073128450752921647),(1132,1720444884026351671),(1133,104466155479194),(1134,9408897944465281007823),(1135,139104127639708),(1136,1148557009912447166),(1137,140204377497775),(1138,1148557009912447198),(1139,3383607),(1140,3088695),(1141,2804202360970796040210),(1142,581897108391433735659549286578),(1143,1062978719374139562),(1144,216059135492124),(1145,2878034374362090684444),(1146,1148549312391004318),(1147,140203773485214),(1148,8670969634171584471212),(1149,8781708649255677542556),(1150,13020651699),(1151,139101912670395),(1152,1139541013624758459),(1153,139103053766828),(1154,120410684539026),(1155,14698569890),(1156,990912328102068378),(1157,100617059377302),(1158,129208120131762),(1159,1148540515224240286),(1160,140202699612334),(1161,2810197),(1162,11437373172956122243122),(1163,972894631594852509),(1164,1148548761293119647),(1165,139103322210492),(1166,140201558532283),(1167,9334908288042316177562),(1168,140754468577483),(1169,8744747603266966757530),(1170,130305752391836),(1171,16040845503),(1172,1071985917487964323),(1173,1148549312122773662),(1174,131404995747998),(1175,1121518367436087446),(1176,11363757331797856657444),(1177,140754468831413),(1178,140204713017525),(1179,1121496924677259414),(1180,968391031363518614),(1181,1040455773166575782),(1182,3137879),(1183,1040449725718405270),(1184,140754200232119),(1185,140204713017564),(1186,1148554809278423230),(1187,17181909175),(1188,16980582583),(1189,8781708631663558746258),(1190,1148538315932745878),(1191,3383679),(1192,3137913),(1193,136903694655657),(1194,3416405),(1195,589316889317888796777419940003),(1196,240188176051530728291399254052),(1197,1040432131384615062),(1198,210564597612600),(1199,16980213949),(1200,228706539470904),(1201,16980582584),(1202,36573252922531324474212374),(1203,986406529182982294),(1204,104465887043734),(1205,69124237313667704336075293944535506994),(1206,14093884496543493087294),(1207,140204444491992),(1208,140200283381914),(1209,17114800312),(1210,140754200223945),(1211,17181909173),(1212,17114800309),(1213,140754200223957),(1214,136903694672053),(1215,1153058408234655928),(1216,136903627808952),(1217,139104932864215),(1218,16711950551),(1219,3416445),(1220,17181909161),(1221,17114800297),(1222,8117540287063797637315),(1223,8670969634171383308442),(1224,8818399453978650075290),(1225,1121500773102297238),(1226,12618608884295005823058),(1227,140754199961781),(1228,102816686727318),(1229,1139515171880214682),(1230,8781690615065019236521),(1231,136903493492920),(1232,1720444884026613847),(1233,855787295844245658),(1234,140754467659837),(1235,136355146301539),(1236,3449209),(1237,8117540287063797637321),(1238,16711876777),(1239,140754200232117),(1240,3383639),(1241,113262516822174),(1242,14130642861308592717856),(1243,1071983720075550921),(1244,1153061707843354831),(1245,9408879927317589729454),(1246,14093884496543493054526),(1247,1071983720075288745),(1248,3121493),(1249,140200014946454),(1250,136903694672041),(1251,16711876791),(1252,140754468700341),(1253,8080529691030267969683),(1254,1035941177416278213),(1255,1148557009174143198),(1256,71939794188723605458084010),(1257,3137917),(1258,38388007008282538612064318),(1259,1144031967324389459),(1260,1071985919434350793),(1261,14093884482798926389303),(1262,8302007728900203421846),(1263,828757450534715528),(1264,828761848849703048),(1265,121510263562434),(1266,8781690634857973399710),(1267,1139511872942653588),(1268,140754602934455),(1269,15436677288),(1270,1376329),(1271,1638568),(1272,9372067505057135509588),(1273,139104932954331),(1274,102266125508775),(1275,12544330956260780974100),(1276,140754602934471),(1277,855784546461098150),(1278,1071983720075223203),(1279,8523224525002375504008),(1280,100067571908759),(1281,999920078253891738),(1282,7822356347589263671432),(1283,206716306915381),(1284,139104932954299),(1285,264948790558036187702056411191),(1286,208915598762044),(1287,1121499673590669476),(1288,12581242475300793319484),(1289,123159664599129),(1290,14093884498193632993367),(1291,70730351788226115544768659),(1292,1153060607929049276),(1293,127006882062499),(1294,8781690634857772146851),(1295,12544200349672563974164),(1296,140754199945385),(1297,1720480069539807326),(1298,67103500542403732950991004),(1299,12544200351321898524692),(1300,12544200349672563974212),(1301,12544200349672429731913),(1302,12617996333166656897079),(1303,3088727),(1304,9150593986731289845845),(1305,8302034753247350612153),(1306,1071986469458731210),(1307,3137847),(1308,11363577186163293044772),(1309,136903627710648),(1310,9187518998432739565704),(1311,72241988714110318246510746),(1312,1071985916682657955),(1313,959370086870974611),(1314,104577802436819111333552210),(1315,860287045637144723),(1316,136903627808951),(1317,1715941285204705374),(1318,38388007008282538612080732),(1319,1724947384947671100),(1320,589330793994077820207731531930),(1321,7748434236364012281879),(1322,1711436584052023349),(1323,12617996334815991488567),(1324,1040453574143418569),(1325,140204712902839),(1326,314473645684251975838515740694),(1327,1121518367436087494),(1328,124258908283027),(1329,1071983720075174051),(1330,981884780365406231),(1331,837767947586076827),(1332,71032767728592055201939643),(1333,140204444418232),(1334,2474709015706600359817204619206709),(1335,1787975785941057554),(1336,1544804499364626526),(1337,124258908332215),(1338,1153061708111864030),(1339,1711437685778645084),(1340,1693419986183954488),(1341,11363464597822077575204),(1342,140203706269883),(1343,302086991736597595949030228018),(1344,12080996517),(1345,8191322758108935610527),(1346,1153061706769293471),(1347,1121517267924459668),(1348,102266796671027),(1349,12544222869869992517705),(1350,990912328840544404),(1351,126458064961609),(1352,12544348973408069525572),(1353,1157529020365422758),(1354,139103053717676),(1355,846821716927331460628863402039),(1356,14093884496542821703711),(1357,126941823295046977894154269),(1358,1139531116543770772),(1359,9408897926320587399322),(1360,15906717853),(1361,1040435979809480854),(1362,11585127268431583174682),(1363,8523251547150365376681),(1364,855785096552431639),(1365,981901272838471763),(1366,8670825501388973662362),(1367,846777347407683748),(1368,15033704603),(1369,124259512541362),(1370,1148548761561784510),(1371,67103352950441143818428595),(1372,1058450378654703779),(1373,1071983720075436227),(1374,14130629347210840129591),(1375,1711436585126076507),(1376,855787295844130979),(1377,127006881947811),(1378,14020088499304699224117),(1379,1711437685778645052),(1380,3121495),(1381,1071983718196175017),(1382,12544348970109601751060),(1383,12618144953603694714950),(1384,14093884496543492792351),(1385,1396163717401862197),(1386,14020088513049064284189),(1387,14020088513049399828509),(1388,1711436583985127484),(1389,1067481766225600674),(1390,12617996332616766865463),(1391,1004406083547447455),(1392,8154316667875466035357),(1393,549711574101294567278608048297),(1394,1148547113099509926),(1395,1062978720179642575),(1396,8781690634858913194150),(1397,17114448063),(1398,12618117933655130783799),(1399,8633891473697612832933),(1400,945859288190328995),(1401,130857387475139),(1402,140754603065527),(1403,122609909522583),(1404,129206912049330),(1405,139650460000379),(1406,1144037465621446831),(1407,9372022476214265176278),(1408,1720444882952609847),(1409,15704498285),(1410,102763306790159455443656772),(1411,1720475121737252923),(1412,1144042956669296749),(1413,8634085152667758051421),(1414,128657491206267),(1415,12617996332616565465143),(1416,122609909285015),(1417,138554170097787),(1418,12618009845614873600022),(1419,8670987650768714547362),(1420,1720444882751512638),(1421,1071983718196175011),(1422,8818561578617231671459),(1423,123160268906652),(1424,1148554809278374072),(1425,12618144953603694714902),(1426,100066833408057),(1427,12617996333166656798775),(1428,959367887847833757),(1429,1071983719337238694),(1430,1004421478052601992),(1431,6936804533563641110676),(1432,140202699579566),(1433,11437260581316170539046),(1434,1144037465285902431),(1435,119859250716795),(1436,139104127639741),(1437,103366958043229176145305673),(1438,139104932864201),(1439,14362566807),(1440,1153061708111863998),(1441,1376377),(1442,314470019054511216773187461173),(1443,855784545857093782),(1444,12802454766704363454484),(1445,75262569062031781549850772),(1446,8043744285420178628660),(1447,945824577910286286124113838110),(1448,123160134688926),(1449,126458199302230),(1450,102266259726501),(1451,1878068121735675954),(1452,851282594758877330),(1453,126458065084500),(1454,12544200349672429731917),(1455,130305551278274),(1456,995399983804268701),(1457,7822369847941442977956),(1458,140754468823260),(1459,103915929641106),(1460,7896156824236415303826),(1461,140754603008175),(1462,140204712976559),(1463,140754602934431),(1464,1121493075581255816),(1465,314473645831970057910187647026),(1466,69520245219352135603650710),(1467,140754602877087),(1468,1153060608599826555),(1469,1062978718233223331),(1470,116561320050837),(1471,1139515171880214698),(1472,140754199961769),(1473,127008761233447),(1474,302086991478316143573691981874),(1475,130307363242181),(1476,124808261599429),(1477,990912328102273171),(1478,986391685037899923),(1479,1035952723227951303),(1480,12986944728738600517663),(1481,7822248249102035091607),(1482,1058467972988494019),(1483,64080005230596461146898578),(1484,1040435979809603753),(1485,124259512377522),(1486,103366625961301253300936735),(1487,7748727257969705503761091743334431),(1488,103367843513966311968006217),(1489,1711436585125765173),(1490,94569275646117),(1491,1711436585058967643),(1492,314474552895283164455555997766),(1493,14020097521898660569173),(1494,107214464581781),(1495,1148518522240180390),(1496,11437233557519181594646),(1497,7822248249102035116195),(1498,140204712886453),(1499,140754603065531),(1500,8781713157805590405283),(1501,11476992165),(1502,131405465313438),(1503,14093884496543895789647),(1504,11363577188362450542642),(1505,69521056876091379293683876),(1506,98966986522773),(1507,12655038458794148028478),(1508,1148520721666203814),(1509,124259244089522),(1510,140754468700347),(1511,69823804871354847736512678),(1512,1076488969238724799),(1513,1153061708111528111),(1514,1153061708111732943),(1515,1153061708111470767),(1516,1076482920313839767),(1517,7010591510958326538409),(1518,76170591776986187913904325),(1519,76170591776986187913904337),(1520,1638503),(1521,1884360),(1522,102265051635863),(1523,1135030266232471725),(1524,67103463608383188885553298),(1525,37783433354953788840624178),(1526,309521886043781438182729097266),(1527,1053963822665654466),(1528,8117553796212875280533),(1529,126455917387828),(1530,68623971450505355584214635521765949470),(1531,1035930180957569151),(1532,38388006945224995593953350),(1533,314473646274709936676339695666),(1534,9187491980683735875782),(1535,66196621669706431376556179),(1536,8523224523902394065032),(1537,8228076619823156813974),(1538,4686036005156035477596),(1539,990912328639176863),(1540,1058466322579734674),(1541,14020097521898660520021),(1542,1071983720075485387),(1543,1148544913472209071),(1544,117660831694999),(1545,1148547113099649225),(1546,7637866384454172639403),(1547,119860459299015),(1548,17047715963),(1549,138553095872635),(1550,14631256187),(1551,842274297670418598),(1552,139654889947259),(1553,71335294344902343740719266),(1554,8080633286467893411994),(1555,123709890928812),(1556,1076460377775333538),(1557,69822771871700018730959010),(1558,100066162565269),(1559,121508518387863),(1560,77077212341207866380173498),(1561,77077839544019371282784442),(1562,1067454278904684692),(1563,968389930576494743),(1564,1067470223769706644),(1565,1067477920552427668),(1566,8744603467186022228116),(1567,77380587426671405947003028),(1568,103915929772194),(1569,121510733455532),(1570,1148544912465666214),(1571,1139532216055341243),(1572,264946674347497482404600463388),(1573,13691756731),(1574,539799590273130441112164728978),(1575,1153061707843092655),(1576,14295916630),(1577,6936804533563976655011),(1578,139104932946133),(1579,1121513418693992617),(1580,13691756725),(1581,8523224525002509721750),(1582,77380439929292655125037225),(1583,626472924255425520687281299624),(1584,1148548761762881719),(1585,1148547113099706558),(1586,140203773452446),(1587,9408879910273146044591),(1588,1878069771338784859),(1589,92370051023005),(1590,524942193923226597285644378258),(1591,15504007314),(1592,557140121178950018838637551765),(1593,855784546662473897),(1594,121510263169170),(1595,9445561728687785975968),(1596,1040449724778659998),(1597,1040435979809628329),(1598,8707921669112951423148),(1599,131407411994782),(1600,113262516953246),(1601,13825990839),(1602,999917328065290387),(1603,69823804839829100253487270),(1604,1040456322922242199),(1605,8523418197381021769911),(1606,103366643867802),(1607,1040432131183288470),(1608,9445746394416463519904),(1609,8818584123005728243870),(1610,9408915964910835785879),(1611,1040449724778561682),(1612,9298194960917522522197),(1613,8523301092793580413097),(1614,7969952822025031942290),(1615,9187464955237546303636),(1616,102816350953621),(1617,123159665344601),(1618,139104060407995),(1619,9372063005311704694879),(1620,139654890078331),(1621,8265105217605241397306),(1622,127007687327907),(1623,139653010866271),(1624,9372081019710214209631),(1625,9187325324955051434148),(1626,9187325324955051434147),(1627,16913350765),(1628,1891581670672023614),(1629,963886880972759098),(1630,846777347407757476),(1631,14361993299),(1632,14363033683),(1633,8781690634858577576099),(1634,102265185853589),(1635,1144037463138140328),(1636,1062978719843868847),(1637,115461787728110503435649086),(1638,1148531167496462510),(1639,8523323606392395554974),(1640,990912328840503455),(1641,1711496509650845756),(1642,77380439947315851472535743),(1643,139653681725563),(1644,824258248886730900),(1645,9408830389920309264546),(1646,1139511873076895892),(1647,113811936993429),(1648,584364524697841972512619298978),(1649,963883583378350277),(1650,1004423127856693406),(1651,70730278001253668527489173),(1652,111613651992722),(1653,918833841732616340),(1654,8191322758108935536795),(1655,67405731997299143102152851),(1656,67103500542408131735937186),(1657,67103500542399335240056991),(1658,67103537435890781596934330),(1659,995400533492850834),(1660,77380439947316950984163519),(1661,302093943207629827955778584631),(1662,71032583252144118314819770),(1663,1144028117624897718),(1664,7527100343922346762388),(1665,918833841732657300),(1666,38388006954238242833793111),(1667,995395035397914781),(1668,1711470125062791260),(1669,9371900854832117121108),(1670,13020602547),(1671,1135024768069632083),(1672,123709890977964),(1673,1139532216457928873),(1674,1148538315999994054),(1675,102816351060133),(1676,106665178718354),(1677,124258908389563),(1678,8707921672961711890605),(1679,1121499673456427156),(1680,128658296529007),(1681,1139532216458059970),(1682,8191340772507579359426),(1683,9297996782744386895935),(1684,1117015867118256217),(1685,122608030015637),(1686,106663500767381),(1687,65289927305006456960729237),(1688,94905288791508336031121434),(1689,131407344656581),(1690,9445588753034933297321),(1691,6936804533563976687785),(1692,631420150387336677060953809086),(1693,841875396936855634202470318148),(1694,1720477324451766366),(1695,1062978719843958959),(1696,815249400431673492),(1697,9298194964223439454301),(1698,71939609590682877617750162),(1699,7822257255747976593469),(1700,8265105231898758324310),(1701,8818561601159636050084),(1702,77379554481081764984471711),(1703,8117553798411898249362),(1704,9298167936026860560442),(1705,106663500800151),(1706,98967321829435),(1707,102266662355071),(1708,918833841732690089),(1709,1035950523265114306),(1710,1013430877136019658),(1711,8117553791813754970268),(1712,138553499222109),(1713,9298167937128117018710),(1714,8523251547150365376687),(1715,628944875251336109587359629507),(1716,9298212978621948969053),(1717,1058450378587398298),(1718,14057472952931844046942),(1719,12214247475),(1720,8080529691030267969695),(1721,14094366441079263150174),(1722,71335294344902343807885467),(1723,76170591740953540590731358),(1724,954862088324022309),(1725,986399931912011934),(1726,138554169589859),(1727,77378263064863823443148975),(1728,7896161326730557489205),(1729,8265096208206829166646),(1730,124258908332213),(1731,1013432526403387566),(1732,123710025195694),(1733,1144045712696926382),(1734,122610245099694),(1735,855786745148760218),(1736,1040455772025512107),(1737,918838790138970266),(1738,121510263587013),(1739,6789217068525815144596),(1740,67103463590368790980288686),(1741,71334150444093495993254057),(1742,9187293798107721253012),(1743,579412764798977389192006615194),(1744,9408830389920308936850),(1745,67405768890801585246396594),(1746,614085967448978315448292016324),(1747,1013430326977437892),(1748,69521425950599286816833686),(1749,950363987530563738),(1750,66196547819680842139271314),(1751,1071985918628880557),(1752,8191345281054673428652),(1753,549711573879897606298606723251),(1754,999919528095088794),(1755,1067457577842262189),(1756,14094366441079263150142),(1757,112162736890010),(1758,7379517383580169338937),(1759,8117553797861740028051),(1760,8117553797861740019867),(1761,940872817863784683876928446523),(1762,9298158932676165722259),(1763,1058459174680486046),(1764,76170997591842810142089363),(1765,67103463621887390765170847),(1766,71333560148283137287602345),(1767,1058466322647048375),(1768,70730278001255318868869300),(1769,124258908332179),(1770,116559172567189),(1771,954863182399823926),(1772,6936818042713390014618),(1773,846779545692692634),(1774,71032730672951778725888163),(1775,7527127367169915355296),(1776,589330491430671611160809824443),(1777,986394983572717723),(1778,626469296887661859241796763817),(1779,123159530381401),(1780,9445872506752915439803),(1781,1153060607526346933),(1782,77077802709064273244840082),(1783,126038412856151823899967547),(1784,67405768890801585246396563),(1785,67103500542409780936261790),(1786,67103500542409780936302778),(1787,8191349784655307579546),(1788,113261375922331),(1789,631425590553520425547173478559),(1790,71637046152936537535758494),(1791,846776247090700436),(1792,76171108344370895697600716),(1793,140203706269879),(1794,8781708649257691111597),(1795,623989487837070851390704033946),(1796,591806371509156780774545195171),(1797,140202833854623),(1798,140202833854647),(1799,131407344877727),(1800,72241656596165144261968018)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2458785,get4 s2458785 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2458785 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x240c355813d155d 0x20662d68818955f 0x202a709c6dd0d9d 0x385641788290de2) (w 0x1c1da80b309f1 0x2a8435b40b3804a 0x102c5e886d29c2f 0x102c27a4e1989e2)) (q (w 0x148436d8e189c37 0x386c5e84e19939e 0x113450c86d316b2 0x14844e78e0f1c32) (w 0x149c6f946db8db6 0x386620583be939f 0x13e25f6c50d17d9 0x2f42617c4f1185e))) (q (q (w 0x94440f4e1b9866 0x1b5670786d484a3 0x386e3678e1b0da5 0x387621f852707ed) (w 0x191642e864510c9 0x34b242ec00700f9 0x47c33d81650b7e 0x387e1348583040a)) (q (w 0x2a710c0131601 0x2f0c5b48e238236 0x1ce25e1c44d0896 0x17dc3fc473b8e76) (w 0x32bc71088349c4b 0x1ae444088711136 0x387c1348bc29c43 0x1b844f44bc39c42)))) (q (q (q (w 0x21c43ca889a9c4f 0x37f470047959102 0x38a669687b89c03 0x1192715c083008d) (w 0x38b621f851d098a 0x310a717c27314d5 0x36fc105805b1b2e 0x21441a188089b2f)) (q (w 0x355c4118d57117e 0xfa4320434389f6 0x1dde5fb87769c63 0x13cc27881b519d9) (w 0x1df422d41b5888a 0xd1c25180530fba 0x358444d881d1a12 0x1a9a5fbc87110be))) (q (q (w 0x355441146a7930e 0x4ec3dd4d55901a 0x38d601c80609c67 0x8b22f7c5ef0ff9) (w 0x38d60df8c351c6a 0x1dcc16589c91206 0x38de4f986e704e6 0x45271cc5cd08a9)) (q (w 0x7b46f2832505de 0x14ac13789f312be 0x202271dc9030a5a 0x3dc4d948098bee) (w 0x289271ec32519fe 0x257c49083e31a9a 0x286650c85210ee6 0x240c16881bf0d61))))) (q (q (q (q (w 0x386427c4e3f8a56 0x114720c007089a 0x16b41a38e389c87 0x106620c88f29c8b) (w 0x23ce01b80c900c1 0x112c5b48e230f75 0x6a3ddc205089a 0xf6c6814b69837a)) (q (w 0x31f41238d2d185e 0x35cc16a8bc30b06 0x22042a680131996 0x212c45c887115f6) (w 0x8143dd8be71c62 0x39261e28a149c8f 0x160c1238d5309e5 0x332c6b982d5172a))) (q (q (w 0x15343dd82050026 0x21c44408e211c8e 0x391e4258afb1172 0x392e34384c117c1) (w 0x391e7258e47116d 0x342415383cd0fb9 0x328c440854d103a 0x22e4438850d1096)) (q (w 0x1ec1b68c809c97 0x1304242848315c6 0x2b8e6638bf7088a 0xaa41298053025d) (w 0x2a2440e88351a12 0x21c42868ae317ef 0x2b8e7238e4b1096 0x22fc4428cb11689)))) (q (q (q (w 0x229457188b6968b 0x9cc13b8cc695c7 0x388671088b89903 0x2b8e6408ae31135) (w 0x3f40808da909f1 0x36a622284c10052 0x212a723c97315c5 0x14342f74bf797ee)) (q (w 0x9dc4388bf71a86 0x2b8c7138e4704e6 0x389442a4ae3916e 0x1fcc2fb883c97ef) (w 0xc2c20f80288fe7 0x1a244a28e0b05e6 0x200a185c6eb0992 0x355433987050f82))) (q (q (w 0x9dc544830b1982 0x1324344824f04e6 0x16b43488ae30dd6 0x13245f0430b97c2) (w 0xc2c13686890f83 0x212c4528ae30dd6 0x2ff436f88888617 0x20f622284bf090a)) (q (w 0x9dc393834309e5 0x22ac344824f04da 0x12fc242883d0dd6 0x22dc571830b088a) (w 0xd0e06981068617 0x328c4408b050511 0x29544e08774907b 0x328c51648ab9a86)))))) (q (q (q (q (q (w 0x32bc7244ae390ce 0x5f2582c89b1ac2 0x19646d44d43862a 0x1b3c70d86d317aa) (w 0x36a622584f89aab 0xe5c7218cf71a46 0x37f400784cb0d66 0x27e418284050816)) (q (w 0x2f4470789f304ee 0x1a0c36988e50db6 0xc2c36c86811aaa 0x225a1cbc30b0056) (w 0x38f40ba45ef8bde 0x14ac4af82771bca 0x240c4f981bb037e 0x1b6e1cb830b0eee))) (q (q (w 0x1b6a3bbc4c113dd 0x1bea36dc30b1c6e 0x2894012838304ee 0x18ec49083e707c6) (w 0x70422584451542 0x1a0434186af0d66 0xe0e36d830b07ee 0x1b6e2908a190d5d)) (q (w 0x265c341826f198d 0xe5c18586db0706 0x18ea1c1c30b0dce 0x32bc034439787ba) (w 0x1a66518cc11102 0xc2e185802b0705 0x1edc52a4383918a 0x1b6e0fa850d0d22)))) (q (q (q (w 0x2bda05cc1c10171 0x9c60a447f88fe 0x1ede1328cdc8df7 0x309244bc6751a95) (w 0x125c59d49f9887e 0x18f61f4863c9433 0x2872512c26b18ed 0x7043bf4a1d8b7a)) (q (w 0x2bde1048cb48eff 0x1eb259dccfd1729 0x7d46984bd199de 0x30962b78e0a982b) (w 0x2ada63bc6591bd9 0x15cc6184ab78cf2 0x30ae0048c2a9863 0x33ca4b6c69512d9))) (q (q (w 0x118c6734cb5820a 0x1d5e103875699bb 0x317a61fc019187d 0x35c63846ad8d5a) (w 0x31c62de8cc298bf 0x35fa661c2071b3d 0x2e46f24ce785ce 0x33ce2938dc099df)) (q (w 0xa224abca8112ad 0x1b9c71d42899946 0xd26058834899ef 0x2fd21b3c49906cd) (w 0xf7460b4bf58d2a 0xa40ec86231992 0x1b4408289b30bd2 0x1b3c2b185b90ada))))) (q (q (q (q (w 0x1dfa0ecc6510dbe 0x1ab4504477f8172 0x1eee22287ba8d5b 0x50a020c6950081) (w 0x148467b495792ae 0x332e35c8cca9993 0x18aa67bc6b9198d 0x10b4010462b8c92)) (q (w 0x1c00482168043 0x1f6c4d287a8842f 0x1b6e21586da8f53 0x874417890b0ff9) (w 0x19436d8029145a 0x19cc3c387050dde 0x7d415486910712 0x9b4554421d8856))) (q (q (w 0x282c3c388390dde 0x196458988b10712 0xa457586d1177a 0x7d4370842b043a) (w 0x1c5c0a48322843b 0x1b443ee810903aa 0xbcc0298a55054e 0x22146b180290552)) (q (w 0x7d4370821d10f6 0x1145ac41499946 0x5141ee889709ee 0x9dc4af82cd0172) (w 0x1b440ea83230642 0x27cc01586e105e6 0x5243b98b1f0052 0x15e42bb85470432)))) (q (q (q (w 0xbcc5e940458dc2 0x212c02288708293 0x22dc36d889a808b 0x9b45c08b74843b) (w 0x335c1c4878700d2 0x10ac10e802b0dce 0x414081867383ea 0x1b6e438804515fa)) (q (w 0x19433989470605 0x335c1c487870dde 0x328c10e802b0dce 0x151c36d81f50856) (w 0x212c438804515fa 0x228a022c3831102 0x1d3c569421d8056 0x211c45588a88607))) (q (q (w 0x8742d6887d10da 0xfc445c4045808a 0x2954158800d0a2a 0x1c4c1c487d70fce) (w 0x21c434881f51982 0x11445b85630a8e 0xc44344421d8706 0xf8c5f084c90b52)) (q (w 0x1b9435786b312be 0x212c022821d0a42 0x9dc3444045914a 0x16b4452421d8b1e) (w 0x28b2022c8c5008a 0x1fa158c1fb0e76 0x25e471043838422 0x187a1f8ce37116e))))))) (q (q (q (q (q (q (w 0x340c27b8b5507d2 0x34b459f8b930812 0x264c2df81030052 0x2f0c2c182d50cf6) (w 0x2c140098d211996 0x2bfc57e82730f76 0x22e434882050616 0x21c471b889b091e)) (q (w 0x25e41f888b71102 0x229440e884b1c6e 0x2dca022c8c5008a 0x22fa1f8c69703f6) (w 0x2faa2c7c6910d2e 0x20ec584850d03e6 0x21dc45089d7117e 0x16fc5cd46739952))) (q (q (w 0x123c2eb8a6c8db7 0x29022ebc54d0856 0x1b0c35f82d50c86 0x1c165f38e308ddf) (w 0x2f9c71882950c3d 0x24a44838cdb09f2 0x15dc07283b90cae 0x1d3e1dd862281cb)) (q (w 0x19640ca8c770b7e 0x211e1dd8d988fb7 0x35ac01185791bf6 0x2c454f48a3815e) (w 0x228a3edc7db042a 0x3943ed802905fa 0x143c08685929153 0x22ae10682448a1f)))) (q (q (q (w 0x1b324d2c76b0335 0x330a366c623120e 0x29b615f801b0152 0x248e3208e311245) (w 0x2eec09f81bd1719 0x153469086c4953f 0x261c5d588b69553 0x216a582c6bf0fce)) (q (w 0x1a343ca4b0997c2 0x29ba3cac8b7115a 0x1c6c22a81ff03fa 0x9b45e441fd8efa) (w 0x24261dc890883ff 0x153436187e3143d 0x35ca3f1c68b0a1a 0x72c1714a6f8a9a))) (q (q (w 0x28544de875901c6 0x2a6c5d586a50b26 0x1e244c387a30fd2 0x1a2c2a680670f0e) (w 0xf0c45c850d091e 0x9b44cc851700ca 0x9ec11b82e5041a 0x175c50a42e39136)) (q (w 0x1a2c41a881d0026 0x11417188b9114a 0xac44d8871116e 0x4e022802b1152) (w 0xb8e2a689b51551 0xc7419282d50212 0x1b9c5e684fb0576 0xf343f44517891e))))) (q (q (q (q (w 0x15342478aa905c6 0x145c13b86ad05aa 0x22e43738bcd09f6 0x27cc48181bb0026) (w 0x21c402286e7179a 0xc94174811485c7 0xb8c2f7827719de 0x2f343b989030376)) (q (w 0x11437389f30576 0x253c53788b885c7 0x32a428686a10fae 0x32dc44d8871116e) (w 0x1ab2171c01305c6 0x2f3429583cd98ba 0x145e17586e10576 0xbac36985471aed))) (q (q (w 0x2ef40ff85170dc2 0x1b4c36a86d10aee 0x4c17186e105d6 0x38dc45b4013808a) (w 0x2a6c3ac41ff8026 0x143435286a1091e 0x1a843178caf0fba 0x287c3be87dd1832)) (q (w 0x86413d81ff0a1a 0x81c15a822f0092 0x226c2478273008a 0x25cc0098e3710e2) (w 0x1bc2009c01304e6 0x4bc35241ff8b9a 0x4e0098880825f 0xd62171c0d10229)))) (q (q (q (w 0x704491451787ce 0x1b560de81448baf 0x121419b872709f1 0x18a378c4450906) (w 0xbdc5ed477381aa 0xcd41ab48a9841a 0x945f743358732 0x1f4491c4f909e6)) (q (w 0x111424286f10e4e 0x32dc6908b048de3 0x2fbc27949b59172 0xda43938a1589f2) (w 0x1114241848506da 0x1fce00187f294df 0x2aa649b89b31325 0xe6c1cc83df0849))) (q (q (w 0x12c42538852960b 0x9bc4548d8c96b3 0x606109818096e7 0x2dd62228ced09f1) (w 0x1a9456386271ad1 0xcf419d8b748c4f 0x2e6e6ec829e867b 0xf9420987b30a81)) (q (w 0x2a4664854507c2 0xed41b984f909e2 0x22a40a980290016 0xb94330844516e6) (w 0x4c136899900f6 0x1b9c3568bcc80f7 0x2f8c260833482a7 0x29cc092800b0676)))))) (q (q (q (q (q (w 0x3c4558661088a 0xb9403d826d0026 0xcee19e8d6680f7 0xba417383a50051) (w 0xcec0058dc90162 0x2f7403d81b50e0a 0x364a0dac013088a 0x2c6cc819b07b6)) (q (w 0xcee0128023015e 0xcf62868c051171 0x188c3128643116e 0x2c2df83bb11de) (w 0xa417381951b92 0x2f8a1b9c1811136 0x4c13b85419476 0x1bc2356c9eb0cc3))) (q (q (w 0xb9c35684c119ca 0xac0a985c305d2 0x198403d8013088a 0x11140c081b48d5b) (w 0xdca0dac6ad0026 0x6d42a385710aea 0x1ab4009844510e2 0x37241738028836b)) (q (w 0xd221b9c5750ae2 0x2c6968dc905ce 0xdb41b48181088a 0x13042228483090a) (w 0x190c19e88068de3 0x188c438889b0c4a 0x16fc1dd81951a7e 0x11140c0800b1b1a)))) (q (q (q (w 0x6d437883730a8e 0x6d600986ad0cc2 0xa402387731735 0x29ba19ec2150162) (w 0x2f8c26081b500f6 0xc4c5cd407b8026 0x1bc66b68a7686e7 0x17bc65489b510e1)) (q (w 0x1ab40da807b0a8e 0x54320407b8cc2 0x88a2f7c017036b 0x3204343422380a6) (w 0x4c03d8be30982 0xbf44518e0e80f7 0x1b4a330c0251232 0x3c38046ad85d6))) (q (q (w 0x2f7403e84c1138a 0x198401482fb1b8a 0xdb444486d917be 0x2f8c2608d15090a) (w 0x111403d85730616 0x14845e640138026 0x94423407b8dca 0x35ac005430b8046)) (q (w 0xdb618580af1b8a 0x2f02330cd110b69 0x1a2c4ea470183e6 0x201e6eb882a8f67) (w 0x4c444c6eb1311 0x74401448a393d6 0x9b42cc83231156 0x17f637585fd05ca))))) (q (q (q (q (w 0x2a454c2771a69 0x1eb40c881891b62 0x26d46d584f2936b 0x29be0df814293ab) (w 0x272a4e9c9d3158d 0x10ac56e49cb842a 0x2e6c5c68d18958f 0x2eee1d783ea96e7)) (q (w 0x4e009858d1145 0x228e00c851f0b69 0x1792322c64510b5 0x30325e0c5e3081e) (w 0x2b0c0054bc38816 0x2ef42f04bc986f6 0xe4c0bd4bd38bca 0x1eb40054bdb8d0e))) (q (q (w 0x35140908d7097c3 0x35c40144bef8bd2 0x30362f1815d0242 0x351263bc36b1855) (w 0x19540144c939926 0xfac5b44cc39482 0x225c05484ef0532 0x2fbc33289d5136a)) (q (w 0x23f400583550cf6 0x5642f24b698026 0x17840ef866497df 0x23540144cc98bca) (w 0x26443324cdb86da 0x264633d8c0d09ce 0x33960eb81db0bc5 0x1eb43298b951295)))) (q (q (q (w 0x2a8c2058d4e99df 0x35ec2784a1d943a 0x33f601380250896 0x332268cc5bd0015) (w 0x1b9c5e64d23992e 0xadc55c800a9a63 0x16d63d68b950b6a 0xa6468b863703d1)) (q (w 0x36c419b82b717de 0x22c24dac9b51a62 0x2ea644c887f1752 0x16d401489b51a35) (w 0x4c27884f3015e 0xdb466189048b6b 0x16d469887ad0026 0x21be5d4886e920b))) (q (q (w 0x2da24dacd831c29 0x112c3d6842706f6 0x34c448286370b6a 0xe3c5b8814496d3) (w 0x13bc15a8c4b056e 0x225c0ed89d50532 0x30342ef866503aa 0x2c31b8b691992)) (q (w 0x16d433c844b120a 0x13be69887ad0026 0x1eb42dacc6f0025 0x101420085e0912f) (w 0x2f045608c4b07d6 0x1006698863706aa 0x21fc4588d691a09 0x35bc40e49059132)))))))) (q (q (q (q (q (q (q (w 0x189c2d787dd0e36 0x22e465b8905116e 0x388c56087850546 0x27945e08a1d0c86) (w 0x13c4214840106de 0x33f4654800b1786 0x13bc012802719de 0x4c3d68d31112e)) (q (w 0x13be37389888803 0x1c1466d462782a6 0x275620080130c4e 0x9dc0ac81eb02e9) (w 0xdac0a189ef143b 0x112c0148d851992 0x10045f3800b0676 0x275400986271b8a))) (q (q (w 0x84c4c8801296d3 0x264620089d516d2 0x2f740a8c37502a1 0x16d400989070016) (w 0x2da61b786f693ab 0x312c1f08ba993de 0x244f18ac102aa 0x10044c889d51782)) (q (w 0x4c3138dc50b6a 0x2e54305894a8803 0x4c66d870509e2 0x16d469184451b8a) (w 0x4c31384011b8a 0x252e1098cac8e0b 0x4c20084450e0a 0x2f7470885e08e0b)))) (q (q (q (w 0x1f413688ab02be 0x1c1401283790916 0x37142da8401088a 0x2a200c0130c4e) (w 0x13cc0578bd3066e 0x11346e9470589e2 0x27560f086649323 0x2f4c4d9892d0bc5)) (q (w 0x4c560c2e913c7 0x37dc50b4cdb8802 0x16d444b80b1142f 0x4c66d86750b72) (w 0x19ec6d9800a8b6b 0xcfa44bc9071322 0x225c2da499186ea 0x62c14f48978802))) (q (q (w 0x84c295890311fe 0x84c33d8d3109ce 0x194c494418b912e 0x24a61a3885e89cf) (w 0x1a843ee877d08aa 0x2f040aa8ba899b7 0x16d45ee8bdf0026 0x139a5d4c18b112e)) (q (w 0x153457144e78772 0x34ec4da8289107a 0x1b043f4877d0f12 0xd0445c8ca31102) (w 0x279432184050dee 0x46c3c289ef06de 0x9c0128bc102aa 0x139c65484450852))))) (q (q (q (q (w 0x62c1728ba90026 0x16d420082d5112e 0x2e3456d8a088317 0xf6c2dc802711fe) (w 0x2c05884f90f5a 0x19d400985bd0b76 0x2e32144c5b50316 0x2f9c2a2819b01b2)) (q (w 0x1eb427c83db0512 0x16f42dc800b0162 0x9c0c586750b76 0x19ca0c5c0130b6a) (w 0xa2641188b30b5e 0x10060588a170f59 0xeec01486550f85 0x16d64f18dc50016))) (q (q (w 0xc2c00580630691 0x361400a85b50046 0x4c48388a30cc2 0x330a185c18b00f6) (w 0x1ec1858ac106da 0x27ba185c0130316 0x31740a0434982b2 0x18dc37581e91896)) (q (w 0x34446cc802313c6 0x2c38283370a3e 0x241c6648d850802 0xc2c0c5807b0026) (w 0x1a241c980108283 0x1bac0a2827702f6 0x30340ea8299037a 0x84c6c28cc913c6)))) (q (q (q (w 0xa40ae8191199e 0x4c0048a15015e 0x5160a0818b0616 0x332434084c906f5) (w 0x240a284450dd6 0x62c009830b0282 0x51668884f08283 0x13241cd81710d0d)) (q (w 0x58a0f4c359037b 0x178420281e914e6 0x2c40058375067e 0x2f0c27884f90a3e) (w 0x50448380271782 0x2ff20f4c18b0026 0x3c1ab430b86f2 0x5544f784c906de))) (q (q (w 0x4c0c581411782 0x20ea0a0c1e90012 0x7a6443882315a6 0x148c3c280631c55) (w 0x37143d68a9f05ca 0x94185800b0162 0x2a03dc07b0026 0x262403d836d8802)) (q (w 0x16ec33b86750dd6 0x4c0a085b90b7a 0x66c5c6407b8316 0x103420885e08283) (w 0x7540e885e28317 0x188c4e58c0883a3 0xa822dac655032a 0x325c5e94661934a)))))) (q (q (q (q (q (w 0x175c5b946738b0e 0x65431184ed0776 0x11c22ebc8d50caa 0x11c2344c8811982) (w 0x19ea3c2c82b100e 0x312c28f84f7051e 0xc842cc8680900f 0x19cc19b86eb100e)) (q (w 0x272c0e88bd30016 0x62c4f1802919ca 0xfaa2ccc01300f6 0x2f241aa855f084e) (w 0x1b5413b817b071e 0x13942768c4b0c6e 0x333c0ae82a10532 0x36142cc80090426))) (q (q (w 0x33944e581d117a6 0x1ec0c589e30052 0x19e427543558026 0xa44f18ce506aa) (w 0xd5603d80130316 0xe3e27683af1b25 0x189c173818b0051 0xd5603d801306aa)) (q (w 0x330c2b085b51b0d 0x13ae009856113c6 0xac0c585d70051 0x13b6009807b06aa) (w 0x13ac00584e70b0d 0x13b4225844d088a 0xd5603d801306aa 0x32dc45b8cc119b5)))) (q (q (q (w 0x734073887109f6 0x1594664836b066e 0x23f43138ca9004a 0x8c08280af0cc2) (w 0x1ec1aa85750026 0x19941098c0c89d7 0x13aa276c023004a 0x4c27686610cf2)) (q (w 0xd5408280af0046 0x36ec6bb44eb80f6 0x151c1b5833f07ca 0x39c05788db0aea) (w 0x159400981050c4e 0x13ac1dd807b06aa 0x16663c4868889db 0x1a2c2dac6bf0fd2))) (q (q (w 0x175e0e688b9116e 0x19ce3458a4f0d7d 0x854023877315bd 0x236c08184ed0016) (w 0x41405784eb1ad6 0x39a276c07b06aa 0x1dce1dd833f1b2a 0x13ec45b86731171)) (q (w 0x2b7c30b82a301ce 0x1dcc00582151396 0x189c2a385e10c86 0x2bc2758d6b0026) (w 0x1ec1aa84ed020a 0x186c32185d68ee7 0xcdc0738be71c62 0x13b43b9835b06f6))))) (q (q (q (q (w 0x189c2b280250a8e 0xd542ba84eb020a 0x13ac6b5890700f6 0x1ec1aa80af020a) (w 0x13ae265868086ab 0x8c00582150cc1 0x76c4e5800a89db 0x75c4e545d79b16)) (q (w 0xa42f3800b0ee7 0x27542f345d78bae 0x2e2a2ebc5d71366 0x1ec430348079242) (w 0x20c19e800a8c0f 0x16f42dd867512ee 0x17f4375855f0026 0xcf61aa807b0ac2))) (q (q (w 0x258c1848be70281 0x19840b182771312 0x10440588bd10bce 0x161c57e800b081a) (w 0x16f42dd867700f6 0xcf400983550b72 0x1a041b986868283 0x2c23d8c790162)) (q (w 0x1ec0a085710bae 0x16e42de85bb0cee 0x19820a0c01306aa 0xcf66b2800b0162) (w 0x19dc0a082e504da 0xd542dc85bd0b76 0x3c19a41418026 0x13b21b9c3710982)))) (q (q (q (w 0x16e40a080af020a 0x1ec1aa85bb0b7a 0xdd42f0407b8026 0xbec60741418cb6) (w 0x2c1b58af286ab 0xd242f145d78cba 0x247432e8c0c8bfb 0x1ec62de82130052)) (q (w 0xbac3e88c4f121d 0x20f603d80130dc2 0x1ec41e85790fa1 0x13c406680b2907b) (w 0x2ccc41a489789f2 0x195431148a39096 0x1a1c2cb8682921f 0x32ec56e8824934b))) (q (q (w 0x1ee241fc841107e 0x269461749b598da 0x179449683370496 0x9bc2f1800b120e) (w 0xcdc5e9492d82b6 0x107c0de49a59786 0x321a0decbc106de 0x2f4a50bc15b04de)) (q (w 0x19543ae4a4f86f6 0x1b842bc8b6e8ebb 0x131c7178c9c953f 0x10fc00589eb069a) (w 0xc8c0688b1e9583 0xbcc45481eb0da6 0xa4068c2770dc2 0x2a7c56082771642))))))) (q (q (q (q (q (q (w 0xed43e88be88647 0x10fc19185770016 0x15dc4c74323953e 0x27aa3e8c1490052) (w 0x22a60688681098e 0x1c0148a150ac6 0xc8c33d80430fa2 0x263e21f86e1153e)) (q (w 0x1e6436785251c81 0x10c3e8898f0aee 0x19ec54f86e10646 0x25144544043887e) (w 0x2fa2191c6e105e6 0xa42bb86cf0816 0x10c00282130646 0x2a7c370843f0cf6))) (q (q (w 0x25145198b208087 0xc8e28e84c50ac6 0x2e3c4f584c71609 0x344369800f0ae6) (w 0x2a7c370802905e6 0x17c2021c0430646 0x25cc3408277098e 0x10c01385770d9e)) (q (w 0xa2021ca9f0dc2 0x10c5b580d1953e 0x15dc4dc43238dc2 0x1b8402183230be3) (w 0xb145b3846c8087 0x10fc2938deb0d66 0xe2c5c38622858b 0x1f461c5861f0647)))) (q (q (q (w 0x22a621f8bf108d1 0x378427c85bf1bc5 0x10fc2bb86570772 0x25ce1978d24928b) (w 0x338216dc43f05b5 0x83c656498f8342 0x2b062dd837a9467 0x13e456dc33715e5)) (q (w 0x2b8e36b80fd142a 0x2c862928b8917a5 0x2dbe2dd81411b31 0x293e2bb8579149d) (w 0x25140058911108d 0x24340c087db042a 0x5c5f24847887e 0x251661783bf142a))) (q (q (w 0x2442091c1230bc5 0x14942728d930312 0x36925b9c2eb1886 0x2dcc0218563087e) (w 0x10042678c9c96e7 0x2dcc0218a7d0cb6 0x2bc0144b87887e 0x196c1758b8711b6)) (q (w 0x2e1e5b9835514fa 0x2e365e185bd1b41 0x13c43d680af0052 0xd5421f851d0e8e) (w 0x196c6e58028971f 0xd5463082f9041a 0x2dcc5c78b869753 0x5062dd814096e7))))) (q (q (q (q (w 0x2c845c3cb8b0015 0x1ec46718bd30b76 0x2dcc2bb85790406 0x34941c58b6e9643) (w 0x2dcc5908b6f86aa 0x6246c94b21887e 0x2dce621852509ca 0x2e3e17d8df10015)) (q (w 0x2f462dd81510051 0x17f2423c8471641 0x15dc5e989111256 0xd242f345fd8af2) (w 0x16ec1bd89110cba 0x179a1a4c5770bfa 0x19740ac85e31582 0xcbc26784668bfb))) (q (q (w 0x16ec4d28af317e2 0xbcc6074467887e 0xc6c0b581c29583 0x17cc6de416b83da) (w 0x2f7e6e084f29643 0x10fc278838b1b49 0x19f2604c3490086 0x34243ee89a91642)) (q (w 0x303645a8b21916e 0x317621f8be91b2e 0x2f0c33b8d371819 0x1ef44c74c5d98ba) (w 0x16f45e1498f800a 0x31744c78be90016 0xc341878bd10052 0x2b0417882f50612)))) (q (q (q (w 0x1b3c021843f0c6e 0x94571498f8dae 0xd24423898e95c7 0x310c27d8043093a) (w 0x377a62ecc090a4e 0x177c5a38b2104e2 0x2b46378bc9067e 0x2d1e61784f91bf2)) (q (w 0x17940ad8d9b1641 0x242dd83370342 0x18dc0f68b471c32 0x22d401482f513de) (w 0x10fc62e865b0cba 0x310c27d849d0692 0x302429388470a4a 0x31645904b478086))) (q (q (w 0x27bc31b815b02d6 0x303c6fc81a1116a 0x13e42f28009112e 0x25cc6928cf51712) (w 0x14942938b470716 0x127460484fb1886 0xd244238043087e 0x37d437186d282d7)) (q (w 0x5ac28e84f10716 0x5ae1a48847087e 0x15e43df8467149d 0x19442dc88470086) (w 0x2b040f3434982d6 0x318c2dc8c431c0a 0x318c6fa84678ca2 0x318c59d849d9a4a)))))) (q (q (q (q (q (w 0x5ac423843f0692 0xdec4d98ae48693 0x23745ca8c6301fa 0xd2428e85630e8e) (w 0x29f20b5c43f02d6 0x2bc3d843498ae6 0x324a1bdc4f30e0a 0x1c1632d8bd11256)) (q (w 0x1f1c473823d1069 0x51c18d824f0cfa 0x179403280f5091a 0x325c0d8848b0906) (w 0x363c6258d9303e2 0x1c1417e80af0ed6 0xdec6218525116a 0xd2432d840118de))) (q (q (w 0x10fc1aa8ba916de 0xdee0b585730086 0x15cc5718ac10051 0x263c6214705887e) (w 0x12346fa89cf09f6 0xde40a084831a4a 0x10fc55a8ae30e0a 0x5061bd816b0ae6)) (q (w 0x10fc33d820905b5 0xddc0058e190032 0x80407d8c6f12ce 0x13c4279838b1be6) (w 0xdec0b58573087e 0x82460642018282 0x2c2468aa30cf6 0x28544a280ad090a)))) (q (q (q (w 0x149c27d843f06ee 0x27bc1388d0085b7 0x3254246845f181a 0x13ec16d848b0906) (w 0x196c29280291886 0x10fc0a0865d0ae6 0x804293804302d6 0x2464b42db86f6)) (q (w 0x4047208a1512ce 0x2b450a437b81fa 0xb6c2dd8c6f0e0b 0x804292802906f6) (w 0x10fc0a0865b0cba 0xa20a0c16b0ae6 0x15cc1aa8de11232 0x1272100c6510b72))) (q (q (w 0x318c1008b3b087e 0x5060a0816b0ae6 0x964075868d0fb1 0x26636e809882d7) (w 0xa62100c0431189 0x84c0148191123a 0x17ac2f9885a85b7 0x50402188a70282)) (q (w 0xd5636e8e1c8283 0x2f7a1bdc7db1221 0x33cc48f449d887e 0x1d1e003834d1b5a) (w 0xd441ee8cf309ed 0xb6c0054847887e 0xefc47f88979716 0x15dc0a08747108e))))) (q (q (q (q (w 0x23123a3c2fb0af2 0x2c4005867b0b76 0x81c5bf899b0322 0x10fc31b8aa10e8e) (w 0x6464a182fb0086 0x17a419f81d7071d 0x10fc1a6836b0b76 0x123433587d8871f)) (q (w 0x32dc075846507ae 0x1f2c0b543d784b2 0x2a4c0ba83d71036 0x75c0e782a30626) (w 0x85405889cb1736 0xd444ab8ccf0016 0x5ae65b843f0032 0x5ac1df8c4b112d))) (q (q (w 0x50402186d1071e 0xbec2bc85770ae6 0x17c546416b8322 0x10c0b588c48323) (w 0x2314637867a82d7 0x50410383511b7e 0x29b2189c043087e 0xafc16d82990312)) (q (w 0xbec0b582070626 0x15dc01485790aee 0x31c4462416b8af2 0xb6e154884a8313) (w 0x9844b0898719a6 0xc4e58988b7103a 0x10c2b987cd0132 0xe3e2d5867a8133)))) (q (q (q (w 0xcfa04cc16b0131 0x27f4005416b86d6 0xc4e3e6831287af 0x5642eb85bd0bc5) (w 0xf441e585908bd3 0x19ec10485d68797 0x23140a0843f18de 0x30f23a3c0430132)) (q (w 0x174a168c64b05a2 0x33ac3e4812d0f56 0x179c0ac8b250cfa 0x270c4628cb70f9a) (w 0xf41c6801b05a2 0xd443278469014e 0x36fc02d838f0682 0x10fc04c87470416))) (q (q (w 0xa42b981410086 0x2dca04cc5790aee 0x1a8407540a785f6 0x96433e87c9130e) (w 0xb46637816a81d7 0x17a42f1816101d5 0x32dc3e688c518de 0x27f2075c4fb1626)) (q (w 0xd3400588c518de 0x10c05380ea85f7 0x26429385730282 0x29e2bc85770052) (w 0x22dc40e82810d41 0x2e3c3e68b13196e 0x29c00280070052 0x13ec2bc85730086))))))))) (q (q (q (q (q (q (q (q (w 0x29e04c85270aee 0xb44075c5a70cf5 0x10fc462828198de 0x29c02184e30282) (w 0x10c0a082fb0132 0xbfc6398cd885a3 0x82c02d80471622 0x15cc21f82d1000a)) (q (w 0xa4053809909ca 0x10c47185790aee 0x22d42bc85770052 0xb6c40e40998086) (w 0x101c0c440a7916e 0x64467887491a66 0x2a427887ad0086 0x62621f809909e6))) (q (q (w 0x6460c48527116d 0x261c350868d1159 0x2074130867d0f92 0x10c52c87cd0322) (w 0x32dc27d80990282 0x10c46281890a4e 0x62402188b48313 0x29f432d836c8313)) (q (w 0x10fc33d85bd0b76 0x2640c488c5040e 0xebc00541898086 0xb46130881c8323) (w 0x1a8445b42db8cfa 0x31c217dccb7130e 0x241df8e19080e 0x101c19b8a1486db)))) (q (q (q (w 0xd5604c8354871f 0x62404c8a590625 0x2314021814106aa 0xc4e02188b50086) (w 0x197c1b581ed1855 0x89c0c8800b0636 0x31bc33d8209044a 0x36fc6fa8a8d1562)) (q (w 0x26421f84f109e6 0x6460c483130282 0x2bc40058d970f79 0xbd4186830917a2) (w 0x2b0421f86cf0dae 0x13e40568280844b 0x2c9418c8dcc844f 0x1f24040867d020e))) (q (q (w 0xdb417d8e410342 0xbd4369822709d2 0x89432d8029058e 0x64427d8c430a4a) (w 0x10fc5608a590f9a 0x2c4c18981410132 0x10c1aa86370312 0xa20c8c043118a)) (q (w 0x28544a2824d01fa 0x2b0432d85bb0bba 0x8040d0ce03087e 0x10fc0c882050cf6) (w 0x64618981890132 0x3164186820b045d 0x34cc3a486cf171a 0x58a112c4f11a72))))) (q (q (q (q (w 0x299c0028c451a06 0x13e40a08be90052 0x31bc0754227887e 0x10fc27c8227015a) (w 0x291c0b68162815b 0x1b5c6228ce90736 0x34cc3a4836d071e 0x117405683ff09d2)) (q (w 0xd3421f82250a52 0x5041a88ac119ba 0x8140d0867a815b 0xc4c462843f015a) (w 0x10c0c880990312 0x50204cc043116a 0x167a056c0991b4e 0x2b43a4841f0dc6))) (q (q (w 0x14742b184c309e2 0x2660a0843f0132 0x48c00540ad86f6 0x24345f880390776) (w 0x19442dc843f151a 0x2b610080ad0132 0x19643df85b90401 0x15e405680290132)) (q (w 0x3ae24e80ad8aee 0x3ac6df85830015 0x2b404c843f172a 0x264233820081d7) (w 0x30f2056c0ad01d6 0xf5c48840eb8172 0xd3446285b90ca2 0x10c0a08099015a)))) (q (q (q (w 0x237466889e28247 0x10fc2338c630b72 0x48c0c4c8c50132 0xe342f041238086) (w 0x24343df803908d2 0x19640a0843f0b72 0x23142bb85790052 0x26409180ad0086)) (q (w 0x78a01cc0430312 0x13e2021c1751502 0x56c6224099871e 0x202c52a8824815b) (w 0x261c473823b1072 0x48e54487c90f8e 0x217a0a0c5fd13dd 0xe1c34441898be6))) (q (q (w 0xe4438419190be 0x37bc17f8c7a8343 0x2b2c1ad835f0f0e 0x19742d785f51006) (w 0xe4456884b0d36 0x8060d085730a8e 0x2a42112c5af1415 0x226c45b850d0322)) (q (w 0x1f1c4d887c912aa 0x64646087cf0f4a 0x6442eb87730bcd 0x26c41af835b1636) (w 0x230417985470f8e 0xe45b6865d0ae6 0x10c12c41918342 0x75c0e78c6711b6)))))) (q (q (q (q (q (w 0x175c4e582150162 0x29e412787b10282 0x15e42bb85730322 0x22d40d082f30cba) (w 0xe241008a888283 0x179c5e981610b56 0x1f1c4d8835f06b6 0x15e42bb85470f92)) (q (w 0x10ac5b68b130cba 0x7ac0ac80428323 0x29e4127820108a6 0x15cc46082f30322) (w 0x6840a080390cba 0x23142b98881116a 0x4c3708b6a8087 0x2f4a021c0390086))) (q (q (w 0x1f1c4d8835f06b6 0x23042bc85770a8e 0x10c2dc80390ae6 0x1d7459241418342) (w 0x15cc46081410cfa 0x30c02185b90072 0x220402185b90cb2 0x112061c8b50ae6)) (q (w 0x10c3ed80c30ae6 0x21430040458072 0x25544d887a5143e 0x14343e487c70f9e) (w 0x15e42bb89e2810b 0x30e01c80130b72 0x2d020a0c5b90eb9 0x11400980c30dc2)))) (q (q (q (w 0x10e48880390086 0x11634d85af14fd 0x2b02061c3ff1409 0x153c03841918086) (w 0x73e0c888c480e3 0x80634881fb0b91 0x345424283691289 0x111401c848d0952)) (q (w 0x8ee27d8456844f 0x93645b850d05f5 0xa06242837109a1 0xe40e781910025) (w 0x73e0c488b48323 0xc4e2de81551781 0xc6636989b903cd 0xd560c880430dba))) (q (q (w 0x23121afc1f3085d 0x6cc0cd435586aa 0xdee36e86ac86db 0xe1e05782fd0535) (w 0x22da1c6c5bd0f71 0x57c549438f86aa 0x83405783870cc2 0x9541af439b85e2)) (q (w 0x16bc10d8bec86bf 0x26a44fb867d103a 0x1a3435087dd0efa 0x32dc44d88ad0a1a) (w 0xe1c014421b9102 0x196c10d82b5040e 0xd54460819114fa 0xe3c0d080430072))))) (q (q (q (q (w 0x32dc2d78bec8437 0x212c0fd8387915a 0x2c4c41a88811136 0xe3c0d083550436) (w 0xe6e1cd80288437 0x1f221c3c1f5070d 0x31ec4018797049a 0x226c4258387103a)) (q (w 0x196c1cd8b131102 0x86c17889e91c06 0x64402181a1071e 0x68645a88c506aa) (w 0xee42738e050d99 0x16e417e86cf0052 0x6444628c630ca2 0x384a10dc0430342))) (q (q (w 0x1944462424d8086 0x58a126c1a1049a 0x79c63142fd8242 0x23140d081910086) (w 0x16e47008ae683cf 0x79c1dc8657004a 0x10c0d0821b049a 0x10c1bd41a1918a)) (q (w 0x245f3833a83cf 0xa40578a1509e6 0x11142008ccd0072 0x79c0d080430322) (w 0x10c36e86d283cf 0x3f404c894c8437 0x24ea126c4450202 0x2c9411a831b02d2)))) (q (q (q (w 0x1f2433e82db049e 0x151417d80d901ae 0x251427983af09f6 0x259c63780f501f6) (w 0x6241b880771862 0x93410d80391626 0x89c0c884450052 0x90c0f380430342)) (q (w 0x93455a86630342 0x10c0d081910052 0x26dc268848480ef 0x318c32885b90202) (w 0x68422280290072 0x1de03b80430322 0x79e5f38e3118f9 0x17c203bc0771189))) (q (q (w 0x86e46280770dba 0x1cb2113c3791189 0x90e0d0807705d6 0x1dc0d0840f0691) (w 0x90c2e1807c849b 0x9344a68077004a 0xe407281a1088a 0x231203ec21b00ee)) (q (w 0x68403e82f90e5a 0x89c0d0407d80ee 0x342441040e580ee 0x1f24091898704c2) (w 0x13cc27d822f05b6 0x943938c2d1402 0xc2418682d50436 0x12344a68065156a))))))) (q (q (q (q (q (q (w 0x1b3c07284450906 0x68403e80431866 0x1dc6198e0300ee 0x1de03e80430342) (w 0x22d203ec0af1429 0x94c097407780ee 0x24542d7878281cb 0x6864dc80288247)) (q (w 0xe400981910086 0x10e03b86e100ee 0x2e5a0c8c15b13dd 0x16bc5f5421b9a0e) (w 0x2a7c021422783f6 0x1de371804380ee 0x230c121c65d0d9d 0x22d4021856300ee))) (q (q (w 0xb6e17c86d2849b 0xa217cc5eb1061 0x936021824d184a 0x1dc12685f11189) (w 0x6ec0e0832080ef 0x17c412180d0849b 0x158c36f80390026 0x1c201cc0770086)) (q (w 0x3322021ca990cd2 0x1c601c857108f6 0x41a03bc1470bcd 0x6a068c6c90d96) (w 0x8bc3b2805d037e 0x2cbc00d4243840e 0x13f444942fb98b2 0x2c54440433b8066)))) (q (q (q (w 0x5ea1a4c88f1136 0x21e21aac15903d6 0x115a1bdc42d0856 0x180219dc37b0676) (w 0xfa429f4387945e 0x160401c8586871f 0x1b7417a831e8737 0x19dc33c833e87af)) (q (w 0x5e40f6814287ff 0x166465c440182f6 0x107e081839a880f 0x2032217cbc3077d) (w 0x210441288450c5a 0x16e450b446790a2 0x2d64255885888f7 0x227c27e88748953))) (q (q (w 0x21ca019c0331126 0x126c58a44d19462 0x356c24344e380da 0x327401a8007125e) (w 0x297a273c43d08d6 0x15160128103139a 0x12ec21e8721125d 0x158e69b801a8a9f)) (q (w 0x15ce34986951119 0x15de47f88fd0535 0x25ea2a2c5451859 0x12ec4d645798dce) (w 0x55e0ab8bae8b03 0x209a2d3c37b1555 0x218a2e1c7f10bee 0xdec43345c9868e))))) (q (q (q (q (w 0x275c01c837b8b4e 0x21ec215886a8b4f 0xdce1b989b68baf 0x20e22eec5f710b1) (w 0x55404b45e99b06 0x19d4225844d0016 0x11f4204841e8bd7 0x17c662d84f309ee)) (q (w 0x17f63dc80351369 0x21ec442850110f1 0x18b61048cac8c03 0x19ca2eec5dd0ff9) (w 0x542a1464b8546 0x165626285948cb3 0x152441d80391059 0xe444746898a9a))) (q (q (w 0xaf613882bc8d1b 0x115a34dcc5108d1 0x10b427e867d0116 0x30a42f2408b8966) (w 0x256c6448a168d93 0x8435f46cb840a 0x57c2fe40218d2a 0x814139873d12d2)) (q (w 0x12040818bd28d9b 0x172403988928903 0x21dc28688be8b93 0x11440ef851a8daf) (w 0xcd41998af30bca 0x29e219ac37106ae 0xf945434387870e 0x190c2f3472188d6)))) (q (q (q (w 0x92e178824a8e5b 0x1554538474784da 0x10b44ac47659646 0x237c35b477389fa) (w 0xf2e1e584548f2f 0x5245ea8b770051 0x1dec54547b18dc2 0x1ef65968b048ef7)) (q (w 0x1efe25d837114b2 0x81c1608c4d16fd 0x35c08e8b4a8f97 0x6dc54a801b0436) (w 0x1acc1f482070862 0x2d2a10dc2c10d62 0x30fa218c01501ae 0xfbc00d8757006e))) (q (q (w 0xfa410380050862 0x10c616086b10d66 0xe43e6c52700f5 0xb0435984310436) (w 0x11a41f3865e8437 0x1b9c10d443188ca 0x1f6e134822e8437 0x11923fec54b111d)) (q (w 0x128433e481b87ce 0x211e24c85929063 0x218e35f81cb0d85 0xa244bc9f50c45) (w 0x2b617f8301015a 0x20aa20bc863082d 0x13da453c84103f6 0x2c02460cbf11942)))))) (q (q (q (q (q (w 0x128452b48c392ba 0xdc4565802891bb 0x251a2bdc57b0afa 0xba4190457d8dc2) (w 0x28c27b48e39896 0x246667f89e29223 0x247e06d80fd0635 0x194c0b48bbd0222)) (q (w 0xd3419783230bca 0x82c0058b5508da 0x8d46ff82430cf2 0x2ce43198a9513ce) (w 0x9c461a85b911be 0x9c461a86408647 0x350409d800a9257 0x250e33c84430882))) (q (q (w 0x24aa4a2c3e708d9 0x250c3ae83231872 0x440bc43238b72 0x1c8c19f816b0bbe) (w 0x16e43ae867907ba 0x6c00889de82f3 0x17822efc3e7069a 0xdac0b587238c16)) (q (w 0x6c0f6817d0022 0x9c400585df02f2 0x19e402e805b0b72 0x5e619182290412) (w 0x15542198abd1601 0x224441b884d1106 0x1ba408a4323917a 0x9467f831b063a)))) (q (q (q (w 0x1ba464b8da4822b 0x19dc00589c9067e 0x213610582090cf2 0x177a4a1cd3d1171) (w 0xf9c550863b037e 0xe41e045df84e2 0x5ac2f08bc30cca 0x5d4008815906d6)) (q (w 0xf0631d81ed02fa 0xf741f4816b1099 0xf02426c6790cee 0x177c426863b037e) (w 0x2c33c827112c6 0x5e410582090cee 0xf040bc86368783 0x2ca462c856282f3))) (q (q (w 0x8fc44343c184e2 0x624191423f9076 0x177e6418c7a8ac7 0x21361388d4312ed) (w 0x18da4a6cbf10ac5 0x5e40058441121a 0x16c221846c92af 0x18dc30685e292c3)) (q (w 0x55409d85bd0256 0xf9c1f4896112ae 0xc7a4abc1790782 0x44e37481130ec2) (w 0x36943b0c6e712ed 0x325c1aa80290226 0x5ac19f801106ea 0x4ec00585bb0882))))) (q (q (q (q (w 0x25844ab82cb045a 0xf9c1ee83e307d2 0x44e13881790782 0x18414f803b1299) (w 0xa1c16589e711e6 0x81c073856282f3 0x66c01481790cf2 0x9c40088c0106aa)) (q (w 0xdd62ef8761050e 0x2cd42cc87e91285 0xa4577829f01ce 0x101c11f4599850e) (w 0x2cd419181e305aa 0x13dc66b819f0bb6 0xec2cc87570cf6 0x18409d816d02e6))) (q (q (w 0x34344f3822d11e6 0xe741ca835b06d6 0xb2c13885df06ea 0x133436e82870d52) (w 0xf9c00c80170dd2 0x1d8431983e307ba 0x5cc1ce419f8226 0xd4647811502f2)) (q (w 0x8b447980610eae 0x1b74165827113ce 0x44c3b084cd0d52 0xf741f380170dd2) (w 0x18cc189819b07c6 0x9e00c819f004e 0x19dc33c89911a19 0xf9c1ee819f004e)))) (q (q (q (w 0x2a8471a863a804f 0x96c0368386822b 0x5e641d888710ee 0xb2c08982710229) (w 0xe742b14115804e 0x56c0b68425053e 0x17842f286530c1a 0x241c00583330672)) (q (w 0x9c4116867b0276 0x133436e82870596 0x9c37481130ec2 0x237c02b80c90b72) (w 0x26943cf4027822a 0x1a20cfc5b90052 0x8fe3f481e38f12 0x67c08382d50d86))) (q (q (w 0x2cd41918179166e 0x2c04087410afe 0x82410382050452 0x15c06780270cf2) (w 0x1aa437482710192 0x1d7446f86dd050e 0x44c3b081150b72 0xd6c32185b4804f)) (q (w 0x5e42f285e3166e 0xc6c59a832302d2 0x44406d80fd0146 0x81c105800b033e) (w 0x8d41178dff0f6e 0x16e446f875d004e 0x44c1388287022a 0x1ba436e87610596)))))))) (q (q (q (q (q (q (w 0x5a448f40278d52 0x325c0cf85e50222 0x37fc103820b0016 0xb2c1388235045e) (w 0x4562dc875d11be 0x223a199c1051505 0x1df44388459085a 0x1fa43f588b88673)) (q (w 0x5bc582848d0672 0xd041ac83330636 0x94321860b067e 0x1d040cf85e10bca) (w 0x814114800b192e 0x9c433c8209040e 0x1ba436e82cb0226 0x1242dc875d0c66))) (q (q (w 0x1aa408a80cf00ae 0x111c005416f91be 0x8b433d813b0453 0x237c08a805702de) (w 0x1aa416582710b72 0x279c5508060822b 0x5be13886790892 0x226a140c2810915)) (q (w 0x22e438888f0116 0x224443984a7144d 0x1e94045889d09a2 0x1fa43f6877d1352) (w 0x323c14085471286 0x1d5c1cb8d2d17e2 0x12447981bf0b76 0x44c4f3822d0cf6)))) (q (q (q (w 0x1aa437486dd0ec2 0x22e165827115e2 0x3324012818b0f21 0x8141058d0d192e) (w 0x5bc578808b0cee 0x44c1388027022a 0x20d2013c6dd0596 0x45633e808b84b6)) (q (w 0x6fc00d83e91391 0x82c4f3822d00ae 0x9c165827100af 0x17940b4832482df) (w 0xbec33b8c9701a6 0x31d411a822f1bfe 0x44c13889c907d2 0x5be0b780270596))) (q (q (w 0x9c0898c751391 0xa1c20381788667 0xf5c1ad8b350646 0xb545bc819f0bca) (w 0xc7c55081eb02d2 0x14d417d80d3064a 0x272400583e91a26 0x37fc3db8677040e)) (q (w 0xccc61a8235045e 0xa1c01382cb04e2 0x5be3b0811302de 0xc7c0b484390bc5) (w 0x3dc48c4179864a 0x178c5e086648647 0xc740f581690667 0x5ba0bcc1790646))))) (q (q (q (q (w 0xb2c138802700ae 0x17847088cc8804f 0xba40144057992e 0xc8e174829882df) (w 0x307456685071421 0xce645b888f10e2 0x22121acc7d50d45 0x221a1bac8870ce6)) (q (w 0xe5623887851602 0x190c1ba86730ee1 0x20fc1ca835b0bc2 0x1f743eb8789129e) (w 0x2b721bac37b06b2 0x227c41c8d27178e 0xdd443a88bf110a 0x3084019837b166a))) (q (q (w 0xd642e4887486eb 0x1fa43f3877d130e 0xe765158870872b 0x209c1ce842d1051) (w 0x1df44258b01105a 0xe5445b83590fba 0x22da1cac8b90066 0x11543be87dd06b2)) (q (w 0xd664478347085a 0xe7642c854b10c9 0xd644f8854b10d5 0x13041ca888f073a) (w 0x1b84019837508de 0x9c4343848d0dd6 0xc2463d82b50546 0x38cc483435992ee)))) (q (q (q (w 0xd646af867b089a 0x316405c82b507ba 0x44c13886250592 0x24aa164c5b9004e) (w 0xeec07383e918ea 0x298433d800b033e 0x9c089807b120e 0x25dc37081410b72)) (q (w 0x82c0da80608283 0x8b40df8640833f 0x44c138892b033e 0x29820cfc2c9004e) (w 0x16e45a580610076 0x6d600c801715ee 0xcfc0b583770995 0x6d433c820b0016))) (q (q (w 0x16e4089819f07ce 0x9c434389770dd6 0x1c8a0cfc2c915ee 0x67c2dc83dd182e) (w 0x5061648af70282 0x12d443984ab10c1 0x6d61438371033f 0x16e4328889715c9)) (q (w 0xcfe33c8b628593 0xfc21acc18b17a5 0x21c44478835085a 0x76c150884b1172) (w 0x1044632802913aa 0x2e4c0b881db9656 0xf403c820b0a8e 0x3c1ac85b90b56)))))) (q (q (q (q (q (w 0x120c243810306ae 0x6d4143819f091a 0x5b40ed4171800e 0x16ac2dc800f02e2) (w 0x82c2a3835906ae 0x40c003803d00f2 0xa1c0cf8483090e 0x34a201ec48d036a)) (q (w 0x31bc1ac416d9bce 0x120c081855f007a 0xa1c0da848d090e 0x554007403d82da) (w 0x2c33a83570bca 0x21c20b8c449088e 0x5c401e41db895a 0x123414381b5033e))) (q (q (w 0x1742998468807b 0x121c240848282e3 0x6d62418567033f 0x178a143c5bb06ee) (w 0x5762de815d163a 0x376a1abc4a11101 0x27045664375832e 0x2e545f043959816)) (q (w 0xf5e15d8298873b 0x1c1c27d8d311931 0x101e009886d1116 0x301202cc0590015) (w 0x1b9c1e644258a96 0x13bc29e43cd9896 0x244c56e4439907a 0x116640b887b0eea)))) (q (q (q (w 0x217a240caa10d61 0x1d6456c44a19516 0x1df43ee8a9b14ee 0x1dec3ff88b70942) (w 0x1ff460d84a3111e 0x34c441e827b10be 0x12b613b8a3b0872 0xac225ac8c918b5)) (q (w 0xbdc55644cd8b5a 0x11d42a48a6485ef 0x1124114447588e2 0x188c1ee83bc8453) (w 0x194c57444498c3a 0x1874205862089a3 0x2cca29ec6750a67 0xa7a2b1c1fb0f06))) (q (q (w 0x16f404b4599840e 0x15bc01440978012 0xc940e981ee8adf 0x1bac4bb41d3863e) (w 0x16d6208839a83df 0x172636986d11c1e 0x15b42b745db8db2 0x12240128c368adb)) (q (w 0x12263de8b050906 0x2d342a680391045 0x2a14014456f9026 0x1202391cbd517ae) (w 0xe3c358448185a6 0x1ba435a438f8d66 0x1b242f046b58596 0x1d062da86d08d93))))) (q (q (q (q (w 0x67a3b8c6e1176d 0x13041b8835d0822 0x212434e888c8eeb 0x16bc0ff477b9086) (w 0x1d603a800a8f07 0x20a203bc35b00ed 0x202c41788330f06 0x11c005478384da)) (q (w 0x8962198224808f 0x1e1642b842d10a5 0x1ce23cfc2d90ac5 0xe8c624473983ea) (w 0x82c64b86c88747 0x2cc46c547b7840a 0x199401287908f7b 0x55449d47918f7a))) (q (q (w 0x1f5634c88928f7b 0x1ff633c8675142d 0x1fda3ffc1f312b1 0x11e434345f78bee) (w 0x2f8c23cc2291586 0x11e23fbc9ef04ee 0x128c722447984ee 0x22cc34c88949047)) (q (w 0xfa41e645738ae6 0x1b645e68a0905d6 0x2c343ea88b0879b 0xf363bd8573079a) (w 0x1acc47f88070589 0xb1601c87cd107a 0x2bf42c38c070cc1 0x2c410a87ad0f32)))) (w 0x58c43f0072 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1144037462735388731),(6,1711436586065240109),(9,136904634491092),(15,990910129817362633),(16,8458710629299623772347559611744277),(19,1139541013356257449),(21,139104932946139),(22,218259165700130),(23,4259959620605676836575634327325539451248533532),(25,1135030266031145053),(28,2089179),(30,1117019715409453145),(31,15167840403),(32,4685914397519326462002),(33,945889557857517473087799877663),(34,264947581410851137839155339314),(35,63475763668198435427893396),(37,1387141674337476627),(38,9445872513348911407290),(40,11363757330148387864605),(43,5152311465089714825106787933634706),(44,959373384130732181),(51,12618144956902162472982),(52,12618716983882350756022),(53,11437553313642615029791),(55,69953097987194788570336865873599848498),(56,70730683861153986564006103),(57,12544200351321898524740),(58,873798943896756375),(59,130857386434599),(61,1144051209248342203),(62,579423041849166354041236054175),(66,933444573017588651120168460373),(67,15385134055458284953650),(68,11437553315291949621270),(69,12214804537),(70,216059739791394),(71,14020088499305101877301),(72,8117526774614708166811),(73,12080865429),(75,1040449175089889443),(76,8634076146023964139674),(77,1747441190875791432),(78,14351828114618972332050),(83,138550948823101),(86,9408879919619531792553),(88,4746638510891091446163131797356691),(89,67103463608385938268831900),(91,140754468823253),(92,15906611389),(94,470971068452286386016636526280717447315474),(97,8265096219756802392200),(99,1153025970560802971),(104,77682892826165798889537686),(111,29017651170518961221894172),(113,1720444884831445023),(114,309521885453314470694936264724),(115,990912328639266975),(117,8744752085973725454484),(119,945879886451073128450752921631),(135,309514329740872988889262284853),(137,1067480119575486633),(138,206720400826456),(140,130857387614403),(143,9187424405246566531220),(145,302089711561410276489335070770),(147,103915862737067),(151,309521885453314471244692078612),(153,93089501971846011145265193),(154,1873567272162672734),(160,9187546031027163406505),(162,8302034752697192235180),(164,140754603040943),(165,1121517267924459716),(166,6288116494234483464275679225823288),(167,31132976175410885589000222),(168,69823804997469932564807875),(169,1139547607674609832),(171,1148518522240229545),(174,1040429382202851491),(178,69520023853916902279889046),(179,126456052408487),(181,69823804956933137469309123),(182,136354475966553),(183,113262516986030),(184,8302007727800892956829),(188,348491351462563001529346640543915883962533),(192,129206710657187),(193,4095654622004349616158),(195,52178243294709244542988366859307597850),(196,1638521),(197,127008761438415),(198,71335294173751263377039523),(200,127007016280231),(201,1058459173606678686),(204,589330793994077818007768629410),(207,69823804983961882663174342),(208,9445881510652762505374),(210,1342130966160039973),(211,129206710624419),(215,140754200207561),(218,69823805024494829400899782),(222,75264155684709944675344553),(227,93696436884974090198638642),(228,11437481256048577101871),(230,1008923978503880793),(231,2031816),(232,127008761061551),(233,9445579743635849937056),(236,1148554809949610209),(237,14228070489),(238,1062978719441445059),(241,15533302547528459911350),(242,124259512279187),(243,623992812456870778963452518586),(244,93701122929993593387991102),(247,16711950517),(251,1387139475112747028),(254,8539877404404399314884249531334711),(255,302086991847296073690285252658),(256,1032479775090467379492092862519),(257,128657827389637),(267,878304194133917875),(269,139104932552885),(270,9445854480802284789813),(272,127006143865001),(273,11363577188362316300324),(274,32342234072453138260385847),(275,309521886043821970579039674423),(276,14430134434),(284,128654940856372),(285,12544781314024360525844),(287,14131349997926533988534),(288,11437553315291882373142),(289,71636714043979869497786549),(293,1148519072331514006),(294,1153051809486839968),(296,9150395774467387613225),(300,819754099503210553),(303,1135009372759720028),(318,945892580172179104599559045199),(320,614088083216772623535689056406),(321,13909268418326325510214),(322,11585118262331840045098),(323,8523409190731657134275),(324,5152356031837749672028860289810558),(338,106390084249006641569701961),(339,309514329740872988887852949536),(341,1711437685778243629),(342,1711436584387567645),(344,302086991736597595949030137911),(350,102816485318825),(351,112162871140533),(354,1153060609539662011),(356,77077692010589831262847148),(360,12080586809),(363,9187469458837173862555),(365,1153061707239088311),(366,1720444883153936415),(368,56221692002956122870136852),(369,123157987205278),(379,8670811988391068295322),(380,126456051998774),(381,7527100343922078220436),(382,819750801170038951),(385,1544782505105088565),(389,75264155680204696317477071),(393,127007485927587),(396,1153061707843354798),(401,846779546229620895),(405,136903493345448),(406,8265114234705067671688),(409,9371999958766017953958),(410,571996308197160840218606608520),(412,623987674079257872002254864404),(413,56497301542742076772539275214978719764),(414,38884604655603609938157180556336840866),(415,954879131828789412),(417,67103537305263849730162838),(420,12618581872594993741846),(421,68312057364085944201273480),(426,1040432680737775752),(427,14362288217),(428,1040455773703422110),(430,9187519002281500098761),(431,36876702051712625482850357),(433,31133049908326391303356434),(434,968380583385489559),(435,4259907893365913860200269024761600356676862018),(438,1053937981793280162),(441,75264413961639477523325096),(442,1058449279075770522),(445,119861130461267),(449,963870937585008791),(451,4464535452037144838166),(452,1878068121400131634),(453,13624737989),(454,69823841733316148160954516),(455,77380587516763741741351068),(456,1884328),(458,38388006945221697126178836),(459,130307833028780),(461,1008928926440472734),(462,8670969634721742938274),(465,32342123319908009335046172),(466,1058466323385409690),(480,959378882964111529),(482,115758226319839991545126997),(485,7140250009032021575736528674111565),(486,136904902918267),(491,1139515171880190122),(503,1153060608599883932),(504,4685914399168258334775),(505,1720444884831838287),(507,9445872498505571590354),(510,1720444884831821886),(511,909835989534924979),(512,6789212559977915629704),(515,5050889507807305304361466407084085),(523,34897276695314462619750924843702179471712300924958),(524,240184851247231833134426472476),(525,1022421581300048022),(527,1008928926440472727),(530,38388006954238242833793115),(535,8634116682268498550978),(536,71636972352453842398707867),(538,8519572712787620338563160908308524),(540,9187487476534151176361),(541,3137883),(548,71939757254718455763452074),(552,8523409194030192017609),(553,2031784),(556,4543789643959992398631254421553207),(563,42207532655816855519051215408051208230),(570,846816880043420845699504947270),(572,1121523315238396073),(573,9187537021625664159913),(575,14967005335),(576,1153060608532717725),(580,67707815860243510402138248),(584,1153060607929000124),(590,8191345281055881461940),(592,12544686743380457906261),(596,1008922878186037333),(598,338958460198379695139246196476258154094644),(602,8523287575947384266902),(614,302088502893872114235498520631),(616,8671010170416655884454),(617,14020363234275937181756),(619,16980467937),(625,1540284404982276151),(627,616563660768709048951132160180),(629,9445854485206171025608),(630,70729318639943150436868250),(631,16980582569),(639,628943363761993171978040287433),(641,1013430876867567764),(647,12986944728738332057629),(648,1711437685778554957),(651,130306356609221),(652,1139534415213011092),(653,123710025162926),(665,1062978719843999914),(666,139103322218668),(670,1062978718837366954),(672,136904634458296),(674,5050889508714959228579277161291925),(679,75264118741675603815604374),(683,1720444883556851791),(684,124826276897692723404488783),(686,29017724957496355705962526),(689,302086991293758629194781614118),(694,140202833862830),(695,963869282814124084),(699,9334971342286396809370),(700,139104932782293),(701,77077802691065819533222057),(702,17114800311),(703,1144037465621479638),(704,136903627808937),(705,129206710608035),(709,140754200305865),(710,16711950537),(711,139654889168955),(714,1121520016971964564),(716,846779546430947482),(723,117661972283475),(730,1076483471210889374),(731,139104932864216),(737,109963377967158),(739,11363640236558076231700),(740,77380661348782630728548542),(742,1535794549719973938),(743,1039908020416364322709259640882),(744,2474696634492708073595776679690260),(747,1008923978503028819),(749,631425893781167082972886253758),(750,123158725460064),(751,1040444775902650537),(756,9298167936026592124982),(757,8523382168034112766121),(759,16913375389),(760,314458129881501514017148109060982212731034),(763,116559507521609),(766,64079857656643871738970263),(767,206716306989109),(768,9298167939327274491990),(769,1630371791967707210),(771,115759148729109518068826154),(787,139104932577467),(788,1148549312391143598),(789,940872817863847750216039440414),(790,127007687352483),(792,8633913994991197044797),(795,16913375466),(796,1071985919098437741),(798,1067481769380061356),(799,1067481769648562348),(802,9371999958214516793416),(805,6973441285741746045020),(807,8634067138824910708890),(812,9298167940976811278509),(815,112161730027669),(816,70729171052474814881349786),(825,4686036005155095937084),(836,819708464871432246),(838,2089050),(845,990910679572709462),(851,15385147574504645165116),(854,140754602934459),(858,1139540463198109877),(868,8523413684433464918178),(869,9187518998431061680297),(870,75264155621640306827894952),(874,103915929796773),(875,9372081013107238641757),(877,129207314702514),(887,115461086585174478713471070),(888,579425456306221821583440986204),(889,544982288182976562),(890,98966516719765),(891,936859236700815528),(892,220457182003228),(893,932356736383549611),(894,36573400640615597048528916),(895,3088737),(896,1387155418501275701),(897,16711950549),(898,579423041849166354041235824787),(899,38386789383549439405645877),(900,213310356422684),(901,3416427),(902,217708402933788),(903,15385134056557192298533),(904,222656205258780),(905,1860053722890649650),(906,213860246470686),(907,3449141),(908,217708537167902),(909,1896082519909613618),(910,4686036005155968368732),(911,136904298897591),(912,75263602232841540619313300),(913,1153061708111732919),(914,9187518980837935972488),(915,12215083159),(916,13020618931),(917,140202833797303),(918,127006881923183),(920,1866199586675567109017255218135060),(921,37782289566742077260628021),(922,3219755),(924,15790962420131488555061),(925,1544801748974714930),(926,1121500773102297254),(927,3416373),(928,77380661303742785492861086),(929,1878068120326152227),(930,71032693923599713257980084),(931,1148554806459416726),(932,128656686538949),(934,3449143),(935,8781708649257691013290),(936,3547447),(937,3383611),(938,3416379),(939,71637488735172821102379162),(940,4021732515179359797276),(942,1058472921193111721),(943,2877975834164675854366),(944,16980582581),(945,7859159753297432559763),(946,38387896273764454123626518),(947,3252551),(948,1153044112771252383),(949,855786745484386458),(950,8744603470484557111450),(951,3219787),(952,140204444598459),(953,29319808815912930834268196),(954,75264450855133672457781449),(955,136903762043048),(957,128657491705979),(958,3449173),(959,1121526613773295805),(960,15827702778744751554580),(961,338960121915916112112895256092168201617458),(962,981901280421765192),(964,3449175),(965,3383643),(967,3416411),(968,628945781908811829962524246190),(970,623992510225384346253496123412),(971,1139539913106489500),(972,990912328840634522),(973,855786745685754026),(974,102816686710948),(975,314473645831916002070074155046),(978,3514721),(979,1071985919098699949),(980,633901768251297062542738120757),(981,3416421),(983,314474553374957062115029606456),(984,140204444573911),(985,4686036005156035461182),(986,6937153597319948578877451872649270),(987,69823804979439589257445538),(988,6789217068525479542932),(989,8080628783416612413621),(990,8523413693780588830883),(991,75264155675697248265117832),(992,136904298930279),(993,9298230999068712730826),(994,7822320315492702863515),(997,76472601713314080195051666),(1000,1071985917353828522),(1001,9298230999067840258243),(1004,37783433413506081285963832),(1005,9187325326054764462228),(1008,114855996598637757629038689),(1009,314474552489414261887409307668),(1010,124259109609619),(1013,1720477324451766382),(1017,9371954905724629713064),(1018,1531277205727518773),(1019,136903627792584),(1021,136904298922165),(1022,1121523314969731241),(1023,240188176051530728291533496356),(1024,128656283598954),(1028,139649252048969),(1036,126455917600820),(1037,8744747601617900683469),(1041,302088503004570591976753799218),(1048,206716306907192),(1054,136903896236219),(1055,103371053738379729923981370),(1059,106389936675054052161806368),(1062,9187329828554074783880),(1070,107214598815895),(1073,1720444884831944751),(1076,56494157432493618276235927470316158996),(1079,41875428505733927440540375657554313286),(1092,16711950505),(1105,11437819095290332250150),(1107,963872587053187123),(1108,8117553799512148492474),(1109,855786745887121574),(1120,8117553796212875223189),(1121,38387859308217061452742711),(1122,2031846),(1123,6789217068525546659988),(1125,8523413693780588945577),(1126,1040455772025462947),(1127,1071986469458452675),(1128,1004406083547381919),(1129,215509513912350),(1130,1062978720179380399),(1131,945879886451073128450752921647),(1132,1720444884026351671),(1133,104466155479194),(1134,12618117933655399260215),(1135,139104127639708),(1136,1148557009912447166),(1137,9445651802879423676575),(1138,1148557009912447198),(1139,3383607),(1140,3088695),(1141,2804202360970796040210),(1142,581897108391433735659549286578),(1143,1062978719374139562),(1144,216059135492124),(1145,14228349077),(1146,1148549312391004318),(1147,140203773485214),(1148,8670969634171584471212),(1149,8781708649255677542556),(1150,13020651699),(1151,139101912670395),(1152,1139541013624758459),(1153,139103053766828),(1154,5111746643766348564519088959619178),(1155,14698569890),(1156,8670960626971926872218),(1157,100617059377302),(1158,129208120131762),(1159,8671010170415783207082),(1160,8117553796212875059357),(1162,11437373172956122243122),(1163,972894631594852509),(1165,139103322210492),(1166,140201558532283),(1168,140754468577483),(1169,70730351788228313896706202),(1170,130305752391836),(1171,16040845503),(1172,13422469189),(1174,338959623496014708693858780314708812742802),(1175,1121518367436087446),(1176,11363757331797856657444),(1177,140754468831413),(1178,140204713017525),(1179,1121496924677259414),(1180,968391031363518614),(1182,3137879),(1183,1040449725718405270),(1184,140754200232119),(1186,8744747599968431874196),(1187,17181909175),(1188,16980582583),(1189,127007687401635),(1191,3383679),(1192,3137913),(1193,136903694655657),(1194,3416405),(1197,1040432131384615062),(1198,210564597612600),(1199,16980213949),(1201,16980582584),(1202,36573252922531324474212374),(1204,104465887043734),(1205,69124237313667704336075293944535506994),(1206,1720444883154198590),(1207,140204444491992),(1208,140200283381914),(1210,140754200223945),(1211,17181909173),(1212,17114800309),(1213,140754200223957),(1214,136903694672053),(1215,1153058408234655928),(1216,136903627808952),(1217,139104932864215),(1218,16711950551),(1219,3416445),(1220,17181909161),(1221,17114800297),(1222,8117540287063797637315),(1225,1121500773102297238),(1226,12618608884295005823058),(1227,140754199961781),(1228,102816686727318),(1230,8781690615065019236521),(1231,136903493492920),(1232,1720444884026613847),(1233,855787295844245658),(1234,1040455772361220254),(1235,136355146301539),(1236,3449209),(1237,8117540287063797637321),(1238,16711876777),(1239,140754200232117),(1240,3383639),(1243,1071983720075550921),(1245,9408879927317589729454),(1246,14093884496543493054526),(1247,1071983720075288745),(1250,136903694672041),(1251,16711876791),(1252,140754468700341),(1256,71939794188723605458084010),(1257,1724948484660756540),(1260,1071985919434350793),(1261,14093884482798926389303),(1262,8302007728900203421846),(1264,828761848849703048),(1265,1040455772562514078),(1266,8781690634857973399710),(1267,1139511872942653588),(1268,140754602934455),(1269,15436677288),(1270,1376329),(1271,1638568),(1273,139104932954331),(1276,986405430141468826),(1277,855784546461098150),(1279,8523224525002375504008),(1280,100067571908759),(1281,999920078253891738),(1283,206716306915381),(1284,139104932954299),(1285,264948790558036187702056411191),(1286,208915598762044),(1287,1121499673590669476),(1289,123159664599129),(1290,70730351788228314702299290),(1291,9187519004478375608489),(1292,12618036870511374032969),(1293,127006882062499),(1294,1121523312553697444),(1295,12544200349672563974164),(1296,140754199945385),(1297,1720480069539807326),(1298,1153022121666224288),(1300,12544200349672563974212),(1302,12617996333166656897079),(1305,127007687368867),(1306,1071986469458731210),(1307,3137847),(1308,11363577186163293044772),(1309,136903627710648),(1310,9187518998432739565704),(1311,72241988714110318246510746),(1312,1071985916682657955),(1313,959370086870974611),(1314,104577802436819111333552210),(1316,136903627808951),(1317,1715941285204705374),(1318,38388007008282538612080732),(1320,589330793994077820207731531930),(1321,7748434236364012281879),(1322,1711436584052023349),(1324,1040453574143418569),(1325,140204712902839),(1326,314473645684251975838515740694),(1327,1121518367436087494),(1329,1071983720075174051),(1332,71032767728592055201939643),(1333,140204444418232),(1335,130304208838818),(1337,124258908332215),(1338,1153061708111864030),(1339,1711437685778645084),(1340,1693419986183954488),(1341,11363464597822077575204),(1344,12080996517),(1347,1121517267924459668),(1348,102266796671027),(1349,12544222869869992517705),(1350,990912328840544404),(1351,126458064961609),(1354,139103053717676),(1355,846821716927331460628863402039),(1357,126941823295046977894154269),(1358,1139531116543770772),(1360,15906717853),(1362,11585127268431583174682),(1363,8523251547150365376681),(1364,9187406390848056967318),(1367,77682818958157147962515625),(1368,15033704603),(1369,124259512541362),(1371,8191327264457543295155),(1372,1058450378654703779),(1373,1071983720075436227),(1375,1711436585126076507),(1377,127006881947811),(1378,14020088499304699224117),(1379,1540282755446382647),(1380,3121495),(1381,1071983718196175017),(1382,12544348970109601751060),(1383,12618144953603694714950),(1384,14093884496543492792351),(1385,1396163717401862197),(1386,14020088513049064284189),(1387,14020088513049399828509),(1388,1711436583985127484),(1389,130857387516099),(1391,1004406083547447455),(1392,8154316667875466035357),(1394,1148547113099509926),(1397,17114448063),(1398,12618117933655130783799),(1400,945859288190328995),(1401,130857387475139),(1402,140754603065527),(1404,129206912049330),(1405,139650460000379),(1406,1144037465621446831),(1407,9372022476214265176278),(1408,1720444882952609847),(1409,15704498285),(1411,1720475121737252923),(1412,15436677192),(1413,8634085152667758051421),(1415,12617996332616565465143),(1419,8670987650768714547362),(1420,1720444882751512638),(1423,123160268906652),(1425,12618144953603694714902),(1427,12617996333166656798775),(1428,959367887847833757),(1432,140202699579566),(1434,1144037465285902431),(1438,139104932864201),(1439,14362566807),(1440,1153061708111863998),(1441,1376377),(1442,42208100588053018892130434807633502261),(1444,12802454766704363454484),(1445,75262569062031781549850772),(1447,945824577910286286124113838110),(1448,123160134688926),(1449,126458199302230),(1451,1878068121735675954),(1452,116561655111769),(1453,126458065084500),(1454,12544200349672429731917),(1455,130305551278274),(1456,995399983804268701),(1458,140754468823260),(1459,103915929641106),(1460,8523332624589249872040),(1462,140204712976559),(1464,1121493075581255816),(1466,8191340775256492654774),(1469,1062978718233223331),(1470,116561320050837),(1471,1139515171880214698),(1472,140754199961769),(1473,127008761233447),(1474,302086991478316143573691981874),(1475,8117553791814291906722),(1476,124808261599429),(1480,12986944728738600517663),(1482,1058467972988494019),(1484,1040435979809603753),(1485,846779546229661850),(1486,103366625961301253300936735),(1487,7748727257969705503761091743334431),(1488,103367843513966311968006217),(1489,1711436585125765173),(1490,94569275646117),(1491,1711436585058967643),(1493,14020097521898660569173),(1494,107214464581781),(1496,11437233557519181594646),(1497,7822248249102035116195),(1498,140204712886453),(1500,8781713157805590405283),(1501,71334740911058234872725699),(1502,131405465313438),(1503,14093884496543895789647),(1504,127008761307302),(1505,127008761307339),(1506,98966986522773),(1509,124259244089522),(1510,140754468700347),(1511,69823804871354847736512678),(1515,1153061708111470767),(1516,1076482920313839767),(1517,75263048758445790094237862),(1518,76170591776986187913904325),(1521,1884360),(1522,102265051635863),(1523,1135030266232471725),(1526,309521886043781440931508166706),(1527,1040455772025512105),(1528,8117553796212875280533),(1529,126455917387828),(1530,8376949635118416150647697652203550),(1531,117661167321174),(1532,38388006945224995593953350),(1533,314473646274709936676339695666),(1534,9187491980683735875782),(1535,66196621669706431376556179),(1536,8523224523902394065032),(1537,8228076619823156813974),(1538,4686036005156035477596),(1541,14020097521898660520021),(1544,117660831694999),(1545,1148547113099649225),(1546,11585118260682169860122),(1548,17047715963),(1550,14631256187),(1551,842274297670418598),(1552,139654889947259),(1553,71335294344902343740719266),(1554,17114603679),(1555,123709890928812),(1558,100066162565269),(1559,8191340772507713486999),(1565,1067477920552427668),(1568,103915929772194),(1569,121510733455532),(1571,1139532216055341243),(1573,13691756731),(1575,1153061707843092655),(1577,6936804533563976655011),(1578,139104932946133),(1579,1121513418693992617),(1580,13691756725),(1583,68010268680582400750887061),(1585,1148547113099706558),(1588,1878069771338784859),(1589,92370051023005),(1591,15504007314),(1594,121510263169170),(1595,8523301092793513304232),(1596,1040449724778659998),(1597,1040435979809628329),(1598,8707921669112951423148),(1599,131407411994782),(1600,1144051209583673529),(1601,13825990839),(1602,999917328065290387),(1603,69823804839829100253487270),(1605,8523418197381021769911),(1606,103366643867802),(1607,1040432131183288470),(1608,9445746394416463519904),(1611,1040449724778561682),(1613,8523301092793580413097),(1614,7969952822025031942290),(1615,9187464955237546303636),(1617,123159665344601),(1618,139104060407995),(1619,9372063005311704694879),(1620,139654890078331),(1621,8265105217605241397306),(1623,139653010866271),(1624,9372081019710214209631),(1625,9187325324955051434148),(1626,8117553787416043864223),(1627,16913350765),(1629,963886880972759098),(1630,846777347407757476),(1631,14361993299),(1632,14363033683),(1634,102265185853589),(1635,1144037463138140328),(1636,9371999958766018216134),(1637,14094321396286896422974),(1641,1711496509650845756),(1642,77380439947315851472535743),(1643,139653681725563),(1644,824258248886730900),(1647,113811936993429),(1651,9445579745285922767023),(1652,111613651992722),(1654,8191322758108935536795),(1656,67103500542408131735937186),(1659,1008908583193346175),(1660,77380439947316950984163519),(1661,302093943207629827955778584631),(1663,1144028117624897718),(1668,1711470125062791260),(1669,9371900854832117121108),(1670,13020602547),(1671,1135024768069632083),(1676,127008828309650),(1677,124258908389563),(1678,8707921672961711890605),(1679,1121499673456427156),(1680,128658296529007),(1682,8191340772507579359426),(1685,122608030015637),(1686,106663500767381),(1687,65289927305006456960729237),(1688,139104932823227),(1691,6936804533563976687785),(1694,1720477324451766366),(1695,1062978719843958959),(1699,7822257255747976593469),(1700,8265105231898758324310),(1702,77379554481081764984471711),(1704,9298167936026860560442),(1705,106663500800151),(1707,102266662355071),(1708,918833841732690089),(1710,1013430877136019658),(1711,8117553791813754970268),(1712,138553499222109),(1717,1058450378587398298),(1719,12214247475),(1721,14094366441079263150174),(1722,71335294344902343807885467),(1723,76170591740953540590731358),(1724,954862088324022309),(1726,138554169589859),(1728,7896161326730557489205),(1729,8265096208206829166646),(1730,124258908332213),(1732,123710025195694),(1733,1144045712696926382),(1734,122610245099694),(1736,1040455772025512107),(1737,918838790138970266),(1738,121510263587013),(1742,9187293798107721253012),(1745,67405768890801585246396594),(1748,999919527357079706),(1751,1071985918628880557),(1754,999919528095088794),(1755,1067457577842262189),(1756,14094366441079263150142),(1761,940872817863784683876928446523),(1763,1058459174680486046),(1767,1058466322647048375),(1768,70730278001255318868869300),(1770,116559172567189),(1774,71032730672951778725888163),(1777,986394983572717723),(1780,9445872506752915439803),(1790,71637046152936537535758494),(1791,846776247090700436),(1794,8781708649257691111597),(1795,623989487837070851390704033946),(1796,591806371509156780774545195171),(1798,140202833854647),(1799,131407344877727),(1803,1139539363350675613),(1804,1076488967493869762),(1807,75264303276668684913254568),(1812,58639691468378040452792471),(1814,1121520016971964612),(1816,138554371711148),(1818,71636677078431928614756508),(1820,302086991662810618554680377394),(1823,9445872497955748356261)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2458785 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22e210ac43f1ba1 0xf3401c88ad0d26 0x252c579800a879b 0x17c5b38e168ae7) (w 0x149c00280b080bf 0x85629382148163 0x362c206857317c5 0x2bc2788afd0736)) (q (w 0x17c54e864f0716 0x85425d84c70162 0x86c293843f0072 0x13202fc2c50dca) (w 0x27ba026c05f0dce 0x31bc4d2405f82fa 0x102c3328e190046 0x2b6c68c842e8163))) (q (q (w 0x1ec66340b18162 0xe41ee80b0842b 0x231a1eec04d0026 0xf744f9442f84ea) (w 0x940c58dfc87bb 0x353400184668ae7 0x15cc664802906b6 0x12340ce812b028e)) (q (w 0x1b544a3868102ba 0x2acc16689891392 0x1b9c359895f07c6 0x357c33d844b0016) (w 0xe403d89f31542 0x1340098c6f07ba 0x2da42c5858682bb 0xb364c489ee833b)))) (q (q (q (w 0x1fca0cec989033a 0x39c0ce8d5d147a 0x257c49083e707c6 0x1acc4e483f7001e) (w 0x1ec4f986e71312 0x113402680130072 0x28844f7415d82ba 0x33042d783f0833b)) (q (w 0xf764568835195e 0xf9e41a81fb1095 0xc9418e80f716a1 0x2ac44918b5081ef) (w 0x3f450a4325963e 0x93467f89e30ed2 0x1ec33c8217064a 0x134009852d0072))) (q (q (w 0x27cc0dd80f704da 0x1b9c295895f1206 0x1e7a10bc15d0a42 0x51c456884b0b5e) (w 0x1e0c45c800b0256 0x19ec214844b089a 0x1ec1e682171512 0x6fc0db84fb0072)) (q (w 0x3dc136824f009a 0x257c48189f30376 0x57429086e70a56 0x7fc4ba8cc08257) (w 0x21c444d881d13de 0x9cc544812b0b56 0x6ec4c480f704da 0xf344f986e712be))))) (q (q (q (q (w 0x13ec026803900f6 0x57429585211206 0x4ae10487b6809b 0x5400c806105f5) (w 0x82c62c8cb282bb 0x9d400c813d02ba 0x28ec65b879482bb 0x124375884d0022)) (q (w 0x9d465982310546 0x22120dbca21009a 0x20e4104cd0f0562 0x261c41f8cd31afa) (w 0x34f43f487e70f12 0x1b5c1134217995e 0x21442d3883b117e 0x32dc10b88b31142))) (q (q (w 0x90404a8a52842f 0x1d4c41a884b154a 0x51c3ee87d70e9a 0x4445b817b0d46) (w 0x31ec10b8a3b1172 0xa8c11583150612 0x32dc13a807b079a 0x6dc2268953091a)) (q (w 0xe40098a210416 0x24a422d417b809a 0x226c3be88710a1a 0x89e6b086a0836f) (w 0x6de02681b7116d 0x22dc0db87dd044d 0x12340268cb7079a 0x21c45d5889a836f)))) (q (q (q (w 0x1f743f48d3d1962 0x82665882088457 0x6dc51d81e30455 0x32dc13a803900f6) (w 0x256c0248953009a 0x82c0bd8b4b006a 0x22e4009815d000a 0xd651086eb0072)) (q (w 0x57601c83af0161 0x17ac600800b09e2 0x13242ce84bf0022 0x4c4a98a210b2e) (w 0x10bc005417b84ea 0x15c26541b79a1a 0x254c0268bdd02d6 0x112c004817b18de))) (q (q (w 0x4c01a88f3036e 0x23cc0db815d0072 0x6da02bc0350026 0x2c40ae801700c2) (w 0x6da030c0130072 0x15c27a8c751b52 0x2a02bc03500c2 0x132c1c9836b1802)) (q (w 0x15c0c580711992 0x9d401a8c6f02f6 0xd6009803912a6 0x75402bc01116e1) (w 0xc4c0aa85e30cca 0x2f6a030c0390026 0x19940ea806104ee 0xc4c0aa8ac30bc6)))))) (q (q (q (q (q (w 0x4c63780390016 0x354465d81fe80c3 0x204a038c845101a 0x1c4154881717da) (w 0x1c665b85af1a8e 0x21d44278b451041 0x85c48280711afa 0x56c3218a890512)) (q (w 0x328c65b85e515e6 0x2a2403882168163 0x21bc4e280719946 0xdac45c84cb116e) (w 0xf3465180b106b6 0x31bc65b803500f6 0x13401c80610026 0x17940ad87908163))) (q (q (w 0x31bc64b811917de 0x8c33241198012 0x1ec49689bf004a 0x5ee0098c6f0072) (w 0x6f46ca87c509e9 0x3624332802502a2 0x112c637803900f6 0x15a0dbc01302ba)) (q (w 0x2fbc0ac81d106d6 0x4640588c6f036e 0x15e01c801300c2 0x5e662086eb02f1) (w 0x5e40be81ed0289 0x362413b80110896 0x1ec579836b02b2 0x5ec63780570bc6)))) (q (q (q (w 0xe408c80b10012 0xd4009806102ba 0x1c012870480af 0x2f0c5ba4061889a) (w 0x1c603886308163 0x35f442782091071 0x1c6651821700e2 0x18208cc211142d)) (q (w 0x62c05841458aea 0x1c40a2802918f2 0x1ec02683cd0232 0x15c01a80130072) (w 0x1d34120884a8163 0x13cc27d8d090fba 0x122c676814700ca 0xa463c84010ae2))) (q (q (w 0x22e400888b7106a 0x2a9c0388a3b028a 0x1bac18780b10cee 0x1341e681eb1312) (w 0xd4009803900f6 0x9dc02b844d000a 0x5f470381428163 0xc2c6428ced0022)) (q (w 0x1342b8837906ba 0x113400280350026 0x466058827700ae 0x2cfc0a18be70be1) (w 0x84464781750d0e 0x1341e6807102b6 0xd4009803900f6 0x9dc02b844d000a))))) (q (q (q (q (w 0x2ffc01440718162 0x357c51d801106aa 0x545f383bf00c6 0x1ec02681430032) (w 0x1401a80130072 0xd613b844d000e 0x44014857506b9 0x46401a817d143a)) (q (w 0x9dc058888900e2 0xd602b844d0026 0x1c944ff81b90285 0x28ec519801100af) (w 0x1dd44db406384de 0x13e46748c9c80e3 0x20aa030c43f00c2 0x15a058c82f0d12))) (q (q (w 0x25c200405784de 0x46631586be812f 0x1fa456888ad195e 0x50e3a5874d130e) (w 0x50c5d8806d1101 0x13141e688350072 0x50e262889b0976 0x20740a182531069)) (q (w 0x13445b80391172 0x4413b8097028e 0xd44d684bb098e 0x12ec13b809702b6) (w 0xd44d684c70022 0x27fc1878c7a812f 0x19dc3b18c6e8287 0x34340ae88c0828b)))) (q (q (q (w 0x5a41168a43046a 0xc5462181450666 0x56621f803903da 0x6c0a884271775) (w 0x310c21f805d08c2 0x13c46c585e082a3 0x5740a88a8d065e 0x310c21f80390016)) (q (w 0x1d8a0a8c145027a 0x34f20a8c1510416 0x1a8c3eb894f195e 0xa8c15a88b9116e) (w 0x50c0ac817d02a2 0x300465b863706aa 0x4404b8a2104ea 0x26b425d84c7098a))) (q (q (w 0xd40268039079a 0x1a1c2638be2812f 0x54613b8035012e 0x11a432783510cbd) (w 0x56621f8c4308ca 0x105a0aec2771475 0x164c56c810b055e 0x1df44a787a10fba)) (q (w 0x152c3fa877912aa 0x4b43924169894e 0x1c5c1298223106a 0x34240fa87dd025e) (w 0x4c03d884b014e 0x217c0088169111e 0x22dc60c8d6102ba 0x22e42c4805312c6))))))) (q (q (q (q (q (q (w 0x1ee13b821910e2 0xfba096c10513c5 0x1092097c6b30a76 0x314423415d8a02) (w 0x126404240bf817e 0x5a634b884a810b 0x5e616a82e5137a 0x5ee16f81c90d89)) (q (w 0x5f65da83e90d61 0x6de16580270d61 0x6e62dc87a70591 0x16242a4868d195d) (w 0x6ec00d41bd88de 0xfa418f831d01a6 0x18fc31e853e8393 0x38fc0df88df07d2))) (q (q (w 0xb2c4e486b101ae 0x14d409e8b4283a3 0x23120eac2cb045a 0x22d42fa88030442) (w 0x7d442581f3106a 0x13742528b4883c7 0x2a5444788710a96 0x236c0d980951206)) (q (w 0x19c40f8866b07ae 0x129422b420989f6 0x6cc3e5420b8ce2 0x35c54a852700b6) (w 0x129412d86fc8367 0xb9441a81b310e2 0x1b7444d88b90412 0x22d433881d10dd2)))) (q (q (q (w 0x122a0d9c4fb0092 0x2abc57880991c52 0xe942228e3f0166 0xa4440888f0a8e) (w 0xbb44b686c3198a 0x19ac16a82ef02f2 0x279c06b82cb045a 0x212c0fd883503e2)) (q (w 0x17d455388028167 0x20d405988b5118a 0x8b40d9884b03f6 0x20740f889e70596) (w 0x5f429f40b383c6 0x2cc45c80390dba 0x226c1058779129e 0x13ec02482cb116a))) (q (q (w 0x78c40e89e701ae 0x2d0a059c87103e2 0x7540598a951a6e 0x78c40e82cb116a) (w 0x9c35b40b383e2 0x23142fa880302f3 0x78c40e82cb116a 0x194c4f240b38166)) (q (w 0xa0c53c41b38052 0x213a0e8c42b0926 0x6ca0eac58f15f6 0x69c00541e38eba) (w 0x364448741e583ca 0x82e36b88a08413 0x8463f28af90015 0x20210bca2d0f69))))) (q (q (q (q (w 0x18a4369403f807e 0x88e37081490d9e 0x8ae5ac84a910d5 0x21e444380530729) (w 0x11e403142319026 0x1403f42358d96 0x1600280b480ff 0x2d2040c0070101)) (q (w 0xdc0054007800e 0x2d6221800a806f 0x2a01dc03b0015 0x2ac005407980f2) (w 0x296052800a8157 0x2d2005c05b0015 0xac026405b8882 0x2d664d87288057))) (q (q (w 0xbda126c6511469 0x10fc3dd4283841a 0xa1e22382868513 0x34ba164c90719e1) (w 0x129c28742df8452 0xbde05584ec85db 0x2302185c4450bd5 0x7ec0e3430f8cf2)) (q (w 0x6e632881b8838f 0x23b2189cd0d1c51 0x113c19d43158e52 0xcce2c484ac864b) (w 0x19ea017c68b005d 0x12f40da433b80b6 0x16ec2de8d2c836b 0xe962b686d28727)))) (q (q (q (w 0x2e421dfc03919ad 0x38c2c943ef8aa6 0x9ac18e40e38aa6 0x10f45fe43f785e2) (w 0xe6424483350b36 0x25d451e837112fa 0xcd62608953001e 0x10e4d8894f0085)) (q (w 0x153a1ccc3bf0ef5 0x2d423d43bf80f2 0x1c622280708803 0x1fa212c5830015) (w 0x91449b81018202 0x19ec2dd800a884f 0x109a215c2051466 0x109e134820502be))) (q (q (w 0x3a0f2c5b903c9 0xdc43758489135a 0x15a217c4c112ea 0x100410782050022) (w 0x1b2c0314401942e 0x110e4a88b1880c7 0x111e12a81f301dd 0x112e25b83790905)) (q (w 0x11366a980fb000d 0x3ee22680fb0009 0x8a2226c55b173d 0x276a22dc675119a) (w 0x129c3994467946e 0x124e4a889a088f3 0x236a254c4990f5d 0x15b436744ad815e)))))) (q (q (q (q (q (w 0x143e2848ad489db 0xc4384827f0139 0x211c1c484dd01c2 0x12642198473017e) (w 0x1e9435281ad0f1e 0x1f1c3e789871362 0xc62a485010f92 0x11aa04ec3e51711)) (q (w 0x2b4431540bf8126 0x1e2070c7dd0fd2 0x313c1d2427f8b76 0x1b7c3e088a5074b) (w 0x1b7c264819c8933 0x97412b880a833b 0x14ee175849884bb 0x1cea29fc9951101))) (q (q (w 0x20d429f85ad03f6 0x132401c8c1d114a 0x212c35c84c50b4e 0x27aa29fc4bf0a76) (w 0x1b7c29f8b810992 0xd1c3c087388a7f 0x20022adc0530b5a 0x1fba091cbf70246)) (q (w 0x2624091825704a6 0x170a091ca89079a 0x132436f81231312 0x1ae425f84c50b4e) (w 0x14fc0ec849905aa 0x15b40d041238a76 0x1b7c09182ff0602 0x2df2091c53f0932)))) (q (q (q (w 0x1ee419f803b18d6 0x67409141a18cf6 0x10cc5c2412392de 0x7666b7871a833b) (w 0x11aa17fc0d50539 0xc06616885d06a6 0x207224cc6eb12f5 0x226a29dc88f0fea)) (q (w 0x8143ed44b38966 0xd6c5c182408a7f 0x127c593424180da 0x10fc33d436186c2) (w 0x5446ab4573907a 0xe9637183a48b0f 0x2aca2c5c67908c9 0x3582095c5b90256))) (q (q (w 0x163e25d84bf0d3e 0x105a2cbc4bf1135 0x6b440483ef0a96 0x1e843ee86a50d42) (w 0x1de44aa877d129e 0x1a7c610842d08aa 0xd1c43844178bee 0x163c2cb885f082e)) (q (w 0x223c24684bb0982 0x165e1548700882f 0x1e640148cb514d1 0xe746f1828309ee) (w 0xa0e21f8a73034e 0xe2c0058c571aad 0xe445c88a90776 0x1654262843f034e))))) (q (q (q (q (w 0x1b6c141439d9c5a 0x2bf40cc4283841a 0x34941df801915fe 0x69c01c838b06a6) (w 0x300a0ccc43f03ca 0x355c24e839b04de 0x2fc40058d2d0772 0xe445c814b08da)) (q (w 0xefe394843f034e 0x66462b8e1f1aad 0x79401c88b9077e 0xd4a0ccc39d087e) (w 0x2fc42638a8d1876 0x19ec0cc860f1152 0xe6a0ccc43f0e52 0x39c1878c9f0b2a))) (q (q (w 0x2e541dd8d5f162e 0x69c0cc8af90b7e 0x30bc4974199887e 0x29c3398547195e) (w 0xeec6d782050c86 0xe445c843f15f2 0x315c12f439b916e 0x10342ba8aa906fa)) (q (w 0x12ec03c8315125e 0x310c1cd81e5034e 0x66427d851d0a4e 0x193420c41a7887e) (w 0xfd4085810d10be 0x43c1538c570ce6 0x22e440e825f014e 0x387a085c8b71096)))) (q (q (q (w 0x32bc24d810b1ab2 0x1ca445281a71102 0x226c0d1839b03ca 0x14742938c430a4a) (w 0xe421f819909f6 0xa0c2928dce8217 0x16ec19e410b8216 0x9b445581250722)) (q (w 0x10fc539820d05ca 0x47a086c10b02a2 0x13143fd410f8856 0x6662198b0e824b) (w 0x68e02482071b39 0x2a5405c81bb01ed 0x94c0f98b8481ef 0xc0c27141a78866))) (q (q (w 0x220440e81e5906a 0x128212fc88f1136 0x794440428389fa 0x2a0f2c88f1136) (w 0x4ca153c5bb0b7a 0x1af41528709055e 0x1f7c4c387a512d6 0x144035862b0e2a)) (q (w 0x217c38b874d0962 0x10bc40e80e103e6 0x9b41398803106a 0x12ec21e8581049e) (w 0x191c32483cd1302 0x3484381889b115a 0x2ec403b84768267 0x1de036874d0f12)))))))) (q (q (q (q (q (q (q (w 0x93c136883501c2 0x1da157c49b0c86 0x126c32180e104a6 0x190c0c885e680ef) (w 0x26642c340e19a42 0x11dc5678065111e 0x126c3c480e106b6 0x1dc41a82af133e)) (q (w 0x4cc4408caf103a 0x22b435c87031136 0x223a070c3cd1a42 0xb74280884b021a) (w 0x1f743f4862b07de 0x1dc41a80e10f46 0x32bc45683cd103a 0x226c09988810936))) (q (q (w 0x1de35c8d210e06 0x370c60880dd0ebd 0x25a40a184270626 0x22b43238649046e) (w 0xa943ee801112ee 0x9cc4cf885f0f46 0x226c440849b00ee 0xf343f486c305aa)) (q (w 0x34843818133195e 0x32dc55f40dd8d72 0x81c0a28573111e 0x1fa406e8d3d056a) (w 0x4cc657869f0fba 0x9cc35c87031136 0x1ee206ecd2100ee 0x19dc2de81510016)))) (q (q (q (w 0xd241ad85e115e6 0x3484321806d164e 0x226c440849b195e 0x50c4f740e18d72) (w 0x20d44cf801112ee 0x9cc06e878901c2 0x1dc69081330e06 0x376375889a80ef)) (q (w 0x265c438835b17f2 0x1dc440869f196e 0xb543f180dc81c3 0x47c2fe80491326) (w 0x17842f3867502b6 0x190c440842701c2 0x9a410288711a42 0x1dc4be848d132e))) (q (q (w 0x384365877681c3 0x27ba070cd2112fa 0xf9a08fcd21066a 0x10b444d8e390666) (w 0x1a1c44784bf0b1e 0xd1c08f815104ea 0xf3419a885f0956 0x86403b88711a42)) (q (w 0x47e45685af01c2 0x1ae442581ef07b9 0x2c8c5648c0a8267 0x32dc099883d111e) (w 0x1dc43884950d3e 0x20d408f888100da 0x26c459140e181c2 0x105c56688810ef2))))) (q (q (q (q (w 0x223c0328687091a 0x348441e82211332 0x1ae4070881d00a6 0x47e136807710e2) (w 0x123465b81510671 0x47c6ab80a7138a 0x38440e80530d3e 0x173a08fc07710e2)) (q (w 0xb842cb82d90e2e 0x14c34f884b014e 0x1732099c25303e6 0x12ac1ca8acd0bf6) (w 0x1c1c440842f10be 0x20f4447842d0a0e 0x47c41a81f30266 0x14c4568d21079a))) (q (q (w 0x1dc43880e1103a 0x1dc4a488b680ef 0x160400787be81c3 0x126c438885f1102) (w 0x16dc44d84a70962 0x1dc45b8d21091a 0x1dc2bc88b6823f 0x190c1b989ee8267)) (q (w 0x20720c8c1331a42 0x4cc0c8807b0ec2 0x22dc35c89831136 0xb54313407b80ee) (w 0x20740448ad31096 0x1d444b18761049e 0x155421984730f1a 0x47c03d888100da)))) (q (q (q (w 0x13444780e1106a 0x2cc2026c077116e 0x1de47088e505e6 0x207403b82f103c9) (w 0x238416a81230072 0x25e445c40778ec2 0x2bd2070c04d00f7 0x17ec353411f8dc2)) (q (w 0x20d42718a0b0f0e 0x1dc442580a7023e 0x220424d85490866 0x223c091889b0a02) (w 0x190c03b88b70072 0x25ec23c8870814f 0x223c3b886e11096 0x94c091889b0072))) (q (q (w 0x1dc45b881d106a 0x22e407080a70c86 0x47c1e688ad009a 0x1de02686431172) (w 0x12ec543809d08d5 0x2c1c6409d887a 0x29e33b85bd0b76 0x2392070c00b045d)) (q (w 0x132c4e2411f881a 0x239409688e08267 0x2b60568c7a8323 0xef20f2c6eb0d05) (w 0x7be30e86210816 0x68213ac0fd0009 0xa961348205084e 0x297c24381030601)))))) (q (q (q (q (q (w 0xc4a157c43d0976 0xc244d7407f80fe 0x2ecc08d84c7141e 0x814139824902ca) (w 0x46c608807e8237 0x17f203fc27305de 0x31dc686411b9766 0x241c33d4165840a)) (q (w 0xbbe2a5889a85c3 0x13243fd4301911e 0xcc37888b68607 0xf340098b35196e) (w 0xcc52688b68627 0x32dc02683cd166a 0xb5436643159172 0xcd635f88b88667))) (q (q (w 0x261c65b83cd044d 0xcd43f388b7044f 0xce645c804d079a 0x2e940618be709e9) (w 0x23cc49b836f045a 0x33642fe8c830612 0x236405884270d9a 0x151c65882270fce)) (q (w 0xc5441e884b0672 0xc4c0b28977001e 0x22e4026876104e6 0xa9446c80b08187) (w 0x22e459a883d1096 0x20f40ea42278b72 0x89c19a41d59842 0x178c5d981a0844f)))) (q (q (q (w 0x75451d82270c86 0x5942dc82730ec2 0x11c422b88668343 0x1241bd8b350066) (w 0xd6c5d98d9d05c2 0x28ec3b085e10bc6 0x16e41398687091a 0x320c366403382ca)) (q (w 0x1e24019865300d2 0x30c0d087e90efa 0x68a019c2731476 0x1fa41928d3d0dde) (w 0x28b43c3878912aa 0x220444d88b9106a 0x46c4c94165966a 0x594102807f0e7a))) (q (q (w 0xcc009887106f6 0x28ec0618687091a 0xce3b081d504e6 0xca03fc481071d) (w 0x1c7448240338606 0x7ba026c04d196e 0x280a061c0090b82 0x46e28e80af0aca)) (q (w 0x35448883bb008d 0x1aba0b2c90701b2 0x311c09741a19bd2 0xa24486412f8342) (w 0x13da0d1c20504ca 0x89e48382c90406 0xd34116cbad08d5 0xa9601c88b88513))))) (q (q (q (q (w 0x1002164c6e9016d 0x14c6bc42e18b72 0x7d410f89310432 0x79412782770552) (w 0x358452a41e58e7e 0x7960f289870d3e 0x12c0d2801d013d 0xb6412982851262)) (q (w 0x1cdc3978835154a 0x223c38886f90216 0x334c44d84d30a26 0x1a941ea800d141a) (w 0x1a44154827b1746 0x7943aa873f130e 0x97412987f0803b 0x131410e41a58432))) (q (q (w 0x7600e86eb03ca 0x23e44d808f111d 0x2d04111818b0259 0x7600e88b8825b) (w 0x48c047418b8072 0x7600e89870316 0x23e01c8987011d 0x136401681171829)) (q (w 0x1b4417984ec805b 0x23c3718148822f 0xaa4348898719a6 0x1a444c38cd28293) (w 0x309447a41e58552 0x5240f286e3022e 0x194408b408f811e 0x196c57541498dc6)))) (q (q (q (w 0x45e37183a5022e 0x1d540fa802d0e1d 0x1a4415486a51746 0x98445a402d930e) (w 0x1cfc1548a7b003a 0x1424016870c83cb 0x1a4415486a507aa 0x7944c38ba30356)) (q (w 0x27c4a782dc805b 0x17fc09881870f8e 0x1c4406f872f0e6e 0x7d413080510df2) (w 0x7940d587550e7e 0x1a4415486a507aa 0x12c50689871746 0x22d401682610de6))) (q (q (w 0x1cfc4c382a903ea 0x7604788b9003a 0xb600d8c271355 0xf02025c2710f39) (w 0x31c07d40519a1a 0x27e1a68464811f 0x31e10282cb1979 0x162a0c3c20d183d)) (q (w 0x1b0a0d5c729069a 0x29400d41e58d26 0x87628a8b5c83eb 0x47e2f0811f0321) (w 0x2ac05083b10035 0x205a050c197031e 0xe4c11741918ade 0x31ec133895b179e))))))) (q (q (q (q (q (q (w 0x2cc210fc20502b6 0xad410386ad19ce 0xa164e3842e84bb 0x1142181c56908a1) (w 0x9fa189c37108b6 0x9ac46584b51436 0x129437e427f86e2 0x121a18ac42d09fa)) (q (w 0x2df469640fb81f6 0x78e2dc81e2864b 0xe416586dd00fd 0xcd607f85b480ff) (w 0x91219ccc270a05 0x30a080c2490202 0x2292061cb7b07b6 0x9163f4878906c2))) (q (q (w 0x1d92124c15113dd 0x21f4445806d093e 0x17b4584433d90b6 0x204c2198814868f) (w 0xd863fa88128693 0x10cc1c4878709c5 0x2014128883686e7 0xe4448425184b2)) (q (w 0x22744418ca70a92 0x23441d78c4a84b3 0x10fc621819b01ce 0x6a0cdc0090046) (w 0x1dac1d98d6b02ca 0x1afa0b2c0af0536 0x22bc4d386930c0e 0x4a433d437d917a)))) (q (q (q (w 0x1f408282a105ee 0x23f40578025087e 0x368c0b280e680fb 0x23f421f81050206) (w 0xba43b5407d80fa 0x2bc03e88fd1b6a 0x41658186a080fb 0x27e4621818f1b25)) (q (w 0x2bc21f83bb01ce 0x1bb2094c2e900fa 0xa244f741658072 0xc6c21f816504ee) (w 0x19fc376416581f2 0x6c4471831b02ca 0x14a429282b71b26 0x12b408d85271886))) (q (q (w 0x1f407c82e9015e 0x545d641658072 0x594113846d0336 0x1f400480af087e) (w 0x59609482e9095a 0x26a411e867d106d 0x66e08287dd0e9a 0x66c45d89651071)) (q (w 0x4413c8177028e 0xfc24684b90cfe 0xc6c032824f00c2 0x7c433b810711c6) (w 0x240118661041a 0x32a415b84fb00fa 0x6c409480390a4e 0x14946c98a811b6a))))) (q (q (q (q (w 0x12b405781651406 0x1bfc423417785d2 0x32c4442889f0cfa 0x9642c9419b9176) (w 0x26a43d2867d113a 0x66c08287dd0fbe 0x131c4f7419b9952 0x424127819b04ee)) (q (w 0x131c124423d891a 0xb4412c837c84f3 0x5d40b385e10c86 0x8f413c819b04a2) (w 0x3d4030848b091a 0x6c454081770212 0x14941cf8d9302fe 0x13e404c84fb0a4e))) (q (q (w 0x5941068a031b6a 0x12b409486610cee 0x8c21f803905d2 0x1f4004811b015e) (w 0x8e06280de8013 0x5d2030c13b0095 0x89a03ec13903da 0x40c50040999bc6)) (q (w 0x121462f86f4818b 0x3d627d850281bf 0x5aa08dc76f11a5 0xb2c48d41298b76) (w 0x15c62b80108273 0x59e0de888082cb 0x43e087842700b5 0x19620b5c00b08d1)))) (q (q (q (w 0x23442c241758032 0x215c2a4885882ef 0x46e08d83a682ff 0x153a080c20f0201) (w 0xb4c117419b8a8a 0x10340dc41b181ae 0x2d041758aeb0812 0x1e6a0dcc6dd14ea)) (q (w 0xffc47e41bd840e 0x11f40ef8746841f 0x250447085c91662 0x77e09182f114b6) (w 0x5963fe8a3302c9 0x52e0a5819b150d 0x26640cdc0331aad 0x23c64642279172))) (q (q (w 0x23e136899905ca 0x1ab412e83350ee1 0x9cc370812312e2 0x1ac4550838e847b) (w 0x11a212cc2a304a3 0x56c643425d8cea 0xb4e1358279816a 0xd620bcc2cb02f1)) (q (w 0xbde52c83710aea 0x23aa18dc68d1171 0x226a027c04f00aa 0x1cd4469405582ce) (w 0xdf65f38c7c866b 0xbf20f3c1e71729 0xdac22481d783ae 0x19442f185e106de)))))) (q (q (q (q (q (w 0x22217ec0390b72 0x50c02b438d88ce 0x18b4005405784ee 0xfcc38a809a8287) (w 0x4c17080348137 0xb86055829a806b 0x28a422b83450041 0x1e1c3c489550fd2)) (q (w 0x20f401a819a8043 0x66e59e88b6806b 0x22dc0cd86e50599 0xb1415d808e8337) (w 0x4ce11a8132811f 0x61c4cc841117b1 0x1dc4370826d05b6 0x34346c681e6830f))) (q (q (w 0x16e40958ab306aa 0x79e41e801304e6 0xbf211ac4c10509 0x113c11f42859316) (w 0x81c4798d1e847f 0x34f2162c8db056a 0x35da166c8b90a96 0x1b0c16a82cd058a)) (q (w 0x152c13b8a3b047e 0x1a7c22781d5111e 0x2b1a162c89b1172 0x220441a8b01127a) (w 0x16e4425807100aa 0xb14009883d012e 0x132038c44f1172 0x226c286844f0d3e)))) (q (q (q (w 0x2ef43258322809b 0x84c09086430ca6 0x16e436485e10bca 0x11240ca81628243) (w 0x1afc37786430bc6 0x4841b7836b047e 0xcc2dc8cf7107a 0x7542868055009a)) (q (w 0x226c45c869f089e 0xe52026c23500e2 0x14c0ff87730b96 0x10b428681a5094e) (w 0xcc40e883503e6 0x4c447869f03aa 0x1ffa090c8b9089e 0x48209bc257026e))) (q (q (w 0x13644d8071009a 0x342400881e700d1 0x1f9c3c48987020a 0x1a7c0ea850d0fd2) (w 0x113c41e804d1136 0x1f7438b859680e3 0x207441a889b158a 0x486227883d1096)) (q (w 0x19ec686837d03b9 0x16e441e830b0282 0x15458341418026 0x1c441e884b1172) (w 0x5040954163889e 0x1dc3f541418026 0x1c409081630282 0x22e434f844f107a))))) (q (q (q (q (w 0x292c0824071809a 0x1df4141412180ee 0x2b445fa41418fd2 0x17e414188350ef2) (w 0x75428681410242 0x152c216869f089e 0x223c02685d51172 0x19120b1c89b00e2)) (q (w 0x2d640fe41a59516 0x216c2d68bbf0e32 0x218c216844f1516 0x113c0ea8ad10a96) (w 0x226c28688b90d3e 0x18941518a5083cf 0x7f6352839f012a 0x1f7426d84dd14ee))) (q (q (w 0x14340d281e70f26 0x190c36182d5085a 0x1a7c22781d50d7e 0x226c2a58b011096) (w 0x7f408241a59172 0x1f7426d84dd14ee 0x6943bc877d0f16 0x2c0416a86431096)) (q (w 0x75428686c30d7e 0x152c216869f089e 0xaca0d2c89b1172 0x1d6c38d83f103e6) (w 0x2a2c42d87110b5a 0x13741e480bb035a 0x1e3c53b86a509b6 0x1fa43f3877d130e)))) (q (q (q (w 0x113c0ea850d034a 0x22e42a5842d0d3e 0x223c0b188351136 0x14ea026c04d00e2) (w 0x1fdc22780630026 0x1c52038c7dd0efa 0x10d45df886307de 0x25543be894f0f42)) (q (w 0x1434452853b0ef2 0x223c2a5869f03aa 0x226c45c844f0026 0x6b4115806310be) (w 0x1fdc0388a770d4a 0x754286826f1476 0x226c45c869f089e 0x1e2c5224063809a))) (q (q (w 0x33dc3fa8779191a 0x223c216854b103a 0x1a94151804d0026 0x143434f844f03aa) (w 0x3422038c89b1172 0x1fdc08285b914e6 0x113c0ea850d046a 0x1c4026889b0d3e)) (q (w 0x14c407407180c6 0x1df410a853a8177 0x113c03180710fba 0xccc3d940639136) (w 0x226c45c850d089e 0x4ac5818077009a 0x226c45c854b111e 0x1c602680630d96))))))))) (q (q (q (q (q (q (q (q (w 0x754286812b0241 0x1a7c365889b1172 0x1b32095c04d089e 0x4ac44781411446) (w 0x754365823500e2 0x226c45c869f089e 0x9a42a0804d00c6 0x19a031c04d00c6)) (q (w 0xb544c980650042 0x22e40ea850d1996 0xdec4478055009a 0x2204247844f0026) (w 0x123c1e2889b0d3e 0x15444d850d1102 0x17f44c9402180c6 0x814361842705aa))) (q (q (w 0x15445c81d504d2 0x113c34f8021009a 0x32fc22b406780c6 0x1a94151853f0092) (w 0x1fa43f3877d130e 0x143401981cd00ce 0x226c34f844f03aa 0x87a019c063009a)) (q (w 0xcc5108c7b0612 0x1b12010c04d0042 0x16e43eb8077129e 0xb546418bc11a12) (w 0x4ca019c22102b6 0x56c01989fb016a 0x22ac67b40339172 0x132c34340679172)))) (q (q (q (w 0x134227806304da 0x2c0c3b2823080e3 0x4ae4f281b30c86 0x178432187651101) (w 0x194095807506d6 0x1c401a8227111e 0x584343848d03aa 0xcc136806702be)) (q (w 0x18c010850d00aa 0x1a7c227889b1172 0x16e40904035809a 0x15434f81d5006a) (w 0x226c28688b900c6 0xb946ab4035889e 0x18c02a80210066 0x226c28688b9009a))) (q (q (w 0x14ea019c035089e 0x332c3f480358efa 0x226c34f81d505aa 0xcc22780130042) (w 0xa6a033c8b900c6 0x8341368999167e 0x1a9456282a31096 0xd43ee40718a1a)) (q (w 0x1a7c0ea881d00e2 0xcc033844f0026 0x13444d80630042 0x3a41fc875e8043) (w 0x1afc43184db09ba 0xce4a7878b0d86 0x122201ac57d0041 0x3c4f784c106e2))))) (q (q (q (q (w 0x262c010404d806a 0x82026c04d00c7 0x113c275406792f2 0x11d41b04071809a) (w 0xd0420a86f706b6 0x1e243d284550b22 0x1f843ee87df0efa 0x1a3c216889b0a1a)) (q (w 0x328c02a8039111e 0x19c031844f009a 0xd401082851606 0x13601086e100e2) (w 0x113c01a869f1aed 0x134452406380aa 0x18e4ba806280cf 0x20d442f81f31045))) (q (q (w 0x18c347842d0a1a 0xe4447889b00ce 0x1b8440e80350042 0x8f401040638042) (w 0x123c266406780c6 0x10b44528881106a 0x19c4258039111e 0x1a3c01a804d00aa)) (q (w 0x8444d8039111e 0xd60268be28043 0xd426089530721 0x8602680630042) (w 0x1bac4c489ef0b1a 0xd643880218042 0x1e943e3894f01c5 0x141426d404d8f9e)))) (q (q (q (w 0x1d044f440638742 0xcbc104802880cf 0x16e45ca8a8d162e 0xf3c3ac40718776) (w 0x164435086a5005e 0x1e8c3ee87e91536 0xc3c038402f8d16 0x1d637381ae80e3)) (q (w 0x371a071cd0d0421 0x23f46f182a10f32 0x5aa074c00903ba 0x16400d412b80b6) (w 0x16c232846906a2 0x253c36181e88267 0x5063ee87d70e9a 0x1ef41b882290915))) (q (q (w 0x16c4c6812a82c3 0x4e40df863e82c7 0x5ae37484d71266 0x7d20b7c2e702dd) (w 0x28401483ad0df6 0x235a050c195031e 0x10dc1c441a583e6 0x16c04f812a835b)) (q (w 0x16c04f81328257 0x92c0818066813f 0x12033c2f10dba 0x2ae46b580ff0196) (w 0x4ce07983208207 0x8cc1178271027d 0xc6209fc2b5040e 0x2cc20d9c6dd16da)))))) (q (q (q (q (q (w 0x253c08c41bf96da 0x4663e487c7130e 0x234a0e6c2eb18c5 0x2a5208cc1190aa2) (w 0x1adc0eac9d1031e 0x4bc35481d483bb 0xd8c0fc81ac83ab 0x79e2e08bb8835b)) (q (w 0x1020f4ca95013d 0x2eb4236404183e6 0x23e373808e83eb 0x23c0fcc035116d) (w 0x1844052829e83fb 0x2b841c741ff8b7e 0x16e4328811e8413 0x84638f81fc823f))) (q (q (w 0x84e0fe82210655 0x323210ac2bf0485 0x1a941518ab91aa6 0x10cc57c80330fae) (w 0x8dc13d88810242 0x22e434a81fd041a 0xce136899905ca 0x83457c818100f1)) (q (w 0x2c0c3784079887a 0x226c280803300f2 0x22e434a81fd0602 0x26641098211111e) (w 0x23c45b403384da 0x7f408681870066 0xa7c33b8e048067 0x13e4625818f124e)))) (q (q (q (w 0x24241dc85251886 0x10fc0c0843f02de 0xdd401d842480f3 0x81c57c82b51a3e) (w 0x20740d388808077 0x1bac66a408f925e 0xfac23082df0afe 0x117c16f857e821b)) (q (w 0x100c206810d184e 0x164696801b011e 0x166610888f05aa 0x2972086c4bb0e41) (w 0x207418081f304a6 0x11c03280830672 0x63c308861900b2 0x23f468d829f0b56))) (q (q (w 0x5bc02d803b05aa 0x1e462a8c2105d2 0xcc41a82eb1172 0x13143758cf8808f) (w 0x1014312815d1136 0x188c3108643124e 0x2be42df83b70522 0x22dc0b78079111e)) (q (w 0x16617588b918aa 0x20c262857f011d 0xc24182868512fe 0x16468d80470b56) (w 0x315417482eb1842 0x223c16a8033106a 0xee02d803b00f2 0x30a023c6d9025d))))) (q (q (q (q (w 0x226a02cc1970172 0x249c2d2808382ba 0x22e447d83e30c86 0xae41848c4b060e) (w 0x189448088b705d6 0x1640cb85c1111e 0x1e603c803b06ea 0x65c03c853d02dd)) (q (w 0x17ba01dc03b0302 0x9d400b81ef18aa 0xa540c085c1087e 0x1e601d829315f2) (w 0x27408689dd0a85 0x2202047c4bb150e 0x23c45c881d0082 0x31540b782eb1a3e))) (q (q (w 0xa2c16a8033106a 0x16c0528d53006e 0x16ac57c8de3111e 0xec14980790676) (w 0x11b426387d08077 0xec520805b08d2 0x23f43e9846a8083 0x312c2a18299098a)) (q (w 0x2d84520805b18aa 0x187a03cc03b0082 0x10403c83e907b6 0x2eb404982fe8083) (w 0x10401d820711fa 0x2be401b82a080f3 0xec520804100f2 0x2be46f182a08083)))) (q (q (q (w 0x19dc3a788fc80f3 0xec520804100f2 0x2e1c14b86da8083 0x310c01484090f32) (w 0x6540c7800911f2 0x104c3b8857e8013 0x131c1ef807986fe 0x2412e846d098a)) (q (w 0x65405580290c32 0x63c052801b021a 0x16c57c80370082 0xec520833b0b72) (w 0x11ac2638078811f 0x23c61383e507c2 0x2ac00d8029021a 0x6540c780a5006e))) (q (q (w 0x186402d8af90012 0xec520833b0b72 0x7cc07240798082 0x23e0248425103a) (w 0x27618883170d09 0x2be4019808f1069 0xa6c27d82a300b6 0x2a5445b868f00f2)) (q (w 0x2904004888f031e 0xdca047c0410076 0x226c440881d03e6 0x1cec23940c38d1e) (w 0x236c06140e58866 0xcc447803b106a 0x23c08680c3916e 0x36454a8c270036))))))) (q (q (q (q (q (q (w 0x16c0208009031e 0xa6c520833b0b56 0x30a047c03b00f2 0x2419d80790b56) (w 0x12ec01d8a410082 0xa2061cc55098a 0x324206cc413020e 0x27406c857f0dd6)) (q (w 0x34b40a5837f0ee2 0x11a404f8b8907be 0xa6c04780c308ca 0xcec2dc861900f2) (w 0x63c02d803315f2 0x29040208009032a 0x31543e940798076 0x38c2047c07911fa))) (q (q (w 0x11b4020818f18aa 0xec520805b011e 0x6c1a18028813b 0x27430d83b1076e) (w 0xa5c0ca808f08da 0x1c0c01f87710afe 0x1040c7800911fa 0x19dc01d8a4100b6)) (q (w 0x1f0a047c03300f2 0x33c0838029076e 0xfc0478bad002e 0x31543b887030afe) (w 0x290400481950066 0x23f410386770076 0x23e0208079052e 0x6a04ec57f020d)))) (q (q (q (w 0x186c46783b1122e 0x30e1f4881a813f 0xd3406cc32f055d 0x30c00d8917030f) (w 0x23f404784bb013e 0x1040c780790cee 0xec0198a4100b6 0x545b084308083)) (q (w 0x120c272817480f3 0x12ec21e832f0932 0x6c46f82d7017e 0x361468d829d00f2) (w 0x1824061860d0efe 0x10f425d80410076 0x23bc19b80fa80f3 0xa7433b88fd1a3a))) (q (q (w 0x1e415b818f0532 0x23e01d843d0976 0x19dc47e83311a39 0x16fc1d88d74813f) (w 0x2eb205fc03715f2 0x5d657c80fb840e 0x10f4047801b021a 0x23f451f8d1a834f)) (q (w 0x43405f81a703df 0x10401d808f0036 0x1e603c843d0302 0x12ec48b8017030d) (w 0x2940f7408f887a 0x10f40c08079011e 0x1e6020803b0066 0x20603c80330101))))) (q (q (q (q (w 0x23e47b80d10d01 0x1afc44082451611 0x15fc08380290ca6 0x1a3c040808f1172) (w 0x309c06988b700aa 0x245c234834d152a 0x1e43218033106a 0x244478d3f002a)) (q (w 0x1040f785bf0c42 0x1d92040c1810076 0x190c44080bf80da 0x20d445c8695091a) (w 0x1884004888f01a3 0x7bc2df80810302 0x1e4019803b0082 0x117408880da830f))) (q (q (w 0x23dc32b838107fe 0x2042638187049a 0x16fc03c8621051a 0xec02081ef15f2) (w 0x185c5b0846c8103 0x1040f780810662 0x194404e40818076 0x131426383810052)) (q (w 0x1e41078917081e 0xec02081ef15f2 0x194c1a3833c813b 0x22e42bf81070052) (w 0x223c3478643106a 0x23e04780db916e 0x41e20884050b41 0x41c21186eb0b51)))) (q (q (q (w 0x2741a68461011e 0x1adc01f81950c2e 0x35c067829d01d2 0xcc00b808101aa) (w 0x7bc2df818100f2 0xa7200bc03b0082 0x2063558a95031e 0x5d2004c00911dd)) (q (w 0xec02081ef002e 0x2b3c2c9887a811f 0x1fa43f687890f4a 0x22e406d81090d7e) (w 0xd6c20783810ca2 0x150c1d88d3f041e 0x190c01d84fb08ba 0x16fc01f8af90082))) (q (q (w 0x1a3c03c80550066 0x1234004888f116e 0x27c00d403f898e 0x204097409d869e) (w 0x204262803e8103 0x23c04e846b08da 0x7bc57c8181002e 0x2eb200bc03b0082)) (q (w 0x190201fc46d01aa 0x2e4480803f069e 0x5c306829d0382 0xec0f78af9040e) (w 0x315432040178082 0x19fc02f403f802a 0x131455883210022 0x2be400b828f0076)))))) (q (q (q (q (q (w 0x17c5d6846880bf 0x29bc01f801b0376 0x81c0c0834f069a 0x3245d6403f95f2) (w 0x81c00b803f08da 0x3014152403f95f2 0x22dc27d80550a86 0xfc5b080fa80bf)) (q (w 0xec00b8af9052e 0x1bac09980068103 0x6ec040805f0b2a 0x2d841f488df0036) (w 0x190c01d8625007e 0xa3c14b80790082 0x8b2003c01715f2 0x18841988207098a))) (q (q (w 0x2be414b85bf000e 0x10ec35f403f802e 0x2cd434a84df00bf 0x13ec2a180471172) (w 0x223c03c80410c86 0x81c04a803f03ea 0xec41cf81810012 0x16fc00386210662)) (q (w 0x2600b8af9052e 0xcc40048b610121 0x16fc14b80070c42 0x1e00b803b15f2) (w 0x23dc447803301a1 0x1e46f180410156 0x5c01b8d1b04ba 0x150a004c181000e)))) (q (q (q (w 0x19cc45b403791fe 0x22e459a80370a72 0x309a01bc4fb0546 0xa640048037056e) (w 0x378c055861511ee 0x1c47e8d1b014a 0x190c01d8181002e 0x168a003c0790082)) (q (w 0x16408184c50dd6 0x2ae4065800501e6 0x1c02d8d6b087e 0x17c27040058076) (w 0x1543478643073e 0x274c37740099172 0x245bd40178c4a 0x15411188b9002e))) (q (q (w 0x1e402088b70d1e 0xa8c081888f0852 0x35ac21f8ab9012a 0x1401d800700b6) (w 0x334698400598aa 0x282448088df06ea 0x26500848a800f 0xffa00bc67703fd)) (q (w 0x19e41bb835d0a2e 0x5bc1db8622806f 0x5c47e81530522 0x1421c80071202) (w 0xee46f86e70342 0x101a01fc6571239 0x2d4c40c87e900de 0xfb45fd86c7049e))))) (q (q (q (q (w 0xcc41a866703a6 0x22e434a86430436 0x20f459a837b111e 0x104329816e8083) (w 0x7c406984390c6a 0xa7401f81e105aa 0x68406689010c1a 0x1401d88df0dce)) (q (w 0x199c0bb80368083 0x182c47e8005107a 0x103c00440378c1a 0x10401b80250822) (w 0x183414e81e1007e 0x240401986790076 0x237c37381a1019a 0x9616a825e8013))) (q (q (w 0x19ec114883d0066 0x5c41e80090412 0x86c003890111be 0x282400286e70342) (w 0x840028870800f 0x1e00388b7000b 0x1600380050335 0x1437382bb04a1)) (q (w 0x8445b819b107a 0x3641a9400790e2 0x12ec21e810d08d6 0x223c05f86008013) (w 0x123441a8097020a 0x1afc3f389870d0e 0x22dc381805500ee 0x22e400283cd09de)))) (q (q (q (w 0x9dc4c080331316 0x2fc41a4037800e 0x123400283cd0066 0x1403b888f1102) (w 0x1540cc887a8077 0x152c6348134807f 0x223c58185dd0083 0x267c0a280770ae6)) (q (w 0x8f415a82731172 0x1c1038005079a 0x49410d88b7006e 0x1c0c0034047800e) (w 0x17e01b89ee80b3 0x27ba037c00700ea 0x76203ac037046a 0x1fa440b84330b5e))) (q (q (w 0x1afc0ae86011616 0x223c37088b90242 0x1403b83cd0066 0x16445b8055008e) (w 0x1c02f81af00ea 0xa2427d80988067 0x54090800f065a 0x56445c894b0032)) (q (w 0x131c0198039087e 0xf3445b805500be 0x11c01b8007000a 0x1e037807500b2) (w 0x2c0c45b86251411 0x34c2003c005000e 0x8445b819b0872 0x20c45c400f90e2)))))))) (q (q (q (q (q (q (w 0x544447827714d6 0x1458184bb00ee 0x3c2bc88b70932 0x3c0038390801f) (w 0xce3c38a18801f 0x172201bc3350309 0x1c00286e105d6 0x4741b64047801e)) (q (w 0x1be381881080bf 0x11c45c81510075 0x1640078005135a 0x331c002c0070722) (w 0x10fc0738070800f 0x31449c400f8776 0xee6868ab706d2 0x212c34e86970635))) (q (q (w 0x743c34047800a 0x9dc4cf885e80b3 0x1b84640407193de 0x142c681af133e) (w 0x2d6c158407180e2 0x11c002884b10ce 0xa03ac01306f6 0x212c59e84ef0ec2)) (q (w 0x1c401a4079800a 0x28b201ac079116e 0x154433881100b2 0x328c002884b0042) (w 0x1e6091805480b3 0x16ac11c812d1031 0x204440b848f0562 0x1442588130322)))) (q (q (q (w 0x25e43708123008e 0x1ea2040c6b90b4e 0x4dc3fc40838dc2 0x1d427d84590106) (w 0x204370811f16ca 0x22dc4b182771946 0x1ae42d3897900b2 0xa8c6c040758246)) (q (w 0x16445b807504a2 0x8dc37081230072 0x20435c85a712f2 0x1c4370897500f2) (w 0x15f441a4059806a 0x20d201ac03500b2 0x214c01088b71292 0x203a02cc071006a))) (q (q (w 0x132c0bf87a9135e 0x2164373802b10aa 0x214c01088b70336 0x1d601a805900e2) (w 0x2ec12982590e61 0x13f43c286e7101e 0x22dc015888f10b2 0x14425805903f6)) (q (w 0x214c010819b0456 0x1d43d8803500e2 0x66c03a87b100fe 0xd44298021116e) (w 0x1d8445b405980e2 0xd442980758042 0x13bc001407980e2 0x840cd88b700b2))))) (q (q (q (q (w 0xd403c807110a6 0x207201ac0051096 0x1442588a50ab6 0xd4251842d008e) (w 0x840cd889b111e 0x94c13b814c80b3 0x131441a868505b2 0x48c45c88670e3e)) (q (w 0x212c0cd801d0e96 0x127c5d04071800a 0x66c00e8787006a 0x16403880051096) (w 0x1e644781231172 0x21b438f849f042d 0x1c4219855500f2 0x14425801d0f0e))) (q (q (w 0x1644478035070a 0x1bc09188b90336 0x1be02c80dd1136 0x139c0a584630011) (w 0x2625d8035070a 0x1be03789851135 0xca004ca490011 0x212c40e8881003a)) (q (w 0x223c4528035000a 0xce00488b700de 0x162412f40719292 0x20d416c800900de) (w 0x1c6002884b00e2 0x31542ed81df0049 0x1c445c86e10066 0x2603785890012)))) (q (q (q (w 0x1640048a8f0069 0x962c08d568013 0x1624009800500aa 0xce00480391172) (w 0x22e400980050049 0x1f9a012c0090072 0xcc6b9881d0316 0x22e402380051096)) (q (w 0x2401588b70072 0x226c38180128067 0x34f2019c0090066 0x212c0c587e70216) (w 0x22dc45c8013000a 0x1545f980390056 0xae0048033006a 0xd41c284c50e89))) (q (q (w 0xaa004c0090026 0x260198009004a 0x205c24b8241164d 0x1d343c4801d1026) (w 0x212c58087e90fce 0x1540048035000a 0x212c2c080028027 0x27ba001c499000a)) (q (w 0xd41c280031316 0x960df81b28007 0xd22015c9ed0069 0x1f9c1c480970552) (w 0x1b0c2d585b919a6 0xb6400980550282 0x22e441a8a89116e 0x262c0b284ef0e06)))))) (q (w 0x11c002884b0056 0xaa001c0030012 0xc0fc40099316 0x2427780068027) (w 0x78026 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,16711852212),(2,2039995),(3,16711942324),(5,959373385405841557),(6,1711436586065240109),(7,4766938251655293107397432337391778),(11,71637525804301904147398813),(14,229256563482677),(15,990910129817362633),(16,16711131221),(17,29017651170518961222033452),(18,140204712976599),(19,1139541013356257449),(21,2039976),(22,68010047306144916444643484),(23,1039908021006615114666025353268),(24,62642404904658560582902644894629290060),(26,2039880),(27,23576193511987594215571486),(28,2089179),(29,65289927318518904305131699),(30,1117019715409453145),(31,103371422682218919239426103),(32,38388007008282538612105307),(33,124826276785102732720005151),(34,264947581410851137839155339314),(35,2039931),(37,102816485286052),(38,113945944521166008970051615),(39,25692477869176789232009237),(40,959378883836551337),(42,15034138719),(43,77682671429220762410827912),(45,14295916706),(47,128654538793125),(48,102816485286051),(49,856691383371008016592323362893),(51,631425892858780330892729966758),(52,12618716983882350756022),(53,11437553313642615029791),(57,12544200351321898524740),(58,16711589973),(59,16712024175),(61,16711590014),(62,828757450534731939),(66,113945870729686114638684245),(67,15385134055458284953650),(68,11437553315291949621270),(69,12214804537),(70,216059739791394),(73,12080865429),(77,945824577910173681840449503262),(80,8670884048183659610267),(82,873801142919995547),(83,8523418196279563821224),(86,9408879919618994905257),(88,1008923976489754678),(89,139104865419315),(90,1040442027123564713),(91,140754468823253),(92,15906611389),(94,470971068452286386016636526280717447315474),(97,1067471873238515917),(99,139100503318692),(111,4564091871488995859241042160550037),(112,64382458077957500022702242),(113,8670987645270283952290),(114,302086991736611107298003533846),(117,8744752085973725454484),(119,945879886451073128450752921631),(122,1013428127953748061),(123,77380587575313836036235448),(128,963871487609323683),(130,1711496509650845788),(135,75264155630660150466355368),(137,1067480119575486633),(138,206720400826456),(139,17114652897),(140,65139818576356007863873413528689164318),(141,32039412254177979615526942),(145,17114800353),(146,136904298897589),(147,103915862737067),(148,8523341629039725543619),(149,8117540287063193460898),(156,139103322210485),(159,842272647664648340),(161,8523355144236184281237),(162,8523418196279832281269),(164,140203505017057),(167,31132976175410885589000222),(171,1148518522240229545),(176,69823805010983479823114390),(177,8117540287063461896354),(179,14362091615),(180,12483289211),(181,139103321890981),(182,136354475966553),(183,13825990843),(184,8302007727800892956829),(188,1139537714083176617),(189,945879886450947027661186547759),(190,9445881522746249674933),(193,4095654622004349616158),(196,1638521),(198,71335294173751263377039523),(201,1058459173606678686),(205,16711950460),(206,302086991625912614161505247282),(207,69823804983961882663174342),(209,1058472920723415221),(210,945879886451073128450752946223),(213,8117540287063193477299),(214,69288483989305655364324813164920455198),(216,9335047897981899915421),(218,69823805024494279309467846),(219,1153060608331391145),(220,140204713009383),(222,104466155479210),(227,11437553330685313744951),(228,9445800440359764328632),(230,1148547113099706555),(231,2031816),(232,4464535452037144952888),(234,626469599635634616806730596539),(235,100067035119783),(237,14228070489),(238,626469599672591155348932886715),(241,1058472919515340958),(242,1720444883825311806),(243,1071986469458370723),(244,9335025395928023793826),(251,1387139475112747028),(256,1032479775090467379492092862519),(257,128657827389637),(261,9372081019710080008285),(266,8744716069821694279861),(270,12544348968460132958285),(271,1040434880298000553),(272,127006143865001),(274,32342234072453138260385847),(276,14430134434),(285,12544781314024360525844),(292,136904902926536),(302,1022438076189417620),(316,8523413686082866700457),(318,945892580172179104599559045199),(319,1040449724912951465),(320,614088083216772623535689056406),(323,1040455223477985475),(324,65289853518031811457220764),(339,1040456322788008085),(341,1711437685778243629),(342,1711436584387567645),(350,102816485318825),(356,139103993340117),(360,12080586809),(361,1040455772226904233),(366,1720444883153936415),(368,58639912860837070832418975),(369,123157987205278),(374,1585320401457291293),(375,123153825914971),(379,8523413695980551971017),(380,126456051998774),(381,7527100343922078220436),(385,9408879932815282159817),(393,8523409194030191943849),(394,4464548965035050205204),(402,954852191914614933),(415,954879131828789412),(421,68312057364085944201273480),(427,14362288217),(428,1040455773703422110),(431,36876702051712625482850357),(434,968380583385489559),(435,4259907893365913860200269024761600356676862018),(442,1058449279075770522),(449,963870937585008791),(451,4464535452037144838166),(452,1878068121400131634),(453,13624737989),(454,38386973832960382882734102),(457,127008827957397),(459,130307833028780),(460,15704998011),(465,32342123319908009335046172),(480,959378882964111529),(485,7140250009032021575736528674111565),(491,1139515171880190122),(507,9445881487010645278889),(510,1720444884831821886),(525,1022421581300048022),(527,1008928926440472727),(531,9187518997881305866403),(545,1697926884614660158),(547,945879886451073164184880848927),(549,69823768117495333209653455),(550,945889557857630063078484361247),(552,8523409194030192017609),(553,2031784),(557,1040449725584162985),(573,9187537021625664159913),(575,14967005335),(584,1153060607929000124),(585,1697926885889761367),(596,38388007003778938246455352),(601,15033376857),(616,8671010170416655884454),(619,16980467937),(625,1540284404982276151),(639,628943363761993171978040287433),(647,14020088513048997175325),(648,1711437685778554957),(652,1139534415213011092),(653,123710025162926),(665,1062978719843999914),(666,139103322218668),(683,1720444883556851791),(684,124826276897692723404488783),(686,29017724957496355705962526),(689,302086991293758629194781614118),(694,140202833862830),(699,9334971342286396809370),(701,77077802691065819533222057),(705,129206710608035),(716,846779546430947482),(723,117661972283475),(739,11363640236558076231700),(744,2474696634492708073595776679690260),(747,1008923978503028819),(751,1040444775902650537),(756,9298167936026592124982),(767,206716306989109),(769,1630371791967707210),(790,127007687352483),(795,16913375466),(796,1071985919098437741),(838,2089050),(845,990910679572709462),(858,1139540463198109877),(875,9372081013107238641757),(887,115461086585174478713471070),(889,544982288182976562),(900,213310356422684),(901,3416427),(905,1860053722890649650),(906,213860246470686),(908,217708537167902),(910,4686036005155968368732),(913,1153061708111732919),(915,12215083159),(917,140202833797303),(918,127006881923183),(927,3416373),(929,1878068120326152227),(932,128656686538949),(939,71637488735172821102379162),(940,4021732515179359797276),(947,3252551),(950,8744603470484557111450),(958,3449173),(964,3449175),(967,3416411),(971,1139539913106489500),(974,102816686710948),(978,3514721),(981,3416421),(990,8523413693780588830883),(1004,37783433413506081285963832),(1013,1720477324451766382),(1048,206716306907192),(1073,1720444884831944751),(1076,56494157432493618276235927470316158996),(1105,11437819095290332250150),(1107,963872587053187123),(1121,38387859308217061452742711),(1122,2031846),(1129,215509513912350),(1130,1062978720179380399),(1131,945879886451073128450752921647),(1133,104466155479194),(1134,12618117933655399260215),(1135,139104127639708),(1139,3383607),(1140,3088695),(1144,216059135492124),(1145,14228349077),(1147,140203773485214),(1150,13020651699),(1151,139101912670395),(1155,14698569890),(1157,100617059377302),(1159,8671010170415783207082),(1162,11437373172956122243122),(1170,130305752391836),(1178,140204713017525),(1183,1040449725718405270),(1186,8744747599968431874196),(1191,3383679),(1194,3416405),(1198,210564597612600),(1199,16980213949),(1206,1720444883154198590),(1211,17181909173),(1216,136903627808952),(1219,3416445),(1220,17181909161),(1230,8781690615065019236521),(1232,1720444884026613847),(1233,855787295844245658),(1236,3449209),(1240,3383639),(1245,9408879927317589729454),(1257,1724948484660756540),(1260,1071985919434350793),(1264,828761848849703048),(1267,1139511872942653588),(1283,206716306915381),(1289,123159664599129),(1295,12544200349672563974164),(1297,1720480069539807326),(1298,1153022121666224288),(1308,11363577186163293044772),(1312,1071985916682657955),(1324,1040453574143418569),(1325,140204712902839),(1329,1071983720075174051),(1339,1711437685778645084),(1340,1693419986183954488),(1348,102266796671027),(1354,139103053717676),(1355,846821716927331460628863402039),(1357,126941823295046977894154269),(1360,15906717853),(1373,1071983720075436227),(1375,1711436585126076507),(1381,1071983718196175017),(1382,12544348970109601751060),(1383,12618144953603694714950),(1384,14093884496543492792351),(1387,14020088513049399828509),(1388,1711436583985127484),(1391,1004406083547447455),(1394,1148547113099509926),(1398,12618117933655130783799),(1401,130857387475139),(1408,1720444882952609847),(1409,15704498285),(1419,8670987650768714547362),(1420,1720444882751512638),(1427,12617996333166656798775),(1428,959367887847833757),(1441,1376377),(1447,945824577910286286124113838110),(1451,1878068121735675954),(1455,130305551278274),(1458,140754468823260),(1471,1139515171880214698),(1484,1040435979809603753),(1485,846779546229661850),(1486,103366625961301253300936735),(1491,1711436585058967643),(1496,11437233557519181594646),(1498,140204712886453),(1506,98966986522773),(1509,124259244089522),(1510,140754468700347),(1515,1153061708111470767),(1522,102265051635863),(1530,8376949635118416150647697652203550),(1533,314473646274709936676339695666),(1545,1148547113099649225),(1548,17047715963),(1553,71335294344902343740719266),(1554,17114603679),(1555,123709890928812),(1558,100066162565269),(1569,121510733455532),(1573,13691756731),(1577,6936804533563976655011),(1597,1040435979809628329),(1599,131407411994782),(1605,8523418197381021769911),(1607,1040432131183288470),(1618,139104060407995),(1621,8265105217605241397306),(1627,16913350765),(1632,14363033683),(1634,102265185853589),(1637,14094321396286896422974),(1641,1711496509650845756),(1647,113811936993429),(1661,302093943207629827955778584631),(1669,9371900854832117121108),(1670,13020602547),(1678,8707921672961711890605),(1680,128658296529007),(1685,122608030015637),(1686,106663500767381),(1691,6936804533563976687785),(1694,1720477324451766366),(1700,8265105231898758324310),(1704,9298167936026860560442),(1712,138553499222109),(1721,14094366441079263150174),(1729,8265096208206829166646),(1737,918838790138970266),(1755,1067457577842262189),(1756,14094366441079263150142),(1770,116559172567189),(1774,71032730672951778725888163),(1777,986394983572717723),(1791,846776247090700436),(1796,591806371509156780774545195171),(1798,140202833854647),(1799,131407344877727),(1818,71636677078431928614756508)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2458785 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x48c37589891a15 0x1c0cd80030042 0x1d44384003800a 0x17b401a40078006) (w 0x9cc4c080068013 0x49402a40138006 0x9cc4c08003000e 0x2292010c0070006)) (q (w 0xc0d180098012 0x18b40078d0c8067 0x1400485b90cf6 0x3e003843f0006) (w 0x16601a83850491 0xe3412b89e11005 0x3c41a8c4300da 0x212c44080590066))) (q (q (w 0x14008801304e6 0xe401a83851172 0x49444d8003000e 0x43a007c0070006) (w 0xc00380090026 0x14112884a8067 0x223c01a849f0042 0x15c4c44059801e)) (q (w 0x16441a84270066 0x2401a83850022 0x49444c801310f6 0x22e2008c003000e) (w 0x1b8445b8cb70082 0x3c44780470dce 0xc4bb801100ee 0x81423d802a8023)))) (q (q (q (w 0x2600180090022 0x223a008c0131101 0x1fa43c4800f09c6 0x1442582d90d86) (w 0x11c00488350042 0x1fa43c4803f0022 0x11c42582d90d86 0x4c0108125006a)) (q (w 0x3c4478003000a 0x1ec0048835000e 0xe460c40038006 0x223c34788b6800b) (w 0x23f41704005800a 0x260018452800f 0x3832007c0031189 0xc0b640118ada))) (q (q (w 0x11b425c8b5e8027 0xc40f402188d2 0xce00184ce8057 0x22d201ac0030dd9) (w 0xc41b40398006 0xf6001803c807f 0x2ca020c003039d 0xc14040478006)) (q (w 0x19f412d82f88007 0x16627c888e80af 0x1ef2037c1db0071 0x14e400f40718b7a) (w 0x1de0cb80a080eb 0xbea03cc5b9121d 0x16e4268407b84e2 0x20605c81c880ff))))) (q (q (q (q (w 0x112a041c2cb02f9 0x10b4031408f887a 0xb6261802c80c7 0xa22048c1c11c69) (w 0x1aa407b40958882 0x26617b84fe812f 0xc204ec2550349 0x1456b40318d1e)) (q (w 0x10fc447409f8d3e 0x2ae222888e8143 0x223a059c907111d 0xeec44740b98766) (w 0x2fe1d5888e8177 0x223a062c571111d 0x147444740cb8772 0x33e28f888e819b))) (q (q (w 0x223a068c521111d 0x157c44740d38a46 0x36e2b0888e81b3 0x223a06ec565111d) (w 0x14ac44740e78aea 0x3ce293888e81d3 0x223a057c0af111d 0x28c44740a98152)) (q (w 0x3de274888e8147 0x223a07dc52d111d 0xed444741038a4a 0x4266f1888e820f) (w 0x223a085c4f3111d 0x13dc447410d89e2 0x20e36e8082821f 0x18a047c567011d)))) (q (q (q (w 0x5404840638d32 0x25e29880968123 0x21201dc4b90075 0x337c08540858a9a) (w 0x43a088c2030e92 0x50a08ec10d1a56 0x47e245809306ee 0x1ac435780e912bd)) (q (w 0x39c06280288243 0x16645cd805e818b 0xba091c8f300bf 0x71401b402f8a96) (w 0xa6c33c810a806f 0x42a092c0af01ba 0x2a4087412d8212 0xfe168803e825f))) (q (q (w 0x36e06580db0219 0x186a099c0a90215 0x5bc18e41358196 0xa40c98078826f) (w 0x120c0aa822880f3 0x1fe2b3837900fe 0xfc16882530055 0x186c05c801a8057)) (q (w 0x16e43298134807f 0xa46258006826b 0x32c05d80b902de 0x23542dc81e70c36) (w 0x5bc07b8d92800f 0x1e207bc18f1a3a 0x308c087810d01fe 0xa7a03cc1350172)))))) (q (q (q (q (q (w 0x3fe33b85bf0212 0x3de07f853301ed 0x186a07fc5bd14c5 0x268a084c0bb0b7e) (w 0x23540b78029015e 0x16a09ac2b5026a 0x3820a0c67918a6 0x38633b85c10b7e)) (q (w 0x820a1c0cb0219 0x2a410a812d178a 0x43408580bf020e 0x41e07980a1018a) (w 0x24c0858409021d 0xcc23480c3042a 0xb9c5e6830d020e 0x3cc0508ca502de))) (q (q (w 0x43e1c5846c820f 0x43408580fd198a 0x41c0b486c30a8e 0x3f607980a105aa) (w 0x5a405487971159 0x28408586c303ca 0x3a083c96d01e6 0x4b6349887f14b2)) (q (w 0x4b46dc8a5900a9 0x5a40108cca825b 0x1e5c05d80a90192 0x284085810d025a) (w 0x43a010c0f30d6e 0x3cc05087970192 0x2f9408f8db88193 0x3f40498b7f02d2)))) (q (q (q (w 0x2a841c5892508da 0x3cc050810b021a 0x42c01080c900aa 0x2842a3854d021a) (w 0x864b680f30d6e 0x102405d816f0aed 0x1e5c31980a9025e 0x32607986b70142)) (q (w 0x22b207ec34d0251 0x79408381690192 0x864b680210d86 0x11b4690811f00a9) (w 0x42c1ec80b917ca 0x1b0c3608547021a 0x257c15d82cf02d2 0x25b405080f30042))) (q (q (w 0x11a406a86b68043 0x15ea083c01b152a 0x43e52c89bb0cba 0x402083c63b020d) (w 0x3c45ce410182be 0x2b6056800e81e3 0x21ea08fc1630035 0x1192096c96d1632)) (q (w 0x446050811d0222 0x21ea0a5c21f001d 0x5364d086bf0a96 0x138c420415192ba) (w 0x284088846882a7 0x566153867a8223 0x22040fd85af0339 0xe6442588ad106a))))) (q (q (q (q (w 0x2b6056800882bb 0x1e5c1ba801503d1 0xb0c5e281e882bf 0x356049815f01aa) (w 0x1a6c02d85550ddd 0x57e34a80d508d2 0x23f4083876d0d6d 0xd4406a809311fe)) (q (w 0x281a049c465069a 0x2f206ac81d06ae 0x6b2000c0010652 0x41b385d90e86) (w 0x3c42ac87190ece 0x1e3c34a8433159e 0x72c35e89b1129e 0xb5432181dc8003))) (q (q (w 0x3f205ec6c30d7e 0x24fc02040f18176 0x546509815082cb 0x5b66ea88f30ead) (w 0xfa054c0a906e9 0x5b4075403f91be 0x3ae16082070a6a 0xdc4565851b0625)) (q (w 0x5d6055845082db 0x9e20bbc44314f1 0x53c1c4417d8b72 0x5fe4ec800e829f) (w 0x228c0fd80ef029d 0x67a0a7c84b106a 0xdc42dc807f08b6 0x1fe25e800f0012)))) (q (q (q (w 0x21c4440849314f1 0x2bc06e810a8303 0xe6467d8850830b 0x62e16086b0830f) (w 0x239c04480650005 0x13404d40658f8e 0x142c1e540898b22 0x23604688d28137)) (q (w 0x218c2ab83270235 0x1e9404d845509b6 0x25543c7894f17ea 0x1f243e387cf009a) (w 0x1362a5842d0d2a 0x2512027c04f0b8d 0x7041cb895f023a 0xb2405081210922))) (q (q (w 0x26e3748531179a 0x20d442582d902b9 0x6dc004411b9172 0x51c396411d8dd2) (w 0x158c5fd812186b6 0xb642aa8433008a 0x20d442588810b5e 0xac1cc88b9115a)) (q (w 0x2f34164811d1512 0x11604d86e90a62 0x26e41a825b0235 0x22022c045001d) (w 0x14c409c411b8782 0x10f452c80de823b 0x592047c08f096e 0x1464047856b185a))))))) (q (q (q (q (q (q (w 0x116022811d001e 0xb4c647839304b9 0x10426180090356 0x11600780450a62) (w 0x135c37480eb0315 0x9c5a1408f8a6e 0x23c04d40df8d6a 0x135c02280df01a2)) (q (w 0x31e0b580c6811f 0x14c2e8408f811e 0x22b2068c6930b5e 0x7cc06880df89ae) (w 0x21c441a8cc1103a 0x23c01580451172 0x11c135800881d7 0x207406f811d81a2))) (q (q (w 0x23c02288711982 0x23c16840df81d6 0x474456408f81be 0x60a06fc871103a) (w 0xe1c0e583fb01da 0x21c40c0817703a2 0x22e2075c8810aaa 0x200a047c00f011e)) (q (w 0x3b637485f5036e 0x10b406c84510081 0x7cc068811d8852 0x22b4076802b103a) (w 0x23c0228871106a 0x37a068c8b9001e 0x31c40e8261023a 0x23c022800f10e2)))) (q (q (q (w 0x102022c8b901a2 0x7cc5ab40c780fe 0x34641a881d114a 0x11604780c70089) (w 0x257c061843d06ad 0x123437484910d5e 0x116022806f0a62 0x20d402a88c31095)) (q (w 0x30e16c8020811f 0x37e41a889b1096 0x57c35482ef0179 0x2dc15d80450972) (w 0x2aec47e40b78d2a 0x1dc07e80a4817b 0x16c05e83d70536 0x29040ea8797002e))) (q (q (w 0xb5400782bb03ba 0x2dc0a6812d0c86 0x1f1c4a780410d2a 0x5e022802b0cfa) (w 0x28406481330f2d 0x5e15d801701e6 0x12e423780930d35 0x288c14d4077887a)) (q (w 0x24fc52c87270a8e 0x5404a88fd001e 0x12e421e8075020e 0x19f43e3894f0576) (w 0x220200ac6950056 0x4b440e889b0002 0xe1434a8015029a 0x1f1c4a787c904f6))))) (q (q (q (q (w 0x6022802b0cfa 0x2c9c6b981210d7d 0x220402a806d1762 0x26c4473894f106a) (w 0x2a5a00ac67d0f8e 0x1a4c01088330d76 0x207400a86691136 0x5c00080f300ee)) (q (w 0x19f43e3894f1362 0x602080450056 0xaf454a8179001d 0x16e404c40018002) (w 0x253c1778d3c802b 0x5e015867d0f8e 0xf02010c001008a 0x34f203ac0750076))) (q (q (w 0x1140a6812d0d7a 0x11b203ac07502d2 0x1742c180e3069a 0x9c407081410f2e) (w 0x22c4ae405d8596 0x4020802100ea 0x1d605080f08043 0x19f43e3894f01bd)) (q (w 0x104022805d0056 0x17601080f30002 0x226c05880c31955 0x15a03bc0451a7a) (w 0x1fa44d480d502f2 0x17408884b900ee 0x104000802101e6 0xf5a000c0450966)))) (q (q (q (w 0x32c30988fd02de 0x1adc3cb812f0176 0x63407b40218576 0x237c00d818f03da) (w 0x15e15d80fb01d2 0x843cb80a90165 0x192010c0570576 0xfa02bc8c30a8e)) (q (w 0x42407d8d0d1a6e 0xb2c2dc802702f2 0x48c4f3402784e2 0xfe16582070f3a) (w 0x19f444d84fd0099 0xa2026c0130056 0x1760a1810b015e 0x114438804d0041))) (q (q (w 0x5a032c5f90002 0x253c69e40178026 0x4c015867d0f8e 0x1de0328001008a) (w 0x1c9c1b280bb00b1 0x1c42dc816103c6 0x151c00780598156 0x1940c4801700ee)) (q (w 0x26c403480450002 0x4c015867d0f8e 0x22200bc001008a 0x152c27e886300c6) (w 0x1e3c34a804d1136 0x1e943e3894f0f92 0x4c015867d0f9e 0x6a43238868809b)))))) (q (q (q (q (q (w 0x1ac51c82ed0d7e 0x5ec34980530de6 0x20d4456881d03e6 0x7dc04640638056) (w 0x1a4c0298389013a 0x22b440e85af03e6 0x154439f802b106a 0x21c444d80630aa6)) (q (w 0x253c3e4873f12aa 0x1f3c3d287c711ce 0x114009802b0cfa 0x5e200bc0170002) (w 0x1fa4007877d0476 0x1a5421682ef0d86 0x23cc46d82d50042 0x81c01f89e70092))) (q (q (w 0x114000801310e2 0x312010c01704e2 0x9e01380590caa 0x20d4425825b1185) (w 0x8402280010026 0x253c473814e807f 0x22943e487c70b5a 0x154401386970cfa)) (q (w 0x212c16c825b0a96 0x20d4438889b00aa 0x1140008013007e 0x9e01080170312) (w 0x3ec074832500f5 0x2ac0bc80710006 0x152c02a87eb1a42 0x253c69e889b0a8e)))) (q (q (q (w 0x8401381150f8e 0x40098189002e 0x237443d4001808a 0x10f40ac4003905e) (w 0x60008008802f 0x8605580c500b9 0x15642ea809d0305 0x3444a788e70086)) (q (w 0x19f421987c90f8e 0x20d4509888102a2 0x1a5440e802b1136 0xae509808e804f) (w 0x4135817d0081 0x9fc020403f801e 0x2d401940638002 0x3cc16a81111732))) (q (q (w 0x220466081e50866 0x3c110806302ce 0x22b434985af0e26 0x41358047007e) (w 0x20742ff87c7129e 0xce00480451136 0x401982cb0295 0x39c1ac40018012)) (q (w 0xce2dc805906e2 0x392000c0011171 0x22b434c85af00da 0x226c50981671102) (w 0x1a3408b80250372 0x440e883503e6 0x56c033403f801e 0x961358a5b004a))))) (q (q (q (q (w 0x49c31083db12bd 0x204123841b063e 0x23dc5b2841f01f2 0x1b44208872317ae) (w 0x1b7413582f114b6 0x289417183f6808b 0x114707866303d6 0xbc43688411004a)) (q (w 0x242a012ca5b0dba 0x1cac61281570706 0x401f80250022 0x25c5da40118012) (w 0x23dc3674025926a 0x19dc6ff8aa1162e 0xbac16581b101ae 0x20417982f50052))) (q (q (w 0x2ed436e893504e2 0x6a01fc0010022 0x9c4012803f0122 0x40088083126a) (w 0x5402040018012 0x600080388023 0x3640ba4005800a 0x16c410e804e8037)) (q (w 0x96337866d0b66 0x212a01fc001116d 0xfc00e80090442 0x2202022c67d0f92) (w 0x3441a802506be 0x261c4aa8045007e 0x1433e87c90e7e 0x141c03f8104804b)))) (q (q (q (w 0x261c012801b007e 0x1440e867d0f92 0x10440e826100de 0xca022c871001e) (w 0x261c13f8105009a 0x17cc3e480251ac2 0x4c33e80090082 0xfc022881d1172)) (q (w 0xc52009c001000a 0x4a012c89b00a6 0x11440e80250d1a 0x3c438881d04c2) (w 0xc433e40138072 0x11344318182804b 0x10cc2aa89a10ab2 0xd5c00289b1129e))) (q (q (w 0x220404385d51102 0xc600287c70f92 0x22b432183a30c05 0x111c018807f02da) (w 0x88441a81f3013a 0x74385884b0082 0x143c3e388e7129e 0x143e48987001a)) (q (w 0x217c257827c8063 0x23c4223801511a6 0x20d40138b0310c6 0x14042a58ba70a22) (w 0x212c44d8221157e 0x7400480130062 0x1e943e388e7129e 0x261c006850f0f9e)))))))) (q (q (q (q (q (q (q (w 0x1401f881d0f92 0x151c07a871c804f 0x24fc45686431a5a 0x5b4143807114b2) (w 0x4c02080d5018e 0x24259867d091a 0x22e4013867d007e 0x31fc06e805c804f)) (q (w 0x2c0c003c00711aa 0x4c401b40318c4a 0x180c2e986050c8e 0x190201bc0050b5e) (w 0x1c63f80bd1b6e 0x49401b88ad0b72 0xf44020891505aa 0xa8c01183c3078e))) (q (q (w 0x29dc35181f3088e 0x212c1108031106a 0x744a788e7001a 0x1f1c3d589870e16) (w 0x113c44080d50f92 0x4c06685890142 0x1e0028001007e 0x1e003801b0081)) (q (w 0x10c38a83fb164d 0x218c3848221106a 0x2a6c00685111096 0x261c00e894f1362) (w 0x12a43e487c71352 0x15450988810cfa 0x2c0a011c0051136 0x2672008c0230022)))) (q (q (q (w 0xb540108655032a 0x27408c8b4f115a 0x13ec110883515a2 0x27c53b884b11e2) (w 0x253c473800d0a22 0x1f243e38987003a 0x19f2006c0050baa 0x44006801d8966)) (q (w 0x1c01f889b0046 0x24013881d0026 0x3608b80079172 0x5fc4408a130049) (w 0x2c0c31785c50ca2 0x46020889b0d1a 0x2afc3ee89a90039 0xfc006889b0022))) (q (q (w 0x1e00780070d1a 0x18da006c0050d41 0x401a40118002 0x7600286c08027) (w 0xff2011c0050711 0x143ec4025800a 0xc600280ee804f 0x32da01ac00519a5)) (q (w 0x46a840378002 0x11600085e88087 0x82a023c0010dad 0x1446b40018002) (w 0x160028104809b 0xa60c280db0051 0x13e41580851051 0x1e40e8261000d))))) (q (q (q (q (w 0x2afc006850710d5 0x1e003803880a7 0x1a02cc2f11731 0x140401740638432) (w 0x7e081801e805f 0x4f409d8c27023d 0xc42ae4065800e 0x239c580804d004a)) (q (w 0xc616c81fb129e 0x19e00384c30255 0x71a018c0311055 0xba034c83111d2) (w 0x261c029402f80c6 0x54c422406b8f92 0x237441a406d904a 0x167a02ac0551102))) (q (q (w 0x1084261802d08fe 0x94469406f8a5e 0xab416c804d11e2 0x229c15582dd0a22) (w 0x261c443887b1056 0x1f1c473894f0f92 0x1a012ca130cfa 0x2ac02b404d843e)) (q (w 0x40218d8300a6 0x261c00780051606 0x20ba000c67d0f92 0x802021c069009e) (w 0x20ec43b80470b4e 0x1f2401280431142 0x16bc01140258cfa 0x7ec44c800309aa)))) (q (q (q (w 0x20d455f800d00da 0x1f243e389871362 0x19f2001ca130cfa 0xb4c004402380d6) (w 0x226a021c00f0b72 0x22e2017c8b9005e 0x40c03c404781d6 0x46c05085b90032)) (q (w 0x1c00780751a1a 0xf4012884a8033 0xcfa012c007001e 0x13e00380b30276) (w 0x23cc05180b900f5 0x9c4027810b021a 0xc42d3404f800e 0x1ec0248457143e))) (q (q (w 0x13ec06980cf10e2 0x78c06e884b009e 0x16240078033007a 0x10c0198025000e) (w 0x19f43e387c912aa 0x1c0078019007a 0x12603488348033 0xaa00cc0190011)) (q (w 0x5600788b9002a 0xfac0aa8e0901fd 0xd44210816300ca 0x16e41e08b290a5e) (w 0x13e00384c304e2 0xb1c0f686170385 0xdac07e8af300ca 0x19e46868171005a)))))) (q (q (q (q (q (w 0x3c00a84c3009e 0x5600480070086 0xdc403882290369 0x3c2ea802f008e) (w 0xf4004867d1352 0x17e42dc8019002a 0xfaa00ac007001e 0x2fc1a8841d0206)) (q (w 0x1c10285df0782 0x46a00cc00f0012 0x7e003803b003e 0x1f2015c02b1171) (w 0x24003827102aa 0x3340b88067005a 0x6400f802b0986 0x66003800f0142))) (q (q (w 0x1c1028c8b1795 0x1bc5098026803f 0x323c15182c70612 0x29c0a280511732) (w 0x40402d867b0b76 0x8141328b29003e 0xf9408d401f800e 0x10f400b869b08d6)) (q (w 0x1c23784b90076 0x2c0c00c801f0136 0x2200bc015001e 0x261c01a82a3009a) (w 0x5c01e867d0f92 0x66003800f002a 0x3c01e801b0001 0x1240184001800e)))) (q (q (q (w 0x20ec2d781868037 0x6c44388b310ee 0x401285891096 0x3c01e867d0f8e) (w 0x5c00a8019000e 0x21c428380048003 0x1f244c38001000b 0x5400b803d0cfa)) (q (w 0x22000c007001e 0x1c000800f0226 0x3c0198008802b 0x212c00d88b8802f) (w 0x1f1c00b80250b12 0x3c021803d0cfa 0x40088007002a 0x3428388708023))) (q (q (w 0xf433e87c9130e 0x4312800f002a 0x1a000c0070022 0xdac0714011815a) (w 0x16e432885e101fe 0xc3464015800e 0x3c00a8b03021e 0x3c0008011022e)) (q (w 0xc0c01140038012 0x1a3422d8c131606 0x75c31c401586e2 0x16e43288ae50046) (w 0x8a00bc68d0292 0x5400b8b03022e 0x1c01e868d06e2 0x1f1c4d88054802b))))) (q (q (q (q (w 0x52400240178cfa 0x1f244c38015002e 0xc01e868d0cfa 0x1c00780010022) (w 0x1c133817c8003 0xfc00080408007 0x744e9803e8003 0xdc15185e70c86)) (q (w 0x56c001804d06de 0x1c63d82d50bbe 0x22c00788b90082 0x200a002c0090002) (w 0x164007401184c6 0x22c0038205000a 0x600080110002 0x1a002c271000d))) (q (q (w 0xad400340118276 0x5e1038006802b 0x1a00cc22f000d 0x2ca4003401b8f3a) (w 0x7e0318758803b 0x1a011c2bd000d 0xf400340258782 0xae0a28006804f)) (q (w 0x1a005c00b000d 0x6f4003402f8096 0xce03080068063 0x1a01ac13f000d) (w 0x17c0034037826a 0x1e0a080068077 0x3201ac0230069 0x654018403d89f6)))) (q (q (q (w 0x2bb4022403185ce 0xa42eb85471a92 0x3427d850d00ba 0x401880370c4a) (w 0x440aa8ddc8053 0xf2008c5b9002e 0xc401b80210c4a 0x1c015867a8043)) (q (w 0x1e00a8017000a 0xea00fc3d3003d 0x5c00d801911e6 0x4a200cc001002a) (w 0xd41a8800b0762 0x4402d8017004a 0x6e0208001001e 0x401080b30051))) (q (q (w 0x30400f4021801e 0x141c56c800d00e6 0x413d8021159a 0x261c4d8800f004e) (w 0x4543e487c712aa 0xc00d802710e2 0x10400780010022 0xea40b981368007)) (q (w 0x4c1b580fd0696 0x16c015802d0016 0xbc012801d006a 0x540118033000a) (w 0x1040078001002e 0x1600280188017 0x2001c00b0006 0x732003c00f000e))))))) (q (w 0x5c0f1801515be 0x1c002800f0002 0xfc00480030082 0x72) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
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
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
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
  intro h32 h50 h52 h56 h58 h59 h64 h76 h96 h114 h120 h122 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3931 u56 56) u120 120)
  have u66 := (R (R Z3932 u56 56) u120 120)
  have u3 := (R (R Z3971 u56 56) u120 120)
  have u67 := (R (R Z3972 u56 56) u120 120)
  have u8 := (R (R Z4007 u56 56) u120 120)
  have u72 := (R (R Z4008 u56 56) u120 120)
  have u12 := (R (R (R Z4028 u56 56) u76 76) u120 120)
  have good : Claims4 f s2458785 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z4043,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u57 Z1234 57),(R u71 Z1991 71),Z2710⟩,⟨⟨(R (R Z524 u67 67) u76 76),(R (R Z4128 u56 56) u120 120),(R (R Z524 u67 67) u76 76),(R (R Z524 u67 67) u76 76)⟩,Z1440,Z2214,(R (R (R Z3099 u116 116) u122 122) u123 123)⟩,⟨(R u71 Z729 71),Z1579,Z2332,Z3335⟩,⟨Z1013,(R Z1797 u67 67),Z2430,Z3713⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4061,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R Z1293 u58 58),Z2048,(R Z2751 u125 125)⟩,⟨⟨Z609,Z4146,Z609,Z609⟩,(R Z1480 u125 125),(R u12 Z2233 12),(R (R Z3179 u58 58) u64 64)⟩,⟨(R u65 Z830 65),(R u96 Z1637 96),Z2358,Z3427⟩,⟨(R Z1056 u69 69),Z1860,Z2483,Z3759⟩⟩,⟨⟨⟨(R u65 Z409 65),Z4080,(R u65 Z409 65),(R u65 Z409 65)⟩,(R Z1348 u59 59),(R u121 Z2098 121),(R (R Z2805 u114 114) u120 120)⟩,⟨(R u6 Z650 6),Z1514,Z2257,(R (R Z3233 u59 59) u64 64)⟩,⟨(R (R Z895 u66 66) u114 114),Z1693,Z2378,Z3566⟩,⟨(R u70 Z1103 70),(R Z1902 u69 69),(R u121 Z2532 121),Z3840⟩⟩,⟨⟨⟨(R (R Z469 u66 66) u76 76),Z4110,(R (R Z469 u66 66) u76 76),(R (R Z469 u66 66) u76 76)⟩,(R u12 Z1391 12),Z2158,(R Z2854 u120 120)⟩,⟨(R u7 Z691 7),Z1553,Z2302,(R u96 Z3297 96)⟩,⟨Z942,Z1754,Z2410,Z3613⟩,⟨(R u71 Z1156 71),(R u70 Z1946 70),(R (R Z2641 u116 116) u123 123),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4047,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u121 Z1251 121),(R u71 Z1999 71),Z2727⟩,⟨⟨(R u12 Z533 12),Z4132,(R u12 Z533 12),(R u12 Z533 12)⟩,Z1453,(R Z2221 u123 123),(R (R Z3103 u116 116) u123 123)⟩,⟨Z739,(R u96 Z1617 96),Z2339,Z3372⟩,⟨Z1032,Z1801,Z2435,Z3719⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4066,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,Z1303,Z2064,(R u50 Z2760 50)⟩,⟨⟨Z616,Z4156,Z616,Z616⟩,Z1488,Z2237,Z3198⟩,⟨(R u65 Z837 65),(R u1 Z1653 1),Z2362,Z3441⟩,⟨(R u6 Z1074 6),Z1879,Z2487,Z3775⟩⟩,⟨⟨⟨Z421,Z4085,Z421,Z421⟩,(R Z1372 u123 123),(R u121 Z2106 121),Z2821⟩,⟨(R u70 Z664 70),(R u96 Z1519 96),Z2266,Z3245⟩,⟨Z899,(R u50 Z1710 50),Z2383,Z3572⟩,⟨(R u7 Z1129 7),(R u6 Z1915 6),(R u50 Z2547 50),Z3859⟩⟩,⟨⟨⟨(R u12 Z478 12),Z4114,(R u12 Z478 12),(R u12 Z478 12)⟩,Z1405,(R Z2166 u122 122),(R u57 Z2924 57)⟩,⟨(R u7 Z700 7),(R u96 Z1563 96),Z2311,(R u96 Z3306 96)⟩,⟨Z978,Z1774,Z2414,Z3651⟩,⟨(R u96 Z1191 96),(R u70 Z1951 70),(R Z2646 u123 123),Z3883⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76),Z4052,(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76),(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76)⟩,(R u121 Z1258 121),(R u71 Z2004 71),Z2733⟩,⟨⟨(R u12 Z552 12),Z4137,(R u12 Z552 12),(R u12 Z552 12)⟩,Z1465,Z2225,(R u57 Z3112 57)⟩,⟨(R u96 Z768 96),(R u96 Z1625 96),Z2343,Z3378⟩,⟨Z1041,Z1832,(R Z2456 u64 64),Z3735⟩⟩,⟨⟨⟨(R u1 Z382 1),Z4071,(R u1 Z382 1),(R u1 Z382 1)⟩,(R Z1319 u122 122),(R u57 Z2074 57),(R u50 Z2771 50)⟩,⟨⟨Z625,Z4160,Z625,Z625⟩,Z1500,(R u12 Z2241 12),(R (R Z3206 u122 122) u125 125)⟩,⟨(R u50 Z854 50),(R u65 Z1673 65),Z2367,Z3470⟩,⟨(R u70 Z1086 70),Z1884,(R u57 (R u50 Z2496 50) 57),Z3806⟩⟩,⟨⟨⟨(R u12 Z433 12),Z4089,(R u12 Z433 12),(R u12 Z433 12)⟩,Z1377,Z2124,Z2843⟩,⟨(R u70 Z673 70),Z1525,(R Z2275 u76 76),(R (R Z3259 u123 123) u125 125)⟩,⟨Z916,Z1730,Z2390,Z3579⟩,⟨(R u71 Z1142 71),(R u6 Z1923 6),(R u52 (R u50 Z2557 50) 52),Z3864⟩⟩,⟨⟨⟨Z493,(R (R Z4119 u56 56) u120 120),Z493,Z493⟩,(R u96 Z1412 96),(R Z2191 u59 59),(R u57 Z2928 57)⟩,⟨(R u7 Z706 7),(R u96 Z1567 96),(R Z2323 u125 125),Z3318⟩,⟨Z985,Z1780,Z2419,Z3665⟩,⟨Z1216,(R u7 Z1965 7),(R u52 Z2657 52),Z4033⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z4057,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1269,Z2022,Z2745⟩,⟨⟨Z596,Z4142,Z596,Z596⟩,(R Z1476 u125 125),Z2229,(R u57 Z3122 57)⟩,⟨(R u1 Z802 1),(R u96 Z1633 96),Z2351,Z3385⟩,⟨(R Z1051 u69 69),(R Z1849 u116 116),Z2468,Z3749⟩⟩,⟨⟨⟨(R u65 Z402 65),Z4075,(R u65 Z402 65),(R u65 Z402 65)⟩,(R Z1344 u59 59),(R u57 Z2081 57),(R (R Z2801 u114 114) u120 120)⟩,⟨⟨(R u6 Z638 6),(R (R Z4164 u56 56) u120 120),(R u6 Z638 6),(R u6 Z638 6)⟩,(R u96 Z1510 96),Z2251,Z3211⟩,⟨Z872,(R u65 Z1681 65),Z2372,Z3531⟩,⟨(R u70 Z1095 70),Z1892,(R u121 Z2525 121),Z3833⟩⟩,⟨⟨⟨Z454,Z4105,Z454,Z454⟩,Z1384,(R Z2141 u58 58),Z2847⟩,⟨(R u70 Z679 70),Z1547,Z2283,Z3291⟩,⟨Z931,(R (R Z1745 u66 66) u114 114),Z2399,Z3602⟩,⟨(R u71 Z1150 71),(R u70 Z1938 70),Z2606,Z3874⟩⟩,⟨⟨⟨Z516,Z4123,Z516,Z516⟩,(R Z1425 u76 76),Z2198,(R u121 Z2944 121)⟩,⟨(R u71 Z721 71),Z1573,(R Z2328 u125 125),Z3327⟩,⟨(R Z1001 u116 116),Z1789,Z2424,Z3707⟩,⟨(R u57 Z1226 57),(R u7 Z1974 7),Z2700,Z4038⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R Z4044 u56 56) u120 120),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u57 Z1235 57),(R u71 Z1993 71),Z2721⟩,⟨⟨(R (R Z525 u67 67) u76 76),Z4129,(R (R Z525 u67 67) u76 76),(R (R Z525 u67 67) u76 76)⟩,Z1445,(R Z2217 u123 123),(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨(R u71 Z730 71),Z1586,Z2333,Z3337⟩,⟨Z1022,(R Z1798 u67 67),Z2431,Z3715⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4062,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1294 u58 58),(R (R Z2060 u72 72) u120 120),(R Z2752 u125 125)⟩,⟨⟨Z610,Z4153,Z610,Z610⟩,Z1481,Z2234,(R (R Z3180 u58 58) u64 64)⟩,⟨(R u65 Z832 65),(R u96 Z1638 96),Z2359,Z3433⟩,⟨Z1057,Z1866,Z2484,Z3760⟩⟩,⟨⟨⟨(R u65 Z411 65),Z4081,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1365,(R u121 Z2100 121),Z2806⟩,⟨(R u6 Z651 6),Z1516,Z2260,(R (R Z3234 u59 59) u64 64)⟩,⟨(R (R Z896 u66 66) u114 114),Z1698,Z2379,Z3568⟩,⟨Z1105,Z1905,(R Z2537 u114 114),Z3841⟩⟩,⟨⟨⟨(R (R Z473 u66 66) u76 76),Z4111,(R (R Z473 u66 66) u76 76),(R (R Z473 u66 66) u76 76)⟩,(R u12 Z1395 12),Z2161,(R Z2855 u120 120)⟩,⟨(R u7 Z694 7),(R Z1555 u32 32),Z2304,(R u96 Z3300 96)⟩,⟨(R Z945 u67 67),Z1760,Z2411,Z3620⟩,⟨Z1158,(R u70 Z1947 70),(R (R Z2642 u116 116) u123 123),Z3880⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4048,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u121 Z1252 121),(R u71 Z2000 71),Z2729⟩,⟨⟨(R u12 Z539 12),Z4134,(R u12 Z539 12),(R u12 Z539 12)⟩,Z1457,(R Z2222 u123 123),(R u57 Z3106 57)⟩,⟨(R u12 Z746 12),(R u96 Z1619 96),Z2340,Z3373⟩,⟨Z1035,Z1821,Z2436,Z3722⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4067,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1312,(R u57 Z2067 57),Z2761⟩,⟨⟨Z618,Z4157,Z618,Z618⟩,Z1490,(R u12 Z2238 12),Z3200⟩,⟨Z840,(R u1 Z1659 1),Z2363,Z3443⟩,⟨(R u6 Z1076 6),Z1880,Z2488,Z3776⟩⟩,⟨⟨⟨(R u12 Z424 12),(R (R Z4086 u56 56) u120 120),(R u12 Z424 12),(R u12 Z424 12)⟩,(R Z1373 u123 123),(R u121 Z2107 121),Z2823⟩,⟨(R u70 Z667 70),(R u96 Z1520 96),(R Z2271 u76 76),Z3246⟩,⟨Z900,Z1720,Z2385,Z3574⟩,⟨(R u7 Z1130 7),(R u6 Z1918 6),(R u50 Z2548 50),Z3860⟩⟩,⟨⟨⟨(R u12 Z480 12),Z4115,(R u12 Z480 12),(R u12 Z480 12)⟩,(R u96 Z1406 96),(R Z2167 u122 122),(R u57 Z2925 57)⟩,⟨(R u7 Z701 7),(R u96 Z1564 96),Z2315,(R u96 Z3309 96)⟩,⟨Z979,Z1775,Z2415,Z3654⟩,⟨(R u96 Z1194 96),Z1952,(R u52 (R u50 Z2649 50) 52),Z3884⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4053,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u121 Z1260 121),Z2005,Z2736⟩,⟨⟨(R u12 Z553 12),Z4138,(R u12 Z553 12),(R u12 Z553 12)⟩,Z1466,Z2226,(R u57 Z3116 57)⟩,⟨(R u96 Z775 96),(R u96 Z1626 96),Z2345,Z3380⟩,⟨Z1043,Z1834,(R Z2458 u64 64),Z3737⟩⟩,⟨⟨⟨(R u1 Z386 1),Z4072,(R u1 Z386 1),(R u1 Z386 1)⟩,(R Z1320 u122 122),(R u57 Z2076 57),Z2787⟩,⟨⟨(R Z627 u69 69),Z4161,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1502 u32 32),(R u12 Z2242 12),(R (R Z3207 u122 122) u125 125)⟩,⟨Z856,(R u65 Z1675 65),Z2368,Z3517⟩,⟨(R u70 Z1089 70),Z1886,(R u57 (R u50 Z2497 50) 57),Z3823⟩⟩,⟨⟨⟨(R u12 Z437 12),Z4102,(R u12 Z437 12),(R u12 Z437 12)⟩,(R u12 Z1378 12),Z2135,Z2844⟩,⟨(R u70 Z674 70),Z1526,Z2276,(R (R Z3260 u123 123) u125 125)⟩,⟨Z926,(R (R Z1742 u66 66) u114 114),Z2392,Z3589⟩,⟨(R u71 Z1144 71),(R u6 Z1924 6),(R (R u50 Z2566 50) u58 58),Z3866⟩⟩,⟨⟨⟨(R Z500 u3 3),Z4120,(R Z500 u3 3),(R Z500 u3 3)⟩,(R u96 Z1414 96),(R Z2193 u59 59),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨(R u71 Z714 71),(R u96 Z1569 96),(R Z2325 u125 125),Z3319⟩,⟨Z989,Z1783,Z2420,Z3689⟩,⟨(R u57 Z1220 57),(R u7 Z1967 7),(R u52 (R u50 Z2661 50) 52),Z4034⟩⟩⟩,⟨⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4058,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,Z1272,(R (R Z2034 u8 8) u56 56),(R Z2747 u125 125)⟩,⟨⟨Z599,(R (R Z4143 u56 56) u120 120),Z599,Z599⟩,(R Z1477 u125 125),(R u12 Z2230 12),(R u57 Z3123 57)⟩,⟨(R u65 Z821 65),(R u96 Z1634 96),Z2354,Z3386⟩,⟨(R Z1053 u69 69),(R Z1850 u116 116),Z2469,Z3756⟩⟩,⟨⟨⟨(R u65 Z403 65),Z4076,(R u65 Z403 65),(R u65 Z403 65)⟩,(R Z1345 u59 59),(R u57 Z2083 57),(R (R Z2802 u114 114) u120 120)⟩,⟨⟨(R u6 Z641 6),Z4165,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u96 Z1511 96),Z2252,Z3227⟩,⟨Z873,(R u65 Z1682 65),Z2374,Z3539⟩,⟨(R u70 Z1099 70),Z1895,(R u121 Z2528 121),Z3835⟩⟩,⟨⟨⟨Z457,Z4107,Z457,Z457⟩,(R u12 Z1385 12),(R Z2143 u58 58),Z2849⟩,⟨Z682,Z1549,Z2297,Z3293⟩,⟨Z933,Z1746,Z2401,Z3603⟩,⟨(R u71 Z1152 71),(R u70 Z1940 70),Z2632,Z3875⟩⟩,⟨⟨⟨Z519,Z4124,Z519,Z519⟩,Z1428,Z2201,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨(R u71 Z723 71),Z1575,Z2329,Z3328⟩,⟨(R Z1002 u116 116),(R Z1794 u67 67),Z2425,Z3708⟩,⟨(R u57 Z1229 57),(R u7 Z1977 7),Z2701,Z4039⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4045,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u121 Z1246 121),(R u71 Z1994 71),Z2725⟩,⟨⟨(R u12 Z528 12),Z4130,(R u12 Z528 12),(R u12 Z528 12)⟩,Z1450,(R Z2219 u123 123),(R (R Z3101 u122 122) u123 123)⟩,⟨(R u71 Z732 71),(R u96 Z1614 96),Z2334,Z3339⟩,⟨(R Z1025 u5 5),Z1799,Z2432,Z3716⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4063,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1298,(R (R Z2061 u72 72) u120 120),Z2753⟩,⟨⟨Z612,(R (R Z4154 u56 56) u120 120),Z612,Z612⟩,Z1486,Z2235,(R (R Z3181 u58 58) u64 64)⟩,⟨(R u65 Z834 65),(R u96 Z1639 96),Z2360,Z3434⟩,⟨(R u6 Z1063 6),Z1869,Z2485,Z3762⟩⟩,⟨⟨⟨(R u65 Z412 65),Z4082,(R u65 Z412 65),(R u65 Z412 65)⟩,(R Z1370 u123 123),(R u121 Z2102 121),Z2817⟩,⟨(R u6 Z653 6),Z1517,Z2261,(R (R Z3236 u59 59) u64 64)⟩,⟨(R (R Z897 u66 66) u114 114),(R u50 Z1701 50),Z2381,Z3569⟩,⟨(R u7 Z1124 7),(R u6 Z1909 6),(R u52 (R u50 Z2542 50) 52),Z3854⟩⟩,⟨⟨⟨Z474,Z4112,Z474,Z474⟩,(R u96 Z1402 96),(R Z2164 u122 122),(R Z2856 u120 120)⟩,⟨(R u7 Z695 7),(R u96 Z1561 96),Z2306,Z3302⟩,⟨(R Z947 u67 67),Z1763,Z2412,Z3629⟩,⟨Z1163,(R u70 Z1949 70),(R (R Z2644 u116 116) u123 123),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u12 Z161 12),Z4049,(R u12 Z161 12),(R u12 Z161 12)⟩,(R u121 Z1255 121),(R u71 Z2002 71),Z2730⟩,⟨⟨(R u12 Z550 12),Z4135,(R u12 Z550 12),(R u12 Z550 12)⟩,Z1459,Z2223,(R u57 Z3110 57)⟩,⟨(R u12 Z752 12),(R u96 Z1620 96),Z2341,Z3375⟩,⟨Z1037,Z1827,Z2437,Z3724⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4068,(R u1 Z373 1),(R u1 Z373 1)⟩,(R Z1317 u122 122),(R u57 Z2070 57),Z2762⟩,⟨⟨Z619,(R (R Z4158 u56 56) u120 120),Z619,Z619⟩,Z1491,(R u12 Z2239 12),Z3204⟩,⟨Z845,Z1661,Z2365,Z3445⟩,⟨(R u6 Z1077 6),Z1881,(R u57 (R u50 Z2490 50) 57),Z3780⟩⟩,⟨⟨⟨(R u12 Z425 12),Z4087,(R u12 Z425 12),(R u12 Z425 12)⟩,(R Z1374 u123 123),(R u121 Z2109 121),Z2824⟩,⟨(R u70 Z668 70),(R u96 Z1522 96),(R Z2272 u76 76),Z3247⟩,⟨Z907,Z1721,Z2388,Z3575⟩,⟨Z1132,(R u6 Z1920 6),(R u50 Z2551 50),Z3861⟩⟩,⟨⟨⟨(R u12 Z484 12),Z4117,(R u12 Z484 12),(R u12 Z484 12)⟩,(R u96 Z1408 96),(R Z2168 u122 122),(R u57 Z2926 57)⟩,⟨(R u7 Z703 7),(R u96 Z1565 96),Z2317,(R Z3311 u120 120)⟩,⟨Z980,Z1777,Z2416,Z3656⟩,⟨(R u96 Z1200 96),Z1958,(R u52 (R u50 Z2650 50) 52),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z4054,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u121 Z1261 121),Z2011,Z2739⟩,⟨⟨Z580,Z4139,Z580,Z580⟩,Z1468,(R u12 Z2227 12),(R u57 Z3117 57)⟩,⟨(R (R Z787 u72 72) u76 76),(R u96 Z1628 96),Z2346,Z3382⟩,⟨Z1045,(R Z1846 u116 116),(R Z2460 u64 64),Z3739⟩⟩,⟨⟨⟨(R u65 Z396 65),(R (R Z4073 u56 56) u120 120),(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1321 u122 122),(R u57 Z2078 57),Z2788⟩,⟨⟨(R Z628 u69 69),(R (R Z4162 u56 56) u120 120),(R Z628 u69 69),(R Z628 u69 69)⟩,(R u96 Z1508 96),(R u12 Z2243 12),(R Z3208 u125 125)⟩,⟨(R u50 Z858 50),(R u65 Z1676 65),Z2369,Z3519⟩,⟨(R u70 Z1091 70),Z1889,(R u57 Z2502 57),Z3824⟩⟩,⟨⟨⟨Z440,Z4103,Z440,Z440⟩,Z1379,(R Z2138 u58 58),Z2845⟩,⟨(R u70 Z676 70),Z1534,Z2277,(R Z3262 u123 123)⟩,⟨Z928,(R (R Z1743 u66 66) u114 114),Z2394,Z3591⟩,⟨(R u71 Z1146 71),(R u6 Z1925 6),Z2594,Z3868⟩⟩,⟨⟨⟨Z512,Z4121,Z512,Z512⟩,Z1416,(R Z2194 u59 59),(R u121 Z2942 121)⟩,⟨(R u71 Z717 71),(R u96 Z1570 96),(R Z2326 u125 125),Z3320⟩,⟨(R Z999 u116 116),Z1784,Z2421,Z3690⟩,⟨(R u57 Z1223 57),(R u7 Z1968 7),(R u52 (R u50 Z2662 50) 52),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u7 Z295 7),(R (R Z4059 u56 56) u120 120),(R u7 Z295 7),(R u7 Z295 7)⟩,(R Z1291 u58 58),Z2038,(R Z2748 u125 125)⟩,⟨⟨(R Z601 u5 5),Z4144,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1478 u125 125),Z2231,(R u57 Z3124 57)⟩,⟨(R u65 Z824 65),(R u96 Z1635 96),Z2356,Z3388⟩,⟨(R Z1054 u69 69),(R Z1851 u116 116),Z2473,Z3757⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4078,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1346 u59 59),(R u121 Z2093 121),(R Z2803 u120 120)⟩,⟨⟨(R u6 Z642 6),Z4166,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1512,Z2254,Z3231⟩,⟨Z882,(R u65 Z1685 65),Z2376,Z3563⟩,⟨(R u70 Z1100 70),(R Z1900 u69 69),(R u121 Z2529 121),Z3837⟩⟩,⟨⟨⟨Z466,Z4108,Z466,Z466⟩,(R u12 Z1389 12),Z2154,Z2850⟩,⟨Z686,Z1550,Z2299,(R u96 Z3294 96)⟩,⟨Z937,Z1748,Z2404,Z3606⟩,⟨(R u71 Z1153 71),(R u70 Z1941 70),Z2633,Z3876⟩⟩,⟨⟨⟨(R (R Z521 u67 67) u76 76),Z4126,(R (R Z521 u67 67) u76 76),(R (R Z521 u67 67) u76 76)⟩,Z1431,Z2203,(R (R (R Z3075 u58 58) u59 59) u64 64)⟩,⟨(R u71 Z726 71),Z1576,Z2330,Z3331⟩,⟨(R Z1003 u116 116),(R Z1795 u67 67),Z2427,Z3710⟩,⟨(R u57 Z1231 57),(R u7 Z1978 7),Z2704,Z4040⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z4046,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u121 Z1249 121),(R u71 Z1997 71),Z2726⟩,⟨⟨(R u12 Z531 12),Z4131,(R u12 Z531 12),(R u12 Z531 12)⟩,Z1451,(R Z2220 u123 123),(R (R (R Z3102 u116 116) u122 122) u123 123)⟩,⟨Z735,(R u96 Z1616 96),Z2335,Z3341⟩,⟨(R Z1027 u5 5),Z1800,Z2433,Z3718⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4065,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1301,(R (R Z2062 u72 72) u120 120),(R u50 Z2758 50)⟩,⟨⟨Z613,Z4155,Z613,Z613⟩,Z1487,(R u12 Z2236 12),(R Z3183 u58 58)⟩,⟨(R u65 Z835 65),(R u1 Z1647 1),Z2361,Z3437⟩,⟨(R u6 Z1067 6),(R Z1875 u5 5),Z2486,Z3763⟩⟩,⟨⟨⟨Z417,Z4084,Z417,Z417⟩,(R Z1371 u123 123),(R u121 Z2104 121),Z2820⟩,⟨(R u70 Z661 70),(R u96 Z1518 96),Z2263,(R Z3237 u59 59)⟩,⟨Z898,(R u50 Z1707 50),Z2382,Z3570⟩,⟨(R u7 Z1126 7),(R u6 Z1914 6),(R u52 (R u50 Z2545 50) 52),Z3858⟩⟩,⟨⟨⟨(R u12 Z477 12),Z4113,(R u12 Z477 12),(R u12 Z477 12)⟩,Z1403,Z2165,(R Z2857 u120 120)⟩,⟨(R u7 Z697 7),(R u96 Z1562 96),Z2309,(R u96 Z3303 96)⟩,⟨(R Z950 u67 67),(R Z1769 u3 3),Z2413,Z3645⟩,⟨Z1164,(R u70 Z1950 70),(R (R Z2645 u116 116) u123 123),Z3882⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76),Z4051,(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76),(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76)⟩,(R u121 Z1257 121),(R u71 Z2003 71),Z2732⟩,⟨⟨(R u12 Z551 12),(R (R Z4136 u56 56) u120 120),(R u12 Z551 12),(R u12 Z551 12)⟩,Z1460,Z2224,(R u57 Z3111 57)⟩,⟨(R (R Z763 u8 8) u32 32),(R u96 Z1622 96),Z2342,Z3376⟩,⟨Z1039,Z1829,Z2439,Z3733⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4069,(R u1 Z379 1),(R u1 Z379 1)⟩,(R Z1318 u122 122),(R u57 Z2072 57),(R u50 Z2770 50)⟩,⟨⟨Z622,Z4159,Z622,Z622⟩,Z1499,Z2240,(R (R Z3205 u122 122) u125 125)⟩,⟨Z847,(R u65 Z1670 65),Z2366,Z3446⟩,⟨Z1079,Z1883,(R u57 (R u50 Z2493 50) 57),Z3803⟩⟩,⟨⟨⟨Z431,Z4088,Z431,Z431⟩,Z1375,Z2117,(R Z2829 u56 56)⟩,⟨(R u70 Z670 70),(R u96 Z1523 96),(R Z2274 u76 76),(R (R Z3258 u123 123) u125 125)⟩,⟨Z913,Z1724,Z2389,Z3578⟩,⟨(R u71 Z1139 71),(R u6 Z1921 6),(R u52 (R u50 Z2553 50) 52),Z3863⟩⟩,⟨⟨⟨Z490,Z4118,Z490,Z490⟩,Z1410,Z2170,(R u57 Z2927 57)⟩,⟨(R u7 Z704 7),(R u96 Z1566 96),Z2320,Z3317⟩,⟨Z983,Z1778,Z2418,Z3663⟩,⟨(R (R Z1212 u72 72) u120 120),(R u7 Z1962 7),(R u52 (R u50 Z2651 50) 52),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z4055,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1263,Z2016,Z2742⟩,⟨⟨Z590,Z4141,Z590,Z590⟩,Z1471,Z2228,(R u57 Z3118 57)⟩,⟨(R u1 Z798 1),(R u96 Z1629 96),Z2348,Z3384⟩,⟨Z1048,(R Z1848 u116 116),Z2467,Z3746⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4074,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1322,(R u57 Z2080 57),(R (R Z2800 u114 114) u120 120)⟩,⟨⟨(R u6 Z635 6),(R (R Z4163 u56 56) u120 120),(R u6 Z635 6),(R u6 Z635 6)⟩,(R u96 Z1509 96),Z2250,(R (R Z3209 u122 122) u125 125)⟩,⟨(R u50 Z860 50),(R u65 Z1679 65),Z2371,Z3524⟩,⟨(R u70 Z1093 70),Z1890,(R u57 Z2505 57),Z3830⟩⟩,⟨⟨⟨Z453,Z4104,Z453,Z453⟩,(R u12 Z1383 12),(R Z2140 u58 58),Z2846⟩,⟨(R u70 Z677 70),Z1545,Z2280,(R (R Z3263 u123 123) u125 125)⟩,⟨Z929,(R (R Z1744 u66 66) u114 114),Z2396,Z3593⟩,⟨(R u71 Z1148 71),(R u70 Z1935 70),(R u52 Z2600 52),Z3873⟩⟩,⟨⟨⟨Z513,Z4122,Z513,Z513⟩,(R u96 Z1419 96),(R Z2195 u59 59),(R u121 Z2943 121)⟩,⟨(R u71 Z720 71),Z1571,(R Z2327 u125 125),Z3321⟩,⟨(R Z1000 u116 116),Z1786,Z2422,Z3696⟩,⟨(R u57 Z1225 57),(R u7 Z1971 7),(R u52 (R u50 Z2663 50) 52),Z4037⟩⟩⟩,⟨⟨⟨⟨(R u7 Z296 7),Z4060,(R u7 Z296 7),(R u7 Z296 7)⟩,(R Z1292 u58 58),Z2042,(R Z2750 u125 125)⟩,⟨⟨(R Z602 u5 5),Z4145,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1479 u125 125),(R u12 Z2232 12),Z3158⟩,⟨(R u65 Z828 65),(R u96 Z1636 96),Z2357,Z3390⟩,⟨(R Z1055 u69 69),Z1852,Z2482,Z3758⟩⟩,⟨⟨⟨(R u65 Z408 65),Z4079,(R u65 Z408 65),(R u65 Z408 65)⟩,(R Z1347 u59 59),(R u121 Z2096 121),(R Z2804 u114 114)⟩,⟨⟨(R u6 Z647 6),Z4167,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1513,Z2255,(R (R Z3232 u59 59) u64 64)⟩,⟨(R (R Z894 u66 66) u114 114),Z1687,Z2377,Z3564⟩,⟨(R u70 Z1102 70),(R Z1901 u69 69),(R u121 Z2531 121),Z3839⟩⟩,⟨⟨⟨(R (R Z468 u66 66) u76 76),(R (R Z4109 u56 56) u120 120),(R (R Z468 u66 66) u76 76),(R (R Z468 u66 66) u76 76)⟩,Z1390,Z2156,(R Z2853 u120 120)⟩,⟨(R u7 Z688 7),Z1552,Z2300,Z3296⟩,⟨Z939,Z1751,Z2409,Z3610⟩,⟨(R u71 Z1155 71),(R u70 Z1944 70),Z2639,Z3878⟩⟩,⟨⟨⟨(R (R Z522 u67 67) u76 76),Z4127,(R (R Z522 u67 67) u76 76),(R (R Z522 u67 67) u76 76)⟩,Z1434,Z2209,Z3097⟩,⟨(R u71 Z727 71),Z1578,Z2331,Z3333⟩,⟨Z1004,(R Z1796 u67 67),Z2429,Z3712⟩,⟨(R u57 Z1232 57),(R u71 Z1988 71),Z2707,Z4042⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
