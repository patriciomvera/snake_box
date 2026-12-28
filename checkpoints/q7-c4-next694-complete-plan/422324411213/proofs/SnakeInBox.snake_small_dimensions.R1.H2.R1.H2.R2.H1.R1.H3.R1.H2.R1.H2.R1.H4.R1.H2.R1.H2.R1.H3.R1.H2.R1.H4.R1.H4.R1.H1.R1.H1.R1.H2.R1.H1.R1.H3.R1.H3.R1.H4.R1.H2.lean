import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s2473765 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3219847) (lf 286739) (lf 286739)) (lf 10994736874783114616866) (lf 1044949476249731208) (lf 7584194667)) (node (node (lf 1433759) (lf 14228185172) (lf 1433759) (lf 1433759)) (lf 132503030833321) (lf 5839167571) (lf 9445818464107210014928)) (node (node (lf 50031738707987) (lf 128654135607336) (lf 50031738707987) (lf 50031738707987)) (lf 8120639513) (lf 52232909905995) (lf 3244303)) (node (node (lf 11476983971) (lf 131956831289446) (lf 11476983971) (lf 11476983971)) (lf 1441185969646010416) (lf 12986944728738600452128) (lf 3178821))) (node (node (node (lf 172037) (lf 1089543) (lf 172037) (lf 172037)) (lf 4094042157) (lf 6241755205) (lf 132507057873069)) (node (node (lf 5570207763) (lf 11274616849) (lf 5570207763) (lf 5570207763)) (lf 33538661834789) (lf 5704818709) (lf 16712007864)) (node (node (lf 6241361941) (lf 116560447045686) (lf 6241361941) (lf 6241361941)) (lf 11584834534455804051482) (lf 6241869853) (lf 3522847)) (node (lf 774711505958748292) (lf 5704818755) (lf 7181459491) (lf 3473749))) (node (node (node (lf 79791760533807327459983364) (lf 13422862408) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1433647) (lf 7449747535) (lf 7449960527)) (node (node (lf 46732801155093) (lf 15033171985) (lf 46732801155093) (lf 46732801155093)) (lf 11437260579666835947558) (lf 122609976533143) (lf 25636356158)) (node (node (lf 6375596059) (lf 136351925076026) (lf 6375596059) (lf 6375596059)) (lf 499757) (lf 1008927826794610844) (lf 3244331)) (node (lf 100617059377319) (lf 56630687899719) (lf 131407143297191) (lf 3506533))) (node (node (node (lf 1679517) (lf 139271) (lf 1679517) (lf 1679517)) (lf 12819226795) (lf 8781650092566125297862) (lf 1974385)) (node (node (lf 118208171532435) (lf 14362001432) (lf 118208171532435) (lf 118208171532435)) (lf 31339772813337) (lf 6510256201) (lf 3350935)) (node (node (lf 2214846489) (lf 119861129461846) (lf 2214846489) (lf 2214846489)) (lf 516143) (lf 123710025195679) (lf 3408183)) (node (lf 10920724715757726105608) (lf 8486430125394151096454) (lf 1117024664621465800) (lf 3457393)))) (node (node (node (node (lf 1204357) (lf 3441021) (lf 1204357) (lf 1204357)) (lf 102815948431523) (lf 58829979607107) (lf 7315742797)) (node (node (lf 1187857) (lf 14630838362) (lf 1187857) (lf 1187857)) (lf 1080961228892078224) (lf 6107619411) (lf 9445818464106941382832)) (node (node (lf 120407194837147) (lf 102266661453876) (lf 120407194837147) (lf 120407194837147)) (lf 136901614297257) (lf 12765570287955624935450) (lf 3195157)) (node (node (lf 2751766563) (lf 136355548954736) (lf 2751766563) (lf 2751766563)) (lf 4765294659) (lf 1013431976714698912) (lf 3227975))) (node (node (node (lf 1220741) (lf 1187973) (lf 1220741) (lf 1220741)) (lf 7315365933) (lf 13758980293) (lf 131957301805228)) (node (node (lf 10403094675) (lf 12214255633) (lf 10403094675) (lf 10403094675)) (lf 11363464596172608782356) (lf 14765695172) (lf 1794235)) (node (node (lf 10537361557) (lf 126456051843126) (lf 10537361557) (lf 10537361557)) (lf 1548349) (lf 6241820749) (lf 3227941)) (node (lf 30239321546787) (lf 97926090784102505085681668) (lf 195719646969892) (lf 3391835))) (node (node (node (lf 368657) (lf 14362386518) (lf 368657) (lf 368657)) (lf 7449485359) (lf 6375989319) (lf 110620845065368920025317422)) (node (node (lf 117110136348821) (lf 15704342545) (lf 117110136348821) (lf 117110136348821)) (lf 11437260579116744491030) (lf 122060220711062) (lf 141303956250849)) (node (node (lf 10805829787) (lf 123158724870216) (lf 10805829787) (lf 10805829787)) (lf 103916399665325) (lf 6510338135) (lf 3522861)) (node (lf 127005338427555) (lf 98530627489893313900199942) (lf 1071984270166769830) (lf 3424615))) (node (node (node (lf 385041) (lf 1105944) (lf 385041) (lf 385041)) (lf 16040583343) (lf 62128917192781) (lf 13577312605488510795824)) (node (node (lf 963857191810515078) (lf 15704342552) (lf 963857191810515078) (lf 963857191810515078)) (lf 8120639543) (lf 5704851481) (lf 3514795)) (node (node (lf 6509830169) (lf 131955757547606) (lf 6509830169) (lf 6509830169)) (lf 4228341791) (lf 122610245099679) (lf 3359035)) (node (lf 128104447402149) (lf 4899528773) (lf 1117024664621220008) (lf 3391859)))) (node (node (node (node (lf 1335431) (lf 3359103) (lf 1335431) (lf 1335431)) (lf 837765199746654370) (lf 981897982156300482) (lf 925805)) (node (node (lf 663569) (lf 15436144742) (lf 663569) (lf 663569)) (lf 3557187603) (lf 6107586579) (lf 679987)) (node (node (lf 837756402579759250) (lf 119858847760436) (lf 837756402579759250) (lf 837756402579759250)) (lf 136351858458792) (lf 14967070923) (lf 3424537)) (node (lf 3020234789) (lf 5570617411) (lf 1153045214430625952) (lf 3293515))) (node (node (node (lf 188423) (lf 11275378728) (lf 188423) (lf 188423)) (lf 15906218155) (lf 15906513101) (lf 62129856929839)) (node (node (lf 15944596496403) (lf 13422362641) (lf 15944596496403) (lf 15944596496403)) (lf 103916265447573) (lf 120960574849172) (lf 25502253116)) (node (node (lf 12684861589) (lf 109963645616186) (lf 12684861589) (lf 12684861589)) (lf 33539064504365) (lf 123709890977949) (lf 3309863)) (node (lf 56628540153895) (lf 7822338331541218279556) (lf 61029808365607) (lf 3375457))) (node (node (node (lf 630813) (lf 15033475168) (lf 630813) (lf 630813)) (lf 4228243495) (lf 14027448519) (lf 132507192058031)) (node (node (lf 1237015) (lf 16643981329) (lf 1237015) (lf 1237015)) (lf 105015642742935) (lf 8120885333) (lf 3162371)) (node (node (lf 10671579287) (lf 136352864600136) (lf 10671579287) (lf 10671579287)) (lf 103916332482716) (lf 52232909938719) (lf 3309873)) (node (lf 8486285992611741450374) (lf 118211393167559) (lf 132506789404841) (lf 3391851))) (node (node (node (lf 647199) (lf 12080701492) (lf 647199) (lf 647199)) (lf 7583703087) (lf 123709085573321) (lf 141303419363561)) (node (node (lf 2214797335) (lf 100066832859176) (lf 2214797335) (lf 2214797335)) (lf 3825639465) (lf 8120967193) (lf 3178765)) (node (node (lf 1335331) (lf 128657491050586) (lf 1335331) (lf 1335331)) (lf 105015911309471) (lf 1008928926440472734) (lf 3350935)) (node (lf 6789194545579406164104) (lf 114912455614661) (lf 61030076801099) (lf 3375481)))) (node (node (node (node (lf 1597603) (lf 3473791) (lf 1597603) (lf 1597603)) (lf 3288703019) (lf 5167996997) (lf 7584194605)) (node (node (lf 1712273) (lf 16643981319) (lf 1712273) (lf 1712273)) (lf 3959840803) (lf 51132995624981) (lf 141303956185273)) (node (node (lf 1946378261) (lf 131953475846196) (lf 1946378261) (lf 1946378261)) (lf 33539064487979) (lf 53332555816989) (lf 3244315)) (node (lf 95119098552483) (lf 13624729795) (lf 811043) (lf 3342673))) (node (node (node (lf 1237127) (lf 12214902838) (lf 1237127) (lf 1237127)) (lf 12684992677) (lf 1695823) (lf 7584211023)) (node (node (lf 46731190509587) (lf 14362001425) (lf 46731190509587) (lf 46731190509587)) (lf 101167217803412) (lf 5839052823) (lf 208914457788476)) (node (node (lf 2214846491) (lf 123157785346106) (lf 2214846491) (lf 2214846491)) (lf 4094124061) (lf 123709890928797) (lf 3457321)) (node (lf 88859811084653856798556166) (lf 954875284611965060) (lf 13208364209366475784230) (lf 3375461))) (node (node (node (lf 1417361) (lf 16107044869) (lf 1417361) (lf 1417361)) (lf 11879702695) (lf 16040714443) (lf 1080995317913796782)) (node (node (lf 47832447000599) (lf 12214255640) (lf 47832447000599) (lf 47832447000599)) (lf 104465886920854) (lf 6510272537) (lf 3227907)) (node (node (lf 14966579351) (lf 126458065109076) (lf 14966579351) (lf 14966579351)) (lf 4228341791) (lf 6376054815) (lf 3424565)) (node (lf 26940786663461) (lf 127007486173379) (lf 136905372803273) (lf 3342703))) (node (node (node (lf 1695889) (lf 12483354682) (lf 1695889) (lf 1695889)) (lf 7583703081) (lf 132506252353737) (lf 141303419347177)) (node (node (lf 1269787) (lf 117659019165736) (lf 1269787) (lf 1269787)) (lf 66524279119913) (lf 52233044189259) (lf 3293453)) (node (node (lf 2886000675) (lf 128657893703776) (lf 2886000675) (lf 2886000675)) (lf 105015575691422) (lf 53332690051153) (lf 3473729)) (node (lf 8560118009301034123400) (lf 1044949476249747652) (lf 13355929156955920744490) (lf 3473785))))) (node (node (node (node (node (lf 548883) (lf 3375485) (lf 548883) (lf 548883)) (lf 10994736881380318601250) (lf 58829979623499) (lf 7584194667)) (node (node (lf 1695903) (lf 14362001415) (lf 1695903) (lf 1695903)) (lf 797232803100295312) (lf 6107603027) (lf 9445818464107210014896)) (node (node (lf 10404224882845128286226) (lf 131952670539816) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 66524279021593) (lf 52232909905947) (lf 3260687)) (node (node (lf 93469629776035) (lf 136354877866086) (lf 93469629776035) (lf 93469629776035)) (lf 1441185969646010400) (lf 141302345490653) (lf 3195205))) (node (node (node (lf 303109) (lf 139269) (lf 303109) (lf 303109)) (lf 7315267629) (lf 7315497029) (lf 131957302051020)) (node (node (lf 1812127763) (lf 11275477032) (lf 1812127763) (lf 1812127763)) (lf 33538661834773) (lf 51132995510293) (lf 140754200363192)) (node (node (lf 6241624093) (lf 117659958689846) (lf 6241624093) (lf 6241624093)) (lf 11584834534455803985946) (lf 6510321749) (lf 3178785)) (node (lf 810742502000967812) (lf 5167980613) (lf 7315677221) (lf 3490133))) (node (node (node (lf 756683911430455428) (lf 14227767301) (lf 756683911430455428) (lf 756683911430455428)) (lf 3288719403) (lf 5302214727) (lf 7449960495)) (node (node (lf 46732801187861) (lf 15033573472) (lf 46732801187861) (lf 46732801187861)) (lf 11437260579666835947542) (lf 14899929286) (lf 210014103650366)) (node (node (lf 6375596055) (lf 116561655005256) (lf 6375596055) (lf 6375596055)) (lf 499741) (lf 1826911) (lf 3260715)) (node (lf 127005338443943) (lf 56630151012419) (lf 130857454854342) (lf 3539301))) (node (node (node (lf 1679533) (lf 1187847) (lf 1679533) (lf 1679533)) (lf 16040452267) (lf 1712209) (lf 62129856946225)) (node (node (lf 118209782145171) (lf 14630469656) (lf 118209782145171) (lf 118209782145171)) (lf 66524279136309) (lf 8120967253) (lf 3416479)) (node (node (lf 6509830175) (lf 123159664394326) (lf 6509830175) (lf 6509830175)) (lf 516127) (lf 123710025162959) (lf 3424567)) (node (lf 10920724719606218145800) (lf 8486466157489704943750) (lf 1117024664621465768) (lf 3482023)))) (node (node (node (node (lf 1335429) (lf 3473789) (lf 1335429) (lf 1335429)) (lf 129204227498147) (lf 12175256455500821782594) (lf 7315742765)) (node (node (lf 139273) (lf 15033171975) (lf 139273) (lf 139273)) (lf 3691421747) (lf 5839151171) (lf 9445818463007429755056)) (node (node (lf 102815008776339) (lf 109963242962996) (lf 102815008776339) (lf 102815008776339)) (lf 136901614280873) (lf 12765561280206010400794) (lf 3227925)) (node (lf 29140078338083) (lf 5033730115) (lf 1153045214564941984) (lf 3342663))) (node (node (node (lf 1351813) (lf 196613) (lf 1351813) (lf 1351813)) (lf 90673421238059478307651620) (lf 14832738507) (lf 1957999)) (node (node (lf 10403111059) (lf 12215001142) (lf 10403111059) (lf 10403111059)) (lf 11363446580124630417428) (lf 120960574849172) (lf 15705260218)) (node (node (lf 12684861595) (lf 128655075131446) (lf 12684861595) (lf 12684861595)) (lf 4094124085) (lf 6241820701) (lf 3309861)) (node (lf 56627600613411) (lf 117111478853827) (lf 1603340847549022244) (lf 3277149))) (node (node (node (lf 630801) (lf 14630469637) (lf 630801) (lf 630801)) (lf 3154468903) (lf 7449731143) (lf 132507192090855)) (node (node (lf 810733704834072708) (lf 15704662122) (lf 810733704834072708) (lf 810733704834072708)) (lf 105015777091751) (lf 122060220711062) (lf 17249009904)) (node (node (lf 10805829783) (lf 126457259802696) (lf 10805829783) (lf 10805829783)) (lf 103916399665309) (lf 6510338127) (lf 3178801)) (node (lf 127005875298467) (lf 98531217785703672605851654) (lf 130857387475110) (lf 3457383))) (node (node (node (lf 647185) (lf 11274616839) (lf 647185) (lf 647185)) (lf 8781505959783715651750) (lf 62128917192777) (lf 13577312605488510795824)) (node (node (lf 18143619768341) (lf 16107044888) (lf 18143619768341) (lf 18143619768341)) (lf 31339772715033) (lf 8120868889) (lf 3547567)) (node (node (lf 87046200935750735069642768) (lf 136353804124246) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 4228309039) (lf 1008928926708973774) (lf 3391803)) (node (lf 101716705222823) (lf 5436416071) (lf 1925227) (lf 3424627)))) (node (node (node (node (lf 1597575) (lf 3383707) (lf 1597575) (lf 1597575)) (lf 1053937981860438178) (lf 1053955576194228418) (lf 7584194637)) (node (node (lf 1187977) (lf 15704342535) (lf 1187977) (lf 1187977)) (lf 3959873587) (lf 1744981) (lf 203416228479026)) (node (node (lf 981871590655615122) (lf 123157382692916) (lf 981871590655615122) (lf 981871590655615122)) (lf 1531963) (lf 999920078253801626) (lf 3490073)) (node (lf 3557105701) (lf 97322144410151951708749891) (lf 843875) (lf 3342667))) (node (node (node (lf 319495) (lf 12080021509) (lf 319495) (lf 319495)) (lf 11879686309) (lf 14832738501) (lf 7584211047)) (node (node (lf 29138736029715) (lf 13422960712) (lf 29138736029715) (lf 29138736029715)) (lf 101716973625493) (lf 1761367) (lf 25502122044)) (node (node (lf 14832345237) (lf 116560715481146) (lf 14832345237) (lf 14832345237)) (lf 33539064504349) (lf 121510733455565) (lf 3375401)) (node (lf 56628540137507) (lf 918844288368394372) (lf 1612349146651181126) (lf 3408225))) (node (node (node (lf 630829) (lf 15435874309) (lf 630829) (lf 630829)) (lf 7449468967) (lf 14966989007) (lf 131407411994831)) (node (node (lf 30238247673875) (lf 16644186232) (lf 30238247673875) (lf 30238247673875)) (lf 104465954168998) (lf 5839167513) (lf 3187075)) (node (node (lf 12819095707) (lf 117661971955796) (lf 12819095707) (lf 12819095707)) (lf 103915929829532) (lf 6376087631) (lf 3195187)) (node (lf 8486322021408760414342) (lf 127007486189767) (lf 136904835915977) (lf 3457387))) (node (node (node (lf 9961593105864873607174) (lf 12214255623) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3288703017) (lf 132505178595529) (lf 141303419363537)) (node (node (lf 2214797333) (lf 102265856147496) (lf 2214797333) (lf 2214797333)) (lf 3825639449) (lf 8120770585) (lf 3195149)) (node (node (lf 2617548835) (lf 131956025983066) (lf 2617548835) (lf 2617548835)) (lf 105015844192430) (lf 1004422578034032798) (lf 3375425)) (node (lf 8560118009301034123428) (lf 128106595147973) (lf 61030076801067) (lf 3408249)))) (node (node (node (node (lf 873787397950718084) (lf 3506559) (lf 873787397950718084) (lf 873787397950718084)) (lf 3020251173) (lf 6241755211) (lf 893005)) (node (node (lf 1543675923) (lf 16644104312) (lf 1543675923) (lf 1543675923)) (lf 3959840787) (lf 46734814781461) (lf 17181909224)) (node (node (lf 6241361947) (lf 136351522422836) (lf 6241361947) (lf 6241361947)) (lf 33539064487963) (lf 6241869909) (lf 3277083)) (node (lf 99517145063587) (lf 1613893) (lf 7181492323) (lf 3375445))) (node (node (node (lf 1368199) (lf 12482723845) (lf 1368199) (lf 1368199)) (lf 15906218149) (lf 5436465227) (lf 7584210991)) (node (node (lf 46732801122323) (lf 14362484822) (lf 46732801122323) (lf 46732801122323)) (lf 103366241058964) (lf 52232641470535) (lf 7449862207)) (node (node (lf 4228128799) (lf 126456320278586) (lf 4228128799) (lf 4228128799)) (lf 4094074925) (lf 8265136760400524181660) (lf 3522857)) (node (lf 88859811120685952352403462) (lf 1630279) (lf 131407277777095) (lf 3391845))) (node (node (node (lf 1679505) (lf 16107217008) (lf 1679505) (lf 1679505)) (lf 12819243183) (lf 14966972615) (lf 1080995317913600174)) (node (node (lf 47832447049751) (lf 12482723864) (lf 47832447049751) (lf 47832447049751)) (lf 1515577) (lf 8120885321) (lf 3260675)) (node (node (lf 14966841503) (lf 128657088397396) (lf 14966841503) (lf 14966841503)) (lf 516155) (lf 105784551419033653416149022) (lf 3473717)) (node (lf 31338833174565) (lf 127008023044291) (lf 136905372803241) (lf 3375473))) (node (node (node (lf 1302663) (lf 13422362631) (lf 1302663) (lf 1302663)) (lf 91882494582086001678942224) (lf 8265082710607389065360) (lf 132507057856721)) (node (node (lf 50029725442067) (lf 119858042454056) (lf 50029725442067) (lf 50029725442067)) (lf 66524279119897) (lf 52233044189211) (lf 3326221)) (node (node (lf 3422871587) (lf 131956428636256) (lf 3422871587) (lf 3422871587)) (lf 4228358193) (lf 53332690051105) (lf 3522881)) (node (lf 8560118009301034107016) (lf 936859236700815496) (lf 13355938164155175485482) (lf 3506553))))) (node (node (node (node (node (lf 548899) (lf 3391869) (lf 548899) (lf 548899)) (lf 96218878664867) (lf 50033081278531) (lf 62129722712141)) (node (node (lf 1695919) (lf 14362402902) (lf 1695919) (lf 1695919)) (lf 1080961229026328720) (lf 5704933443) (lf 8892402629997261095088)) (node (node (lf 10404368998033204142098) (lf 136350717116456) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 101717107974313) (lf 12765570287955625001034) (lf 3293455)) (node (node (lf 1351717) (lf 131957099724906) (lf 1351717) (lf 1351717)) (lf 1441185969377509408) (lf 141302345490641) (lf 3342661))) (node (node (node (lf 565253) (lf 1187845) (lf 565253) (lf 565253)) (lf 4094009381) (lf 7315628109) (lf 131957302050988)) (node (node (lf 5570256915) (lf 12080021521) (lf 5570256915) (lf 5570256915)) (lf 29140480991253) (lf 12544200348022960848916) (lf 1925339)) (node (node (lf 85837127663781805736280084) (lf 119858981978166) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 11584825526706189451290) (lf 6510321741) (lf 3211553)) (node (lf 810742502202318980) (lf 5704851525) (lf 195720318304324) (lf 3424599))) (node (node (node (lf 900799099506311300) (lf 14228168788) (lf 900799099506311300) (lf 900799099506311300)) (lf 3288719399) (lf 6375989323) (lf 7449927759)) (node (node (lf 83418980732527781374738436) (lf 15435874321) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 11437233557518980268054) (lf 14899929238) (lf 210014103650366)) (node (node (lf 6375858207) (lf 117661166649416) (lf 6375858207) (lf 6375858207)) (lf 4094074925) (lf 6510338139) (lf 3309867)) (node (lf 127005875314855) (lf 56630687883331) (lf 130857454854310) (lf 3359079))) (node (node (node (lf 918828892453732484) (lf 1187975) (lf 918828892453732484) (lf 918828892453732484)) (lf 12819226791) (lf 62127843434569) (lf 1657386792662171728)) (node (node (lf 118209782210711) (lf 15033171992) (lf 118209782210711) (lf 118209782210711)) (lf 3825655849) (lf 6510256153) (lf 3449251)) (node (node (lf 2214830105) (lf 126458199326806) (lf 2214830105) (lf 2214830105)) (lf 4228341815) (lf 123710025162911) (lf 3473719)) (node (lf 10920724719606218129416) (lf 1646665) (lf 1080992019110232232) (lf 3539313)))) (node (node (node (node (lf 1597573) (lf 3506557) (lf 1597573) (lf 1597573)) (lf 102816082649251) (lf 12175328513094859710530) (lf 7315742797)) (node (node (lf 270353) (lf 15033491552) (lf 270353) (lf 270353)) (lf 3959857203) (lf 5839151123) (lf 811091)) (node (node (lf 120407194820755) (lf 116560312827956) (lf 120407194820755) (lf 120407194820755)) (lf 101717040857256) (lf 12765570287405265141786) (lf 3277077)) (node (lf 3557072931) (lf 5570601027) (lf 9445746397716005126304) (lf 3162443))) (node (node (node (lf 1613957) (lf 1089560) (lf 1613957) (lf 1613957)) (lf 11879686315) (lf 14027432133) (lf 62129856929895)) (node (node (lf 84672462880915) (lf 12482723857) (lf 84672462880915) (lf 84672462880915)) (lf 11363464594523139899412) (lf 14765695124) (lf 7315628093)) (node (node (lf 10805813397) (lf 131953610063926) (lf 10805813397) (lf 10805813397)) (lf 4094124061) (lf 105180088500219139439820828) (lf 3326245)) (node (lf 30239724216359) (lf 117111747289283) (lf 195720318058532) (lf 3318163))) (node (node (node (lf 237573) (lf 14630821978) (lf 237573) (lf 237573)) (lf 4228243499) (lf 7449862223) (lf 132507192090799)) (node (node (lf 954848892909928580) (lf 16107044881) (lf 954848892909928580) (lf 954848892909928580)) (lf 105015777091735) (lf 6510272597) (lf 17249009888)) (node (node (lf 12819112095) (lf 128656283091016) (lf 12819112095) (lf 12819112095)) (lf 103916332548268) (lf 6510338079) (lf 3211569)) (node (lf 127005875364007) (lf 118210990497987) (lf 136905372803303) (lf 3539303))) (node (node (node (lf 253959) (lf 11275395112) (lf 253959) (lf 253959)) (lf 1450033) (lf 101553310987325458780586000) (lf 1657386792661942320)) (node (node (lf 1677910037) (lf 16643981336) (lf 1677910037) (lf 1677910037)) (lf 66524279136297) (lf 8120967241) (lf 3383707)) (node (node (lf 88521290514576) (lf 123159932829786) (lf 88521290514576) (lf 88521290514576)) (lf 4228309023) (lf 1008928926708973726) (lf 3440955)) (node (lf 101716168335497) (lf 5436416069) (lf 61030211084331) (lf 3473779)))) (node (node (node (node (lf 1335443) (lf 3408255) (lf 1335443) (lf 1335443)) (lf 1053944578930204834) (lf 1679437) (lf 7584194605)) (node (node (lf 1319057) (lf 16107044871) (lf 1319057) (lf 1319057)) (lf 3691405347) (lf 5704933445) (lf 2039929)) (node (node (lf 1286173) (lf 126455917625396) (lf 1286173) (lf 1286173)) (lf 34638710399027) (lf 1810525) (lf 3162395)) (node (lf 3557138469) (lf 13356277955) (lf 876643) (lf 3178833))) (node (node (node (lf 581639) (lf 12080685108) (lf 581639) (lf 581639)) (lf 12685025453) (lf 15906480325) (lf 62129856897103)) (node (node (lf 46730922074131) (lf 14227767313) (lf 46730922074131) (lf 46730922074131)) (lf 103366442524836) (lf 6376054867) (lf 208914457788476)) (node (node (lf 14832607389) (lf 117660227125306) (lf 14832607389) (lf 14832607389)) (lf 4094124085) (lf 121510733455517) (lf 3408169)) (node (lf 56628540203047) (lf 954873085387358340) (lf 1612349146651181094) (lf 3490145))) (node (node (node (lf 9887797121271134814212) (lf 15436128358) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 7449600047) (lf 16040730831) (lf 131407411994799)) (node (node (lf 30238650343447) (lf 11274616856) (lf 30238650343447) (lf 30238650343447)) (lf 104465954168982) (lf 6510272585) (lf 3195139)) (node (node (lf 14966579355) (lf 119860995244116) (lf 14966579355) (lf 14966579355)) (lf 1564735) (lf 6376087583) (lf 3375413)) (node (lf 8486322024707295297670) (lf 127008023060679) (lf 136904835915945) (lf 3285391))) (node (node (node (lf 1302673) (lf 12214919222) (lf 1302673) (lf 1302673)) (lf 62125695672361) (lf 132506252353743) (lf 141303419363505)) (node (node (lf 3825410069) (lf 109962437656616) (lf 3825410069) (lf 3825410069)) (lf 8120639541) (lf 1794139) (lf 3244301)) (node (node (lf 2885984291) (lf 136354072559706) (lf 2885984291) (lf 2885984291)) (lf 105015844192414) (lf 1843297) (lf 3408193)) (node (lf 8560081976655523119240) (lf 110514274869385) (lf 13355938164705535475786) (lf 3424633)))) (node (node (node (node (lf 1089541) (lf 3539327) (lf 1089541) (lf 1089541)) (lf 7315234859) (lf 5436448837) (lf 892973)) (node (node (lf 1812111379) (lf 196625) (lf 1812111379) (lf 1812111379)) (lf 92484965266054652776169490) (lf 6241820741) (lf 140754200363192)) (node (node (lf 4093911069) (lf 102266795671606) (lf 4093911069) (lf 4093911069)) (lf 34638576115739) (lf 51133398294557) (lf 3490077)) (node (lf 99517413499043) (lf 4899512387) (lf 6913024067) (lf 3391829))) (node (node (node (lf 1630343) (lf 12483338298) (lf 1630343) (lf 1630343)) (lf 15906349229) (lf 5436465223) (lf 7449960551)) (node (node (lf 29139004497941) (lf 14630469649) (lf 29139004497941) (lf 29139004497941)) (lf 1499191) (lf 52232641470487) (lf 25636487262)) (node (node (lf 6375612447) (lf 128655343566906) (lf 6375612447) (lf 6375612447)) (lf 4094074909) (lf 1008927827197264028) (lf 3162411)) (node (lf 100616656707747) (lf 56629748359235) (lf 131407277777063) (lf 3424613))) (node (node (node (lf 1417349) (lf 16643981317) (lf 1417349) (lf 1417349)) (lf 16040468655) (lf 16040714439) (lf 1080995317645164718)) (node (node (lf 84023517438318590189256710) (lf 13422362648) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 3825655861) (lf 5839069209) (lf 3293443)) (node (node (lf 8191210140627843104918) (lf 131955623329876) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4228309023) (lf 123710025195735) (lf 3522869)) (node (lf 10920724719606218145828) (lf 127008023109831) (lf 132506789159081) (lf 3408241))) (node (node (node (lf 1433735) (lf 13422878792) (lf 1433735) (lf 1433735)) (lf 132503030849709) (lf 8855378520966094717072) (lf 141303419314385)) (node (node (lf 50031738724379) (lf 123156577386536) (lf 50031738724379) (lf 50031738724379)) (lf 3825541145) (lf 51133398278219) (lf 3162383)) (node (node (lf 6644129827) (lf 136354475212896) (lf 6644129827) (lf 6644129827)) (lf 4228358177) (lf 6510338081) (lf 3547567)) (node (lf 1400875) (lf 1044945627757707400) (lf 1071986469458493610) (lf 3539321))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3416479) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 102816082665643) (lf 58829979639883) (lf 893035)) (node (node (lf 927837191354318982) (lf 14630469639) (lf 927837191354318982) (lf 927837191354318982)) (lf 1080961229026295952) (lf 5704933395) (lf 9445818464107209818288)) (node (node (lf 87421711769747) (lf 100067638165556) (lf 87421711769747) (lf 87421711769747)) (lf 136901614297269) (lf 12765570287955625000986) (lf 3326223)) (node (node (lf 29139809902627) (lf 136355146301546) (lf 29139809902627) (lf 29139809902627)) (lf 1441184869865881632) (lf 1153045214564942032) (lf 3211591))) (node (node (node (lf 1122437) (lf 1089553) (lf 1122437) (lf 1122437)) (lf 7315234853) (lf 14027432139) (lf 130307833036972)) (node (node (lf 10134659219) (lf 12080783412) (lf 10134659219) (lf 10134659219)) (lf 11363464596172608782372) (lf 121510330671253) (lf 1925307)) (node (node (lf 10805813403) (lf 123157516910646) (lf 10805813403) (lf 10805813403)) (lf 855787295844155546) (lf 6510321693) (lf 3277089)) (node (lf 1368103) (lf 5704884293) (lf 195720318304292) (lf 3359067))) (node (node (node (lf 237585) (lf 14362001413) (lf 237585) (lf 237585)) (lf 4228259887) (lf 7449731147) (lf 7449927727)) (node (node (lf 117110136283283) (lf 15436226662) (lf 117110136283283) (lf 117110136283283)) (lf 11437260579666835849238) (lf 14430027926) (lf 210014103650366)) (node (node (lf 86441664369572614550798358) (lf 119860189937736) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 4094074909) (lf 53332690034719) (lf 3326251)) (node (lf 100617059360931) (lf 56630687948871) (lf 127558852591782) (lf 3408231))) (node (node (node (lf 253969) (lf 196615) (lf 253969) (lf 253969)) (lf 16040452263) (lf 62127843418185) (lf 1657386792662171696)) (node (node (lf 819742003734659206) (lf 15435874328) (lf 819742003734659206) (lf 819742003734659206)) (lf 3825655833) (lf 8120868937) (lf 3482023)) (node (node (lf 6509830173) (lf 128657222615126) (lf 6509830173) (lf 6509830173)) (lf 4228341807) (lf 122610245099727) (lf 3522871)) (node (lf 97318121824421) (lf 44535120453701) (lf 1117020816129196200) (lf 3359091)))) (node (node (node (node (lf 1204359) (lf 3539325) (lf 1204359) (lf 1204359)) (lf 129204361715875) (lf 120410416455883) (lf 7315742765)) (node (node (lf 401425) (lf 15435874311) (lf 401425) (lf 401425)) (lf 3557187619) (lf 6107586627) (lf 811059)) (node (node (lf 120409073901723) (lf 117659824472116) (lf 120409073901723) (lf 120409073901723)) (lf 136351858475176) (lf 14967087323) (lf 3227927)) (node (lf 29140078370853) (lf 5033746499) (lf 1153045214564843680) (lf 3195211))) (node (node (node (lf 73735) (lf 11274616837) (lf 73735) (lf 73735)) (lf 12684992683) (lf 14832771277) (lf 7584211051)) (node (node (lf 1220629) (lf 12483436602) (lf 1220629) (lf 1220629)) (lf 11363464596172608667668) (lf 14295793812) (lf 25502253148)) (node (node (lf 14832378013) (lf 136351656640566) (lf 14832378013) (lf 14832378013)) (lf 499771) (lf 123709890978005) (lf 3227943)) (node (lf 56628003282983) (lf 117111747322053) (lf 1892455) (lf 3342687))) (node (node (node (lf 368669) (lf 15033171973) (lf 368669) (lf 368669)) (lf 7449468971) (lf 14027448523) (lf 132507192058063)) (node (node (lf 7822230220957683957892) (lf 16107315312) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 101717107859607) (lf 5839167561) (lf 17248944352)) (node (node (lf 14966595743) (lf 131954818023496) (lf 14966595743) (lf 14966595743)) (lf 103916332548252) (lf 6376087639) (lf 3244337)) (node (lf 6715398561535624495238) (lf 127007083520195) (lf 132506789404873) (lf 3359083))) (node (node (node (lf 385055) (lf 12080021511) (lf 385055) (lf 385055)) (lf 3288719401) (lf 101553901283135817486237712) (lf 1657386792527724592)) (node (node (lf 18143619768329) (lf 98967321215016) (lf 18143619768329) (lf 18143619768329)) (lf 66524279136281) (lf 6510157849) (lf 3211529)) (node (node (lf 123156108116112) (lf 126458467762266) (lf 123156108116112) (lf 123156108116112)) (lf 105015911309487) (lf 1008928926708908190) (lf 3522875)) (node (lf 128105521160359) (lf 44535120437257) (lf 59930565173291) (lf 3252619)))) (node (node (node (node (lf 1597587) (lf 3441023) (lf 1597587) (lf 1597587)) (lf 1417261) (lf 5436448843) (lf 7584194637)) (node (node (lf 1450129) (lf 16107233392) (lf 1450129) (lf 1450129)) (lf 3691405331) (lf 51132995625029) (lf 25233924152)) (node (node (lf 2214830107) (lf 128654940913716) (lf 2214830107) (lf 2214830107)) (lf 34638710399019) (lf 6510321755) (lf 3195163)) (node (lf 88253503491431971867082756) (lf 13624713411) (lf 811075) (lf 3211601))) (node (node (node (lf 1122439) (lf 12214255621) (lf 1122439) (lf 1122439)) (lf 15906250925) (lf 15906611405) (lf 62129856897071)) (node (node (lf 29139004465171) (lf 14228267092) (lf 29139004465171) (lf 29139004465171)) (lf 103366442524820) (lf 6376054855) (lf 208914457788476)) (node (node (lf 1302559) (lf 119859250413626) (lf 1302559) (lf 1302559)) (lf 4094124077) (lf 123709890928845) (lf 3424553)) (node (lf 88858040197222780681601030) (lf 954875284410613892) (lf 1612345298024710182) (lf 3514795))) (node (node (node (lf 1286289) (lf 15704342533) (lf 1286289) (lf 1286289)) (lf 11879702699) (lf 13893198023) (lf 1080995317913796814)) (node (node (lf 47830836387863) (lf 12080021528) (lf 47830836387863) (lf 47830836387863)) (lf 101167352037526) (lf 8120967255) (lf 3219847)) (node (node (lf 12819095703) (lf 123159530176596) (lf 12819095703) (lf 12819095703)) (lf 4228341815) (lf 6376054863) (lf 3391797)) (node (lf 1384489) (lf 118211393151171) (lf 128108608430249) (lf 3309935))) (node (node (node (lf 1433745) (lf 12482723847) (lf 1433745) (lf 1433745)) (lf 7583703085) (lf 132506252353741) (lf 132507191877809)) (node (node (lf 84626873552489231146975240) (lf 116559507521576) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 31339638497305) (lf 52233044189267) (lf 3260685)) (node (node (lf 3422855203) (lf 126458870415456) (lf 3422855203) (lf 3422855203)) (lf 105015844126878) (lf 6510338141) (lf 3440961)) (node (lf 8560118005452542083208) (lf 128107132035269) (lf 13355938164705535475754) (lf 3449251)))) (node (node (node (node (lf 73733) (lf 57349) (lf 73733) (lf 73733)) (lf 3288703013) (lf 6241787981) (lf 132507057873101)) (node (node (lf 3422724115) (lf 1187864) (lf 3422724115) (lf 3422724115)) (lf 1482805) (lf 6241820693) (lf 17181909176)) (node (node (lf 6241394717) (lf 109963377180726) (lf 6241394717) (lf 6241394717)) (lf 11584834534455804051498) (lf 6241869901) (lf 3522845)) (node (lf 99517413531813) (lf 5167947843) (lf 7181459523) (lf 3424597))) (node (node (node (lf 40134926082057) (lf 13422362629) (lf 40134926082057) (lf 40134926082057)) (lf 8707709976289488486564) (lf 6376005711) (lf 61030076833839)) (node (node (lf 46731190542357) (lf 14630920282) (lf 46731190542357) (lf 46731190542357)) (lf 34638307581975) (lf 12617996332616565440534) (lf 25636487230)) (node (node (lf 4228112411) (lf 131953878499386) (lf 4228112411) (lf 4228112411)) (lf 499765) (lf 995415378645057692) (lf 3195179)) (node (lf 127004935774371) (lf 56630151028807) (lf 128108608413863) (lf 3457381))) (node (node (node (lf 1417373) (lf 16644087928) (lf 1417373) (lf 1417373)) (lf 11745452199) (lf 16040845519) (lf 1076488969238724782)) (node (node (lf 100615985488019) (lf 14227767320) (lf 100615985488019) (lf 100615985488019)) (lf 31339772813353) (lf 8120885273) (lf 3326211)) (node (node (lf 1318945) (lf 136353669906516) (lf 1318945) (lf 1318945)) (lf 516151) (lf 123710025195727) (lf 3359031)) (node (lf 10920688686960707141640) (lf 7896134315035445444742) (lf 136904835670185) (lf 3441009))) (node (node (node (lf 1695879) (lf 14227767303) (lf 1695879) (lf 1695879)) (lf 132503030849705) (lf 8855446076609906966672) (lf 141303419314353)) (node (node (lf 50031738740763) (lf 126455112319016) (lf 50031738740763) (lf 50031738740763)) (lf 8120639529) (lf 51133398278171) (lf 3211535)) (node (node (lf 11208532131) (lf 128658296356966) (lf 11208532131) (lf 11208532131)) (lf 4094042145) (lf 6510321697) (lf 3490115)) (node (lf 10994520702001000833058) (lf 1044949476249747592) (lf 1941613) (lf 3187075))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x257c4b584cd12f9 0x138c26889629317 0x254c26b8956931b 0x248a4c5c98b131a) (w 0x25224c6c91f09b6 0x25124c7c4d709b6 0x263e4c7896309da 0x227c4c8c2e71155)) (q (w 0x20224c9c0c900ca 0x265e35789958dca 0x1bfa4ccc6ff00e5 0x1c03986d51002) (w 0x26760d981b51337 0x1ac24cfc3d50985 0x268e30889a1867e 0x1e524d2c3650d7d))) (q (q (w 0x1d7a4d3c6fd0ffe 0xb043f889a99026 0x1b443ff86f09357 0x26be00389ad80aa) (w 0x1bca368c6d1000d 0x26c602a86f38dae 0x6544d649b38dfe 0x1b5400349ad800e)) (q (w 0x1b8c3ab82a8936b 0x26e6261898a936f 0xb0a4ddc1b10581 0x1b9c3df49bd81b2) (w 0x270605782aa937f 0x1d944e1c7e30f95 0x23940608912938b 0x1eec40387f2938f)))) (q (q (q (w 0x272e31689769393 0x1f3a4e6c269010d 0x273e40187cf9026 0x165430389a10bea) (w 0x165430385f493a3 0x165430085f693a7 0x273622e89cc93ab 0xb0a121c24303fd)) (q (w 0x1d8c154838301d6 0x1bb437287550ee6 0x275e1458811102e 0x1b5c36a8597000d) (w 0x276e2c985a693b3 0x1f124eec3a50b51 0xcd415349df9026 0x1f543a149e1851a))) (q (q (w 0x174c2e347438e36 0x1b2434d49e387aa 0x279e18382d693cb 0x171a3c4c7ef0f11) (w 0x1fdc40b49e987aa 0x27b61dd84c693d7 0xaaa4f7c3d5098d 0x1da24f8c0230042)) (q (w 0x27ce18f87698dda 0x1fe2397c7ef0e5d 0x164c2d449f58fc6 0x1fcc37187bb13ef) (w 0x27ee4ef87f093f3 0x1fc44fec8131021 0x28064df875a93ff 0x1e72501c30b0d41))))) (q (q (q (q (w 0x1ba43d1479d900e 0x1e8e18282d68dd3 0x1afa3aec6eb0eb9 0x1712502c6ed1022) (w 0x15a42654a078c56 0x27d64fa87389413 0x1d52505c5450d81 0x15942624a0d9352)) (q (w 0x1b8c40286b2941f 0x201c4024a118a2e 0x28561d684a89427 0x1a4c3aa88130fcd) (w 0x1ce63738738942f 0xb5250cc32f0d65 0x1f6c3334a1b860e 0x1b0250ec8110dda))) (q (q (w 0x1af250fc6ed1022 0x27fc3604a218c72 0x288e50f875493ff 0x1bfc38bc8010e2d) (w 0x1afa37fc073020a 0xde2512c6c1089a 0x177c5014a2782b6 0x1b943fa86969453)) (q (w 0x1fd43fb87769457 0x28be3f88696945b 0x28ce4088a318dda 0x1b0238ac7ff0e29) (w 0x1b943fa4a359466 0x1d7c4098772946f 0x28ee1d784a89473 0x132251ec63d0b71)))) (q (q (q (w 0x176434d4a3f87aa 0x27ae4f586be9483 0x1eea389c7b70e25 0x15742624a43900e) (w 0x291e51986bc948b 0x201c3ab4a498a86 0x292e22086bc8eaf 0x1a7a526c7570ee9)) (q (w 0x19043634a4f860e 0x173434d4a518aa6 0x29563ba838294a7 0x9940434a578dc6) (w 0x296e1ea85c294b3 0x171252ec5490d81 0x18cc2da4a5f838a 0x164c2db4a618b26))) (q (q (w 0x29962c985b294c7 0x26543ac4a678c66 0x9401189f694d3 0x29b653486b294d7) (w 0x1cda537c9fd0f71 0x191435e47378fee 0x1cee375873a94e3 0x28bc37687c514c5)) (q (w 0x29ce30886ae945f 0x214a53ac39507c1 0x29bc35e4a7794d6 0x29ee19a832094f3) (w 0x1c1e03986e10e0d 0x10fc5254a7d8f5e 0x29fe30886b09497 0xf042d94a81865e)))))) (q (q (q (q (q (w 0x2a162e68a769507 0x792543c9df0f71 0x1fdc3d24a8984f2 0x2a2e1af86c08f4b) (w 0x27f44014a8d8a92 0x2a4616d86a0951f 0x1a5a549ca8f0d5d 0xd7c35f4a958fe6)) (q (w 0x2a663038856952f 0x170a54dc36514b9 0x9743404a9d8c9e 0x18ac35e468b8d16) (w 0x2a861e985c2953f 0x73a551c433076d 0xf6c2e185c70ca2 0x3940434aa58032))) (q (q (w 0x170c26586510c9e 0xec2265c3db154a 0x42428943b18866 0x2a761ee8a9c954f) (w 0x2aa632881c90b89 0x2692555c1c503f1 0x1acc40186ed1022 0xd3c02f834c955b)) (q (w 0xe5c21483b6869b 0x1e363ff878c869f 0x192438287ad0fad 0x265c3de47d780e6) (w 0xaa2558c5a5155f 0xcfc3594ab38182 0x2ade30386ae956b 0x1692368c6d30da1)))) (q (q (q (w 0x265c3fa46d3874a 0x1bc637880548feb 0x16d24cbc5d70b85 0xcac1c14ab9834e) (w 0x2af605e82a89577 0xb0a55fc6071341 0x1b843c94ac18516 0x1ca370c7470816)) (q (w 0xe844da47479366 0x5a41c346d78dae 0x1b5640086d49367 0x16544dac6010b49) (w 0x2b1640b86be9587 0x2b1e16089eb0ec5 0x16da564c6070d61 0xd5c1614acb8362))) (q (q (w 0x1b42567c0d9159b 0xe8c2d24ad18916 0x2b5628a84b095a7 0x19ba56bc63d0b69) (w 0x11ac3324ad988d6 0x2b7618382b495b7 0x199a4cac9950f79 0x26545644adf83b2)) (q (w 0x2b8e2a486bc95c3 0x2b9637287bd0b4d 0xf04573c63d0b65 0x2bae3dc85a695d3) (w 0xe0c375c6eb0ef5 0x282a576c81d0ef7 0x16542d34aef86b6 0x1b8c3dd85a695e3))))) (q (q (q (q (w 0x72c2e347bb8fe6 0x2bd60e585ca95e7 0x2ba62e68ae9118d 0x1af257bc30b0d39) (w 0xc245554af98c5e 0x1a1257dc0970126 0x9e43334afd8c56 0x2c06269889e95ff)) (q (w 0xaaa581c8b71176 0xeec1fd4b058326 0x9e40f14b078736 0x2c2e1af82c69613) (w 0xaba586c19313ed 0xca43594b0f8326 0x2c4e180889e9623 0x229a58ac1b11145))) (q (q (w 0x1f9c3494b17860e 0x6cc2da47e78dda 0x38c0664b198b26 0x227a58dc0571052) (w 0x2c7e45b8b1d89d6 0x2772590c4e9113d 0x2c8e0c982a71402 0x174c590cb211165)) (q (w 0x1fdc3e44b258d36 0x16d4594c817164f 0x22ca361c6330d86 0x233c2ec8b2b89d2) (w 0x6c41af85930d86 0xc2c455889f1146 0x1fdc3b146c3949e 0x16ca596c8170ec7)))) (q (q (q (w 0x1e6c3e484a5160e 0x204440b86ed0dca 0x24c44f80c10d7a 0x19842f286330132) (w 0x1e6e0eb88c70b26 0x1e8425280c1113d 0xe944ee87bf0dce 0x1e6c46785d91166)) (q (w 0x1b9e46385930326 0x1b9c45185df1641 0x2c9446386c3114e 0x2c7c469869f0d36) (w 0x160c2ae88bf0906 0x2c0c45b85430a2a 0x1b9e0d885b48d87 0x1e6e2ef88a30b26))) (q (q (w 0x234a3d0c0c10555 0x174c1ff47bf8d2e 0x26404989dd87aa 0x2c1e2ff85a49607) (w 0x1f2437288170d79 0x2c8631986bc963f 0x16c02b850f0a75 0x13b4459453b8d86)) (q (w 0x2c960c989da8d87 0x2cbe057839b095d 0x27b2598c28b054d 0xecc25749ed81a2) (w 0x20a40738017014e 0x2cce03a886500b6 0xa9a59ac4f1113d 0x1a9c4654b378326))))))) (q (q (q (q (q (q (w 0x2c9259dcaf91673 0x173434388c70bfe 0x2cf604c80970d36 0x1b2459fc50f0add) (w 0x22bc59d88cf167a 0x1af4360862b06b6 0x1bb437288110f7a 0xcfc35988031012)) (q (w 0xc1c18488a71146 0x150c28a807900ea 0x2d062c18b3e967b 0x1e403a8b3d0d3e) (w 0x2d0e5898696967b 0x29cc40286e30fe6 0x2cec1ad88ae968b 0x2cee37688110d82))) (q (q (w 0x1acc515ca2b1011 0x234c28a8b44968f 0x1fd434b4b45967a 0x17fc5a086869693) (w 0x201435e86af0c56 0x1fcc37686e31022 0x25c03c80750fe2 0x233c2a185150132)) (q (w 0x2cd44614b45968a 0x2d2e54786bc966b 0x2cf43df4b4d8d5e 0x2a3c35947bf968a) (w 0x234c58987be968b 0xbbc44f47bf967a 0x1bb44018a72967b 0x204c3ed4b4f9022)))) (q (q (q (w 0x19945a9c81116a3 0x1e403a8b4096ab 0x219405380e69683 0x277c4014b5780ea) (w 0x18cc357879b16b3 0x2c0c46788c70c22 0x1a6c4558b330bb2 0x2cce2c98aca8f37)) (q (w 0x176c2e688a3118e 0x1f243578611119e 0x205c37686e51006 0x131c1dd8a8b1022) (w 0x1b96455869b0f36 0x1e6e34b86110fe9 0x1abc31585ff0d0d 0x1b8c40888050d7a))) (q (q (w 0x1a5c3f887f30dda 0x233a3fac099012e 0x234c3fac7f50f36 0x150c28a82db0dca) (w 0x1b965a087bf0a76 0x150c28a8b3d0fe9 0x1efe5a087bf1156 0x1b943df869f11a5)) (q (w 0x14bc2b946e59682 0x14ec03c80750ae2 0x164c463453b8dca 0x201435746e58b9e) (w 0x137c44f46e38dc6 0x1bb440186ae8f7f 0x176c34d46ed8f8a 0x2cf619a86b28feb))))) (q (q (q (q (w 0x1ae23dfc7bf1175 0x20243594b418c22 0x29b653682a696b7 0x230c5aec4d9113d) (w 0x273e4e785f696bf 0x1aba5b0c3fb1165 0x31c0734b638c06 0x16a25b2c07510ca)) (q (w 0x1edc3da4b67830a 0x1f8c3e585b28f6b 0x1c0638080728f97 0x29925b4c60115e1) (w 0xd6c35f4a658782 0x2c5658a85b496d7 0xb4a5b6c7e30fc1 0x2ce44574b6f86aa))) (q (q (w 0x20143578a190c0e 0x2dc634b87f3100e 0x7144514b738a2a 0xd7c13c81831156) (w 0x1afc33381fd030a 0x165431789d50b4e 0x29c00d86a71196 0x2c0c1ed83b3095e)) (q (w 0x2dd6414886500b6 0x17545bbc1bf0b89 0x6c31582791146 0xcbc05386bf0702) (w 0xecc45784af06b6 0x231c58183db16ea 0x1f4c408877514ce 0x201c3de87c90fc2)))) (q (q (q (w 0x20143fb87e31026 0x1abc404880b1006 0x233c26186110776 0x2dcc46986c9098a) (w 0x163c41488650a2a 0x25402b805b0a7a 0x200a5b9c53b0132 0x18442a786af1676)) (q (w 0x234a59dc6c9119e 0x2dcc45d8b3b16e2 0x14f42c788bf0a2a 0x26404a805700b6) (w 0x192c4654b718a76 0x25c2ff86070d0a 0x2c4c4694b738132 0x2c4c5b84b758d92))) (q (q (w 0x228c17e889e96f3 0xeec53388c70baa 0x2cec45d84c30d42 0x1fdc3e48b7911a6) (w 0x233c30886af1012 0x163c5b882db16ea 0x15c02d85150a7a 0x22fc29d8099012a)) (q (w 0x2c562ed8b149677 0xffc20083ab07c5 0x264049886500f2 0x2dd61dd84c296e3) (w 0x2de63fb87c90b66 0x15c02d8b3b0a7d 0x2cee1aa86be8a7f 0x230a5bdc6a51195)))))) (q (q (q (q (q (w 0x2df629f852f09e2 0x227c5be84eb116d 0x164c30886d296fb 0x2e06308866496ff) (w 0xb0a3b3c77d0ecd 0x1d7a5c1c8090ec6 0x1aa4457475f9462 0x299a5c2c3651463)) (q (w 0x295a533c6110dda 0xd6c169880505b6 0x22bc1bb8a19065e 0xf6c00d81cb0d52) (w 0x1dc03a882910ca 0x1fdc3de8b0c94af 0x2ad425788090736 0xc2445380cb1146))) (q (q (w 0x231c02b8829060e 0xb4c35483769053 0x17641f0801903a2 0x1a7c35086cf0bb6) (w 0x219403c8a571052 0x230c0b4807700ea 0x131426180e3113e 0x15c02d85150a82)) (q (w 0x2df4469853f0a76 0xa3451848299176 0x20243fb87590552 0xcfc06082f3156a) (w 0xadc354835090cb 0x15c43288a7060e 0x131458d889f00b2 0x1454414852f116e)))) (q (q (q (w 0x2df4469853f0a76 0xb745c148299176 0x2dea432c28b156a 0x1afa52bc8cf0c5e) (w 0x233c1af8a57169e 0x14542a0858f0d92 0x26404a805700b6 0x234c29f88291156)) (q (w 0xb0a52bc53b16fa 0xcbc14983831472 0x5a417386a9115e 0x2e1426280d11156) (w 0x22ec414889f1156 0x295c29788c30a76 0xc3435048298a7e 0x2c361af886494af))) (q (q (w 0x1c423e5c7cb1031 0x1fdc3de47118fee 0x2bec57f88a29637 0x204435f835f1156) (w 0x1f8c409862f0fc2 0x1454357880b1006 0x1f8646588cf0c06 0x1a6c3f086c916bd)) (q (w 0x135446147e19052 0x16941d288b70a5e 0x1abc40487f70f7a 0x1654414853f0a2a) (w 0x174c46788b30c02 0x1f8646587e10b9a 0x1f863f086a50a7d 0x163a3cfc7f70f3d))))) (q (q (q (q (w 0x299a408c099012a 0x233c41485150782 0x16925a7c7e1118e 0x1ef63fb839b0f7a) (w 0x1abc1dd880907f6 0x22cc2c9861114ce 0x145436488cf169e 0x1f8446380990126)) (q (w 0x2d7e3168b7a969f 0x16c2a08b4f0b1d 0x14ec04c809500ae 0x150628a8a7280af) (w 0x24c1dd83c116c1 0x20142a04b4f8132 0x164c2d987c7100e 0x2ac22a0c7e1118e))) (q (q (w 0x18442a08b4f0736 0x20a43f088c70b26 0x9e433745418a2a 0x231c5af8540969f) (w 0x2dc22a0c53f0fc2 0x1bb45744b5f8bb2 0x189c32f86070d0a 0x16c2c986a51196)) (q (w 0x25c03b805900f2 0x2d7c45988c70132 0x1f8441485150966 0x1504467853f00ae) (w 0x150614682a680af 0x197e014802d0961 0x1bb62d98a870b49 0xa9a3f0c3970825)))) (q (q (q (w 0x1ffc37e48299402 0x164c2ca897e8dfb 0x64c4148b249403 0xa34145891c9053) (w 0xa401684ae95d3 0x296601d8a5896bf 0x2bda3f4c7e90d25 0xd5c1604b618bb6)) (q (w 0x2df61728b718526 0x24f2218c43108f5 0x4c40664b85865e 0xdda5c3c2b9056a) (w 0x11743424b8982b6 0xe025c5c3df08a2 0x1f225c6c27906b6 0x156436049eb93d6))) (q (q (w 0xdca5c7c36d0ab3 0x13121b9c3750102 0xb621bac15702b6 0xd941904b918396) (w 0x1f242da4b938526 0x71416947c98fee 0x16b42cb83a8972b 0x18c3124b978b4e)) (q (w 0x284c3ee46238c46 0x2e6633386b10c4b 0x25525cdc5930b69 0x158c2614b9d8912) (w 0x254c26f88de973f 0x2e8e2ef86a29743 0x2e623e2cb510f89 0xca43584b518c22)))))))) (q (q (q (q (q (q (q (w 0x2e9e2ef86a0974b 0x1af45d4c5430985 0x13c44ab4bab8776 0x269e4d38072975b) (w 0x1ac25d7c63d0d79 0x1ac25d8c807100a 0x145c3574bb3951e 0x1e0e4008782976b)) (q (w 0x1d325dbc0af0551 0x1322379c0550de6 0x1b540034bb98776 0x2eee1ea89968dab) (w 0x2d8a5d6cbad11bd 0x1a8a5b1caf9151e 0x13544a14bbd8bb6 0x11ac5aa8ae2977f))) (q (q (w 0x2f0628b895496ab 0x29fa5e1c6030d61 0x237a402c807100a 0x1be25e2c94309e6) (w 0xaa237cc0550f5a 0x1b025e3c0bd068e 0x2f2e1b68bc98a9a 0x2f3612a82530581)) (q (w 0x149c5e7c3470d65 0x1bf637e807297a3 0x188630f862100c9 0x25523e8c8070fa1) (w 0x1fdc3ac4bd38a9e 0x1f4a5eac2a70eb3 0xb844de47d38fc6 0xf9e1f386648fc7)))) (q (q (q (w 0x2cea5a9cb530d7d 0x205c52e4b3b9466 0xd4e031835297af 0x2f660b482f30705) (w 0xd3a5edc22d0509 0x10a43f0434f805a 0x68601581a08fc3 0xee20d1c02b0345)) (q (w 0xb41d943b9805a 0xede01683b68767 0x7520e8c03b03a1 0xec0e941d58076) (w 0x69601581a483a7 0x73a142c0970509 0xe407441cf8076 0x39e01c80e681d3))) (q (q (w 0x90a4e6c03d1399 0xdc02242438432 0x5be04a816e808b 0x5b2021c0370085) (w 0x25c144416d812a 0xa1e04b82868513 0x33a141c0970505 0xa406640cf8052)) (q (w 0x32e01480ca819b 0x11fa23ec09908f9 0x26423d447f8132 0xed601683b488f7) (w 0xf7a1f0c03d07c1 0xf41f143df807a 0x2a8e0168aa287c7 0xec257dc5d515f5))))) (q (q (q (q (w 0xf453a43b1805a 0x10c604c843094eb 0x11ba5edc09717b5 0x7c020446f8122) (w 0x106048846c803f 0xf2a1d4c0250751 0xd41e443cb806a 0x6ee01981ba8793)) (q (w 0x6e20dbc033036d 0x8c0cb41b98066 0x31601080c4832f 0x9ea0b5c08d02d5) (w 0xc406e427b811e 0x11b62cd8a3c81bb 0x2e2a4c9c0291325 0xcc4ce4a3d807a))) (q (q (w 0x2a960098aa4933b 0x1bb2265c0130995 0xb844eb46ed8b26 0x1b6636c800693af) (w 0x1a36dc6db000d 0x1b7c00346dd8dba 0x1b7e37b8054800f 0x15237ac6f500a9)) (q (w 0x1c0c03940558df6 0x1ce38280728def 0x49237dc71d0249 0x1c840a341258e3e) (w 0x8ae3a4822a828f 0xe4a14ec7530539 0x1fb434943938efe 0x1a4e3f586928e07)))) (q (q (q (w 0xe4a37dc7b70df5 0x1df43b743938f6e 0x4963be81248e0b 0x8aa0a3c77d028d) (w 0x204c3d3422b8efa 0x1c7e403876a8e3b 0x1fa2390c8070f51 0x1fdc3494749900e)) (q (w 0x1cf63ff873c8d27 0x1cfa384c8010e11 0x20043c7473f9002 0xa76400829c8ea7) (w 0x1c3a385c7ef0e15 0x1fbc394470f8fde 0x1b663f786d88e53 0x1b7a36dc7d50db5))) (q (q (w 0x1f5437b46df8faa 0x1dae3d687908def 0x1ca36ec7ad0db9 0x1dc439640738f5a) (w 0x1e3b880068e5b 0x6a02ac77100a9 0x1fc00d40398072 0xde01b801a80ff)) (q (w 0x6a01dc03b0035 0x1ec00d403d807a 0x1f603e801a80f7 0x6a3b7c8890035) (w 0x21b400d477190f2 0x1dfe448801a8efb 0x6a3c7c8690035 0x21f400d479190e2)))))) (q (q (q (q (q (w 0x1ea644d801a8f4f 0x6a3d6c88d0035 0x220400d47b790ea 0x1fa6442801a8fab) (w 0x21a00dc8970035 0x44043400f801e 0x4e00980868023 0x7e045802f003d)) (q (w 0x10a022c0270089 0x95c5ed4043804e 0xde0138036810f 0x1dc212bc84d0edd) (w 0x20c43be476f907a 0x1df642a877e8ee3 0x1e423bfc82d0f1d 0x21043d3478f906a))) (q (q (w 0x1e9e42f87a88f23 0x1eda3d4c8510f59 0x21143ea47ad9072 0x1f5642487e88f6f) (w 0x276a00dc85b0035 0x28e41c047e98322 0xd5c17281b10582 0xb941c047eb8526)) (q (w 0xbc459b47ed86ae 0x174c35047ef851a 0xadc11c81a08fef 0x200606387ff8572) (w 0x172a403c19313c1 0x442409c03d0076 0x29a4358483d80c2 0xcd430888071093)))) (q (q (q (w 0x25ac26c88ec909b 0x54400486992fa 0x135c27888e09003 0x21b607182d489af) (w 0x21c625781330951 0x21d6438853d0951 0x135c4b184df11c9 0x238c06c892489af)) (q (w 0xbf417288d890f3 0x23c417388d490fb 0x272c4bc488190fa 0x21a626b8868910b) (w 0x2542444c3ab07f5 0x22364be88ed09de 0x22464a484f111b9 0x224427684f311c9))) (q (q (w 0x564074488d911a 0x1fc03d85709123 0x15b4041856a912f 0xac01482b88ad7) (w 0x226e04085708adb 0x56432e85bb098d 0x15ac22f856f0102 0x272e1b286c08ad7)) (q (w 0x2cde30886071309 0x24725c5c5950b49 0x181c2d24bdb9516 0x17d25efca0117bb) (w 0x2be44954be18c5a 0x2f964e58be3925a 0x2f6c5f3c35b0d81 0x25e428b897097b7))))) (q (q (q (q (w 0x2b5e2cd8ad697d3 0x2fae4758b4f11a9 0x23625f6c1690b01 0x131a5f7c8db1396) (w 0x172a5f8c03d0072 0x99c0c14bf38392 0x181c4954bf584c6 0xbbc17688d497ef)) (q (w 0x23c418188d897f3 0xcbc1c04bf997f2 0x116c1ff4bfb86ae 0xe542634bfd88a6) (w 0xa4c1604bff895e 0x15142a489609803 0x25b42a789629807 0xcac3f74c039806))) (q (q (w 0x23bc17188f08fdf 0xbb417c890685c7 0xbd447742e385c6 0x16644cd4c0585fe) (w 0x302638b8998980f 0x288e1ad8a230fdd 0x1d22603c597180d 0x1c3c54c0b8b26)) (q (w 0x1e01a84430796 0x272c1e5c7491029 0x134c26688e4981b 0x258c27288e0981f) (w 0x1c3c3804c0f981e 0x254c26c88de8e1f 0x40a608cc0f12ae 0xa343a44c099812)))) (q (q (q (w 0x305613c87ea9827 0x4c007801104ad 0x174c34d48bf917e 0x306608089ae982f) (w 0x235a60dc81517cd 0x307e4898c1d89b2 0x1b6e06286db0e19 0x30861b483670e8d)) (q (w 0x1c62611c45d07bd 0x1c6608280c50e16 0xe0c08b809d0272 0x3096154832117b2) (w 0x309e13c82f10701 0x2f64614c6eb1039 0x13345df4c2b94ba 0x255c2678948977f))) (q (q (w 0x1e343784bbf977e 0x2614235894c985b 0x30c60d88ad6985f 0x7940f181730375) (w 0x30d60c782a69867 0x5642b743318662 0x267c4f78a5b08be 0x30e619582a8986f)) (q (w 0x30ee0d781ab1335 0x23b261ec48f0e91 0x1d1a61fc2f70d3e 0x1a5a620c8c5111e) (w 0xbfc51a4c43980a 0x124436c4c4586b6 0x150c06884c4988f 0x23dc27288d49893))))))) (q (q (q (q (q (q (w 0x237c27789429897 0x313e27288e2989b 0x314624284870da1 0x16a2629c4e511d9) (w 0xcc224dc68d0936 0x192c2e14331851a 0x315e1ea85cf18ab 0x1c6262cc4e511ad)) (q (w 0x93c37f4719813a 0xd6c1958c2498b7 0x1c7c40b8759051a 0x309640e86eb102a) (w 0xaa462ec0af0959 0x64c2d64c5f8eb2 0x165430485f698c3 0x184c23486648c13))) (q (q (w 0xc9404e810488d3 0x184e38b873f0402 0x318e15481190641 0x3196009800f0075) (w 0xa3419980c30551 0x31a606c88d498cf 0x2f64635ca4d0551 0x167c3494c6d8182)) (q (w 0x16544b3459f890a 0x31c61d285ac98df 0x20b22bec57d0705 0x167c1004c7389ca) (w 0x2f3438780dc8b3f 0x28c19040dd8586 0x16544c340dd81ba 0x22c04781e48e1f)))) (q (q (q (w 0x72c1ee8c6498eb 0x2bae3f38aea98ef 0x1b02636c32b18d9 0x1d8440a82c31892) (w 0x8460c0821098f3 0x31ee24284870da9 0x31f64bd862f12f1 0x1ebc0b584d30ab5)) (q (w 0x45c37e87070e46 0xe0c0a0824f089a 0xc8418f86bf0d82 0x1d5c3b489fd0eea) (w 0xcac1ad828d0eaa 0x18f44bc472385e2 0x1c8e39187ee8f5f 0x276262fcc5f102d))) (q (q (w 0xa6436b49d98b32 0x1b5e4ec87e70b52 0x296a63fc3d50b95 0x126c36b4c818b9e) (w 0x245c31789188937 0x320e2ca89168daf 0x321617c82f711d9 0x2024643c759100d)) (q (w 0x2c8e2c98b229913 0x412381c9c30e05 0xa3463382a90176 0x314e2718c529917) (w 0x126a646c0c30559 0x26640c982ad0176 0xcd444e88671056 0x1d6458d8803051a))))) (q (q (q (q (w 0x240a24dc24f1012 0x23fc35186330bb2 0x130c64583d505b6 0x23e447a86f70e36) (w 0x139424d88a110d6 0x15342a58c5309c2 0x1b0452e824f0a86 0x27f4190831f0d7e)) (q (w 0x202440187590ed2 0xa3419a8523167a 0x322c190449b89ea 0x202440187590ed2) (w 0x27cc3aa4c8f851a 0x1bc44f9c331043a 0x2cf435885290a56 0x1bdc37e871b191e))) (q (q (w 0x1bc2647c28d066a 0xc842948c8b0e2a 0x1c7c6338331167a 0x205c40a87591426) (w 0xcd46478a251917 0x2ec1564c91851a 0x13c0c781051927 0xc7c0be85f30402)) (q (w 0x1d6434987690642 0x325614688091006 0x324464bc2f711c9 0x2304427888b09ea) (w 0x321c3b64c9191fa 0xcd4127831f1933 0x322c35f4c9b851a 0x213c14683351936)))) (q (q (q (w 0x13d46488c971182 0x32641904c8b91fa 0x324614683350282 0x1b0464ccc87102d) (w 0x23f46458c971922 0x41224dc35b0936 0xaa436f809d0e36 0xc92645c28d0662)) (q (w 0x28404e86930be6 0x26643868613018a 0x292c2c045f38dee 0x17be2f782008c27) (w 0x312648c63d1305 0x1bdc2f9870d0002 0x64c62e82ac8be7 0x327e4ca86b0993b))) (q (q (w 0xc824f9c28d13e5 0x20543ac871f1916 0x266464d86bf102e 0x1ac429289f31362) (w 0x15341468335167a 0x2cc62d4ca18a96 0xaa4190831f0d7e 0x200c3ac876913fa)) (q (w 0xa3419a8ca11012 0x2f1a651c54b0a9a 0x328c5e3cbd114d2 0xa3464c86c111be) (w 0x21fc45a884309ea 0x32965098c789933 0x200c3ac876918c5 0x237a631cbd11012)))))) (q (q (q (q (q (w 0x2cf264ccc9905ee 0xcd46314ca78aee 0x317c3604c63851a 0xcd459e8515194e) (w 0x32646448c5f851a 0x32a600887a69933 0x326416d82f9187d 0x1afc04e8c5a987f)) (q (w 0x27f41548321063e 0x202440187590ed2 0xcd42a6854b194e 0x318c43588a1051a) (w 0x2b24037820098b7 0x1b7c3a2871b020a 0x5d404e85250df2 0x2cf4190831f0436))) (q (q (w 0x284c38f85410552 0x1b0440b88150eb2 0xa3419a8c6318b6 0x241262dc82f1142) (w 0x443b84c998d3e 0x326417d88d4994f 0x30fc62d82db1933 0x30fe24d84f506b6)) (q (w 0x14b629686df0f55 0x1eae15487590ed9 0x14b408d81210642 0x2cf4358842513e6) (w 0x1bfa62dc28d066a 0x46404e8c9b0282 0xc8435f86c1144a 0x1d643b489fd0552)))) (q (q (q (w 0xcd462d88091006 0x2304427888b051a 0x23f41ad8c970dff 0x126e24d84f5187e) (w 0x2cf461fca8f0d81 0x1b0264bc5170a8a 0x1d744fe880f1942 0x221c45e88070eaa)) (q (w 0xd6c6318c971096 0x13ec3604ca18936 0x1fc438f89fd0642 0x13ec59e4cab8fe6) (w 0x27f440783210d82 0x201c3aa875d0ed2 0xcd4650896d06b6 0x325a650c49b051a))) (q (q (w 0x328447e88fb06b6 0x148c5e0449b8936 0x1a7c642849a9783 0x2cf2642c49b05b6) (w 0x321464c4ca19426 0x245a24dc49b05b6 0x443c74c858d4a 0x1e3e453800f0026)) (q (w 0xe0a64cc29318f1 0x1a4a656c32f02d2 0x40418e8447180e 0x200c38e85070a0a) (w 0x26ac34b431d9012 0x187435849ab8362 0x412657c337180f 0x32c618f83230536))))) (q (q (q (q (w 0x246c48984f111ad 0xd6c6564cb38936 0x32de1498acc996b 0x32e634f82db1969) (w 0x32e265dc61d0fd1 0x235c50c880f0dd6 0x15dc5f34cbd9226 0x126c6598913197a)) (q (w 0x32fe5098a18997b 0x33061b483671331 0x32e63758cb911ad 0xcdc358821d063d) (w 0x32f465c881c9987 0x126e24d89131966 0x2c12659ccbf1029 0xccc55e4b05815e))) (q (q (w 0x10944d84abd851a 0x32f638f87749973 0x331609480a90195 0x782663c1c705a5) (w 0x332601780330326 0x1c9a665c1cd0b95 0x103428647278dee 0x333e07e8506999b)) (q (w 0x181623386050cc9 0xd6c668c32b17b1 0x146628c8cce99a7 0x314e4af8c5312f9) (w 0x1a94667c4570825 0x32c1ca851300c2 0x335625684a9198a 0x335e1ca83f30765)))) (q (q (q (w 0x309a66cc5930d25 0x12b2613c35b0656 0x33760578cdb8a2a 0x335266fc33514fd) (w 0x335626284ad014e 0x338601080230559 0x19141df87cb14e1 0x2cf428a8c9c877f)) (q (w 0x205c40a87591426 0xcd4146835b0d82 0x203c3758cac8f97 0xbdc62f82f7193b) (w 0xaa438c832099c7 0x202440187590ed2 0x338c1788c6318be 0x1f2c2a2854d06b6))) (q (q (w 0x1c6619a828d0926 0xaa23e5c4e51169 0xbdc5594c5f94d2 0x210c43f8ca298c7) (w 0x1f2c1468bc7192e 0x29a459e47cb85ee 0x328e2918c63178f 0x31ec08281871919)) (q (w 0x1d1438d8c95090e 0x338403986f71332 0x93c19088090eb2 0xa344018769063e) (w 0x1b0264ac867113a 0xbdc64b87cb184a 0x1f2e19a828d1946 0x50464a4c2591be))))))))) (q (q (q (q (q (q (q (q (w 0xc843608a250d7e 0x2cf4401876913fa 0x325c3e58c250a46 0xcd4146871906b6) (w 0x1f2e35289008e33 0xcd4402c8051029 0x32565098760984b 0x20545098ac90f95)) (q (w 0x32823e5c8fb066a 0x32b466a87750a2a 0x23e446a84c305e6 0x1f2c3608a5d0a86) (w 0x1c641ad8c9711f6 0x276238cc7191896 0x1b023e5c1931926 0x312e19a8805900a))) (q (q (w 0x1eaa649c7590551 0x13ec2568321015e 0x17ba3d5c28d0a2a 0x146c64745ef82fa) (w 0x203c1908b3d0282 0x318c3aa875d0ed2 0x318e19a828d05ee 0x2024647c7590fdd)) (q (w 0x288c37f87ab167a 0xbc41ad83350926 0x14a409c8c8a8dff 0x2cf419083830a36) (w 0x284c38f86eb18ce 0x205c40a881d0eb2 0x288e1788335051a 0x222c59e851b0e45)))) (q (q (q (w 0x1c9c0b547239182 0xc841c181410e4f 0x1d643b486eb18ce 0x1c8c4048803101e) (w 0x289435f8c9b18c6 0x1bfc4ab8a230d82 0x23f419a835b05e2 0x1c64445884f1182)) (q (w 0x6144e046ff851a 0x12c605784b08e33 0x2662391c7b50b01 0x27064d8816304de) (w 0x1e0c4d88191172d 0x246c27889129447 0x2e5e37f88d70dfe 0x318e1cb84290765))) (q (q (w 0x6c46004c8b8952 0x184456f89da9937 0x18643584adf94c2 0x1aca651c3371943) (w 0x126a671c5270672 0x76c1c0449b8d9e 0x164c4fb85b503b2 0xbf465a41db922a)) (q (w 0xb6c2bf838299cb 0x339e2e686a08aff 0x339c48a863d1909 0x32161ad89130afe) (w 0x32142bf8ce703b5 0x243448884a90736 0x286428a85230a2e 0x2c6c5938a130dd6))))) (q (q (q (q (w 0x1b0440b8815103a 0xd6c197891311de 0x15fe66a84c283b7 0x321628a8523121a) (w 0x203c3758ce511ad 0x24444878c851432 0x76c2a185450a92 0x23bc4898b970936)) (q (w 0x30a436041db8dfe 0xa341998c8c8937 0x10402a87988667 0x321631786be972f) (w 0x1642646c7dd0cc9 0x204404a80990a76 0x253427988e88a77 0x335609685909023))) (q (q (w 0x2b0a674c19318e9 0x18ec35f4ceb874a 0x23c3364ced86ce 0x134447b466d8122) (w 0x33c65378af899df 0x33d64808cf39586 0x33de2b2856318c9 0x1af457c863312fd)) (q (w 0x2da60c98b6899f3 0x12b22adca7d0ab5 0xe541d94a7d8a5e 0x12bc29b8cd699f7) (w 0xbcc5594cfd895a 0x40407e80c49567 0x3406382880e99ff 0x340e401871d0a09)))) (q (q (q (w 0x341628f85211841 0x284c25685151679 0x266440e8cec9a0f 0x148419089b10e0a) (w 0x2cf465184fb0a3e 0x15542a98335051a 0x342617b88ea8e0b 0xd6c3608817190e)) (q (w 0x19bc1f781de990f 0x17cc02982750752 0x276439780b70376 0x1cdc4cc87010f06) (w 0x1d6414682ad19c2 0x169c2cb859918c2 0x33320ddcb1b0326 0x1d4c18e8cff0842))) (q (q (w 0x2db44cc81bb0e12 0x200c38e87691016 0x1d6414682ad19c2 0x169c2cb868d18c2) (w 0x6ee4048b1b0326 0x6ec048808f0cdd 0xda419a861110ce 0x213417b836706ca)) (q (w 0x18cc57c880b16da 0x200c4fe86bd0c72 0x18443e585a68377 0xd9c1b489990326) (w 0x20243ac8ce11636 0x1af431c828d066a 0x337c0dd880313fa 0x321c42682f710ce)))))) (q (q (q (q (q (w 0xc76308866e8377 0x6ec1b3c091011e 0x321c66f880b16da 0x6ee19a8c87100a) (w 0xcd459e87ab18b5 0x32244ae88cd10b2 0x26621f7cd090aea 0x1afc5128141049e)) (q (w 0x1da44fe831f0642 0x27cc4d888070eaa 0x2cf435885290a56 0x167a2f9c335051a) (w 0x1c0403986d90e8a 0x61c05d8141049e 0xc7c19086bf144a 0x27f44f082a90662))) (q (q (w 0x202440187590ed2 0x342419a828d0be6 0x233442c889507de 0x2134198c1bb06b6) (w 0x26c405b89d887df 0x1994525841d1982 0x169c6308ce1055a 0x2c6c3ac8b6d13fa)) (q (w 0x2024405880304ea 0x64c30886b11732 0x219c35d8335051a 0xfbc17b889d05ee) (w 0x14b205bc3310376 0xc8430b82758236 0x2cf43588ca30e0a 0xcd41468a130e3e)))) (q (q (q (w 0x50404e899a87df 0xc7c190817d0b2e 0x1d643b485a7055a 0x1ac440488031636) (w 0x33b451281930c22 0xa342ba83ef102a 0x20ac44e8867066a 0x16b425082ac82fb)) (q (w 0x1ac44048b1b0eb2 0xcd414681930c22 0x5f642682f702fa 0x5f22cfca051005) (w 0x76c0dd8331016e 0x5f63088902816f 0x6ee0ba821b0401 0x27408c82f30189))) (q (q (w 0x1d140dd89e1055a 0x50437b80730e1a 0x1d643b4831f0642 0x18bc66f88091006) (w 0x205467686bf144a 0xa342ba8c4b07de 0x21ac41788a1066a 0x120c4ec86928437)) (q (w 0xab419980bb020a 0x266438d87450376 0xc840a086f700e6 0x200c3ac8769063e) (w 0x28943178cdf1012 0x30943608ced0d7e 0x228419a828d0436 0x240c1ad886b105e))))) (q (q (q (q (w 0x32a10dc1db016e 0x120c2834331814e 0xfbe2a986bc8667 0x25aa2f9c39b0951) (w 0x29d237bc4f309ba 0x1712382c4c708b6 0x154c53847ab8c96 0x4400980388f97)) (q (w 0x18741ce89ae900b 0xa3c2d385a90c36 0xa9c05e80b30d1e 0xbcc3ac8b1b055e) (w 0xa441544807867e 0x5144cc484d8166 0x39a502c44913e7 0x1f143334c2582a2))) (q (q (w 0x1844128824714c2 0x145425447c58c66 0x2dfc357839b116a 0x1f7458d8a130b4a) (w 0x164c308866d0fbe 0x316e4d88a049897 0x8941d181230f8a 0x29ac35786b10d7e)) (q (w 0x284c4fe89db0b4a 0x1f7c3ee87db1636 0xd431985930c22 0xe8c1f586648747) (w 0x18cc62586330c22 0x2db41f385a48747 0x1af440b88191636 0x18cc2c986110746)))) (q (q (q (w 0x1cac4d081968747 0x5cc21081230df2 0x1abc358866d044a 0x16945358a6115be) (w 0x2c9c5098b6d13b6 0x205c40a88191636 0xf9e31985930c22 0x10741e485490081)) (q (w 0x1021f5c4490712 0x202c357841f0af2 0x1e2c1f585a5137e 0x199437e87070f2a) (w 0x5142c986110cda 0xe8c01a86bf0f8a 0x18cc1f386bd0892 0x1cae01a8c5a87d7))) (q (q (w 0xea23c5c30705a5 0x1f162108783093a 0x1f143c384b70791 0x284c2d286af0712) (w 0xfac3ef87dd1636 0x164c30883a30892 0xe8e31983e70d7a 0x15e43cc83ed0081)) (q (w 0x48c11280551496 0x276c358866d0cca 0x10845218a130fbe 0x299c3e38b27004a) (w 0x1af41d185b30dda 0x18442c9863307ce 0x166414787488747 0xfae1a28c0687cf))))))) (q (q (q (q (q (q (w 0x1afc2bcc1a716dd 0x1f160c689ac8f0f 0x230c008800f0f51 0xea620c83a88f53) (w 0xa9a0a7c14f02d9 0x1d642d387db8d1e 0x107c5cb49ad9636 0x1ac435783430682)) (q (w 0x40c05184be94c3 0x1f743d287210a1a 0x2bfc24487150fbe 0x110421f852d0de2) (w 0x107c038843b087a 0xd0c19786af14c2 0x1c630886b10682 0x28e1a18165070d))) (q (q (w 0x288e0208a230f2d 0x299e57f8a430fb9 0x2b7e2ca862f0b4a 0x284c5b680710cdd) (w 0x184413c88151032 0xa2c5c189a080e3 0x64c4d64b6f86be 0x7fa5c1c33f05e2)) (q (w 0x1d820bcc24b02f2 0x2c6c2d2424b936e 0xf8a5cbc809136f 0x11e41ff43e3872a) (w 0xf141e3899a980f 0x2bc60ca8af09897 0x200a62dc4e51089 0xe844d74c878fce)))) (q (q (q (w 0x33060618c89874e 0x1df43b88b231081 0x242e685db0bb2 0x2a2a591c00d0016) (w 0x9e43f64ccd8a9e 0x338640486b099bf 0x1622424c8490551 0x2dfc3be4cff82be)) (q (w 0x77613c81dc96ff 0x7dc0fd82590509 0x17602e80270056 0x7ee2cb85990da1) (w 0x170c2e38651039d 0x342e27887a69a13 0x1a5a686cb5f0f6d 0x10023ddc1930f76))) (q (q (w 0x1a5c3d34d0f88f2 0x344e1af82c09a23 0x1eda68ac0f11059 0x14542918d178cbe) (w 0x3466006800b0012 0x346e1b58bcd0d7d 0xe0268ec9fd1515 0xe0a08ec385023a)) (q (w 0xda45e44d159a2a 0x347e2b688349793 0x2d7c690c4eb1089 0x102a691c7a7105a) (w 0x14a43574d258716 0x240068d0c9a4f 0x9c6874d298016 0x34644284d2b805a))))) (q (q (q (q (w 0xdb406a82c29a33 0x95c29784aa9a5b 0x34c621086ae9a5f 0xdb416181430d81) (w 0x34ce32086fc86db 0x275269ac1cf0b95 0x13a44164d378c5e 0x6c5bf88409a73)) (q (w 0xc3459185df0baa 0x2c004869f0d36 0xa2c16e829f001a 0x34aa591c33f1072) (w 0x1e445a0885b0bb2 0x34005800909d2 0x1b244d1801a9683 0x1d644df88091646))) (q (q (w 0x3400580090eb6 0xcfc1548b5f108a 0x30441c828b05ba 0xc323adcb5f108a) (w 0x2d7c62d4b238bb6 0x2ad23adc75b10a2 0x2dfe15487591012 0x2c004875b1a15)) (q (w 0x329455a4c5b801a 0xa2c16e854f0faa 0x20e4006800b0012 0x34ae19f89d69a17) (w 0x342e68588391516 0x342c69dc35f1071 0x2401680291a5e 0x316c428800d0016)))) (q (q (q (w 0x243ad87a71a42 0x156a62dc00d0016 0x345a685c6c1144a 0x1e9c62d851509d6) (w 0x3400580090eb6 0x316e2ea86a08eb7 0x343a3adc75b1059 0x345e01680270bba)) (q (w 0x2aee16e83571575 0x1d82690c33f0701 0x30fc55a4c0b9816 0x3482697c51b0a9e) (w 0x11242d94d3d83b2 0x87e10f83809a7f 0x30d26a0c33b054e 0x205c5464c358676))) (q (q (w 0x35163648a529a87 0x6c413c885510b6 0xc2c19487710702 0x2401582b90576) (w 0x20e4014800d0016 0x34526a3c75b106a 0xa401582bb0652 0x20e4161875b106a)) (q (w 0x352628d86b29a2b 0x2d7c42084e91089 0x36442a87d513c6 0xc2c3b8877f0362) (w 0x2c004802b0572 0x1d6c41a8029001a 0x20e416081a70586 0x34543bb8a371a22)))))) (q (q (q (q (q (w 0x2156006800b0012 0x109463d80f30949 0xe9c4fb85a50312 0x16d422589991362) (w 0x209c410801d0b6e 0x294c3be85931a1a 0x216c4288d470d92 0x9cc0b0816902ca)) (q (w 0xe0c1c0826f04f2 0xc2c19487710efe 0x1a5c42f82b90576 0x1e744e187770ffa) (w 0x1d943b187671486 0x2401588550ec2 0x20d4014800d0016 0xb6c2b647718eb6))) (q (q (w 0x1dc42b6c75b106a 0x1aa43b747719a76 0x2400588390526 0x211428d8257001a) (w 0x343b885150cbe 0x210212bc0090016 0x1b5423c85b7077a 0x351c4cc858f0efa)) (q (w 0x4f40af86c914a6 0xe0442f82490a86 0x289435f86c10706 0x28dc4fe86eb0d2e) (w 0x2024401880f164e 0x208400e82570d66 0xa5c347856d104e 0x2c0068771052a)))) (q (q (q (w 0xca441c835f0012 0x20d4014802b0576 0xc2c418415f8eb6 0x1a5c1c0885f04f2) (w 0x20244078a370dd6 0xd7c2b6875b106a 0x57c00d8a7f1072 0xac15c82bb0652)) (q (w 0x343ad88350052 0x20b20afc0090016 0x203c375838302d2 0xaec68c83290d66) (w 0xac1af815f10a2 0x20d441c856d0052 0x69c16340298eb6 0x26c4d7402b81a2))) (q (q (w 0xa5c243874882bf 0x15b6122838084af 0x197e0bd8173054d 0x1aba2b6c2510ad9) (w 0x284c3ba475b8a2a 0xe043cec6b10ee3 0x9e419f8b989073 0x211613281d09083)) (q (w 0x1b0242ac25b0509 0x1b0209dc13b027a 0xd8c3a3485b8a9e 0xa4414786d090bf) (w 0x16a2410c821003a 0x1a1253fc39d0b2e 0x18f435f4b5f84da 0x34461d1801a9a1b))))) (q (q (q (q (w 0xaba68ac55714e1 0xb6268cc347017a 0x15543604d3b81ca 0xe8441086f09a8f) (w 0x76413801d0846 0x108e1a185210d65 0x2fe0b280bf0249 0x51a00ec33d0039)) (q (w 0xaba092c0ff06b2 0xaaa0a3c33b032a 0x51c4ed82af003a 0x9c1ea83fc803b) (w 0x297a013c5d3005a 0x153c57c402d8ba2 0x18741a086b0828f 0x20865e389e08677))) (q (q (w 0xaba413c5db13c9 0x2f1e3e1875d067e 0x1d64404833f1681 0x2f1c4fb849d003a) (w 0x1e443ea80270efa 0x1dfc27484d30182 0x34a4006800b0012 0x177c02e401d8326)) (q (w 0xc2469c87911a2e 0x31cc428801d1062 0xa4006800b0012 0x13ac416401d9a52) (w 0x24694801d0f4e 0x1dfa00ec00d0016 0x34005800905e6 0x9e68f801d803a)))) (q (q (q (w 0x20d401383071a45 0x340058009003a 0xc245de40098052 0x3607282d48017) (w 0x760c88189135d 0x9e1d383a10f89 0x682014c33f0d71 0x17615b82bb0616)) (q (w 0x172a35cc43f13e5 0x4ac08847a78c56 0x1f162a786bc8257 0x22ea416c4350765) (w 0x24032483189aa 0x20d60048b8680cb 0x204a310c0090c41 0x2401e48138012))) (q (q (w 0x21460048bf0807b 0x1fa01dc0090075 0x2401c407f8012 0x1ee004807a8073) (w 0x1f244bc009112d 0x24632407d8012 0x2d060048c7693e7 0x33da402c0091009)) (q (w 0x9dc3a340098012 0x259464d8934970f 0x6c406c88e6977b 0x2f1e5de82c10586) (w 0xa2c5f8c2dd0581 0x4c007877e98cb 0x44a3bfc89f0022 0x2b0a639c0c70192)))))))) (q (q (q (q (q (q (q (w 0x1f6a63bc6971392 0x8c2d64c9b8b46 0x9244cc4cf7804a 0x345e35f8a250276) (w 0x15f640786eb0af9 0x15f62be85770d65 0x267c4f7815901cd 0x3c00987ac9a3f)) (q (w 0x2b4a691c8ab0022 0x70c2e24ad38c36 0x161a69cc5d11a53 0x1f6c2d44d4b88f2) (w 0x30226a6cb1b0eb2 0x1434282813f0236 0x52409381109813 0x311a6a7c5130d52))) (q (q (w 0x4d40324c47891e 0xc2c0214437886e 0x185c19c86f09aa3 0x280a6a9c6af0d66) (w 0x8f40324d558baa 0xd241a580649aaf 0x355a6adc2b51ab3 0x355e15c82b50262)) (q (w 0xa4c3f68cbd063d 0x5c0664cbd86ae 0xb521d8c1330762 0xe026aec2d7108a) (w 0x358640e8d5f8dd6 0x24726b1c6010be9 0xf8c2004d65865e 0x1a3c15543e387fe)))) (q (q (q (w 0x27f45104d678b52 0x12241e5885a9ad3 0x35ae14987028797 0xe0a58ac9eb1629) (w 0x152458f4d6d8ee2 0x35c628d86ae9adf 0x35ce3038aaf17bd 0x1aba6bac6111561)) (q (w 0x186c3574d778a3e 0x35ee30385a69af3 0xb526bec1610705 0xe026bfc2d903de) (w 0x29c41a4d818446 0x28dc5a14d838572 0x1efa6c2c8171687 0x26404a85890aba))) (q (q (w 0x2a7e4fe8a9e8f7f 0x26f26b0cd610d81 0x11343324d8786be 0xd041c0443f887e) (w 0x362e19786b09b13 0xe8c4638b031655 0x234c29d86c9119e 0x2c7644f88bb163a)) (q (w 0x2a2601f82fd1511 0x1afa595c3a3118d 0x199a6c6c3610c8e 0x363e30c86b10442) (w 0x2caa6c8c0c1055d 0x364e4518b2b95f6 0x2e0c4044d9585fa 0x92c6c34d979342))))) (q (q (q (q (w 0xb9c060833f0516 0x2c065808b1c8497 0x2c7630c82770ccd 0x3282138c271170d) (w 0xba41634b878682 0x366629586b29943 0x14bc29f4d9b8686 0x26c229fcb01116e)) (q (w 0x227a6cec5210a3e 0x233c36488d309e6 0x14ec35388cb0c5e 0xcfc14582a89b3f) (w 0x2c4c52485889b43 0x367c29f8099012a 0x199c13c8d929493 0x233c35388cb0c06))) (q (q (w 0x131a6c9c53b0d92 0x12a402d8b6519f6 0x14fc58088b7095a 0x2d946d0878e96cb) (w 0x1d645b68d931156 0x2bc35e88171032 0x1dc03a8079095a 0x16242a18d9f07ca)) (q (w 0x2c0445b8a4911a6 0x2d9604a853f0132 0x227c5b284dd1175 0x26466ca899096cb) (w 0x1b244678b65113e 0x292629d8a4911a6 0x14ec3648b2b119d 0x264413c8d609657)))) (q (q (q (w 0xcbc595889f1146 0x16242a186c9119e 0xd6c04a853f0132 0x264652488af0a76) (w 0x16c4c982dd0f1d 0x1dc03a805900f2 0x3c41c149939156 0x1bac4c9889f0586)) (q (w 0xa4c40b881d0ec6 0x12b44c888ab1396 0x2542c4854306b6 0x14fc58088b70132) (w 0x3c652488af065e 0x3c60788b4311a5 0x150c078881717cd 0x14fc04c80950b12))) (q (q (w 0xe0a078ca49115e 0x1a9c1084991823e 0x232c31585fd0b96 0x222457c86bd0822) (w 0x231c3f883d513fa 0x19841d186970c52 0x24c03b805900b6 0x1d43df85730a86)) (q (w 0x25404c858900f2 0x22dc07888b30a7e 0x181c59c46299602 0x311452188af0b4a) (w 0x177434b88a30fe6 0xfec1ff839b0dca 0x2642c485430126 0x3c4459853f012a)))))) (q (q (q (q (q (w 0xb621fdc629119e 0x2a2c36088ab06aa 0x1a5c0d387f113fa 0x13041ea88c7145e) (w 0x15cc2a183fb0776 0x162403c80750f7e 0x22cc29f80950132 0x2dea1fdcb1301e2)) (q (w 0x184459588a315be 0x24c2e984010736 0xe8c4638b030ae6 0x1e403a86c9119e) (w 0x162429d83fb11a6 0x14fc04c80f11166 0x28a44534629812a 0x1c450988a31346))) (q (q (w 0x18a44558a8b102a 0xe8c4638b031176 0xfec46986c9119e 0x3c445985890a86) (w 0x15d4580853f0a76 0x26404a8089104a 0x3c6367869a812b 0x14ee04a83fb8bbe)) (q (w 0xecc1ca8b57098d 0x15c02d84a9095a 0x230c29d88b31062 0x230a29dc661012a) (w 0x14ec45b809509ca 0x2eec463453b913e 0x230a29fc62b0c66 0x1b0a314c095151a)))) (q (q (q (w 0x230c31488bb0a7e 0x27f41af86bf012a 0x234c17486970fe2 0x18a654b88aa8a7f) (w 0x14ee455853b0a7d 0x7d40c287a1113d 0xb741458c65034e 0x1d8c3ac80970126)) (q (w 0x1b0e2ed8a028a7f 0x22dc0fa87190959 0xa2c632853f034e 0x15c04b809305ba) (w 0x229a02bc7630eb2 0xd7c40b80571406 0x14ec46785db1156 0x15e455835f0d7e))) (q (q (w 0x234c1748a330c51 0x1a2202bc8ab00ae 0x25c2e880938d9a 0x24a29fc0950132) (w 0x24e04a8099012e 0x1bc2314c5451515 0x1bf42be83410686 0x22cc5698bcb1516)) (q (w 0x191432380930bba 0x209429f88c70b26 0x1a541af88630112 0x1fc44fe87f31486) (w 0x15c31582e90d2e 0x230c455853b119e 0x2a4c3144093812a 0x1a9445f453f8a2e))))) (q (q (q (q (w 0x189c372c53f0afb 0x234c2ed86850bfe 0x233c02b862b0126 0x16403c805b0a76) (w 0x26404b807700ea 0x15e45580951186 0x205c2c981b10f91 0x18ac32586bf118e)) (q (w 0x230c2ff86e48127 0x1d403b8079012a 0x16402d86271156 0x16e5a98afe80b3) (w 0x25446186e51155 0x14ee03a807700f2 0x1b32372c62f00b5 0x1a1434388c70b9a))) (q (q (w 0x26404b862b0c7a 0xcbc5184719812a 0x1afc40a8a130d62 0x232c37288cf0e32) (w 0x1e429f88bf0a76 0x1dc03a80951186 0x15c45188ab06be 0x2c54463453b80b2)) (q (w 0x35438047198b9a 0xa5c1de86d9113e 0x344c16385b7052a 0x2244128763164e) (w 0x15f2044c35f10c6 0x191c04488170c52 0x164c0d887190c8a 0x17342ec88c71166)))) (q (q (q (w 0x24c34286870d9a 0x184430388cf1196 0x1d403c80590a76 0x230c04c809700ee) (w 0x228c172835f012a 0x16d202bc8ab00ae 0xd7c2c981b113d6 0x22617f869680b3)) (q (w 0xb4c049c17f0341 0x26628b8ab6812f 0x1a9c35488cb117e 0x230c03b807500f2) (w 0x61415a43bd812a 0x2b242d383290a77 0x2dca2bec6070b2a 0x1c6630888cf0b9a))) (q (q (w 0x233c3d0c30719cd 0x1c644d08aff114e 0x284c5b6808911a6 0x205c40a8819146e) (w 0x1afa38cc0570d7e 0x2bec46987bf9b0a 0x1c6602b87191146 0xddc669878b114d)) (q (w 0x230c03b8075115e 0x16d40d383bd012a 0x20745938a130dd6 0x227c35f8817102a) (w 0x1c64463859300ae 0x2d2a38cc7bf11a6 0x1aa445f83bd0a8a 0x230c03b807500f2))))))) (q (q (q (q (q (q (w 0x1c641ad88af012a 0x1c661b186c0877b 0x88413d47bf8a9a 0x234c04a8b348443) (w 0xd6c64b8b168f93 0x176445788bf0d42 0x233c46586a70d4a 0x2c0c46386330c7a)) (q (w 0x22ec44f84ef1166 0x230c03b807500f2 0x2544618b5d012a 0x1de0748d5c80eb) (w 0x15c1de80750f91 0x1d65a286be80af 0x1f8a03cc0170195 0x290c2d240958516))) (q (q (w 0x1afc1288b9a877b 0xa2c16242518c8e 0x1f261d584a8858b 0x1f8e00a817f1069) (w 0x9ea412c30b0d3d 0x20c61c18387048e 0x2022431c1bd05a5 0x281a44fc193135a)) (q (w 0xd7c63248a3834e 0x22ae19a86b0914f 0x2a2a457c54b14e1 0x22de1af88b393ae) (w 0xaa245dc32f19bd 0x2122170c0c105c2 0x546ae48bf866a 0x32a461c8351b06)))) (q (q (q (w 0xa4406248c7802a 0x2cc2465c2a7055e 0x444f948cf85ba 0x264e02b8a5891a7) (w 0x3c00980111025 0x281e55089f380ae 0x4400780130ef9 0x2ac612477d80ae)) (q (w 0x84612f82109463 0xea210ec21d0bdd 0xd450243a98716 0x1ae604886b88bdf) (w 0x2b9a502c6511a71 0xe3c0034a498b36 0xe3e1788c34800f 0x310252cc5951ac5))) (q (q (w 0xbe43dd4aa190a6 0x2b9e16e8b6e8f77 0x86a57dc0331875 0xd4625421b853e) (w 0x9e01180269603 0x288a00ec0230039 0x21432c4a238122 0x182c57846578cae)) (q (w 0x2bc62f58bde8cb3 0x1bfa581c2e71b0d 0x180456f46ff853e 0x2de0eb80b695bf) (w 0x234a589cb8311fd 0x39426248d380ae 0x2c5e13388d2962b 0xb4a595c1571399))))) (q (q (q (q (w 0x146c4b64b318382 0x239a59acbc112ae 0x2d0e4bb8b3989ca 0x20125a9c5930b49) (w 0x32b25abc057001e 0x235c48482e706ae 0x2ac0884b5d920e 0x2dbe308893e96cb)) (q (w 0x2dce16e82f111e1 0x1aba5bdc19311e5 0x2f062408bbb990e 0x241a566c2dd1599) (w 0x1bb25efc9090526 0xf045244c258782 0x30ee267890a986b 0x235a5eec59517b9))) (q (q (w 0x111c3eb4c4189a6 0x1b0435e850504aa 0x162625c9fd0e3a 0x2a3c5f34c978c7a) (w 0x1bb269ccd8b19bf 0x116c4c94d618c7a 0x36165a58ab69ac7 0x1b1e3a488150d8d)) (q (w 0x235a6c3c1cd0b89 0xe943764d9389d2 0x367e1dd8a489b2b 0x2dac6d1ca8f1b15) (w 0x24626d3c9091b4b 0x2a3c5454da98746 0x24226d6c6af1b57 0x31044874daf83b6)))) (q (q (q (w 0xd9414982c89883 0x36c640a89a48593 0x242a070c0e100f5 0x13ac46b4db389ce) (w 0xd0413b83809b6b 0x6c40d9819684ef 0x36e631e89169b6f 0x158c6ddc3d10985)) (q (w 0x36fe096816c9b7b 0x3a25b2c15116c9 0x2141ef8dc1802e 0x38c16c4dc38102) (w 0x27a62eb89e89b8b 0x10426e3c5d50b89 0x1dba208c4570732 0x15c008800f0026))) (q (q (w 0x37265948b9a8edf 0x15c29b853900c9 0x373605380e69b97 0x2cac2e24dcf898a) (w 0x2cae02b82d70b8e 0x329e02b8013194d 0x374665a87711b15 0x4d611c813506a1)) (q (w 0x29026acc0571ab1 0x10bc23e4dd38d92 0x25da217c58b0b1e 0xe3a6eac9270362) (w 0xe3e36a89b1051e 0x32a602b80131951 0x213211dc23b0575 0x16546bd4dd785e6)))))) (q (q (q (q (q (w 0x14d429980649af7 0x15c032453380ae 0x14d602b89cc80cb 0x10a022c0570089) (w 0x15c265404380ae 0x188602b86208997 0x3a009c0570025 0x15c008400f80ae)) (q (w 0x273602b8b408023 0x22402c0571009 0x15c6ad400980ae 0x355e02b8d569683) (w 0x10da6a8c0571aa1 0xae4171405780ae 0x6a4689443785b6 0x87a0d4c2e5052a))) (q (q (w 0x8a46c0421f844a 0x1afc51287d69ab7 0x2b2430389ce8faf 0xc3c15a49cf8b2a) (w 0x376620187469b03 0x4233ec67d0b15 0x28ac3584ddb841e 0x377e29087469bbb)) (q (w 0x1bf44cc8d9d1aa5 0x328c3608a250aaa 0x27f467687f31426 0x1bf46a94d9d8fe2) (w 0x328e1b48ca31a0a 0x3674651863907dd 0x1fc450989fd19da 0xc642fb4ca38fe6)))) (q (q (q (w 0x205c40a87d10d26 0x171461185c68633 0x18f458f8ad69847 0x34160e682d2963f) (w 0x2b6656c86251b15 0x197c090842502bd 0x2ad44d08d410552 0x284c37582c10586)) (q (w 0x205440e87590ec6 0xb7414586bf102e 0x53c2c3415f867e 0xc04474414f8b22) (w 0xc0417488d89a83 0x36761828d569aa7 0x177c6f0c3090d41 0x345c08f8cb89bc7))) (q (q (w 0xe0c4d08ab50446 0x1ddc40488171a42 0x16740af4223867e 0x142a0afc35f0b62) (w 0x71416b45b18a36 0x34ce3218d329973 0x281a6f2c5d70b91 0x2ed2503c5c5039a)) (q (w 0x17c0d04de79426 0x162241ac835019a 0x4b6030812d08fa 0x1dd26f4c3051661) (w 0x28461978cad1422 0x1f5265cc3051971 0x1f56009800f0022 0xf6c1ee800f0079))))) (q (q (q (q (w 0x37b613c8b989bd7 0x2e526f7c1610e8d 0x357c4074df1860a 0x37ce39486f49abf) (w 0x37d632a865316ad 0x79610f827303c9 0x22264cf84531111 0xe0a6fbc3db0b95)) (q (w 0x139c46e4df9867e 0xf6c01e4dfb89d6 0x37fe2c184a89bfb 0x380625788710195) (w 0x5a419f89a31061 0x381627888e69c07 0x3712703cd010641 0x299a704c00f039a))) (q (q (w 0x3792533cb690c02 0x3f460c4de587aa 0x382e14d87e69833 0x28ae17a8a2b1345) (w 0x1642706c42d08f9 0x16d2707c42d0866 0x27ec34b463f8c7e 0xbc40f049fb9736)) (q (w 0x146c4b741e18326 0x384e6df85889c23 0x3856297847914fa 0x26aa70bc41f0a59) (w 0x2b0c4b349ab8516 0x138c4bd4e1992d2 0x33cc4ae4e1b9312 0x157c4c54e1d92b6)))) (q (q (q (w 0x2cdc2d64e1f8ace 0x388e1d189769c43 0x1692712c62f16a9 0x38a63608e2794de) (w 0x38ae40b8b1b0b59 0x27f467c4e2d8d82 0x15244be4e2f8fe2 0xf044a74e3192d6)) (q (w 0x15244bd4e339302 0x15244b24e3592d2 0x38e61d18e3792ee 0x26144b48e331ac1) (w 0xad2719cb371302 0x389c67c4e3b8616 0x38f65008b371c66 0x262a71fcb1b0b51))) (q (q (w 0x32444c34e418b0e 0x34345378af09923 0x1eea721c9871306 0x2f744c34e458c0e) (w 0x245c0c989009c8f 0x2804724c5a915e2 0x1b02726cb1b1c97 0x39467268e4f902e)) (q (w 0x38fe7278a011c7d 0xdda714cb371c51 0x1aa4727c0850106 0x39561f984c29ca7) (w 0x25a26eacdd511f9 0x16d272bc95d0902 0xa3453d4e598b36 0x396e59b85a494f7)))))))))) (q (q (q (q (w 0x25444b584d512f9 0x4a4088498f931e 0x397e1d1893e9cbb 0x398e0ed8e619276) (w 0x1bfc4798e451279 0x264c13081829c8b 0x54c2894e658022 0x39967328e6782b6)) (q (w 0x1ee2734c0190769 0x13447214a1f943e 0x39b650f85a89cd7 0x150c0c283551c7d) (w 0x39b62a18e6c9c7f 0x39b2737ca01030a 0x2fcc7374e6d9402 0x4413483550022))) (q (q (w 0x5408885130d4a 0xd3c73380611cca 0xfcc00c839b076e 0x246a733ce531cd2) (w 0x13ac46d40b7816e 0x18cc71b4e699266 0x39be36086bf1c6a 0x2562738c08911f1)) (q (w 0x39ac25b895b1492 0x277c3fc86c11ce2 0x16a43dc89bf13fa 0x162735ce431402) (w 0x25744ac88f70c5e 0x25fa739c95b1242 0x39d647f898115be 0x1a5a73bcb291861)))) (q (q (q (w 0x134c4764e799aa6 0x2c6c72d4e7b92d6 0x28047144e5b902e 0x399a73fc5431cfb) (w 0x8340c14e678d52 0x205c58d8e209d03 0x157444685cd0d82 0x144c2a18bf307be)) (q (w 0x1847328111030a 0x541aa839b0766 0x1f8413480810032 0xfcc5f94e219ca6) (w 0x3392710c2691c42 0x39742564e659852 0xe6c71f4e838a26 0x394c3f08e831c42))) (w 0x9941308183002a 0x710ce670102 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,30830375736082308503060484),(4,8302039254095380144290),(5,1153058409979240617),(6,968378385838825631),(7,113261375897747),(8,113261375938718),(9,113262785314974),(13,1080970574069645424),(14,188186834760201105790816354310),(15,145140366901257),(19,210470662604424519479910858758),(20,208914457788469),(21,11437733509854981980215),(22,1085498367583641769),(27,106663500726409),(28,106663500767378),(29,106663836401810),(30,109414427410578),(32,12396644407632502292552),(33,1376393),(34,1638537),(42,15089778950057228369924),(43,130306960498860),(44,60480052191273),(45,508967238280658985),(46,9187325324954648723604),(50,13691617436),(56,7768442681664898050875803968864260),(57,14942214005766452543494),(58,60479314051132),(59,569517102391850379341217382546),(60,107214464581781),(61,106663500832914),(62,106664373272722),(63,113812473921682),(67,16107577515),(68,25233924137),(73,94569275646117),(74,11437373172956055117849),(75,7010591510957923827877),(76,208914390720603),(81,1441182670305599513),(91,9150666023434606567465),(95,130869614557032126341136409),(98,10182981046451145187346),(101,98966516703378),(102,116558702747794),(103,954862087519248530),(110,15769979936829933274843858372045950117769850368637283774627846),(112,968380583385489559),(115,100066162565266),(116,117658348609682),(120,136905305686240),(142,1441185969377509405),(146,130869688371029469389119510),(149,851282594758877330),(150,594279229125681128750839996565),(154,121508719968421),(157,25635856415),(163,1720437187243892823),(167,1153045214430625948),(175,255045571036204359031145414660),(181,10625756950164884652056),(182,10805821596),(183,15033704604),(188,1342104577746755623),(190,131952670515240),(203,10773132750418941878306),(208,94569275629730),(209,98967590576290),(210,98967590600869),(212,170427993628707),(219,10846928735012546469922),(220,10847144907794660253730),(221,1342130966160039973),(231,819750800968704162),(232,1035923583082487970),(233,1035927981128999074),(234,1035927981531652258),(237,123157383282747),(238,10920981429183024775204),(240,1333094629511577608),(242,96724986320915936273833992),(253,1751954682080706564),(264,102266125508775),(269,131952670105653),(270,1342132618984276011),(271,1441185969377484837),(272,11216124833512066236456),(273,126939498708031920593223684),(277,130870204740245898366631972),(285,1067456477927940244),(289,1342104578082299938),(293,391859900516835353),(296,210030746722351),(299,1878054926387961875),(312,2292105426830165765949484571869188),(314,1947341606001797778061369744162820),(315,1441214007326736429),(317,11216124826914795126824),(321,97318457409704),(322,131953275027628),(323,131953275027624),(324,131953275011240),(334,118779101842672837326028818),(354,11437233557519181594646),(356,1396148323769171990),(368,93090424327065194845323289),(369,819754099503210553),(396,948295319537619351837998555195),(398,202317723467824),(408,98966516719765),(409,12765570287955625025562),(413,3113005),(422,12685099188),(423,14228742341),(425,112712626897052),(435,24696987665),(438,14094708618988599263263),(441,12819316918),(442,14429970591),(455,534975057619179537808024170889405196713988),(457,129660910084843282132140099),(465,925799),(468,1459212463790161989),(472,995412079304810645),(473,112163609419970),(474,116561655931074),(475,116561924366530),(476,116561924391109),(478,229255422951492),(479,463924643997802569),(484,12027664488512367419458),(485,441402797100351538),(495,963883583378350274),(496,1035941177416278210),(497,70126184003807081819349128),(499,229253677752355),(501,25501802541),(503,210014103625807),(509,1121528263644618921),(520,119860459299015),(529,25502113821),(535,77380107905923623541080224),(536,1067476271016558792),(539,6715371537737561612345),(543,1657386792527847503),(564,1657386792662081613),(566,1612347497383510054),(567,12396716465226540220488),(573,1008921229322191048),(574,1080978823360118984),(575,1080987069898670284),(589,21542715454),(600,120960574849045),(613,72846340961485183151268008),(619,15034138745),(652,104575662488404121520398365),(662,1947341606001797778061369811271684),(665,121510733455532),(666,131404995747998),(669,103366442524709),(671,59380138205239),(672,11363464597822077575204),(684,210012559884319),(685,1947346557762028715567063146561542),(693,8855513643799665172698),(694,1441184869865873447),(700,101167351193639),(702,1711563583820046443),(703,8191345281056015818932),(719,25569378366),(728,12765556773307848146970),(759,14462675234789779685392),(761,14765695045),(770,13577312605488443662409),(772,1630363545428926506),(777,115465402717925824784883744),(784,132507057873052),(785,16108069098),(786,3121521),(788,210013231210551),(799,13208350698567593484326),(811,131957436268774),(812,195720250826797),(815,11363464596172608692259),(822,202317723713553),(830,72846377827951733141807264),(837,9445818463007429755055),(841,231453774987314),(860,14462675240287337824262),(865,136905372377257),(867,4058725100662133604402),(872,14351864145614343290884),(873,1603340847549161545),(874,14499438098204019703812),(875,1080992565509873716),(876,14647012050793696116740),(877,1703885825068828578298268649308164),(878,14942159955973048942596),(879,14794631044877875544068),(880,11031558322930829582402),(881,27985281116),(882,508966138701922345),(883,13208364209366475661353),(884,3514709),(885,3547457),(886,495455339551440964),(888,14315015698961427202052),(889,11252856182725641633796),(890,14610163604140780027908),(891,136353803739161),(892,14942204997467551956996),(893,129660688624812113319378964),(894,14351918195407746891782),(895,123156577083445),(896,14610172612439680614406),(897,197368914526258),(898,8486506694834220736662),(899,15089787958356128956422),(900,3219733),(901,3252501),(903,136355146301539),(904,3449113),(905,3514649),(906,3186971),(907,3219739),(908,25636356127),(910,3383643),(911,3416379),(912,3416411),(913,15827743316089871400992),(915,1947304454500553425822304321011718),(916,3252517),(917,1927017100693637863179502787624964),(918,3350821),(919,3252519),(923,3449129),(924,3481897),(925,3547433),(926,3186987),(927,3219755),(929,2449691),(931,1582216129875072045039775274549252),(932,229254751731762),(937,3219787),(939,3416373),(940,3449141),(941,25503178860),(942,3547445),(943,20871847992),(945,3449143),(947,3547447),(948,3383611),(949,3318091),(951,927843789497942074),(952,3121473),(957,1950092727538876448),(958,1035941175671111782),(959,113261375897624),(961,3219781),(963,1720476225007108135),(964,3252551),(965,1121500773102297254),(966,3187019),(967,927840490963058740),(968,900826588974825544),(973,66528037535800),(974,21542830140),(975,3449173),(976,1121528813870047413),(977,824258248953872534),(978,3449175),(979,127006881923183),(980,8265069193209423577184),(981,1085496718383702182),(982,873798394140835894),(983,1053965465556934752),(986,3514721),(987,954869784503271508),(989,544994935116832809),(990,231460418977890),(991,25636380703),(994,210014103625815),(996,120960574890179),(997,210013633863759),(999,3383659),(1000,3416427),(1001,3481963),(1002,963883581633183830),(1003,7748157799204035661956604951134214),(1005,11363640238757300838436),(1008,128656686538949),(1009,954864288220373155),(1011,227055728476210),(1012,1603340847884378153),(1013,3800299527601094262825),(1014,11806186455591039664169),(1015,169328750534697),(1018,140754200436905),(1019,136904701452472),(1023,828761848514101396),(1024,959367887847751827),(1026,927837191354376338),(1027,1042367577930015173592267931652),(1032,128656283213930),(1033,1071983717927633042),(1040,414363605069635620),(1042,140754199945385),(1043,136905372737705),(1044,32644797429120939409686569),(1046,130305551278274),(1048,792373507637275007030577659936),(1050,64079857656638373778071698),(1052,486422848643465264),(1054,923340188796805266),(1056,508967238280585257),(1058,1035932928931324066),(1060,3984766966688788135956),(1062,11363464596172608577555),(1064,118210520432786),(1066,131954214576300),(1069,210012828524606),(1071,1582216135013080628428638888443908),(1073,855785096552456355),(1074,414365254269968406),(1076,16644833494),(1078,968378385838825619),(1080,14295793821),(1082,1008926177594278084),(1084,981884780365406231),(1086,12214280233),(1088,12215189561),(1090,8634112177563251892320),(1092,571993285771895304358878273672),(1094,16644833480),(1096,122609909031058),(1099,8265145765399547363474),(1101,1008928926440472751),(1103,14056905405915541708841),(1105,127558851878951),(1107,170427993727014),(1109,208914457518133),(1111,210013633912911),(1113,3468267142023332929561),(1115,423371354013081625),(1117,1441214007125401641),(1119,3984762463089160765460),(1121,69521056876091379293683876),(1123,98966986522773),(1125,6247665526216056093914274134720536),(1127,1387141674270367780),(1129,113261375971486),(1221,136354475983060),(1222,963880283634868278),(1223,136354475983048),(1224,11806335076028345942045),(1225,113262516822174),(1226,3121509),(1227,1071983718397690025),(1228,14462598659850004201478),(1229,1582191371073917402547305542893572),(1230,2089281327771555914135819929124868),(1231,127008492937417),(1232,25502253109),(1233,25502294069),(1234,210014103363639),(1235,12433456811741953523718),(1236,3383607),(1237,36573806351875683616464937),(1238,15532644931812305838116),(1239,1541626551262151142884897198227460),(1240,14499483139698522718212),(1241,11806353089327075295257),(1242,1603343596932317252),(1243,231454446207044),(1244,1117015867790098630),(1245,93695551328666912121307177),(1246,93694961032856553415655449),(1247,3481957),(1248,132042519879867488054623876698442056122372),(1249,3481959),(1250,2941239),(1251,1008905279020638229),(1252,3088741),(1253,210013029621815),(1254,69823399079013472785457310),(1255,60480320667690),(1256,60480320782389),(1257,199018987479114),(1258,1630365194897940522),(1259,14130485216627453763609),(1260,1769969080590188548),(1261,195720318345252),(1262,9187518998432739565704),(1263,3383655),(1264,1387141124581662756),(1265,1121523315238314150),(1266,136905372795105),(1267,1121496924677259414),(1268,1040449724912836774),(1269,24092983358),(1270,14428987415),(1271,127008023060630),(1272,1387139475112869893),(1273,1071983718733037726),(1274,3088681),(1275,195719982514212),(1276,207264854605860),(1277,544996034964029478),(1278,3383679),(1279,25300811838),(1280,15705358435),(1281,136904768397481),(1282,132506654728361),(1283,8781695141206379913374),(1284,986406529182982294),(1285,210013231210558),(1286,2548021),(1287,123709487833238),(1288,3579078211954564071449),(1289,3416445),(1290,120960574922947),(1291,169881123831858),(1292,25502122043),(1293,1121500773102297238),(1294,1724940787072729136),(1295,23958634558),(1296,210014304976975),(1297,484580037020678788696915828548167222394884),(1298,25636233278),(1299,122608365781166),(1300,136902688022697),(1301,8121098293),(1302,3088705),(1303,544992184458739750),(1304,12215083159),(1305,25703686200),(1306,66526762221624),(1307,3449209),(1308,2629943),(1309,120960574922953),(1310,596758434119163686108693807280),(1311,1040453574143320214),(1312,140754200436937),(1313,3416421),(1314,123709756727446),(1315,66527836225592),(1316,196819762864198),(1317,25636249679),(1318,2629941),(1319,140754199961781),(1320,1720433887635169342),(1321,140754200436967),(1322,1873531533873578016),(1323,1121523862779363496),(1324,1630365194897940554),(1325,1071984270166909129),(1326,210013231177790),(1327,1071984270166646953),(1328,940867074396158300518887849988),(1329,196819494158374),(1330,1612349146651091017),(1331,508967238213476393),(1332,3121461),(1333,23891599365),(1334,3394471156330082484260),(1335,3137893),(1336,210013633888335),(1337,25502294108),(1338,1035941177416278213),(1339,23892639749),(1340,23958765662),(1341,1414164371814653978),(1342,123709756711060),(1343,195717969240100),(1344,25502294075),(1345,13208364209366475923529),(1346,1603418372716699653),(1347,2941285),(1348,10920981438528873594905),(1349,25636356151),(1350,210013231177783),(1351,3137917),(1352,16712007737),(1353,25703579740),(1354,27918278712),(1355,25636487223),(1356,15704367109),(1357,1720428389808431159),(1358,1085495069049020623),(1359,27717918814),(1360,569483248557709473859642834972),(1361,121510263562434),(1362,72846340961481333518287016),(1363,8191345281055142961309),(1364,1085495069048692899),(1365,70126220762173494508462216),(1366,495446540572647479),(1367,23958749276),(1368,59380205322308),(1369,11363577188362316300313),(1370,25502122037),(1371,25502244956),(1372,1612380483202375778),(1373,1441184320042999840),(1374,11363460092572981239833),(1375,25502244917),(1376,11437260579666835972118),(1377,195720653922372),(1378,28186624062),(1379,4058562950183015301158),(1380,25502244924),(1381,13208332681418425950249),(1382,11437247068318063804438),(1383,93694961019345754533543961),(1384,117571246064808974679588868),(1385,195719647043657),(1386,117111142907997),(1387,196819762864166),(1388,4169450602749328056368),(1389,13577312605488510935113),(1390,1121499673590669476),(1391,62129588174889),(1392,23958741052),(1393,210014103674967),(1394,231454446207012),(1395,59377319321622),(1396,102266795630643),(1397,486442641329111076),(1398,1724912746170351648),(1399,210013231210555),(1400,195728505659460),(1401,1044962120432017571),(1402,1071983718196240547),(1403,1153058409375244457),(1404,210014305083486),(1405,2089281327771039405301756061679620),(1406,8892393620597372223599),(1407,1657386792662171689),(1408,2089303612203088261587729672962052),(1409,1396163716932059161),(1410,11363865416539444756521),(1411,195728975347780),(1412,10920981429183024775176),(1413,1396146674501730326),(1414,50581226299414),(1415,11363464596172608708628),(1416,25502916700),(1417,15533194430343963000885),(1418,122060220588191),(1419,131405465313438),(1420,1612349146650828835),(1421,3449189),(1422,202317723713581),(1423,58830785069094),(1424,210014305050718),(1425,9187564044323074261172),(1426,1603340847884443689),(1427,3449191),(1428,3137895),(1429,8560329686730864517286),(1430,3137847),(1431,14294753301),(1432,855785096552505513),(1433,1612345296145539113),(1434,123159933780061),(1435,16108044397),(1436,126450683093077),(1437,105011481526328),(1438,208913383776309),(1439,1008928926910234782),(1440,918837140670292132),(1441,126458870415445),(1442,25703448636),(1443,66526627987512),(1444,66527701991480),(1445,25569378398),(1446,60480388055132),(1447,1657386792527724585),(1448,62129789435952),(1449,195720318345284),(1450,4169459615997507592265),(1451,113261375897751),(1452,3121511),(1453,28186476604),(1454,11806753976772442464308),(1455,8892402629997261094961),(1456,1153058409979224233),(1457,62129588387932),(1458,102265051635863),(1459,195724143509572),(1460,1603343596931948585),(1461,25636487227),(1462,3481969),(1463,131953878474810),(1464,1396148323836420134),(1465,100066832883765),(1466,14899929159),(1467,1071984270166532259),(1468,15533158427385601515618),(1469,837761893560393765),(1470,1396148323769196582),(1471,3394471156330082484244),(1472,202317723713616),(1473,231454445838377),(1474,128655343566909),(1475,25502294061),(1476,122608365813934),(1477,195720318378052),(1478,11806425146921314615337),(1479,210012559826975),(1480,1040435979809480854),(1481,1414163272303042586),(1482,1040435979876753577),(1483,209464213651524),(1484,508967238280642608),(1485,196819964190758),(1486,981901272838471763),(1487,123709488226502),(1488,117661972242516),(1489,1153058407294894249),(1490,25502916716),(1491,136902688047273),(1492,14430027871),(1493,210021150212167),(1494,123159530381396),(1495,210013902397534),(1496,27985281084),(1497,25703579708),(1498,208914457829467),(1499,11363865418738669363250),(1500,122060220317767),(1501,486442642000461874),(1502,6288116494234483031871838868660265),(1503,123159531028567),(1504,3984938123268119502898),(1505,208914793455676),(1506,116561655308372),(1507,6288116494234482923782149209735209),(1508,210013230948383),(1509,210013230915615),(1510,11437481256048577101871),(1511,208913383727133),(1512,208913719271453),(1513,981901273375367252),(1514,15532428756830967447588),(1515,230903952105534),(1516,11806353090426855399449),(1517,210019204644958),(1518,23891632196),(1519,837769598329061427),(1520,109411956125732189210689610),(1521,14094393464879741386806),(1522,14094393464879741386811),(1523,25636356155),(1524,1053965472737607773),(1525,13577884594527024054296),(1526,12986944728738600452121),(1527,1720477324451495960),(1528,11437260579116945915942),(1529,1071983718196175011),(1530,131403384914083),(1531,128655075156022),(1532,100066833408057),(1533,1441184320110125104),(1534,1044957722989633672),(1535,968391030960472212),(1536,11437260581316170539046),(1537,123159933796447),(1538,98967321780281),(1539,8892375602350102462600),(1540,3858156880637391879129872562009310750438457350),(1541,170980971003954),(1542,3615985221895981555762),(1543,15034138709),(1544,15034138836),(1545,1878054926186668085),(1546,4169428064409286533161),(1547,140754200355017),(1548,15121510078609214046209153087049875460),(1549,27918057531),(1550,98962556772404),(1551,123157382619188),(1552,1582216135013560243774555336785924),(1553,8560329699376322068646),(1554,4058770141606545268804),(1555,1441214007125385257),(1556,3137857),(1557,3579060197556121673753),(1558,12212086874558538317828),(1559,8855491107651666583633),(1560,1612347497383387177),(1561,6004321182253668927820097734909960),(1562,1612347497383649353),(1563,8560329704875088339145),(1564,11363460092572981411860),(1565,900818887359766580),(1566,1878054926790713394),(1567,25569247294),(1568,117659824463924),(1569,206720266993785),(1570,66526762197033),(1571,14647124667723489001476),(1572,14429184023),(1573,562165081495519316631958159016609311752198),(1574,116561655111764),(1575,119853277724757),(1576,14351949740946371952644),(1577,136354475966584),(1578,1085496718383702214),(1579,1085496718316462281),(1580,98962556756020),(1581,136904701313193),(1582,14765694997),(1583,14056689230934203318292),(1584,1603340845535633449),(1585,13624737989),(1586,1396149973036736550),(1587,11363577187812761837597),(1588,756652569845366807),(1589,11843079942089057124372),(1590,240186059582692592508274622489),(1591,128657222557782),(1592,1603340846676647972),(1593,8043739782374401204373),(1594,1333096278779002897),(1595,544997684500004920),(1596,15348659377334850609202),(1597,14499523693536048365572),(1598,1080992568462663776),(1599,1071983719337238694),(1600,1085498367583903945),(1601,128654940856372),(1602,210014305083454),(1603,209463542431794),(1604,1724175665335251888982071854546948),(1605,120960574906568),(1606,1873559574775955536),(1607,231451157504041),(1608,1117021365884354671),(1609,15532428756830967447572),(1610,3121463),(1611,58830784749609),(1612,15348659377335051943991),(1613,11363685296194319745077),(1614,14056855867419353612313),(1615,23958749244),(1616,11437526295343385591830),(1617,113945427872699460832247812),(1618,14057387292175181996082),(1619,7600842277073078861864),(1620,9150512897751291936888),(1621,113944690002938164670849074),(1622,11806353090426788315161),(1623,25501851693),(1624,6369374840931900075437192479227932),(1625,25703448635),(1626,1441205211032387609),(1627,1396148323836420118),(1628,1040432131384615062),(1629,195719982325801),(1630,2213875031462952386601),(1631,27985150011),(1632,14124447072712326717601454937149063172),(1633,14020939660391073857581),(1634,12080865429),(1635,855785096552505507),(1636,1333096279584350215),(1637,1071983718196240559),(1638,210012828524599),(1639,1053954476615459010),(1640,11806353090426788290585),(1641,1441205211032363033),(1642,9445746396615687774357),(1643,128106796474565),(1644,231454110531634),(1645,14295400541),(1646,14294949909),(1647,25569247291),(1648,28186607676),(1649,208913719320605),(1650,1441205211032264729),(1651,136905372786872),(1652,1333096279584350225),(1653,1603343596932210761),(1654,210014304690223),(1655,954855488100163624),(1656,196270409736286),(1657,62129588387908),(1658,8633832893362184159272),(1659,23891640325),(1660,1720503715951943774),(1661,112163609436357),(1662,1049462422531268756),(1663,1013431976714698785),(1664,3121467),(1665,14056842373115293614154),(1666,1040435979876753583),(1667,1878118152534450229),(1668,72846340961471986796920994),(1669,7748118180286484955518932774682630),(1670,210013902397502),(1671,8892375602350102446216),(1672,1080970574069645415),(1673,1396146674501828646),(1674,210013633830991),(1675,118488823913956090365214726),(1676,11363446580123690835993),(1677,14094708618988599263279),(1678,27716730935),(1679,1040449724912943250),(1680,1441185969377550384),(1681,927841590474686518),(1682,12175256455500821782597),(1683,208914457731149),(1684,1071984270166581417),(1685,1724912745834782745),(1686,11437233557518980210713),(1687,409875400551284789),(1688,208914457665605),(1689,14352066847730554765318),(1690,71939609554645283163668642),(1691,199019188805674),(1692,7248527419),(1693,968378385771577503),(1694,96716353217666192903561253),(1695,13208364209366475989071),(1696,128650981490745),(1697,230903952105527),(1698,136905372786913),(1699,210012828319775),(1700,208913316880444),(1701,9445818456959444811977),(1702,15532464787827211018276),(1703,8191345281055142977682),(1704,136901614280841),(1705,12214804537),(1706,136904701288617),(1707,1067465274222354596),(1708,112162871140533),(1709,1441211808303480877),(1710,8486331036854419472534),(1711,1715905546915610672),(1712,486447590540886084),(1713,1004412131129745566),(1714,102266795696182),(1715,107605761446326966176481300),(1716,227056735207503),(1717,1616846147799179319),(1718,1715905546915610656),(1719,197369719955543),(1720,208914457780309),(1721,1053968763823292484),(1722,62128984391748),(1723,208914457780301),(1724,25502122061),(1725,23891632164),(1726,11806195463340117188633),(1727,1049443179064270998),(1728,9150431837357589463204),(1729,954864288220348567),(1730,60480320946268),(1731,1071984270166646959),(1732,1441185969377509421),(1733,25502253115),(1734,25636429871),(1735,1711570176124502061),(1736,93090424327065744601022489),(1737,98961751351348),(1738,4058770141606411051078),(1739,7248191529),(1740,208912914022429),(1741,25502064669),(1742,8744675525879773077668),(1743,196825936912487),(1744,1387139475247112212),(1745,25703579707),(1746,7382859835),(1747,837768494120271924),(1748,131953475772468),(1749,25569247287),(1750,59379936886839),(1751,1008908583193346100),(1752,228705801035831),(1753,900818889641467956),(1754,98964167368756),(1755,88255385108873683681992741),(1756,1053941276301123636),(1757,122060220784841),(1758,123709488226505),(1759,10805821589),(1760,117660831694999),(1761,963880284776161431),(1762,968378385771577491),(1763,1121527164602491046),(1764,210563859537958),(1765,123709890928812),(1766,100066162565269),(1767,999917326991343765),(1768,486442090029842457),(1769,136905372737737),(1770,8486511180289757937703),(1771,1387141674135920659),(1772,145655974592827369775372087065332959723524),(1773,1058459173606678686),(1774,66527701729336),(1775,15454121343415196740905966772840087556),(1776,136904768413865),(1777,136902688039081),(1778,8781690628810659405990),(1779,229255422943323),(1780,855784546662473897),(1781,8523364145386782736542),(1782,508967238280642601),(1783,12961514535936590303646308439838212100),(1784,1040435979809628329),(1785,10810134324956612395012),(1786,1076489519061254295),(1787,1071983719337189542),(1788,1441185969377550368),(1789,13422764117),(1790,1040449724778561682),(1791,1157548814259364036),(1792,117111143170194),(1793,7708108022894718615768727002873881),(1794,126451958202465),(1795,14056698240332883968026),(1796,69823399110542519071654035),(1797,1860040527677186067),(1798,1080978823360086213),(1799,1153045213423902880),(1800,1035947767908507733),(1801,8302034753246813470869),(1802,72846082666534105169600670),(1803,1947341606001797800579367948124164),(1804,13135162773048992120900),(1805,1117024664016519253),(1806,8855491114247930937412),(1807,1117015317832958159),(1808,4746660793811798506434791621386403),(1809,126458870505568),(1810,4169450608248497037385),(1811,210563725279300),(1812,8855491051575768023102),(1813,210563725033508),(1814,486440441366429732),(1815,1697985717815091294),(1816,1117015867252473951),(1817,72544183289049822014603332),(1818,1080987070233444447),(1819,1035951073959657567),(1820,1035951073959747679),(1821,1121499673456353444),(1822,72544183289049822014455876),(1824,77380403040316905037136080),(1825,9150639029324633112638),(1826,70730425426562726388056117),(1827,1603417822490198084),(1828,107603032057855374235811908),(1829,13135135749249923612740),(1830,15533212478832165322820),(1831,13893099706),(1832,70730646760470011326267454),(1833,14698537151),(1834,1049460773398061253),(1835,1080981572541087827),(1836,1612349146919657510),(1837,1725010614382510148),(1838,837756402512601234),(1839,131953878425658),(1840,131956831895610),(1841,8855473106452666024104),(1842,1724931987556605977),(1844,116560715784250),(1845,5030617007165130612267780885954596),(1846,8634112177010475778084),(1847,14094393462683537686590),(1848,1693471118910758998),(1849,72544183289048721295474772),(1850,8855491124148501790788),(1851,1724937488067649577),(1852,25234423929),(1853,136353804124245),(1854,8855491124143535456318),(1855,8855491124152192499774),(1856,842269348727128227)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2473765,get4 s2473765 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2473765 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x388271fc6cf0d3d 0x1a943f04e218d4a 0x399e0ad81530a26 0x25444b584dd11d9) (w 0x399c71080109d07 0xba45194e219ca6 0x38863548e209ca7 0x3a161f983950769)) (q (w 0x3a1e030806306a1 0x39c4744c4d112b5 0x1a5c16d8e718afa 0x205c40a8a371426) (w 0x150c50f86c10aba 0x353c2c44e8b9c86 0x1a1c3668e8b1d1b 0xee400b83f70bba))) (q (q (w 0x172c1a7839b076e 0x68415d4e8f9d0a 0x4445b280a90f46 0xc1429d8e6c9d23) (w 0x1b3474885131d16 0x18c2168e870d0e 0xd541cd8e8f00c2 0x96c040834f1c42)) (q (w 0x3a1413282690b96 0x10b41dc453b86e6 0x5c41e4e6d87ee 0x392a41ec3b50772) (w 0x301434b87f31486 0x139c4ad4e8b9c86 0x150c50f8af1129a 0x3a2c2ee883d0a26)))) (q (q (q (w 0x14ec1cd8e43069e 0x9a42e5808106aa 0x390229dce8504ca 0x38a2720c6cb0986) (w 0xd547208e8f8a86 0x99413485cb1402 0x3a461d189889c83 0x39b41cd853b1c81)) (q (w 0x139446d453b9d0a 0x76c49989391c83 0x18c74381a1056a 0x1a1c1dc86c90d32) (w 0x39b471085d90bb6 0x3a4e29d826904b6 0xd5441e8e8f0a25 0x172c5008081069e))) (q (q (w 0xe6c742826504d2 0x1b3c5278e629d2b 0x353c05582d69d2f 0x3a5c2c385890d32) (w 0x2cdc3584e998a26 0x3a760c28adc9d37 0x3a542ef8e8f1d31 0x39b41a783550736)) (q (w 0x99413485cb1402 0x38d2747c3731d0a 0x3a4c7474e959c72 0x2ac074453b8a76) (w 0x39760548e5c9d1f 0x13444c389b51311 0x1b0440b8b1b1c32 0xd3c5c48512936b))))) (q (q (q (q (w 0x54c1bb4e938a76 0x391a0a9c53b1d26 0x1b0440b8a370d2e 0xb74497453b943e) (w 0x13844b14e4785ea 0x6e007801a9d27 0x225a69ac5d51a69 0x159c4c5489790a2)) (q (w 0x54e35481529d33 0x11ee1fb842d08f5 0x24f44a08c77127d 0x3a861ca83de9d3f) (w 0x39742564ea38b96 0x2043f08ea58a26 0x399a753c153010a 0x39945f34e678106))) (q (q (w 0x25e427788e89ccb 0x287e50f8af1129a 0x1a1c36685d90b9a 0x3aa62a1839b08f6) (w 0x3a2751c5cf1d45 0xb6c25682d7014e 0x150c132839b0a76 0xdcc0428ea90aba)) (q (w 0x9a412d8ea706aa 0x3aae0a98e6706ee 0x17343648a4f1ca1 0xe6c7548eab0bb6) (w 0x9a4042837306aa 0xddc753854304b6 0xb6c29d4e519cce 0xe6c2e584c105ae)))) (q (q (q (w 0x18bc5c24ea98a86 0x76c2ca893c9d57 0x293c2ea8e291d5b 0x1b3c2a1839b1d52) (w 0x131c071807c9d53 0x1a7a757c3f30756 0x17842f28eb18612 0x1b3c2b88ea91d5e)) (q (w 0xfcc7504ea9810a 0xe6c2e58e7c9d5f 0x3aa42ae80851d5e 0x99475385431ca2) (w 0xd541bb837304d2 0x54e0a98e671c42 0x2d5c07183d70079 0x24521ebc4c50986))) (q (q (w 0x15246794db99b72 0x24f449a8939127e 0x280472d8e6e9c43 0x2dee5bd89089ca3) (w 0x37340638dfd098d 0xeac4c74dfd895a 0x54e35481529cb7 0x399e49a84df11b5)) (q (w 0x3a9e4a184dd11bd 0x3aa649a821b121d 0x2ef64918bbd11f1 0x3ace49d8633127d) (w 0x2de4a080b71209 0x131a75ac65b13e5 0x343275bc4ad014e 0x3a444c14eb99652)))))) (q (q (q (q (q (w 0x54e35281529d23 0x2402174c2e90d2d 0x28dc34b82ff15e2 0x8fc58888091636) (w 0x1b340c2853100ca 0x1a1c72185151cd6 0xe6c73683550bba 0x96c13083b90986)) (q (w 0x9a474282650b96 0x2ac2298c1530866 0x14542988b11966e 0x9942e58a010736) (w 0x14c60a982691d0a 0x2cdc558ca011561 0x172c29885d91cd7 0xe6c28a826904ca))) (q (q (w 0x54c21983b91d0a 0x256c26889668a63 0xd547218ab10c0e 0x2b0c4bc4ebb8b9e) (w 0x534365858f1c6a 0x152431584610026 0x27f470c86c10d7e 0x1abc40488031636)) (q (w 0x14541aa8ebb166e 0x174c7354ac38986 0x14c45618ebb8bb2 0x39b455183b90a2a) (w 0x54c219834f1d0a 0x1b3434345318736 0x15742e58ab1166e 0x96c13282690a2a)))) (q (q (q (w 0x2cdc61f86ae9563 0x2ac42b885830d0e 0x56c2a1851506aa 0x3aec12d8269010a) (w 0x3aec70f4ab18a2a 0x14c40ad8ab10026 0x39b474285150736 0x54c21983b91546)) (q (w 0x1b8e59b86e28a63 0x205c11f8b1b16cd 0x1b3c5278e6f069a 0x280412d826106aa) (w 0x21a42ec85d306e6 0x130c299839b0766 0x14c4297843319ae 0x1a6403b434d82a6))) (q (q (w 0x3ac203bc5db0d0e 0xdcc03b85e50d9e 0x641d585cb131e 0x96c23d834d002e) (w 0x214040826904ca 0x335c29884c30a5e 0x21a203bc1530866 0x10cc66b84c30a5e)) (q (w 0x24f2132c53102a6 0x279c1a6c1db1ae6 0x21141bb837302ae 0x179223dc5db0b9a) (w 0x196c16583090b96 0xdcc36780830d3e 0xecc00c847b06ee 0x14c429785150736))))) (q (q (q (q (w 0x1dc0a9843319ae 0x1b3c527407784ca 0x174c1a6837308f7 0x99403b85d90bbe) (w 0x14c429785150736 0x1de0a9850f02a6 0x1da0a9ccd70985 0x39ec4af40778d4a)) (q (w 0x13ac26888e084cb 0x24d406c88da8a63 0xae2422c2c30d0f 0x33415d4ab1860a) (w 0x24cc10d890c9587 0x4c13485ca96cf 0x30fe0ad85671326 0x24d26b9c4ef11bd))) (q (q (w 0x55c5ab4e7b95c6 0x24044d5892a9d63 0x159c5ab49ab92fe 0x199c55b89849d77) (w 0x26fc521880b0fba 0x30fc2614ebd8b4a 0x3afe2ec83b2987f 0x3aee2618ebb098d)) (q (w 0x261203bc6a900ed 0x25fa760c9810c7a 0x3b0676086330c5e 0x2e12761cb5d1225) (w 0x2502762c6b3156e 0x1fe440586971156 0x3b1e7258607137e 0x2a8a764c0830fc1)))) (q (q (q (w 0xd947214ecb8a5e 0x1312766c941125e 0x10cc767c51316ca 0x395463183b300c2) (w 0x3b4e1ad893c9da3 0x390e4a0835b1c85 0x24f2768ced110d1 0x3b1457886ad1726)) (q (w 0x3b5650085a517ee 0xec230810d001d 0x2e442df85bd039a 0xb6416a81ef0bce) (w 0x144c030842d16ca 0x5b20f7cc630766 0xd3c03085130292 0x3b2470a4ed7876e))) (q (q (w 0x385625680c71a9e 0x290c2d4835b16f5 0x3a2c60286970fe6 0x28047218ed71c2a) (w 0xfdc2e785dd0b12 0x3a920f7c39b03de 0x3b2628985890292 0x318c1d983b5085a)) (q (w 0x8541354ed79d96 0x52400a800f03a6 0x18c2898d4f08c2 0x24220e9c3b7069e) (w 0x30141ad8ed31d8e 0x19fc0e98e151d16 0x16242c38e430ce2 0xfcc1fb85cf0bba))))))) (q (q (q (q (q (q (w 0x3b2c1cd81ef1dae 0x262a0f7c0771da2 0x2fdc5c544619caa 0x2f7449e46719256) (w 0x385672a88688cff 0x19fa745c3f70b0d 0x1b04338c67106ca 0x1fcc3f88a4313fa)) (q (w 0x36e47438ac28cff 0x27f42d486bd030a 0x1a5c3f987f11486 0xb6c0308a011c8a) (w 0x201401c8cc718a6 0x159c2b484c701c6 0xe6c1db88690a86 0x32410280649d8f))) (q (q (w 0x1af40c28db90306 0x1fc452189fd0b52 0xe6c72286970fe6 0x71c16d8e431402) (w 0x38c4028039198e 0x21a42b38569098e 0xe6c76383af095a 0x1a5a0e3c50f0a86)) (q (w 0x816766867f17f2 0xfcc2e785dd038e 0x150c03b839b111a 0x331c42841c783de) (w 0x15a4263886d16ae 0x734751467f8ace 0x234c16c486d8ca2 0x21b4402c00f100a)))) (q (q (q (w 0x1fc454f826a90db 0x390c00a8697042a 0x70416982db1122 0x150c6bf8b5704fe) (w 0x15841cd886d0bce 0x19c210ac55d0abe 0x14ec34b87f31486 0x2e2a469cbf910db)) (q (w 0x181c4e58a9f94de 0x2fe64a08987125e 0x331e2a188d391a6 0x391647084db11b9) (w 0x3b34436898d05de 0x85466385d105df 0x1dc1cd83b300c6 0x7bc0e3855d0a86))) (q (q (w 0x1fcc5218af0842b 0x14ee29d86971da6 0xb6c60280971185 0x150c1db80630a76) (w 0x3a416a40978736 0x14ec16d8c051002 0x15742a180970736 0x18f453c40978ac2)) (q (w 0x25c4c3898315e2 0x1774102839b0a86 0x150c0e382150b9e 0x25e03b839b03de) (w 0x29720e3c3651241 0x7be4b389791da6 0x1a5a102cae917bd 0x3014523421593f2))))) (q (q (q (q (w 0x131c05388509003 0x263619a83249187 0x242449d82f90429 0x76c4a088f316f6) (w 0xbe61af891c842b 0x144a04bc6a5012d 0x2fcc4fcc0111d32 0xaea53cc8130222)) (q (w 0x18c0d08ae99d0e 0x262c2b48e5497bf 0x2f7c00a8a79198f 0xedc030834f1546) (w 0x29e62f185e907e6 0x2fcc6638e5d13f1 0xfcc1a78aa31026 0x54461898a93f3))) (q (q (w 0xfcc2f18a7913f2 0x157c00849f98bd2 0x204c5f98e8d0ac2 0x7342988bf894f3) (w 0x15842af8e1d1d6a 0x2a446185130a86 0x27e45748a79002a 0xd3c55183f70736)) (q (w 0x17a41f985cb0126 0x27e61db80630bc6 0x2dc0ed84371d3d 0x33e40980cf0396) (w 0x10da574c1db1c41 0x38c05b886d1186 0x2ba472a84c70a86 0x1841cd80cf002a)))) (q (q (q (w 0x17a41f985cb0126 0x33e1db80630bc6 0x10de05b853116cd 0x21b25b3c5e91caa) (w 0x27cc0e680b705c6 0x2d9c2a185610abe 0xe6c2e589f9019e 0x2de2f483f30bc6)) (q (w 0x1af2067c4610bd1 0x225c0c181851c56 0xb8e1cd8543166e 0xb8c00a80a717bd) (w 0x2041318571098e 0xfcc067845f0cb6 0x16f431583b70bd2 0x3a2a067c5e3016e))) (q (q (w 0x165418c42e38d96 0x12042688941130e 0x2c6c5098e191d36 0x387435e8817102a) (w 0x33c17185430aba 0x2a8c2f48b370736 0x234a067c0b70c56 0x3ad45fa80391b8a)) (q (w 0x131c2b485670a86 0x17a41f9839b1caa 0x69421b85e30b7a 0xedc03180b7019e) (w 0x33e57a8812816f 0x21a218cce150bd1 0xacc5fa44379a3e 0xb64169865b0072)))))) (q (q (q (q (q (w 0x10dc06785bd08be 0xc6428784ad018e 0x2dc2f483f30bc6 0x29e428882e2819f) (w 0x1f8218cc3f707e6 0x6740c1443788b2 0x157c32d826300fa 0xc642de84371d92)) (q (w 0x29f406480c700ca 0xfdc2f180cf1d96 0x33e2f480b7075e 0x2fd40d2805f0195) (w 0x12b405388c317e6 0x15a42b3850f16ae 0xe6c5748e55098e 0x2dc2f483f30bc6))) (q (q (w 0x73446940cf819e 0x150c2b0855f1d6a 0x178c2f4839b05c6 0xb640538890834b) (w 0x3b242a1855d11a6 0x29f40d285cb086e 0x178c1cd80cf1d96 0x2dc2f483f707e6)) (q (w 0x25ea05bc09700ee 0x3b3427180cf9c46 0x2ac20d2c5431c3a 0x7a40de803b014e) (w 0x7a66bf830505a6 0x386c7218e2f0d2d 0x19fc4c5431985b6 0x150c70e81a50632)))) (q (q (q (w 0x389c35e45bd9372 0x150c44bcec11027 0xe6c2de82e385c6 0x175c5008e85166e) (w 0x6fc2e545bd876a 0x204757807b0cb6 0x3a9426280a90106 0x244a054c513095a)) (q (w 0x2d9405449b99156 0x178463185bd0a26 0x32a054c3b300c2 0x21b24f9cdf11c12) (w 0x159c4f98bf91aa6 0x27ce2a180610ad2 0x263a4fcca6f0ce1 0x2a42f084ad13e6))) (q (q (w 0x2a62de839b0766 0x38824f9c3a31259 0x390a574ce5106b6 0x19fc16d853b8a76) (w 0x131c2b48dcd0a86 0x175c2568ae90986 0x16f41cd80a907e6 0x10b4365814e8153)) (q (w 0x130a1f9c3b300c2 0x67c15a45bd8aba 0x175c50082e295d3 0x2cdc1cd80a907e6) (w 0xecc2eb8e6a8153 0x2dc05485150866 0x25e04b80770736 0x20140e08e8f05b1))))) (q (q (q (q (w 0x24fc59e89188153 0xb8e0cc8182816f 0x3c3be80111a21 0x2016291897687e7) (w 0x24b204bc6a5012d 0x24fa5b3c92b19e6 0x2d9c1b2893d19e6 0xe24dac9b517bf)) (q (w 0xa4c3a44bf3814e 0x331e149892e97f3 0x65a679c3571259 0x148c4a94d119be6) (w 0x3644724dc592c6 0x38261fb85889be7 0x24d449183571779 0xc841268200977b))) (q (q (w 0x14c45d04325864a 0x1374475426584ca 0x2e8618282b48a63 0x24e22c6c1490b19) (w 0x24fa70acb6b1cf6 0x16342894e1995f2 0x544289458d8ac2 0x388657189389c37)) (q (w 0x24ea70dc1591c35 0x148c4994e2386b6 0xe2728c9391c5f 0x150c28940ab8156) (w 0x24f410d89169cd7 0x24fc10d89189cf7 0x150c16d8a469d17 0x2a40e0851305a6)))) (q (q (q (w 0x162a054c7e116ae 0x157472a458b9b7e 0x2f9470c893c9d1b 0x386622d83e097cb) (w 0x3a3e769863d1c45 0xd6c4984e998d82 0x1bdc26f89449d3f 0x33944744e459c8a)) (q (w 0x3a8e49e89791202 0x2422677ccef11f1 0x2422763c32f067e 0x3b36359832f156a) (w 0x2daa5bec1b116f9 0x130a768ca19151e 0x337c50c4d9f9b3e 0x3b5e291897a99bf))) (q (q (w 0x254a402c80512b1 0x2efe5df89451d26 0x2214197827916a1 0x221676b852311fa) (w 0x24d4749c4dd11b5 0x1fbc48a4ed99262 0x1a640a74edb91fe 0x3b7e58f8e229dbb)) (q (w 0x11f404184531d49 0x37341f084c69dc3 0x3b3c771c5690ace 0x20c2278e129dcb) (w 0x299a227c7e10a22 0x24fc484893d0c66 0x241a288c8f31276 0x246448a88ef182a)))))))) (q (q (q (q (q (q (q (w 0x1446288821b065e 0x14c64a7853112d1 0x144a60ac55d1d91 0xad2709ccc51dc6) (w 0xc1c3c580931d0e 0x74c2c44ee380c6 0x2f7c73f41d39546 0x1a9432b81d30a86)) (q (w 0xedc77180630512 0x3a1473680770736 0xed42e985df0bb2 0x221472841d3812e) (w 0x1a945008e731622 0x74c1cd86cf149e 0xed42e985df0bb2 0x3b7c71441d3812e))) (q (q (w 0x2d9428985431cf6 0xb4c16a8a01034e 0x1a942888edd0d4a 0x39b455180770736) (w 0x17641db8061069e 0x25c1da85d30bbe 0x174c0e98e6303a6 0x25c1da85d90bbe)) (q (w 0x3b242a1881283a7 0x2cdc5008ec1089e 0x3b2c1fb839b0d4a 0x38ca1a7c1d314fa) (w 0x28047148e230746 0x30542a183b58d4a 0x318c1d9842d1d92 0x74c765839b069e)))) (q (q (q (w 0x184216814e869f 0xd3c75f86c9076f 0x2f6a1a7c0971d96 0x1f45fa81851c56) (w 0x2cdc77180c714f2 0x157c2b08eb50a86 0x113e53e86a51d92 0x2e2a288cedd1a09)) (q (w 0x2a7c73d48139636 0x1754288888597b6 0x29e62e686a5166e 0x15847578eb5089e) (w 0x3b2460a85430abe 0xecc030842d0d4a 0x174c2e685d518c6 0x1dc1cd8ecb069e))) (q (q (w 0x3a8a1a7c09703a6 0x207458d86eb15e2 0x150c72a444f902e 0x3b042278e1517b6) (w 0x1b3c527839b0d4a 0x2a7e1a780970bbe 0x398a551c63300b1 0x25c2ef834f153e)) (q (w 0x1fc03d83f2953f 0x389c5f24b1180fa 0x280459b8e331c72 0x12b435281e91dca) (w 0x184219839b0bca 0xed20f4cc630766 0xc247098cc51cd6 0x1b3c2f284ad0d3e))))) (q (q (q (q (w 0x38cc71c8e3c96cb 0x10cc0f48b6497bf 0xe6c54f8c630766 0xd3c04b81d300ee) (w 0x2f6c31e8e3683d3 0x113e2278e1503de 0x1a6415a80930f16 0x293c22740938d4a)) (q (w 0x19fa049c6a50126 0xf8426380e7060e 0x24c76785690ace 0xe6c74384ad018e) (w 0x10cc031806118c6 0x24e2ec8ebf0bb6 0x74433fc0851135 0x54053851305b2))) (q (q (w 0x24d244dc0cb198a 0x393449c891d1a86 0x1a9444d8a9f83b6 0xf8475b80ca9137) (w 0x12b444d8ecf0ace 0x318c03084330126 0x7a42ec85db1d7e 0x25c0e980770736)) (q (w 0x2b7c4b34093869e 0x7a671a854911f2 0x2c6c3758b8b1d45 0x2cdc5f28817103a) (w 0x23f456f89789137 0x293c44d8e3503d2 0x386c07441e98d9e 0x305635281e896cb)))) (q (q (q (w 0x7243c586a51135 0x159c42885431d6a 0x1a9460a8ecf0ad2 0x17541cd84ad018e) (w 0xecc03084330b9a 0x299a44dc5d318c6 0x3a2c47989090c5e 0x1a9460ac1db1cf6)) (q (w 0x17342ea889b1a87 0x1dc0e9834f0126 0x3a040084093812e 0x256c64b892083a7) (w 0x248a1a7c95911ee 0x259447c8967192e 0x384e12887469137 0x261c713c0891201))) (q (q (w 0x2b865708af09c53 0x3a6a715c1850b59 0x148c4ad4e339426 0x39ae35480929c73) (w 0x17da739c33f1785 0x3b5c4ae4e818fa2 0x3ad61af89289d0b 0x60a765c35f1259)) (q (w 0x7240084ed78412 0x13ac4744edd83a6 0x116c22f85ca9dbf 0x2be43178a1c9dc7) (w 0x3b961af892a943b 0x1af2773cae1130d 0x18f44804ee99d82 0x16a40c98eeb91fe)))))) (q (q (q (q (q (w 0x290c50088011b72 0x24aa400cc430fe6 0xd7c4974eed9516 0x3bb457c8eca9ddf) (w 0x33c45c54ef18d82 0x3ad2779c9871312 0x27f452386c10c7a 0x3bca77ac6970fe2)) (q (w 0x3bce4c389890c02 0x3bde486819311ed 0x3be612f82630b95 0x234a74cce990d79) (w 0x157c00986511996 0x311447e48d38a86 0x311677984e31272 0x2cc2469c5d111a5))) (q (q (w 0x179c29d82ef05b6 0x4c2ae854311a6 0x1dc1cd855f0ac2 0x39ac35486a5072a) (w 0x28dc5098e7085df 0xb6c40b88151636 0x390c29d8e991002 0xbbc1d585cf0bba)) (q (w 0x1a942a1839b0aba 0x2234177ce6b0d52 0x284c2be8e289003 0x205c40a8b1b146e) (w 0x85429d8e9905b6 0xbbc40085cf0bba 0x1a9435485430736 0x7345b282d8842b)))) (q (q (q (w 0x150c7228ef285df 0x14ee2ae839b0d4a 0x3b044da80a91afd 0x1a947798a010bc6) (w 0xbb467740a98736 0xbbc7798b6710da 0xeac70e80a90bae 0x15742b080130a76)) (q (w 0xe5c00b839b0abe 0x2cc2054c6a50a86 0x38740d285e30632 0x38720d2c6a50a86) (w 0x6942eb8543188a 0x387c4c585690026 0x854054888d0756 0x39ac03b839b0d4a))) (q (q (w 0x181c49e40a98d52 0x85633e8588834b 0x5c1cb80a91a9e 0x12b441e42ed9cd6) (w 0x28244c742ef9cba 0xe5428982ef1c36 0x118218cc3970d52 0xbb418c84618756)) (q (w 0x1622176ce6b0152 0x353c17780831c1a 0xe5c28986a9002e 0x5c1cb8d4f1c12) (w 0xc66261898e85df 0xbbc23082ef072a 0x2a673580a905da 0xbb635e863d1dd9))))) (q (q (q (q (w 0x2382177ce6d0b21 0x2372230c94509d2 0x118623084cf09a6 0x186c08d88c90a59) (w 0x293c76a8af11d8a 0x16942d482271c9a 0x2c6c50085db150a 0x2054509871f0b9a)) (q (w 0x124c2e68e99102e 0x1b242ba839b09ea 0xbbe364854305de 0x5b229dcdbf0959) (w 0xbbc29d83b900c2 0x2a435485610bb2 0x29bc5ee42ef8d4a 0x287c74c8ed30bc7))) (q (q (w 0x17342ec85430736 0x2a435282ef0d52 0x2e2c630890085df 0x20061d18eca8cfb) (w 0x245a436ce751cfe 0x2c6c33ec67d1716 0x3bc2469cb37102e 0x225a288cee90a22)) (q (w 0x134c47548979402 0x263e4ae898b92d2 0x2cdc4daca010b49 0xe6c77488171636) (w 0x287e1ca80191a6a 0x25e2537c5d517bd 0x177c5df4a859c72 0x2d9e1848b3096cb)))) (q (q (q (w 0x2f762af85610025 0x3aea622c45f0cb5 0x389449c4cef8ad2 0x3aa473d8e8b1262) (w 0x3052704cb3703b6 0x179469a88911436 0x175471e4e1d988a 0xe6c1d58cef1c3a)) (q (w 0x150c1ca8019002e 0x15a40094cef97ba 0x1e2c73145678ace 0x287c5df85d303a2) (w 0x159c5b28a1f8032 0x150c5ee8c4519de 0x14ee29d85908acf 0x234c44882d517c9))) (q (q (w 0x2e125b2c55d0a86 0x2c6c5098e9b0afa 0x3242888817102a 0xed2288c54316ca) (w 0x14ec34c85110baa 0x5c1cd855d095a 0xeb423e80810a86 0xed62b380850756)) (q (w 0x14466fe8b371109 0x1e2c31588d30d79 0x179428881cd0b96 0xc2407345118102) (w 0x131c28886cf0d3e 0xe6c1d583b50ae2 0x150c1ca8019002e 0xed62b38081010a))))))) (q (q (q (q (q (q (w 0x1847438ac314f1 0x144603185e50342 0x225a29dca01136d 0xe6c1dc85110baa) (w 0x1e2a288ce6d166e 0x205c4698b271572 0x21b473a8ec11dd2 0x177c2e98a010a86)) (q (w 0x6400b839b0a22 0x14461da85670a86 0x6847438ac31829 0x3ba22b8c06300c2) (w 0x2d9c436ce7d13f2 0xe6c1dc85710baa 0x174c74b886c8ae3 0xed428885710bbe))) (q (q (w 0x5c03b839b0ace 0x39ac35280a90032 0xbbe35482ef0a86 0x386c0e882d9089d) (w 0x130c10a8ea50102 0x5c6a783950736 0x176c1cb80190d52 0x1b242c643b58b9a)) (q (w 0x3a1c5618a9e8a23 0x28240d082d90a22 0x42470d806303a2 0x20f41dc8e6d0102) (w 0x17642ed85cd076a 0x144c00b83950736 0x4261cb80190d52 0x350a1dacee10b11)))) (q (q (q (w 0x386c32d8d351436 0x179475280830102 0x4ac02f805c8a23 0x144202ec1111cba) (w 0x130c1d683b514de 0x353c1ca839b0756 0xe5c00c86a9002e 0x39b42c441118212)) (q (w 0x286c69a412b9a9e 0x21b21dac5e51c12 0xed42ea8d7f1d2a 0x20470d865b1412) (w 0xed61cd883d0106 0x3a5402e8081143d 0x174c72a86571cc6 0x44409583b50bbe))) (q (q (w 0xbbc28986a90212 0xe5c1ca80a90d4a 0x1dc73580170032 0x396a03bc50f00bb) (w 0x2df448f40a98a5e 0x42649888f51296 0x23ac0c982f71041 0x446481893f1232)) (q (w 0xee2095c5d90771 0x396c04b42ef8ba6 0x54c02e852f0d52 0x25e02e80770866) (w 0xd343ff8307089d 0x6426186a50d52 0xe6c2ed8ebf19ae 0x129c03b84330a2a))))) (q (q (q (q (w 0x25e04b805d0a5e 0x1aa404983ab17bd 0x25c66b84c30d4a 0x14bc03b84330736) (w 0x3a244c3409780ba 0xd3655a891682a7 0xe5e47b81b11241 0x39620a9c15312cd)) (q (w 0x25944b389230362 0xcfc48d43b591f2 0x992288cee7089f 0x10cc03b83b91caa) (w 0x2b822b3c09700ba 0x1afc7698ebd06f6 0x280476086e3102a 0x1aa43528515166e))) (q (q (w 0x10cc2b3812b0736 0x202204bc09700ba 0x2cdc0a986af1026 0x2a41cd83b90b9e) (w 0x1aa404983950986 0x17421985150d4a 0x3822049c09700ee 0x130c35486a503d2)) (q (w 0x17541778cd70a5e 0x25c04985d30b9a 0xe6c02e843300ee 0x260c524898680bb) (w 0x224c42b822280ef 0x214c11140939192 0x24c68688c5111e 0xb4a049c6bf1b72)))) (q (q (q (w 0x27f404940a98622 0x301462187f1146e 0x54e29784a88257 0x1afa0f4c00f1951) (w 0x26ac48b42ef9526 0x159e6028ef51dca 0x15c64a185231291 0x1d1a2c6cec10d7d)) (q (w 0xa3418f465782ca 0x16742d946e3866a 0x20f61978dec9027 0x2422436c7d31031) (w 0x30bc332488596d6 0x24ca44bc98512f2 0x18f449e49ab96d6 0xc0446a49b79276))) (q (q (w 0x3a1c5d049f985fe 0x37ec5e24a099b3a 0x38c1e6803c943f 0x27f43c38e5894df) (w 0x18f44048803164e 0x112437081fe8f0f 0x8940b989d30bee 0x2adc56483890842)) (q (w 0x1aec3038ad71492 0x3ad472482511af6 0x28042b3835b1dca 0x1f445098a430256) (w 0x27f43fc89c30fe6 0x24520b9cc430fe2 0x128c1574389957e 0xd34724833f0326)))))) (q (q (q (q (q (w 0x280448b890112b6 0x1aa45bd8d7a8947 0x301452187570946 0x2dac62187f31426) (w 0x301425183890c7a 0x1fcc3ab8a131486 0x128e62187f113fa 0xe2456b81a70151)) (q (w 0x1fcc509812b06aa 0x5cc62187f91386 0x12c415740a989ea 0xcfc0c985150736) (w 0x245c480834d1c92 0x301450084a30152 0x1fcc3ab8a131486 0x64c6bd40a99886))) (q (q (w 0x5ce1dd8ba88257 0x1f1c40a8bab1491 0x14bc6a543898c7a 0x17ec30581788947) (w 0xa74001840b0bea 0x524093816c8007 0x52619e8382824f 0xe3a9873f0005)) (q (w 0x22b214ec3151591 0xf2218acb6b0d52 0xe4622484bb0722 0xc02981ff0c11) (w 0x1e241c88749053a 0xcc2f787010e7e 0x51422487d11426 0x291c14f84f5062a)))) (q (q (q (w 0x27ec0d581b1035e 0x270c52487f30c7a 0x1fc44fe8d0d0ff2 0x284c2be40038d2e) (w 0xbfc00140539486 0x1caa001ca0107ca 0x343411284210246 0x2adc5648a4904a2)) (q (w 0x270c4fe8d7b15e2 0x1fe43f88a431426 0x130c47c429d8fe6 0x1f1c52483bb096e) (w 0xa7434b82db00a6 0xa762a188a1105e 0x48c2218c2d1a49 0x2b244e98421044a))) (q (q (w 0x2c6c6c28d7b15e2 0x20543e88a13102e 0x2c9c52483158d7a 0xa741c8c6bd102e) (w 0x18f4001882f1142 0xe05485e709ea 0x7fa054c4451a49 0x274c2fc8643065e)) (q (w 0x1543a287930152 0x62421081230df2 0x2bc455b8ac9044a 0x290c50987d11af6) (w 0xa763038853118a 0xf2634b830311cd 0x13d41e4829d0fe5 0xd8c699429d9402))))) (q (q (q (q (w 0x110e37886bd0d82 0x110c40b8a370791 0x2b240c884210246 0x284c6bd8af1156e) (w 0x214c44788c51486 0xf263f983c88887 0x112640b8a370111 0x23fc14e84430791)) (q (w 0x186c2d240038006 0x3b7c4ad429d874e 0x110e6cd885e8793 0x12c61cd8b07012d) (w 0x25e225dc5251af1 0x12c4474815309e2 0xf2471387f31486 0x3662001ca010006))) (q (q (w 0x9cc6c443c9868e 0xd401985b68acf 0x186c6988b528afb 0x1aca2f3ca131486) (w 0x1fcc50983431322 0x16922f7c7fd0dd6 0x191c5cd45fb884a 0x1a940014609835e)) (q (w 0x149c1a186b28007 0x152c2a689991362 0x1cae3ca846e8dc3 0x16ca3c4cce31841) (w 0x3c653443d887a 0x234047838490bf 0x24e427888da9323 0x32ec4ca833a94f3)))) (q (q (q (w 0x11bc0b185809527 0xdbc0f44a9f9332 0xf1c2d94ab986e2 0xd8422143c78c8a) (w 0x2502221c8090446 0x260c31e8da50d52 0x343255fc9870c0e 0x1f1c40a8ad70af2)) (q (w 0x1af459480768af3 0x18f4468885d062a 0x2afa03bc983130e 0xe00183158d4a) (w 0x24c254fc797153d 0x286449d4abf9432 0x2c1e1f586f09587 0x2ca600185dd143d))) (q (q (w 0x22325b2c34915d1 0xc625b3c5dd02a6 0x1abc28a86a91d92 0x17fc33d89bf1016) (w 0x25c66b84b118c6 0xc2ee806316ce 0x189a18cca010a86 0x14cc2548097086a)) (q (w 0x25e59486a50632 0xfaa18cc28b18f1 0xc52258c659132a 0x32bc3c44097812e) (w 0x189e0c68324862b 0xc523c4cbe71211 0xc565218a1315a6 0x22c44a6863d0721))))))))) (q (q (q (q (q (q (q (q (w 0x47c4184391907e 0x1af431e88e8907f 0x2bc41f48a489653 0x205c58d8b271022) (w 0x1a941c884f31652 0x13d400185dd012e 0x252c27988e687d3 0x1dc00185dd07d2)) (q (w 0xe27a80970d4a 0x252203bc8c10ab5 0x244a04bc9450a92 0xe021f4c939051a) (w 0x3322adc32b05ea 0x4c3d440cd802a 0x314470586d08f53 0x2b5656a8ab49023))) (q (q (w 0x25a25b3c0a10189 0xe8c4ae4ba18746 0x2eae50c88da9753 0xe8c5dfc4f111d5) (w 0x25da5e2c3a312f6 0x2f165e28bdf9c0a 0x3b025f2c4eb11d5 0x2f947484c058d4a)) (q (w 0x2f960018ba90746 0x3a6a60ace8d02a5 0x137c4754c2d8d4a 0x2f941d18c151742) (w 0x2f960018e910bc2 0x30be4ac84eb11cd 0x137c4734c15982a 0x3a4460a8c4392ca)))) (q (q (q (w 0x17860018be50bc2 0x3a425dfcbbf12f5 0xe00185e1178a 0x17865b58a971239) (w 0x2f1611c823503e1 0x2eb427584e311c9 0x2bb65768d0c89c7 0x18dc5cd82450ccd)) (q (w 0x24e2122c9c316da 0x32b449a46379432 0x26a41634bad92c6 0x30564f08ec297cb) (w 0x394454286071b15 0x36c5804c519d8a 0xe5c600892081b7 0x271456543979266))) (q (q (w 0x329e1e08b0196fa 0x24fa05bca73016d 0x2dbc3574ca99b16 0x395c5fc892c99df) (w 0x1acc1978b6e97f3 0x2d645cd4d258d5e 0x2e6e2cd8be096b3 0x17ea5f0c5931229)) (q (w 0x139446c45fb8842 0x1d0e3a181049a63 0x34d649f8aff11e5 0xcbc6c583571c0d) (w 0x148c5e04d438526 0xa4c3818aca9783 0x248465388f68e07 0x18f44ad4ca79286))))) (q (q (q (q (w 0x353e31e894c9a97 0x28046bcc9eb1505 0x362631e89669aff 0xf0448087031255) (w 0x353c4db863d0902 0x35ac61847039a96 0x250c498891f0902 0x35e4618c8f5129a)) (q (w 0x24ca6b5ca010e06 0x290c33883a5038e 0x1c0c6188a830f8e 0x39a338ca011ad6) (w 0x2a1c5784703802e 0x254c6c483a5076a 0x392a1dac94512ce 0x19c41da4a87874a))) (q (q (w 0x248458088f6876b 0x181c6b046719266 0x2404580892a9863 0xe946184d61927a) (w 0x3692618ca011ac2 0x24c46a78d6b8c0e 0x19c46188d79929a 0x17641da84c30776)) (q (w 0xed60018a010bb6 0x24cc4ad8d4b1ad5 0x1ee44ef8c348ce3 0x3692578c3a515e2) (w 0x181c57889351b12 0x30c6267896695e3 0x2bc66bc867115e2 0x277c0498e8f0b65)))) (q (q (q (w 0x24e3dc8b1b13fa 0x28040498a871af1 0xeec34f82db0ce2 0xed457884c3149e) (w 0x24e00185db0bb2 0x252c1d2832f15c1 0x24ec1dac97f12b2 0x24e00185d90126)) (q (w 0x161c254867b00b9 0x35fa33dc0930a5e 0x2b8c1df8815062a 0x21fc4a18d4b0a92) (w 0x254c4998843116a 0x1aba18aca0112ae 0x14ec61288091b8a 0xe9461886070c7a))) (q (q (w 0x353c04b8d848a77 0xc5429d894d0ae2 0x18f45ba8d94862b 0x13844bc453b8c0e) (w 0x3a7c686453b8a76 0x200c4fe853b129a 0x1764338831518a2 0x1d6c25443158006)) (q (w 0x1bb43e3839b1426 0x14ee303863d1492 0x24f40ed8a4f1ac1 0x14ee26183bb0a76) (w 0x34340d383550f15 0x14c3e3881515ae 0x270c40c8e208ae3 0xe423adc9351506)))))) (q (q (q (q (q (w 0x36943ad4097812e 0x14ec04b86070c7a 0x19ec2ed80931402 0xe4627a80030bb2) (w 0xe444b384d512f1 0x280427a853b012e 0x17642ed867b0126 0x374447340938006)) (q (w 0x25fc303869f05b6 0x19ec049893b12ee 0x292475140938006 0x20244078b270dd6) (w 0x25e26183bb1d8a 0x27f40f7863d1c29 0x145404b8ec51006 0x1b242ed83150952))) (q (q (w 0x24c33c805d0006 0x1bac67288e6812f 0x25fc3038d8b101e 0x25c49d88ff12ee) (w 0xc2ed80930d92 0x25e26789308127 0x24a18acb2d058d 0x1d845be40938d4a)) (q (w 0xe8c481892d17f2 0x8cc11a82ba8723 0x19ee31e8da48a77 0x1a9459b83a3130a) (w 0x1ffa3adc0931cbe 0x4400d4a8797e6 0x2b8e0e8878a8037 0x3652578c3a31d15)))) (q (q (q (w 0xe8c4ae894f1d82 0x271404a4bf9966e 0x1743528622938b 0x2362618c153184b) (w 0x33fa16fc2df05ee 0x20f447f4cff88c6 0x1a944bf8ec10c06 0x1d6c49d80931302)) (q (w 0x119461086be9ac3 0x18143328123066e 0x1f7440a8ae11aea 0xc2c4a58053074a) (w 0x214c5008d610bbe 0x180c4ac88c5111e 0x2604352897f1d82 0xc3ad893b0126))) (q (q (w 0x86c2ef894a866f 0x2f0c4048b1b19d6 0x1a944bf8981066a 0x24c0018337122a) (w 0xcde3ad89591276 0x3b0423580531919 0xc2c352894b12fe 0x18440018d610bbe)) (q (w 0x11963ad80931302 0x2db42358c050cc9 0x22ac2ef880b1296 0x25dc23289150436) (w 0x24ec00186111862 0x24c3ad83371302 0x119630086e4866f 0x1a6a302c60115fd))))) (q (q (q (q (w 0x164c65346e5866e 0x249a3adc93312a6 0x2f0e47e8979192e 0x32b2618c4cd1245) (w 0x28e46724c8d85ce 0x71c47b88df072e 0x3b343b88cd2992f 0x1d0a653c8df121a)) (q (w 0x305432381bb18ce 0x1afc18f832116ba 0x1bac2438d0d1792 0x1d6434989fd0ed2) (w 0xcbc4048803101e 0x1d0e1ad82051d9a 0x388c4738c9d1585 0x24ca60ac93b12ee))) (q (q (w 0x164c3a14c67994e 0x319c16d81db0612 0x1d0e27a8c671c82 0x1a82633c3370d41) (w 0x1a943384c9d860e 0x2f9c6098814994f 0xb7463c4ce58902 0x324e64982229ac3)) (q (w 0x2b326b5c2f30182 0x88a6bcc2230ec6 0x325c4994d7f8d26 0x23645be88d4992f) (w 0x203c3b186eb196a 0x36262918a191012 0x23cc02c86a5136d 0xc2c64b8d89123a)))) (q (q (q (w 0x1d0a64bc2db060e 0x319c64b8ca70a46 0xb6c4028c148e87 0xc2c3528bc2900b) (w 0x35ac4724c15860e 0xcbc60a891307d2 0x23044ab893906b6 0x20143a1884f1116)) (q (w 0xa345e0474398ce 0xa4c65688d8900b 0x71c64689209783 0x330c13a8320838f) (w 0x298c5c7899c84eb 0x205c245848d078e 0x1d943b187491386 0x1b925c7c5930ec2))) (q (q (w 0x236a372c7430d92 0x305649a874389a6 0x2562633c14b02d9 0x325e3728c8d9752) (w 0x23ac496824b1231 0x1a4c4048d8b0c22 0xe42125c481040a 0x1b9419b824b1406)) (q (w 0x1b945d08593192e 0xc241838af08497 0xcdc12583918d42 0xb9c567424b8dca) (w 0xa346b54af18526 0x30145b54c97865e 0xcbc358880313fa 0x92c602c9810c22))))))) (q (q (q (q (q (q (w 0xc1c34e424b8dca 0x1b941258e608d3b 0x240c4e18b328497 0x246465b8a290eca) (w 0x225442c8c9705ce 0xb746bc4765919a 0x1d944754b338526 0xe441d1892d19e6)) (q (w 0xeec37283371752 0x92c26184c501a2 0xed21c8c6e5180a 0x1b941c886a517f2) (w 0x398412584c30776 0x30a452e424b8dca 0x243446f835b19a6 0x235a1c8c95712a6))) (q (q (w 0x325a1dac2dd05ce 0x123456846e586b6 0x28643b88cb4891b 0x249c63688d88ecb) (w 0x243a3b8c921120e 0x29bc2614ad1983e 0x2741924a6f898a 0x30162a48bae97f3)) (q (w 0x307e046808f070d 0xec202bc23d00ad 0x1a54722423d894e 0x2a620c80a88763) (w 0x26324e6c1cd1399 0xa2c566498d851a 0x22fe14688be959b 0x4b2444c3d11111)))) (q (q (q (w 0x4c1f9412d8266 0x1de44580768267 0x345a1f9c5571ad1 0xcc0af4c6d811e) (w 0x2cce1af8b3282bf 0x288a530c09114c1 0xbcc7014a2399ee 0x16c624185b0992f)) (q (w 0x1bfa61fc3db187d 0xcfc6b54ca78aea 0x33ce1258264996b 0x1fba68bc5db0d05) (w 0x63436d4d69949a 0x1b6e16e88cf0552 0x1e423dbc0110f6d 0x1e4600780130022))) (q (q (w 0x1ede00780130f6d 0x1a0a467cb251205 0x9d2218c6890862 0x109440a8a130e3e) (w 0x337c1ad8d3917ce 0xa3445a88430656 0x1a0e13f8d1684eb 0x1b242ec84790d15)) (q (w 0x1bd40ba86d88d13 0x1264661831f055a 0x284c38f8487090a 0x205c40a87590d26) (w 0xcac294852b17ce 0x211c4418cdf06b6 0x13d413a8ce51172 0x30442a1828d0aea))))) (q (q (q (q (w 0x1d0c499448599e6 0x12162428487926a 0x8720afc15f1a25 0x330c37186f90e8a) (w 0x14ac40a8a130e3e 0x337c69c86c10a52 0x23143be82411c46 0x13d413a859310a6)) (q (w 0x157c2b085750a86 0x164c49d42758d1e 0x33cc608848504ea 0x12162ec86a084eb) (w 0x30ea345c2931819 0xe8c2ff89190d12 0x1e3c48a85431a72 0x92c48685610abe))) (q (q (w 0x293c3ad4743921e 0x19342ff86830d12 0x19c45d48d390d92 0x15842af87b70a86) (w 0x1a2448f46718496 0x348c69c84cf0bfe 0x1b2452784810d16 0x92c2af85610a86)) (q (w 0xcbc61644cf8ce2 0x133c5f388151426 0x133e2c9824b0a86 0x293c47c8b7d1245) (w 0x259c3b1864d0d06 0x17fc30388170d92 0x1f5469c8be71742 0x157c2b08543099e)))) (q (q (q (w 0x25fa267c7430496 0x150c69c86070d4a 0xf8a267c4cf0496 0x1b2423c86a31aa2) (w 0x24d472f80970bb2 0x92c499855f1276 0x1a2a1f1c4cf1212 0x2a3c56444cf8b26)) (q (w 0xd7c16e8d7e8abf 0x1bac1c2464d8516 0xb740af864c8ce3 0xf14409415f8516) (w 0x1a0e2ed86a0878b 0x1dea344c2970db1 0x26c440781670686 0x2f2c54589990dc2))) (q (q (w 0xec16b474386be 0xa2c46b475b8072 0x1e3e16e8ac08ef7 0x1ede16e82e511dd) (w 0x204e4bf80591201 0x2cc2560ceb91491 0xc245d14b3186de 0x24c427788da9747)) (q (w 0x286a5e5c9391753 0x2482606c9e71326 0xb0a616c8df05ce 0x10b423f4c3b86be) (w 0x32d21fec3ff07fa 0x13846b9447f8516 0x250c27288dc996b 0x3ad43604cb5996a)))))) (q (q (q (q (q (w 0x26542d542ed85da 0x33ce184868299cb 0x1acc35886071509 0x2d5e0728b56950b) (w 0x247a68bc607122d 0x252c6a788f500b2 0x35ae65a89489a47 0x35ac65a84e911c9)) (q (w 0x20545098c509ad7 0x92c2a186a51d32 0x2cb45ed4d738d52 0x224c4648746965b) (w 0x352c4ac4d7990ae 0x35fe6d489149a97 0x362614582dd16fd 0x2a5a6cac9f31251))) (q (q (w 0x4ec1c14a979d82 0x20064008eb49b33 0x367647383a311d5 0x2592170c28b05c1) (w 0x180c50e4da99742 0x1aa413a83e2943b 0x181c77242759ae6 0x2ece5d986c087c7)) (q (w 0x17da6e2c27911e1 0x1644814ded8b36 0x1aa41254dfb8746 0x92e6b982750aba) (w 0x171a13acd4f1295 0x170a22ec5c508ba 0x170a22bc45908ae 0x256a22cc5c7162e)))) (q (q (q (w 0x99c32d4b178c5e 0x2532133c5c70b86 0xf742614d4f98e2 0xec01e85c69ae7) (w 0x17d443686be8077 0x18bc30085951bfb 0x3816134865a9c07 0x11644c985350b89)) (q (w 0x16543178dfc8a6b 0xd4e03083529327 0x381e4a7862f1299 0x1a826a7cd7b1a9d) (w 0x2572704c3ff03da 0x98c2e24b17962e 0x117c2e1426384be 0x2d1435e445b88b6))) (q (q (w 0x382e5548010968b 0x2d3a70ec7630f1d 0x300449646258c4a 0x20d43ff4e1f927e) (w 0x24f45338908906b 0x3822710c93f11e6 0x382622e83d308e2 0xc245cacb2b1729)) (q (w 0xf7c22c4e25838a 0x34a632a8d289c4f 0x252a714c5df0d35 0x3b6c49d4e3989de) (w 0xb0c51c8df89c7b 0x390e1858b649473 0x248a722c4d911b5 0x135446e4e4989ba))))) (q (q (q (q (w 0xcbc5d887609c97 0x24e44728af11763 0x248a726c963124e 0x135448f4e5789b2) (w 0x13544984e599246 0x398e26e89489cb7 0x2512735c4dd129d 0x25da736c8dd09b2)) (q (w 0x247a71cc8e71c72 0x13544704e7189de 0x317c0144e7589de 0x23a426c89669cf7) (w 0x235426c88f89cfb 0x25ec26c89689cff 0xb7462f4e8991d6 0xa619f80290516))) (q (q (w 0x235262fc33f1b11 0x13bc4854d8985e2 0x39ea746c91311ae 0xe0a73dc28b067e) (w 0x70c2e44e8f82ce 0x3a5e30389869d2b 0x249a4dcc9b91271 0x274c5c24ea996e2)) (q (w 0x3ae650987d11d36 0x1d2275dcac91279 0x29944b1448d891a 0x15e02b823a9d7b) (w 0x8ee49c89b311b5 0x26ce4528ce91141 0x25e44898b6911f9 0x3a562eb8e9499d3)))) (q (q (q (w 0x34a2754cea91271 0xd5c4934ebf8baa 0x7fc2fc4ec99272 0x6060c081ce9da7) (w 0x1fca0e7c5d515ed 0x2d3a57bc6971c66 0x185c6934a6194c2 0x2574273894e9a4f)) (q (w 0x183430786f489cf 0x175c67589509c67 0x202458d8aff120a 0x1c9a76ac80b16da) (w 0x6a08bc139022e 0xb9c476401b8026 0x23d458d8cea8273 0x362c41e88091202))) (q (q (w 0x1cb639687988e4f 0x29623ccc1a70b91 0x22fc48d483d8c5e 0x22ac4834edb9282) (w 0x1d8c1114edf923a 0xbcc1af8b031dc3 0x3bce14f8ecc9dcf 0x1bac1538d3d1a25)) (q (w 0x88c40787590ec6 0x34f619f835f156a 0x3bd65ed8a8f1d99 0x1d2437a8c470a59) (w 0x2b242fd82a1068e 0x19645098595156e 0x19665218d7b031a 0x3bee241848112c1)))))))) (q (q (q (q (q (q (q (w 0x25bc77ec3a312e5 0xe0c13786569dff 0x115c20946578702 0x248c6a189348827) (w 0x3c0e2ea8e249e03 0x1d22649c33f1925 0x18444d645a18b42 0x7144f44f058326)) (q (w 0x131470c84c69e0f 0x12bc70080a7002e 0x3c2653a84c29c33 0x3342382c7050989) (w 0x13bc4894c299852 0x249c1af878e9e17 0x334c48e478f9226 0x30ec786c90711b2))) (q (q (w 0x5646e64f0f8f1e 0x3c3e1028f0e9e23 0x2aea786cf0d124d 0x68a635c32b18d6) (w 0x18403180cb002a 0x1d8c3758f0e9e27 0x2f6c6248c3a9e2b 0x1dcc4fe87770ec6)) (q (w 0x3c6627789269e2f 0xaa278dc91f11b2 0x8147618f1d867e 0x2f6c40b87591e3f) (w 0x241c61c891c9e43 0x3c843bb8f170eb2 0x1d6478e4c39840a 0x3c6a78ec0af0eee)))) (q (q (q (w 0x3c7678e8f218516 0x27f478e8a8b120d 0x3c841544f1d8ee6 0xb6c0578e8d067e) (w 0x1bcc64b4f218d42 0x2364493861b0a4e 0x268455a88371152 0x75c74683eb1516)) (q (w 0x27f435082db1e3a 0x3c843ac88090eaa 0xe5403083b28de7 0x13140538e010196) (w 0x32e37985430986 0x2ffc07381590985 0x10cc1d98017072a 0x32c379c4ad095e))) (q (q (w 0x12b428a8ef48197 0x203a5ffcc39015e 0x3c7a61cc8091e2a 0x2492506cf0f141a) (w 0x283478b89270a8a 0x1454256857f015e 0x13140688c391d9a 0x28361028bff0a86)) (q (w 0x2a2c1af8e1d102d 0x212619f884897ff 0x373261cc28b18d5 0x29d63828a750106) (w 0x31ae48588bf1261 0x192c35f85e312f1 0x181c72645e38c56 0x300c35286a912f2))))) (q (q (q (q (w 0xb1c3b188171516 0x3641af85c5034e 0xb6c49388e512c6 0x1a6c36486a1193a) (w 0xe2c14b89ae992f 0xcec56481230842 0xbbc6fe81a9137a 0x181c2ca87631426)) (q (w 0x1afc4bc8817102a 0x325c315864b0bc6 0x2304445884f05b6 0x258c1af8a0311fa) (w 0x327449386a111ca 0x2472210c69b0d92 0x325e49388d90eca 0x2e72726c32f0d69))) (q (q (w 0xd7c4924b9d9df6 0x3c3e30389709d1b 0x1a1e6008687058d 0x3c763b188170bc1) (w 0x254a17cc35b05f1 0x30425cecb9d1df6 0x1a9c4bc4efb9a8a 0x255a78fc637156e)) (q (w 0x18ac6408f219ad6 0x3c7c40189fd0d7e 0x3514493835f166a 0x34b45e680769e47) (w 0x3b44404844d0ec6 0xa4c1738f1f19be 0x278c6b54077924e 0x255c3b18ea9034e)))) (q (q (q (w 0x278e49388e505ce 0x2f6c51281410cad 0x1ddc40b83210ace 0x1dc29489e30eda) (w 0x1aa449c8293065e 0xb9c1af8f2309ea 0x23f4472892712ae 0x12cc427888b1182)) (q (w 0x237a0a0cd451df6 0x2a120e3c523038e 0x1dd41978a130d4a 0x5046a28e51038e) (w 0x1d9449941c78d52 0x3724f1c8df185a 0x1da466f8143144a 0x32dc433889d13fa))) (q (q (w 0x1d9455688030526 0x22041978a19192e 0x39043b184b305f2 0x202476240dd93c6) (w 0x1aa40e386a501ba 0x3760a08d451df6 0x256c62a83d51969 0x13944aa853f0c0e)) (q (w 0x139449041438b9a 0x1a9c47441438286 0x14fc66f860711b6 0x50c46c88e30a8a) (w 0x50406e8d45166a 0xe5468440dd9df6 0x50e1af8bb28283 0x207430386eb1d45)))))) (q (q (q (q (q (w 0x1a120e3c6c11766 0x18c21682830bc6 0x347c554882d0766 0x12a4063839b10a2) (w 0x10841af8aa5095a 0x178e2e68d45124e 0x3a8c4f1c6a912e1 0x1aa42b48ece950b)) (q (w 0x2c6c7468ac4955b 0x2ab47878be91716 0xa0c342862b0c96 0x2a74031842d1c16) (w 0x2aa44168c630766 0x3241cd88511a3e 0x2a9425684a9018e 0x178c28b85cd1a8a))) (q (q (w 0x238a552c51501ba 0x2b22556c96109b2 0x1bac3438a851aca 0x205440e87631426) (w 0x1aa417c85e1102e 0xa0c342862b0c96 0x20b41d98063085a 0x2aa461181a70952)) (q (w 0xb6c6a285cd0032 0x50401d4a8599ce 0x12b42548a85018e 0x5062f185cd155a) (w 0x1ab41978e451e01 0x2a1617c8577038e 0x24d40e3c32f038d 0x13640e388da958b)))) (q (q (q (w 0x3e42898543158a 0x104c35482f9150a 0x12a41d583af0d4a 0x2a940a085cd1a8a) (w 0x145406e85e30a2e 0x178c28b8aa5155a 0x18a207cc51501ba 0x280c07c414193fa)) (q (w 0x29c41a40f98b9a 0x145c4b040a78ffe 0x327407c41c792c6 0x2bc449c40f98b9a) (w 0x2eb2209c92711ca 0x1bac5d58abf09ba 0x2f6c40a881d1426 0x2f6a2f1c2f91806))) (q (q (w 0x24c23ffc80313fa 0x337a41ac4ef0eca 0x238c46d8a858a8a 0x284c64c4835906a) (w 0x18dc49c8927154b 0x3e46a285e3106a 0x339c18382f905b6 0x1dc3b184128bc7)) (q (w 0x18dc49c88e51012 0x20d617c8cac80ef 0x20d44708c7911b1 0x27f43758a5d1782) (w 0xbe4401880f1426 0x3e43528ec4906b 0x2ab441a8ba8955b 0x35142f184f500ee))))) (q (q (q (q (w 0x339c18382db01f2 0x178e303853e80ef 0x253241ac4d911d1 0x20545098ab709de) (w 0x13bc4a34aad8c52 0x2ab67388aad157f 0x238c46c85e311d1 0x1dc35486a7155a)) (q (w 0x178e07c8ce7060e 0x266432b83431361 0xb1c34781ad15a6 0x155426280d118f2) (w 0x2a2c51285431806 0x1d8c4fe86eb03ca 0x203c5098b1b0e6e 0x3c7c01f88091006))) (q (q (w 0x23944a4896d06be 0x222c460892711fa 0x1dc35485e3109e 0xc1c16d80f91a8a) (w 0x347203bcce70616 0x3c7c4cf88030a86 0x35142e689270842 0x339c183807701f2)) (q (w 0x56459f8eb68843 0xf544f78d1f08e6 0x35446a289dd133e 0xc2c18380dd00ee) (w 0x1a9c77645e399ce 0x1a9c73e4aad97b6 0x14f602f853c958b 0x69c56282f90d0d)))) (q (q (q (w 0x1d8c73e864b0b8a 0x36ac55b8aad102e 0x108416d80f90b9a 0x2b1667383070bc6) (w 0x178c5628e5711b1 0x178e2108ce7060e 0x23843b286a91269 0x15142a4899f12c2)) (q (w 0x10842f182db0a86 0x1de67380f900ee 0x3182210c9ad19c1 0x2a0a2f1c6af132a) (w 0x4bc0b64a839ade 0x2f5a097c5870b1e 0x2b1649a86870ec6 0x376673830701b9))) (q (q (w 0x2cfe260815908b1 0x1b3a5d4c4330959 0x339a5d6c6a10bb6 0x2eb434f4bc18616) (w 0x11e42e783fe975b 0x137c42887d4979b 0x44009800f0efe 0x176460341e983d2)) (q (w 0x177c551885e97af 0x7a43fb877d0d42 0x1df43ad87ac8efb 0x1d6e0098011001e) (w 0x440078c171621 0x1df633081e90026 0x1df434c803b0265 0x44009800f0eb6))))))) (q (q (q (q (w 0x1dfa01dc66103d2 0x3c42887d509ba 0xec3c880130022 0xb741458c928077) (w 0x2f5c3d4413386be 0xdc26e84d90f22 0x7a442887d5007a 0x6c00780110026)) (q (w 0x3b9a007c77f0076 0x18ac2fe40118516 0x6e11681f48027 0xa1201bc2f50445) (w 0x191c2da403b846e 0xa4436c8afb0e02 0x26c201ec68f051e 0x18044a6422d9a4e))) (q (q (w 0xa163088bb4846f 0xff23adcceb1255 0x174c4cf83fd97fa 0x1ec007477d87aa) (w 0xada03dc07f00fa 0x13a4498407d860e 0x1dfe3f788fa80ff 0x24aa3c8c663070d)) (q (w 0x2ab23d4c9010612 0x23620a3c54f028e 0x1f5648f87ad89d2 0x95635e82550d81) (w 0xc401982c510e5 0x217e2418bba90a3 0x3802556ccd5029d 0x312465b4afb802e)))) (q (q (q (w 0x2f5e5198bda9623 0x26a44e584bd196d 0x2c444e544bd93fa 0x1d7a588c9fd1352) (w 0x69c563475f9aa6 0x1925f4c62b0b8e 0x12a425683af0192 0x1abc20f8b4e97fb)) (q (w 0x1f6430d85e70c92 0x284c4cc87071362 0x81425e87e6883f 0x3a25ec9071212) (w 0x1eaa328c6510c9e 0x1eaa603c1c50ba2 0x84635385fd0422 0x8425d8cbb116e1))) (q (q (w 0x18c30f8685084e 0x18bc4c442118c96 0x257c27489508c3f 0x196a50fca1f11da) (w 0x3a22ec5c508ba 0x60a329c6530caa 0x15144ab465b837e 0x9941ea8a1e985b)) (q (w 0x324e22d845898c3 0x38c00a830f014d 0x29c2eb8c92814f 0x131c2618159143e) (w 0x53c26518c2 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,136355080093915),(3,30830375736082308503060484),(4,8302039254095380144290),(5,1153058409979240617),(6,968378385838825631),(7,13825851550),(8,26296165957170817820311556),(9,1062978718233084015),(13,70124080881306451792134280),(14,188186834760201105790816354310),(15,145140366901257),(19,210470662604424519479910858758),(20,486439340982312980),(21,11437733509854981980215),(22,1085498367583641769),(27,126941675450854216084537348),(28,106663500767378),(29,131957301584046),(30,487301464823420983661580900075798882467844),(32,12396644407632502292552),(33,1376393),(34,1638537),(41,229260523905131),(42,15089778950057228369924),(43,1067474619869798548),(44,60480052191273),(45,508967238280658985),(46,129758010237125),(50,13691617436),(56,7768442681664898050875803968864260),(57,14942214005766452543494),(58,60479314051132),(59,136905372786869),(60,107214464581781),(61,13020446866),(62,1121499673590669460),(63,900822185760210969),(67,16107577515),(68,25233924137),(73,8892380108699918360762),(74,11437373172956055117849),(75,900822185894649914),(76,208914390720603),(81,1441182670305599513),(83,1117019715409453203),(84,1486240109874995269),(85,106663500800151),(91,1711499812279844956),(95,130869614557032126341136409),(98,10182981046451145187346),(101,5050894463195273309758031662579881),(102,116559172567189),(103,131956832206944),(109,17115575191170419564760689313000325124),(110,9187564043225374564520),(112,968380583385489559),(115,100066162565266),(116,117658348609682),(120,136905305686240),(124,1121528813870030941),(132,93700237423229859704143944),(136,8855274923878597394524),(139,237708063293524586463538315270),(142,1441185969377509405),(146,130869688371029469389119510),(147,1319067),(149,195720250826793),(150,72543851211623300177567893),(151,1153045214564843678),(153,2029380549884491382788),(154,121508719968421),(156,136347495374903),(157,25635856415),(160,227055661441079),(161,59379936624695),(163,1720475120797704279),(164,11806195461140892614685),(167,1153045214430625948),(169,123709756711108),(175,767553957222304602344709472260),(181,10625756950164884652056),(182,10805821596),(183,15033704604),(185,14429184071),(188,1342104577746755623),(190,131952670515240),(192,819750801170038951),(203,10773132750418941878306),(208,94569275629730),(209,98967590576290),(210,128655343591482),(212,170427993628707),(219,10846928735012546469922),(220,10847144907794660253730),(221,1342130966160039973),(227,1008926177660477526),(231,1153058409308135593),(232,1035923583082487970),(233,7600900822769125843102),(234,1035927981531652258),(237,123157383282747),(238,10920981429183024775204),(240,1333094629511577608),(242,96724986320915936273833992),(244,136353267695774),(247,14094366437786567262314),(253,1751954682080706564),(258,102266796671027),(264,8892389116999288594608),(266,8892380105951139299488),(269,131952670105653),(270,1342132618984276011),(271,1441185969377484837),(272,11216124833512066236456),(273,126939498708031920593223684),(277,130870204740245898366631972),(278,973135723000519276660128874500),(283,1053952271551668296),(285,96722330548217875788136496),(286,121509458256021),(289,1342104578082299938),(290,1914091971288031279),(293,136904634491092),(296,210030746722351),(298,25636356143),(299,1878054926387961875),(305,127558852403371),(306,16644751572),(307,8855491125252242129094),(312,2292105426830165765949484571869188),(314,1053968770064572488),(315,1441214007326736429),(317,11216124826914795126824),(321,97318457409704),(322,208914793373787),(323,131953275027624),(324,131953275011240),(334,195719647109197),(354,11437233557519181594646),(356,1396148323769171990),(367,100059383767081),(368,11363577188362450542617),(369,779216205366214819),(372,25233924151),(374,1720503715952509022),(375,60480388038718),(380,12483739711),(394,14130485214428430385174),(396,15348659377334850609205),(398,202317723467824),(402,6369414459848786694579663816376346),(408,98966516719765),(409,12765570287955625025562),(411,1049465171914481850),(413,3113005),(422,1711496513341702236),(423,8634112170970813104212),(425,13758865588),(435,24696987665),(438,14094708618988599263263),(441,12819316918),(442,14429970591),(452,228712847859815),(455,534975057619179537808024170889405196713988),(456,8265105231902449238075),(457,129660910084843282132140099),(459,6288071919930440816244659912687672),(465,925799),(468,1459212463790161989),(472,14362935417),(473,112163609419970),(474,12080062519),(475,1153045214430601413),(476,116561924391109),(478,229255422951492),(479,463924643997802569),(482,1612349146651091011),(483,1612345298024849487),(484,208912913965085),(485,441402797100351538),(491,8191322743263917785246),(495,963883583378350274),(496,1035941177416278210),(497,128655075156031),(499,229253677752355),(500,1008908583192756275),(501,25501802541),(503,210014103625807),(505,227056735150159),(509,1121528263644618921),(510,72544109475056877282312328),(520,119860459299015),(521,11437990234283248975959),(527,38094489911156171706324259306025926593078125182980),(528,486421748863377444),(529,25502113821),(535,77380107905923623541080224),(536,633898146676441619514552549552),(539,131407344656581),(542,13208364209366475874383),(543,1657386792527847503),(545,69786193976666011504801958245710217220),(548,25703686185),(551,136351522422845),(555,127558852665547),(556,1044962120969011358),(557,127558852796623),(558,8855491125252241866918),(560,14362935381),(562,62129588125737),(564,1657386792662081613),(566,1612347497383510054),(567,12396716465226540220488),(573,1121528263644471477),(574,1080978823360118984),(575,210468547058099226118329516036),(578,136905372541112),(579,117661972774970),(582,1032559564415918351057835573252),(589,21542715454),(593,77380144799411771832705225),(600,7181082669),(605,25502163021),(606,1022594694215761731968412614708),(613,72846340961485183151268008),(615,463922444169076791),(619,15034138745),(625,15034122361),(627,1080980472224227440),(648,9150639029328660070468),(652,104575662488404121520398365),(662,1947341606001797778061369811271684),(664,131955758268528),(665,121510733455532),(666,1044962120968954014),(669,99517682000020),(670,1008927827197264045),(671,59380138205239),(672,11363464597822077575204),(684,210012559884319),(685,11806461176817845182512),(687,25703571516),(691,1441185969377484841),(693,8855513643799665172698),(694,1441184869865873447),(696,9187307311656254398567),(700,1873598612337680487),(702,196819494387719),(703,8191345281056015818932),(709,9445746397716004716693),(710,1720507014756220990),(719,25569378366),(720,1878059873988919331),(728,1558295504554115098),(734,123709756727494),(752,210019204644974),(753,486439341854728233),(755,27985240141),(759,207262103044125),(761,14765695045),(765,195719647174733),(770,1657386792662163497),(772,196819493969961),(777,115465402717925824784883744),(783,1117024657037189227),(784,132507057873052),(785,16108069098),(786,1715933587683541033),(787,52178243255081260602010120081843200026),(788,210013231210551),(795,1711491016186134620),(799,13208350698567593484326),(806,29621708094313620784070660),(808,132507192058014),(809,131407411994782),(811,29230902579136943336392081341416150767514767376388),(812,1032474335071835034255357952004),(813,1040424983753687203),(815,11363464596172608692259),(822,202317723713553),(824,1950092727270375456),(829,59380809392187),(830,13135135721761327120452),(831,123160269340847),(833,136905372401833),(835,93699647064300928037740582),(836,119988322814695694584037380),(837,441404446032224311),(841,231453774987314),(846,1153058409375260853),(860,14462675240287337824262),(865,136905372377257),(867,4058725100662133604402),(872,14351864145614343290884),(873,1603340847549161545),(874,14499438098204019703812),(875,1080992565509873716),(876,14647012050793696116740),(877,3434429106416349445111423792840035259767635972),(878,14942159955973048942596),(879,14794631044877875544068),(880,7707555838470048453009705858547716),(881,1414164371814653994),(882,25691850621316092909371396),(883,13208364209366475661353),(884,3514709),(885,3547457),(886,495455339551440964),(888,14315015698961427202052),(889,968391031296278676),(890,14610163604140780027908),(891,136353803739161),(892,14942204997467551956996),(893,129660688624812113319378964),(894,14351918195407746891782),(895,123156577083445),(896,14610172612439680614406),(897,107214598815895),(898,1035946125218586774),(899,15089787958356128956422),(900,3219733),(901,3252501),(903,136355146301539),(904,3449113),(905,3514649),(906,3186971),(907,3219739),(908,25636356127),(910,3383643),(911,3416379),(912,3416411),(913,15827743316089871400992),(915,579416390875153676116215636027),(916,3252517),(917,14315177848892333588552),(918,2760997),(919,3252519),(923,3449129),(924,3481897),(925,3547433),(926,3186987),(927,3219755),(929,519967575126858997174787853328707678683140),(931,1582216129875072045039775274549252),(932,229254751731762),(937,3219787),(939,3416373),(940,3449141),(941,107603031841645752912257078),(942,3547445),(943,20872347769),(945,3449143),(946,436899745349697561),(947,3547447),(948,3383611),(949,3318091),(951,927843789497942074),(952,4543784692807397075788520652980274),(957,98959737905176),(958,75264487748620720365183112),(959,11364176226488867577909),(961,3219781),(963,1715972625379713127),(964,1720477324317278260),(965,1121500773102297254),(966,3187019),(967,11437990232084091502614),(968,96718235033290478383988768),(972,1071984270166769703),(973,66528037535800),(974,21542830140),(975,3449173),(976,1121528813870047413),(977,824258248953872534),(978,3449175),(979,127006881923183),(980,9187532492732100952104),(981,1085496718383702182),(982,100061262979126),(983,1053965465556934752),(986,3514721),(987,98967321255991),(989,544994935116832809),(990,231460418977890),(991,25636380703),(994,210014103625815),(996,120960574890179),(997,210013633863759),(999,3383659),(1000,3416427),(1001,3481963),(1002,109963377287222),(1003,7748157799204035661956604951134214),(1005,11363640238757300838436),(1008,128656686538949),(1009,954864288220373155),(1011,227055728476210),(1012,1603340847884378153),(1013,3800299527601094262825),(1014,11806186455591039664169),(1015,169328750534697),(1018,140754200436905),(1019,136904701452472),(1023,209469448831070),(1024,131956831862847),(1026,32644613128330433104666677),(1027,1042367577930015173592267931652),(1032,8377598313280522735265044985069572),(1033,8634112146776724946999),(1040,414363605069635620),(1042,140754199945385),(1043,136905372737705),(1044,32644797429120939409686569),(1046,130305551278274),(1048,792373507637275007030577659936),(1050,128649974784087),(1052,486422848643465264),(1054,199019188805706),(1055,6491123774565774360724352868352029),(1056,508967238280585257),(1058,767587508750753203584749723698),(1060,486419549638770708),(1062,11363464596172608577555),(1064,1396215943801511943),(1066,131954214576300),(1069,210012828524606),(1071,3984938123268387938354),(1073,855785096552456355),(1074,414365254269968406),(1076,16644833494),(1078,3137899),(1080,14295793821),(1082,1008926177594278084),(1084,981884780365406231),(1086,12214280233),(1088,12215189561),(1090,1720477324317409332),(1092,69823399142077063520346248),(1094,16644833480),(1096,122609909031058),(1099,911196413097301902847384584298),(1101,8634112172070324731990),(1103,14056905405915541708841),(1105,127558851878951),(1107,170427993727014),(1109,208914457518133),(1111,210013633912911),(1113,3468267142023332929561),(1115,423371354013081625),(1117,1441214007125401641),(1119,486421199107563540),(1121,968382784556253333),(1123,98966986522773),(1125,6247665526216056093914274134720536),(1127,107603253139523694431625269),(1129,14131286953027026878532),(1221,131955757547605),(1222,1414162722144469018),(1223,131955758366832),(1224,175926021652497),(1225,508966138702020670),(1226,3121509),(1227,1071983718397690025),(1228,14462598659850004201478),(1229,1582191371073917402547305542893572),(1230,2089281327771555914135819929124868),(1231,127008492937417),(1232,25502253109),(1233,25502294069),(1234,210014103363639),(1235,12433456811741953523718),(1236,3383607),(1237,1720491618371223636),(1238,15532644931812305838116),(1239,1541626551262151142884897198227460),(1240,14499483139698522718212),(1241,1333164457022914577),(1242,1603410125640269892),(1243,1053968769125048378),(1244,14020534404602452082784),(1245,93695551328666912121307177),(1246,93694961032856553415655449),(1247,3481957),(1248,132042519879867488054623876698442056122372),(1249,3481959),(1250,13245154092179591176217),(1251,1008905279020638229),(1252,3088741),(1253,210013029621815),(1254,8523364145387386757278),(1255,60480320667690),(1256,60480320782389),(1257,199018987479114),(1258,1630365194897940522),(1259,14130485216627453763609),(1260,1769969080590188548),(1261,195720318345252),(1262,9187518998432739565704),(1263,3383655),(1264,1387141124581662756),(1265,128655410675802),(1266,136905372795105),(1267,1121496924677259414),(1268,1040449724912836774),(1269,24092983358),(1270,14428987415),(1271,127008023060630),(1272,1387139475112869893),(1273,131953609990198),(1274,3088681),(1275,195719982514212),(1276,11275280441),(1277,544996034964029478),(1278,3383679),(1279,25300811838),(1280,15705358435),(1281,136904768397481),(1282,132506654728361),(1283,8781695141206379913374),(1284,8744594461086480408740),(1285,210013231210558),(1286,67707778957739916317327416),(1287,123709487833238),(1288,3579078211954564071449),(1289,3416445),(1290,120960574922947),(1291,169881123831858),(1292,25502122043),(1293,1121500773102297238),(1294,62129588387888),(1295,16644735176),(1296,210014304976975),(1297,59152836550375828698353982977071194140),(1298,25636233278),(1299,122608365781166),(1300,136902688022697),(1301,8121098293),(1302,3088705),(1303,544992184458739750),(1304,12215083159),(1305,25703686200),(1306,66526762221624),(1307,3449209),(1308,18740416487090127596945430),(1309,120960574922953),(1310,596758434119163686108693807280),(1311,1040453574143320214),(1312,140754200436937),(1313,3416421),(1314,123709756727446),(1315,66527836225592),(1316,196819762864198),(1317,25636249679),(1318,2629941),(1319,140754199961781),(1320,1720433887635169342),(1321,140754200436967),(1322,1873531533873578016),(1323,1121523862779363496),(1324,1630365194897940554),(1325,1071984270166909129),(1326,210013231177790),(1327,1071984270166646953),(1328,7708226807412688134203926705938436),(1329,196819494158374),(1330,1612349146651091017),(1331,508967238213476393),(1332,3121461),(1333,23891599365),(1334,3394471156330082484260),(1335,999917328266616994),(1336,210013633888335),(1337,25502294108),(1338,69521167628622212755800213),(1339,23892639749),(1340,123157785550906),(1341,1414164371814653978),(1342,123709756711060),(1343,195717969240100),(1344,25502294075),(1345,4058747620860300550217),(1346,53332488708155),(1347,7158165462447820128407),(1348,10920981438528873594905),(1349,25636356151),(1350,210013231177783),(1351,3137917),(1352,16712007737),(1353,6912581673),(1354,27918278712),(1355,1720507014756220983),(1356,15704367109),(1357,1720428389808431159),(1358,1085495069049020623),(1359,4371425195095786384578469203107781320043003910),(1360,569483248557709473859642834972),(1361,62129319632937),(1362,14057387292175383330871),(1363,8191345281055142961309),(1364,1085495069048692899),(1365,70126220762173494508462216),(1366,1153045214430625941),(1367,23958749276),(1368,824258248953856148),(1369,11363577188362316300313),(1370,25502122037),(1371,25502244956),(1372,9150512907099087233144),(1373,1441184320042999840),(1374,11363460092572981239833),(1375,981894676439842841),(1376,58830784872510),(1377,1711494314721067100),(1378,529894555443702443279594741798),(1379,4058562950183015301158),(1380,25502244924),(1381,13208332681418425950249),(1382,1396148323769294870),(1383,93694961019345754533543961),(1384,123159665082420),(1385,195719647043657),(1386,1711484969543696437),(1387,196819762864166),(1388,4169450602749328056368),(1389,13577312605488510935113),(1390,1121499673590669476),(1391,62129588174889),(1392,126451018399804),(1393,616563659809334224336228516002),(1394,231454446207012),(1395,59377319321622),(1396,846777897163530409),(1397,486442641329111076),(1398,3948067136624350658592),(1399,210013231210555),(1400,1396163717200535577),(1401,1044962120432017571),(1402,1071983718196240547),(1403,1080992561550032952),(1404,210014305083486),(1405,117111143293108),(1406,8892393620597372223599),(1407,1657386792662171689),(1408,3800470670434516787241),(1409,1396163716932059161),(1410,11363865416539444756521),(1411,117279824370417759823200260),(1412,10920981429183024775176),(1413,1396146674501730326),(1414,50581226299414),(1415,11363464596172608708628),(1416,1860104847563882551),(1417,15533194430343963000885),(1418,122060220588191),(1419,1080992567657357396),(1420,1612349146650828835),(1421,3449189),(1422,202317723713581),(1423,58830785069094),(1424,210014305050718),(1425,9187564044323074261172),(1426,1603340847884443689),(1427,3449191),(1428,1720503707428962328),(1429,8560329686730864517286),(1430,170986541858910),(1431,14294753301),(1432,842274297670394025),(1433,17833685219866764329926660),(1434,123159933780061),(1435,16108044397),(1436,126450683093077),(1437,105011481526328),(1438,208913383776309),(1439,8560329704325131124887),(1440,918837140670292132),(1441,126458870415445),(1442,60479448514620),(1443,66526627987512),(1444,66527701991480),(1445,25569378398),(1446,60480388055132),(1447,1657386792527724585),(1448,62129789435952),(1449,195720318345284),(1450,4169459615997507592265),(1451,968387181864665239),(1452,209464347910182),(1453,28186476604),(1454,11806753976772442464308),(1455,8892402629997261094961),(1456,1153058409979224233),(1457,62129588387932),(1458,842274297536159913),(1459,10182981076687983411221),(1460,1603343596931948585),(1461,25636487227),(1462,3481969),(1463,131953878474810),(1464,1396148323836420134),(1465,100066832883765),(1466,14899929159),(1467,1071984270166532259),(1468,15533158427385601515618),(1469,837768498012176421),(1470,1396172513293557801),(1471,3394471156330082484244),(1472,202317723713616),(1473,231454445838377),(1474,128655343566909),(1475,25502294061),(1476,122608365813934),(1477,195720318378052),(1478,11806425146921314615337),(1479,770029837485410358727807205380),(1480,1040435979809480854),(1481,1414163272303042586),(1482,8560329682882506596518),(1483,209464213651524),(1484,508967238280642608),(1485,13355951675504417628234),(1486,119861130461267),(1487,123709488226502),(1488,131955757473878),(1489,1153058407294886057),(1490,25502916716),(1491,136902688047273),(1492,117111747289236),(1493,208919692279832),(1494,136904231551145),(1495,210013902397534),(1496,486421199107579942),(1497,59379936641084),(1498,208914457829467),(1499,11363865418738669363250),(1500,122060220317767),(1501,486442642000461874),(1502,767592345487607844760214749240),(1503,131956428710000),(1504,1121528813870031017),(1505,8634085132879434408032),(1506,6973698017312745242760),(1507,6288116494234482923782149209735209),(1508,210013230948383),(1509,123158725607482),(1510,8892371098750475092104),(1511,208913383727133),(1512,208913719271453),(1513,981901273375367252),(1514,15532428756830967447588),(1515,837769594369982520),(1516,11806353090426855399449),(1517,210019204644958),(1518,1013432526403297454),(1519,126458870571110),(1520,126455917600820),(1521,14094393464879741386806),(1522,15237289858851003482134),(1523,25636356155),(1524,591805464999236928762565550130),(1525,13577884594527024054296),(1526,12986944728738600452121),(1527,1720477324451495960),(1528,11437260579116945915942),(1529,106663500767381),(1530,131403384914083),(1531,128655075156022),(1532,52178243255081260601996605983754985491),(1533,1441184320110125104),(1534,990909029500231852),(1535,51680737927190),(1536,11437260581316170539046),(1537,123159933796447),(1538,1720433888440623191),(1539,1085496718316200105),(1540,3858156880637391879129872562009310750438457350),(1541,170980971003954),(1542,9187406390848056967318),(1543,15034138709),(1544,15034138836),(1545,1878054926186668085),(1546,117660227117114),(1547,140754200355017),(1548,15121510078609214046209153087049875460),(1549,27918057531),(1550,98962556772404),(1551,175925887434769),(1552,1582216135013560243774555336785924),(1553,8560329699376322068646),(1554,131957033492677),(1555,1441214007125385257),(1556,14130642843714191794201),(1557,3579060197556121673753),(1558,1008922871139622996),(1559,126458065264742),(1560,963870382325669942),(1561,6004321182253668927820097734909960),(1562,1612347497383649353),(1563,8560329704875088339145),(1564,2176968032516986634260),(1565,1396146674501828630),(1566,1878054926790713394),(1567,1040451924875829439),(1568,117659824463924),(1569,126458199482470),(1570,1080995317913739438),(1571,14647124667723489001476),(1572,14429184023),(1573,562165081495519316631958159016609311752198),(1574,116561655111764),(1575,119853277724757),(1576,1711496516295360698),(1577,136354475966584),(1578,1085496718383702214),(1579,1085496718316462281),(1580,98962556756020),(1581,136904701313193),(1582,14765694997),(1583,50581226299412),(1584,136354945728711),(1585,13624737989),(1586,1396149973036736550),(1587,10805805207),(1588,756652569845366807),(1589,60453153980234190075396116),(1590,14463967762934093062150),(1591,128657222557782),(1592,1603340846676647972),(1593,8043739782374401204373),(1594,1333096278779002897),(1595,544997684500004920),(1596,15348659377334850609202),(1597,14499523693536048365572),(1598,1080992568462663776),(1599,1071983719337238694),(1600,1085498367583903945),(1601,128654940856372),(1602,210014305083454),(1603,209463542431794),(1604,1724175665335251888982071854546948),(1605,120960574906568),(1606,131956832108628),(1607,231451157504041),(1608,1117021365884354671),(1609,1044962122109862046),(1610,3121463),(1612,15348659377335051943991),(1613,11363685296194319745077),(1614,136904768413877),(1615,23958749244),(1616,11437526295343385591830),(1617,113945427872699460832247812),(1618,14057387292175181996082),(1619,92365486776373),(1620,1711499812279287916),(1621,113944690002938164670849074),(1623,25501851693),(1624,6369374840931900075437192479227932),(1625,25703448635),(1626,14228717665),(1627,1396148323836420118),(1628,1040432131384615062),(1629,195719982325801),(1630,2213875031462952386601),(1631,27985150011),(1632,14124447072712326717601454937149063172),(1633,14020939660391073857581),(1634,12080865429),(1635,1116992771199557683),(1636,1333096279584350215),(1637,1071983718196240559),(1638,210012828524599),(1639,1053954476615459010),(1640,11806353090426788290585),(1641,1441205211032363033),(1643,128106796474565),(1644,231454110531634),(1645,14295400541),(1646,14294949909),(1647,6308986939),(1649,208913719320605),(1650,1715930838233284644),(1651,136905372786872),(1652,107603032030833776471711840),(1653,1603343596932210761),(1654,210014304690223),(1655,1711499812279124026),(1656,196270409736286),(1657,136905372393641),(1658,8633832893362184159272),(1659,23891640325),(1660,1720503715951943774),(1661,112163609436357),(1662,1049462422531268756),(1663,1013431976713658401),(1664,3121467),(1665,14056842373115293614154),(1666,1040435979876753583),(1667,1878118152534450229),(1669,7748118180286484955518932774682630),(1670,210013902397502),(1671,8892375602350102446216),(1672,1541591888941272553707278082113540),(1673,1396146674501828646),(1674,210013633830991),(1675,128654940938292),(1676,11363446580123690835993),(1677,14094708618988599263279),(1680,1441185969377550384),(1681,8634112164373743337544),(1682,208923316928604),(1683,208914793275469),(1684,1058473471284469929),(1685,1724912745834782745),(1687,409875400551284789),(1688,100062068383798),(1689,14352066847730554765318),(1690,111230030679463161708249146),(1691,199019188805674),(1692,7248527419),(1693,968378385771577503),(1694,1866120349445039241369422615592964),(1695,13208364209366475989071),(1696,128650981490745),(1697,59377587773466),(1698,136905372786913),(1699,210012828319775),(1700,208913316880444),(1701,1053968770869878868),(1702,15532464787827211018276),(1703,13135135732752416677924),(1704,136901614280841),(1705,12214804537),(1706,136904701288617),(1707,1067465274222354596),(1708,112162871140533),(1709,1441211808303480877),(1710,8486331036854419472534),(1711,1715905546915610672),(1712,15348659377334783483954),(1713,1004412131129745566),(1714,102266795696182),(1715,107605761446326966176481300),(1716,176475576115241),(1718,1715905546915610656),(1720,208914457780309),(1721,127008492937423),(1722,62128984391748),(1723,208914457780301),(1724,579387977797812130688010534940),(1725,23891632164),(1726,11806195463340117188633),(1727,131956831846452),(1728,9150431837357589463204),(1729,954864288220348567),(1730,60480320946268),(1731,1071984270166646959),(1732,92362802372632),(1733,25502253115),(1734,25636429871),(1735,1711570176124502061),(1736,93090424327065744601022489),(1737,98961751351348),(1738,131956831862838),(1739,7248191529),(1740,14094753658283743445023),(1741,25502064669),(1742,16108011544),(1743,1612410726818603111),(1744,1387139475247112212),(1745,25703579707),(1746,7382859835),(1747,837768494120271924),(1748,131956832125014),(1750,59379936886839),(1751,1008908583193346100),(1752,228705801035831),(1753,900818889641467956),(1754,98964167368756),(1755,88255385108873683681992741),(1756,1053968768722395188),(1757,122060220784841),(1758,123709488226505),(1759,10805821589),(1760,117660831694999),(1761,963880284776161431),(1762,819747498741907505),(1763,1121527164602491046),(1764,210563859537958),(1765,123709890928812),(1766,100066162565269),(1767,999917326991343765),(1768,486442090029842457),(1769,136905372737737),(1770,8486511180289757937703),(1771,1387141674135920659),(1772,145655974592827369775372087065332959723524),(1773,1058459173606678686),(1774,66527701729336),(1775,15454121343415196740905966772840087556),(1776,136904768413865),(1777,136902688039081),(1778,8781690628810659405990),(1779,229255422943323),(1780,855784546662473897),(1781,8523364145386782736542),(1782,13355938164705535516714),(1783,12961514535936590303646308439838212100),(1784,1040435979809628329),(1785,1008859098928046103),(1786,1076489519061254295),(1787,1071983719337189542),(1788,1441185969377550368),(1789,1080956276928471095),(1790,4058770143806306730046),(1791,1157548814259364036),(1792,117111143170194),(1793,62129588224062),(1794,1080995317913600191),(1795,1080992566852051016),(1796,75264192600716090231300265),(1797,8892375605648972603550),(1798,1080978823360086213),(1799,1153045213423902880),(1800,1035947767908507733),(1801,520010941697286677950813439790964336017412),(1802,1720498217320661102),(1803,1947341606001797800579367948124164),(1804,8486470664937690136756),(1805,990912328102043799),(1806,1896049531674861590),(1807,767595366769121160316886384678),(1808,72544183090872744565129274),(1809,126456320278591),(1810,1121523866067722409),(1811,70126220897294129324114078),(1812,140754200109225),(1813,195724143591492),(1814,486440441366429732),(1815,954865382094250042),(1816,1117015867252473951),(1817,14610312257563099529220),(1818,1080987070233444447),(1819,1035951073959657567),(1820,126458871218278),(1821,1121499673456353444),(1822,11364230279586041364582),(1823,136905305620664),(1825,1121499123700572329),(1826,102261091655738),(1827,136351656124469),(1828,963870380714803225),(1829,109957673050136),(1830,208914457788475),(1831,13893099706),(1833,25703686199),(1834,1049460773398061253),(1835,963870382325415961),(1836,963880283634671670),(1837,900822186565754938),(1838,102265185853589),(1839,131953878425658),(1840,131956831895610),(1841,1008916274136932377),(1842,436900844861202457),(1843,117660227412026),(1844,116560715784250),(1845,1080973869248602137),(1846,117661166739528),(1847,14094393462683537686590),(1849,208914793455669),(1850,14362091593),(1851,1724937488067649577),(1852,25234423929),(1853,3984911081876998234132),(1855,117659019255848),(1856,15385080012813586153514),(1857,136353804779640),(1858,1080987070099226717),(1859,13758865594),(1860,131956429471856),(1861,1080966177231274096),(1862,119858981978175),(1863,11806353090426855424029),(1864,136355549855864),(1865,102260420452410),(1866,8781690621113876734121),(1867,136355146301549),(1868,1720503715952541790),(1869,208923317321788),(1870,1121499673590669349),(1871,109963645616191),(1872,963883583378350277),(1873,11806970172644703666282),(1874,67103500542409781338914974),(1875,116561655029844),(1877,1053944574970290237),(1878,8634085135079263502435),(1879,1049456374747553989),(1880,113262516879511),(1881,1080990366889271354),(1882,126456051843135),(1884,15385665550039678566474),(1885,1711496513743978554),(1886,108207125960685133325140041),(1887,1121525515335098537),(1888,131957100691567),(1889,11806925115757440696372),(1890,208922914275420),(1891,12483723325),(1892,1008908583326974015),(1893,131953610063935),(1894,208919693000796),(1896,7382728763),(1897,60153611234756722313895573175625154594),(1898,63309513913788202262106448030574927957),(1899,842268249215500451),(1900,117661167468602),(1901,74960263815616339657555988),(1902,8523323606392395554974),(1903,14020363265617588748342),(1904,93996270123533275582480388),(1905,127008559980710),(1906,128655075131455),(1908,1720507014756221022),(1909,1053968767917088808),(1910,1720503712730660958),(1911,136351656640575),(1912,1720507014755827806),(1913,208919692279861),(1914,837769598329405532),(1915,954862088324022309),(1916,127006881996971),(1918,131956025909338),(1919,131956832157786),(1921,136904701305001),(1922,15532667449810442690601),(1923,1040449724912951465),(1924,8486502191234996043973),(1925,1008905277476864025),(1926,11806925115757440696374),(1927,128657491075162),(1928,122607761547413),(1929,112712022794389),(1930,1072183321728632872403487621142),(1931,97024229961795276384952370),(1932,1008906376988508185),(1933,123158725574710),(1934,170986541858926),(1936,123159531028576)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2473765 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x35c2271c4e318a5 0x25d44c386011daa 0xb6c523898912be 0x18ac32a8e051a0a) (w 0x39c6498ccb0b9e 0x15742b180a7001e 0x131c261854302b2 0x138c50f826518c2)) (q (w 0x39e31788e8814f 0x314e06485390959 0x1314630c14b0b11 0x32b60078c978aca) (w 0x130a66ac3b11d05 0xc9a670c4c7167e 0x82603182091ab2 0x3426261856319c1))) (q (q (w 0x2fd42e24d1d87b6 0x19541354bf58392 0x72600781c91bb6 0x347e47584df12d1) (w 0xfe2696ced11281 0xb8a1d5c3cf0756 0x30f200dc1990036 0x10442fe41998b3a)) (q (w 0x55c57142e38d4a 0xfe61838d5d0102 0x251a2cec5451699 0xe8c4a54ae3974e) (w 0xcfc6c84c3d929e 0x1b541cf89b09ab3 0x21e45738924873f 0x153c28d8dac90f3)))) (q (q (q (w 0x2444483890f121a 0x9dc6cd822c9abb 0x1992116c7771012 0x378221ec635087a) (w 0x340c35746358bae 0x5340a582d89a07 0x1a7c2ec86ce829b 0x1d2c4184d6b8d42)) (q (w 0x2cac6f84d6f8dfa 0x17445ca4d91860a 0x1f842894b95838a 0xff42614dab8952) (w 0x39062a4890e87fb 0x253c4a68e9f1909 0x39c62a78be69ca3 0x240273ec3a311fd))) (q (q (w 0x383c66b4e838c0e 0x2b9657287de9d3f 0x1dac03985550151 0x2a622281ff0e8a) (w 0xf544cf845f19c1 0x1a1c78644458ba6 0x25942a7896e8d0f 0xe606f80388ed7)) (q (w 0x247206fc3bb0f31 0x1ea3b8c2050ee2 0x30d447c4799815a 0x243a61ac90111ea) (w 0xd6c49b4ea990b6 0x248c6148a8a9d6f 0x24d44b188e1121e 0x13bc4b14c2985f2))))) (q (q (q (q (w 0x237c24188e29d9f 0x25bc24189589dab 0x30b661689549dcf 0x235277dc4e111c9) (w 0x540e84f0189d2 0x224616a82d31122 0x2362780cf0111e9 0x3c7e48f892309ba)) (q (w 0x23ca791c54f11f5 0x13bc49c4f2583b6 0x13744874f2791b6 0x3762795c8d71e53) (w 0x6fc4f44dd9880e 0x32d665a8f2093d3 0x1a7a264c0e50991 0x4ba591c69b1646))) (q (q (w 0x3c861f084510106 0x3cb617982fd11dd 0x36267968d8911ad 0x2434796c4e91215) (w 0x3cc62748c3c9e5f 0x23aa799c33f1219 0x1fc46d4f3589d2 0x178a79cc9331e6f)) (q (w 0x3c1440445e38c22 0x3cee17889a3067e 0x34f614582f11a79 0x30f22f1c3a50bc5) (w 0xf6c2e14f3d89c2 0x24b43ad891e9e7f 0x3d066aa824a8eb7 0x31aa6d3c6d71b4d)))) (q (q (q (w 0x31ae06084e905e6 0x3d0e0738da511b5 0x3d164998b171b49 0x31ac7a1cf4311d5) (w 0x3d043548da71e8a 0xbcc4244c6b966e 0x3d141028da70182 0x31ac31a8b371e86)) (q (w 0x18d67a0824b0d52 0x239446b880511c1 0xfa2402c8df11b6 0x1206240869309ca) (w 0x120624084e512c5 0x201424083911265 0x27f40f785950c0e 0x351462888091006))) (q (q (w 0x3d0431a824b0d52 0x371c33a86a283df 0x18d412585d503ce 0x3c345f88ec283cf) (w 0x202440787630dd6 0xe460d389e518a2 0x18d42ea81e703ee 0x3d0478182f9040a)) (q (w 0xe420f3c6a90496 0xbe410286350baa 0x1aa41258f411e06 0x3144652877083ef) (w 0xb6c35482f9040a 0x18d42ea81f913ca 0x3d0412581ef1e06 0x3b0a0fcc04503ee)))))) (q (q (q (q (q (w 0x314440786eb1a42 0x9b40f382db13ca 0x18d42ea804503f2 0x92c7a08f0305f2) (w 0x15a432841e78d52 0x7dc0f3899f1bca 0x79e31a824b03de 0x371a0f7c44514b5)) (q (w 0x158471341f78386 0x318c2898bdd08b6 0x29f40a9852f198a 0x320c25e890e83f3) (w 0x2bc76688491006 0x81475284af0a2a 0x28f435485ff105a 0x3c22d845707b2))) (q (q (w 0xf667508afa8723 0x7ac1c8808307be 0x1b3c16d85c50b86 0x316c1848d5503f2) (w 0x7e60f385d50d36 0x32c2ae852f0afd 0x316c1848d550baa 0xe440fb81f88723)) (q (w 0x11cc36741f983ce 0x17240f683ff08e2 0xdcc0ae447187a6 0x2fcc0b786a90a1e) (w 0x43425484af10e2 0x1bac343416f80f6 0xbe4404880f0ec6 0x362c5628ede8903)))) (q (q (q (w 0x1aa417c84811372 0x5bc1f886850bfe 0x36aa1f8c69b0d9e 0x4341f8852f0ac2) (w 0x6fc0f583cf00f6 0x7bc2e285c3034e 0x7e40fb8471001e 0xb6c6aa85d50d36)) (q (w 0x7de0f38c5b0612 0x205c3ac82ab1b4d 0xfd40fa81851de2 0x8140e1825d1d42) (w 0x31142b0855d1926 0x2cdc354854308b6 0x2bc66284370a26 0x29f40a9852f0d92))) (q (q (w 0x316c18482db1aaa 0x7dc0f385d50d36 0x1bac1558ec283f3 0x81440b881d0eb2) (w 0x1aa40fa81851c2a 0x12a425683f5015e 0xb6c6aa850f04bb 0x1b3c33a83090c56)) (q (w 0x79c0fb869b18b6 0x2a9c03243cf8baa 0xebc1fa801b0a66 0xfc600a8e01086e) (w 0x202440780d11e29 0x14542538ecd015a 0x1ec0b7810d04ba 0x171c1e786a907e2))))) (q (q (q (q (w 0xc2431582db1aaa 0xeac22286750ca2 0x316c0fc86cf0ce6 0x17540f381f70d36) (w 0x7b42e083fe815b 0x7e43678673015a 0x7dc2ea869b18b6 0x12b46628daa815b)) (q (w 0x1aa42408ecc821b 0x4360d3810d0a2a 0x8145638bf71dbd 0x150c5a586a905f2) (w 0x308a086c1a7021a 0xe4408685c707b2 0x7e4367864f015a 0x316c18482db1aaa))) (q (q (w 0x18ac0f385d50d36 0x152449140ad83ee 0xbcc483410d924e 0x17220b7c3b511b2) (w 0xcfc5d941ed8ca2 0x2bc42441f79002 0x365414580f114fa 0xb6c18583091afe)) (q (w 0x79c59b80ad0d42 0x2a0c5aa898083f3 0x2cdc5008ec1187a 0x2ebc0b98a4884bb) (w 0x225c56d898102e7 0x27f459b8ec1187a 0x202c4018b2716da 0x12a428a86af1012)))) (q (q (q (w 0x33c59b825d1b52 0x7e42ef805d02a6 0x7e605681e70c46 0x18f412ec4d911cd) (w 0x284c18c4391815a 0xc244d089291d6a 0x1b0c3508db905b6 0x7e42ed839112ca)) (q (w 0xc6605686070c7a 0x24a418581331b71 0x1b24057800b0d46 0x223c18c897714fa) (w 0x79c31e8853118a 0xc660fc85db015a 0x25da1c8c82703f1 0x124428c43b58f5e))) (q (q (w 0x1b4402a82430a8e 0x1e043c2873d0dfa 0x7be2e981ee80ab 0x296a1e7c15b0a69) (w 0x4ca1ecc3d517d2 0x2f521f8cab519ba 0x26121fac223067e 0x2a9469244378d4e)) (q (w 0x64c5754445927e 0x64c1fa44718516 0x12242ca84708903 0x4641c589ae88e3) (w 0xaba25ec5070a0a 0xa2c240450f9982 0x36c531448185ca 0xa5c3b18b27058e))))))) (q (q (q (q (q (q (w 0x216c1e58817052a 0x3b8463240db8b26 0x112c0b389c08797 0x1b9c53183830702) (w 0x2c6c59386eb1976 0xb943598809101e 0x1672225c5930362 0x15d471a45198a2e)) (q (w 0x1abc24b85a48a67 0x35c447d44978d1a 0xd7c491454791ee 0xd5c508457f8a9e) (w 0xd7c23f895c8b3b 0x233448c88eb125a 0x241a23fc859112a 0x3bec46e463586be))) (q (q (w 0x1af45f38eb28d0f 0x1dc667f83848dcf 0x1e0617380c11cf5 0x1e1646f8d4911c5) (w 0x44a074c01501d1 0x5c0894015802a 0x38e071807a802f 0x1ea085c10b00f5)) (q (w 0x31c03d4107820e 0x31e5e080dc80f7 0x2b3a06ec2f31ab1 0xb7461c41138526) (w 0x10f62c9843c8f5f 0xf2a400c28b1471 0xaf478b43cb85ba 0x195e17e8656900b)))) (q (q (q (w 0x2e7a25ec0210979 0x1e62228c47d08a2 0x342201cc039020e 0x3404371410787aa) (w 0x228c16447999156 0x200c3b189fd134a 0x386c75248719012 0x225e522855d0a5e)) (q (w 0x169c2d2818d073d 0x1cc40dc49af93b2 0x13043d386bc9373 0xa1449f49c18a86) (w 0x28f61b086be9473 0xd8c2ac4a5b8c76 0x2a0e2f38e128ab3 0x128e49b85430945))) (q (q (w 0xf541fe85850985 0xff660b89dd0ba6 0x31c22c2ca290086 0x1bf230ac6150322) (w 0x162a552c44d0492 0x114e23e808308a6 0x397a23ec6c90d45 0x139449889391ba6)) (q (w 0x236c499893b09d2 0x20242a18b788b17 0x164c28a86af1b0a 0x150c5d74aa78c0e) (w 0x1ee44fe83bb0986 0x12a41cd85a50dda 0x24f44db8607154e 0x162c49d85930d4a))))) (q (q (q (q (w 0x2f6c17283148ddb 0x24ec48e81b105f2 0x270c40c8bda936f 0x34426383bb14c6) (w 0x24ec48e81b1136e 0x1d9c17c82c6954f 0x298c34f87cd05b6 0x24e41dd80d10d92)) (q (w 0x150c2a284c3098a 0x398449d81b1154e 0x2a9e48e86ed126e 0x176c0b789e51419) (w 0x2a9c4794a0d8d86 0x2a9e730858b141a 0x353438e84bd055d 0x1a44148828f0eb2))) (q (q (w 0x29b440488030c36 0x3b1c7668d9705e2 0x22b443b890916f6 0x12f60eb89390a2e) (w 0x12f41838d6b1795 0x2b1649c85451526 0x23cc567c3091759 0x377a562cac515d7)) (q (w 0x2ad43e5836306c2 0x202440b82230c36 0x23cc4038d971526 0x24245bd88db1b12) (w 0x374c527800b1262 0x24dc5538ac50d92 0x20ec45688770dda 0x24da376ce611276)))) (q (q (q (w 0x26c42908aa78d4a 0x34542ac83611332 0x202440b8223156a 0x186c3038807127a) (w 0x17646cb8a931262 0x2dec46d8d8911e6 0x293c005869b1212 0x2b1641d88ad10ee)) (q (w 0x34542ac82550e8d 0x1524404881717a2 0x353459782ae8e8f 0xbc430d87470eb2) (w 0x24245bd8ec71b2e 0x75c41d88ad10ee 0x2e2444847479526 0xc1c64e80930cfe))) (q (q (w 0x2b1436489390e8e 0x24ec2c586ed126a 0x396a33fc1d71cc2 0x24dc25e83071ad6) (w 0x24e42a48a930cfe 0x398449d8ac50d92 0x1b2457586ed126a 0x24d4730893b158a)) (q (w 0x391449a44bd8dda 0x12e44db467f8dda 0x6c45938a63096e 0x128a25bc93b123a) (w 0x24d417c8bdb10b6 0x1b242c584bd0dda 0x128e730867f1272 0x128c25cce931261)))))) (q (q (q (q (q (w 0x1bb449a84b7102e 0x2422251c8f3097a 0x1a8c46d830b0022 0x24e436484a30bb6) (w 0x20ec45688770cfe 0x247437689351cc2 0x14542f944a3897a 0x60c12c8286896f)) (q (w 0x2a2211fc20b047e 0xf542de4287830a 0x162e5bd80dc897b 0x30522abc5571441) (w 0x16f628d8937097a 0x388204bc0970946 0x38942e2862b1bea 0x38c07281cb1c16))) (q (q (w 0x3874111467f8946 0x19fc48e82f905ba 0x15745228d7301a2 0x24d468e851b126e) (w 0x20ec4568877012e 0x25e48489390946 0x128c04b85d31e6d 0x1a9456f893c812f)) (q (w 0x24fc1d2851b126e 0x355447989311a8a 0x16f425180971272 0x124c71784a31272) (w 0x16f62e980f0812f 0x19842518f271262 0x2dec3038ce48cff 0x24f47638ead1d76)))) (q (q (q (w 0x3894351c6a50736 0x3e449c8517126e 0x128c33f893f0b9a 0x25c49985150952) (w 0x12b405781328ddb 0x20ec45688770e8f 0x128c07c89090a2a 0x19fc49f80971266)) (q (w 0x114207cc6ed123a 0x12a4629814f085a 0x24f40a38aa68cff 0x3b641f2846500e2) (w 0x15d441d88ad126a 0x23cc17c8d45127e 0x128c04b80f91aaa 0x22466a285848ddb))) (q (q (w 0x373c6b98e0d192d 0x12b46a28bdb0a86 0x34c61d49b78952 0x16b43478597003a) (w 0x205c58d87630b4a 0x24dc290851f136e 0x21dc5b78c63112e 0x247447982e5115a)) (q (w 0x224446d84a90736 0x35546a286ed0a2a 0x128c04b893301f2 0x743a38908803b) (w 0x20ec4568877123a 0x7604b89330a2a 0x351449f8f3b1211 0x3e400e8f0311e6))))) (q (q (q (q (w 0x37d42fe40d38946 0x279c64b837704c2 0x20b40e5842d05a6 0x12b4183807b0766) (w 0x32742e984a918c6 0x37d4665876e84c3 0x130c26385630aca 0x2b7c49e8261072a)) (q (w 0x24fc28a84a90736 0x128c78188f31a8a 0x25c499801d01a6 0x3a742d6409781f2) (w 0x32742e984b881f3 0x24d400e80d30946 0x55c074401d812e 0x172c2c1856a812f))) (q (q (w 0x37041ed8c3f0986 0x339c16989e702ae 0x34e5278c9d060e 0x34c0d382fd1611) (w 0x3554479803f127e 0x1cdc46d87f71262 0x339c5b786af1012 0x128c18384a9003a)) (q (w 0x674105818281a7 0x3a60a98dcb0d56 0x34c03d81cb1796 0xc1c3fb84a9095e) (w 0x2ea41d940d38946 0x1fdc6aa81a10032 0xc1c15c82b70472 0x33ba0d0c4a301a6)))) (q (q (q (w 0x7454487351426 0x128c3fb8931127e 0x355447988db030a 0x8e6251830719ce) (w 0x34d46ab822f0025 0x24f45b68e8706a2 0x35d435a85951016 0x8e456e832916de)) (q (w 0x6840648d5518c6 0x1fdc49f80d30736 0x74251830719ce 0x4742338dee8027) (w 0x1bac0f28b4f070a 0x202c407873716da 0x33bc31c863b1012 0x9e401f8b6f05de))) (q (q (w 0x355417c888111e6 0x7441d88ad10ee 0x339c49f88db0026 0x34e25187f71262) (w 0x136449a877d1795 0x236c49c84a30cc2 0x68403b893e8343 0x6860698d510946)) (q (w 0x7961ae81610709 0x35d44ee868f1089 0x128c233841d1262 0x2c22117c463003a) (w 0x26c401f8999035a 0xbe42b3822f1446 0x2d3c051844103ca 0x1d8c5b686eb1a6a)))))))) (q (q (q (q (q (q (q (w 0x202c4078b1b0e6e 0x21dc5b78d251012 0x124c00e883b115a 0x9e42ba88db123a) (w 0xb6c00988f3127e 0x3514069830b1aa2 0x1ada009c4a30342 0x1eac49e8607113e)) (q (w 0x3cec763893f0b9a 0x236c179801d0946 0x3bca069c0131212 0x6860098909003a) (w 0x376462541ad901e 0x2f642a283630a0a 0x8ec49c826f04e6 0x20ec45688770d92))) (q (q (w 0xbcc00e84a30b5e 0x24fc46d80131212 0x201c498422f8e3a 0xa9c348822f182e) (w 0x3b1c68c88091006 0x1d7437581dd0342 0x34c0d381ad0e76 0x128c41d88ad10ee)) (q (w 0x23cc48488db05e6 0x12ba069c01316f6 0xabc0578a7d0d46 0x2424179875d1d8e) (w 0x24dc0098b7b11b6 0x24d2069c1ad01a6 0x4477a8b0d1892 0x21dc0698f03123a)))) (q (q (q (w 0x74251883b115a 0x4e46d80131212 0x24e400984e51265 0x34e46d84a31a8a) (w 0x1fa0d0c013090d 0x2dbc3c089090b0a 0x4c499801d0946 0x6860d088db01a6)) (q (w 0x236c009807f1265 0x32742c5890880ff 0x236c2e989331bc6 0x128c0d0891d00fe) (w 0x2dbc35788090eb2 0x4e009801d01a6 0x1c6200ec33f1a91 0xd7c01b407f8aaa))) (q (q (w 0x68659582d281a7 0x6b653886451a7d 0x25c20eec4330765 0x5a117c95b1ae2) (w 0x52055c0ab02a2 0x23a200ac0ab02a2 0x3a0c17e80ab8c0e 0x8e6303894c82a3)) (q (w 0x259a11dc60712b5 0x2a0c4bf42618c0e 0x9be303861d1192 0x15241aec60712f1) (w 0x181c30e8d7888c7 0x128e3288684890f 0x38a25cc2950b41 0x15ae1ee80e51c16))))) (q (q (q (q (w 0x3cfc071458b87b6 0x76c00945a18ca2 0x1ad629b84ac8d47 0x1bb659b8de31419) (w 0x1bb411d80c10155 0xcd4146831316fe 0x13bc05546ed8a2e 0x2cda376c6ed0472)) (q (w 0x254055471999e6 0xd944e588170ec6 0x15d4231871917ee 0x1bb417980aa812b) (w 0x1bb66f08a0c88c7 0x9842318f0f03ce 0x2cdc18985db012a 0x79e303897e812b))) (q (q (w 0x2aa04ac095194d 0x3942d0446389be 0x173c1ea8af313de 0x11cc1ff45a1966e) (w 0x98426c835c88e7 0x2ac26f8e971a8a 0x8e42d08261166e 0x1c6674b84db0b43)) (q (w 0x1d1e11d84e90155 0x1c6659b8d450e31 0x1c642d084d506b9 0xb642e084c68e33) (w 0xd7404a801306e2 0x3943d08d17141e 0x2cdc328871904c2 0x3a5c27685a0812b)))) (q (q (q (w 0xb6c59d44ed812a 0x18ac2e082d705b2 0x194438c826101ca 0x25659b80951d2e) (w 0x13b41ae85650991 0x2cdc328871904c2 0x13cc74b4095812a 0x2ac79f85cd0993)) (q (w 0x168459b84c701c6 0x2aa276c09515ea 0x1594007476f89e6 0xb442e5477d8ac6) (w 0x10946cc848685a3 0x1bac7628a250d5a 0x1ff42f78a1313fa 0x54434b87f30fe2))) (q (q (w 0x1e042e68e968f03 0xdbc2e28b370ba2 0xd5404a8241039a 0x3c0ad8b14812b) (w 0x25627683dd012a 0x1734264c4c90155 0x2cdc4e682d90b16 0x25604a84ed0b42)) (q (w 0x13b605584ef06b9 0x25407285a1141e 0x25438c8260812b 0x69635481a4812b) (w 0x2aa2c5cbd11a2d 0x118c13045a189e2 0x2cdc3b782391902 0x2541f186bf0c56)))))) (q (q (q (q (q (w 0x1c6613d838488c7 0x2545fb8e5308c5 0x1dbe03b8d1688c7 0x3a5a3c0c4e90475) (w 0x20b659b846314a6 0xc320a0c1411005 0x25435080ad00ee 0x2cdc2318e970b9a)) (q (w 0x284c55a876e908b 0x3c3c28b8629102a 0x20b4364835d108a 0x3a5c04a8bf7166e) (w 0x1aa4009409588c6 0xa2c50b82e088c7 0x79e04a81e68edf 0x9ba416c521179d))) (q (q (w 0x28040f3857d1532 0x1374055426f812a 0x176c36180ca908b 0x225e02e81528197) (w 0x76c231489f93ca 0x92c44f84ec926b 0x227e2ff8b37012a 0x13b24dbc3071c31)) (q (w 0x13b659b8a4f0d92 0x2540558e190f01 0x13b4422826107ca 0x130c1ca8f208f03) (w 0x11dc219814e93bb 0x18ac5a24a1780c2 0x81c256826b0a2a 0x81e032807904fa)))) (q (q (q (w 0x2bc111871101ed 0x19c036836302c2 0x45429c8487095a 0x1aac1df8241040e) (w 0xb3c741800f007e 0x39416685430ac6 0x277434f800b01a2 0x285c1d983b90e0a)) (q (w 0xbcc277835d0d92 0x2a6430d8b370156 0x227c0f380951402 0x211413083e50f02) (w 0x1b62768d17067e 0x155406a83151515 0xf8c32386451af2 0x186c303861d00b2))) (q (q (w 0x2ac173889f1e1e 0x2fdc0f38e830362 0x3c44261411580da 0x12b42548a750e0a) (w 0x9f604a8515040f 0xf8c166cd6d0d65 0xb9c08a834302ca 0x1d1c13e8bf70156)) (q (w 0xf94422826100da 0xf8c65286b2822b 0x1b0c08a43b997ee 0x9f455a4115966e) (w 0x1dbc349823b1012 0xcfc05580951402 0x13b65fb8d170516 0x120c11d827d0771))))) (q (q (q (q (w 0x345c19f828b09da 0x2fdc05582e7022a 0x98444f8f0f00da 0x2aa036c3e5108a) (w 0xd8c6cc41158602 0x16dc12985b28477 0x1b603684c884fb 0x2c52264c1150d2d)) (q (w 0x149c5a344ed8aca 0x4ec38c47478686 0x356c4d884870e9a 0x2cdc33089910bde) (w 0x1ff43758a990c36 0x13243f889fd1b1a 0x5946b7471983ce 0x2ac02780470686))) (q (q (w 0x6b438c8363090e 0x186c59b86610afa 0x1fe44e180951402 0x27f46c687fd0dd6) (w 0x75c0f384c90fe2 0x34346a085ee8e33 0x13243f889fd03ce 0x45608a87188edf)) (q (w 0x3c3c3b7835b0349 0x284c1a186b30a42 0x2d7a0d2c4c90fe6 0x4ec35f83850c56) (w 0x6940d6826f06c6 0x28042ff811502a2 0x270c3f981e7012a 0x1bac3f889fd0ff2)))) (q (q (q (w 0xd7423c84c90ffa 0x1b411c8b370b42 0x1fc211826e822b 0x45400181ad1e1e) (w 0x1fc450989c313fa 0x280426487f30ff2 0xe34a81e7012a 0x19c034806b090d)) (q (w 0x290411c41158c36 0xc74b8b3700da 0x121c64e858a82a3 0x95417687bf115e) (w 0x1ecc3d88a1313fa 0x3a5c2ec80950c36 0x1b411c8b370006 0x1efc4d341a583ce))) (q (q (w 0x27f444988c908de 0x18f4323864517da 0x2ad45a281a51006 0x1aa478785170a8a) (w 0x1b241ae81db0026 0x186c33081511bc6 0x327468b833f03ce 0x2cdc0018e970bb2)) (q (w 0xbb20d2c06d0472 0xa2c4eb83b90aee 0xb9c1f18095067e 0x136413081a517ee) (w 0x2cdc0a886c906ba 0xe0a137c0031d2e 0xee635685770936 0x2bb444988c90895))))))) (q (q (q (q (q (q (w 0x108e0f38a990c36 0x11bc40d854d0e45 0x191c32287431af2 0x2cdc33088931026) (w 0x1e5c03681e7012a 0x2a6430d81151362 0xb1c4f6846c812b 0x343440b8763164e)) (q (w 0x108c1148343012a 0x28a474181b10772 0x1364130826f1a2e 0x544364835d02d2) (w 0x6945fb83e305ce 0x1b411c81e7166e 0x1b605580031d2e 0x25647a8d971215))) (q (q (w 0x247c34f86c91e31 0x3b4a055c8d9090a 0x1b444d7838b157a 0x1d2c3a682470e7a) (w 0x6345ec8831070e 0x1f4c37585a51bae 0x203c58d8759135a 0x12c44d088091016)) (q (w 0x45619f859502d2 0x241c08a89e5124d 0x1b40eb85db0616 0x20dc454892b0cc2) (w 0x2ac16d88d910e6 0x169425b86ae822b 0xe240a8ca431426 0x176448f8e4902d3)))) (q (q (q (w 0x24a42ca88d913ca 0x301449141a59a8a 0x54440a87c702e6 0x69449380771252) (w 0x1b40558115061a 0x297a055c92b0b2a 0x36245c641158baa 0xc4c48c88ef1d8e)) (q (w 0x36ca0d2c80f0dd6 0x362a0f3c911097a 0x69648c8611034a 0xe6c3538adf122d) (w 0x241a11cc9090952 0x91e16f88d705d6 0x243c130c4dd1215 0x1374473426f91ae))) (q (q (w 0xd7638183e085bf 0x52e2c7814b0989 0x23a2134c2691d61 0x1a9c59b438789ba) (w 0xd7c65289a08773 0x86c0d243e38516 0x112e35389708847 0x314c2628c670b11)) (q (w 0xdcc0e486aa88db 0x6141aa8e2c8393 0x8340e98b3704d6 0x16fc14481c90d4e) (w 0x3c60685d50b76 0x158c2b284c107c2 0x225c03d846d0a86 0x14dc2168435095a))))) (q (q (q (q (w 0xe6c66b839500c6 0x1ec10480e88393 0x74e6e583db0b7e 0x3b041738f1d196d) (w 0x21c2fe420d9b2a 0x7c4106865d0076 0x67c00c801303aa 0x17946ce83e11c86)) (q (w 0x20c040837503a6 0x372c34c80451b9e 0x314c262801501a2 0xee0a985370822) (w 0x2f140e081bd07ad 0xdbc07441d595d2 0x16fc00781d300f6 0x7542f28d7307b6))) (q (q (w 0x372c00a803b09da 0x12bc0a984a9098a 0x11434c81c91bfe 0x21c4726403b98a6) (w 0x35946af8d8a8393 0x111449641d38392 0x74c0e48dc483ab 0x1aac11f85ff03aa)) (q (w 0xdd4104801305f2 0xac4159807b1b9e 0xecc0688015095e 0x160c29b8dcb098a) (w 0x327462985150a5e 0x347450186a105b6 0x10b45fa8cac802b 0x12b41d982b300f6)))) (q (q (q (w 0x34741ee80150952 0x12b200ac03b0d42 0x31e20e4c4a914ea 0x4c17c8293197e) (w 0x54440a41d39b2a 0x2cdc5008a9703ab 0x74c3538c9d1b2a 0xb6c00a81c90a2a)) (q (w 0x5601d8c9d0d42 0x66c03283ad01c5 0x37a412d81f1033e 0x9a42e5403b8382) (w 0xec2f281cd1a0a 0x12b46e68307193a 0x15942c18dff001e 0x5426184c70ac6))) (q (q (w 0x12ba00acc53008a 0xee6e687030766 0x72626184c70aca 0x1ec1598ed701d1) (w 0x335c1ed85bf095e 0x14dc6e585e50392 0x1a7c33f8a4f0616 0x69200ac0150d36)) (q (w 0x175418640e9917e 0x1a7c34d80151c32 0x836211801283a7 0x64c155828b17c5) (w 0x8fc11c8918847f 0x1ee43e189fd0eba 0x33d448142398cfa 0xc4c3538b370472)))))) (q (q (q (q (q (w 0x8f41db8cd68473 0x3a20e9c69b03a6 0x44628a81110c22 0x4c0888e9f0951) (w 0x3c26082d906de 0x36fc1ee85bf085e 0x74c18484ed0bca 0x1a6c00a8cfd015e)) (q (w 0x1142088c69f05b6 0x12b46df85911c1e 0x231c46141d38952 0x234c4e0407980f2) (w 0x12bc1cd8ccb0caa 0x17940e9853900f2 0x1a7c00a8309059e 0x158c00784c70d36))) (q (q (w 0x74e08884c30aca 0x74c0e48dcd0d69 0x44426184c70aca 0x2cdc07480128223) (w 0x3be432a8e05064e 0x2bc6c485e51996 0x29341c040e9998a 0xcac1ad82f30552)) (q (w 0x3674009826d051a 0x2cc40e081f11afe 0x11434c80e90baa 0x3cec47f40e9815e) (w 0x1a9c74541d38746 0xcfc57081d3130a 0x1a8467083091afe 0xecc00c81a301d2)))) (q (q (q (w 0x17c098800f1b9a 0x1e42b1856500c2 0xe6c08884c3098e 0x6600a84ad0952) (w 0xb5c16c8699079d 0x8e202fc563139a 0x12b405784a90736 0x150c507805f041a)) (q (w 0x245a02fcd89098a 0x17c08840798d4e 0x1844638bf30e0a 0xe5425680150766) (w 0x362a02fc4a90032 0x368c77840e99426 0x215404383270026 0x3afc0e18b3703ea))) (q (q (w 0x37ac02f85d51e06 0x13143828a0f0a86 0x3c4c1a988c717e6 0xe541d9806100c6) (w 0x12a42568cc50032 0x12ba00cc015008a 0x1314261833119f6 0x642c185370a72)) (q (w 0x23aa00cc0150222 0x112435f405f89ca 0xc5431440618c6a 0x17448986351222) (w 0x3442f286790d92 0x386438286a10d3e 0x235c48584dd121e 0x1edc18689150362))))) (q (q (q (q (w 0x2462043c90711de 0x44635085d91546 0x241c48a830d010e 0x444477408791de) (w 0x3cb448a830d120e 0x21e043890d11ae 0x44646b87f704c1 0x3c2a098c7f71e5d)) (q (w 0x242c33081310032 0x2462098c90f0fee 0x44446b813119ce 0x242a043c30d010e) (w 0x13c448984bd09e6 0x243c043891b11ae 0x137c48d41119222 0x446043811111ae))) (q (q (w 0x1d9c3fe808911dd 0x18a2098c0871236 0x2f320d1c8ef0892 0x244c279890b07aa) (w 0x10c46b89070346 0x44608880871236 0xf5451f802b0b95 0x69c2f485c48057)) (q (w 0xac485803f1612 0x1ce44fe86c10a86 0x18ac04487f90fe2 0x241c3db863500c2) (w 0x2464477813111ae 0xae043891b0222 0xac01fc4df121d 0xae043891b11ae)))) (q (q (q (w 0x16da030c1b11615 0xd7c160868f1772 0x26a403080d10362 0x1863fc89c30fe2) (w 0x27f403085431515 0x39e448d803f0fe2 0x245448388d70f6e 0x23bc043891b0056)) (q (w 0x18e42a98a468057 0x1862eb8a5e807f 0xffc16786730b91 0x2fe2043c9ef07aa) (w 0x25a2088c0c50002 0x2602098c01909ba 0x240c1848f030f0e 0x12bc05782af0326))) (q (q (w 0x2c6c3ac85a50736 0xbcc0368ac91012 0x68e4c2859511d6 0x1fc37e8d3307dd) (w 0x8361d28b8a8387 0x1c0a11cc33505c1 0x8f626184c70aca 0x214c4948eb50901)) (q (w 0x15c211fc88f118a 0x174c7604261860e 0x9b6277897a84d7 0xa26142846b0c49) (w 0xaae4a384ef11c5 0x18bc475826d129d 0xa244bc426d84d6 0x26144a6890112e2))))))))) (q (q (q (q (q (q (q (q (w 0x2cdc2ea826b04da 0xfb44a6426d9d82 0x103407d850a8513 0x1c1c4cc879313b2) (w 0x215c449807f1af2 0xac62cb868d1192 0x1484159c07f1af1 0x16942d681910562)) (q (w 0x1c745a784670512 0x200c58d8b6d13fa 0x26144a688091016 0xbf40b086708513) (w 0xd8c2ac80e7103a 0x147c00c8d7912ce 0x1abc19d822f0a42 0x9e431c863b0512))) (q (q (w 0x2cdc4c2890112e2 0x9ac2ea862f045f 0x2572144cec104da 0x253c4758d710262) (w 0x3ec05886fa8263 0x1b641a1852102ca 0x6441ce87010de2 0x2b4c03f81c30312)) (q (w 0x2c6c4fe8d7b1716 0x4c44048803101a 0x240c4b986430c82 0x216446688eb129e) (w 0x165459b8289112a 0x9b413585d5045e 0x13bc63e40b19d82 0x261427780e68263)))) (q (q (q (w 0x2532117c26b129a 0x225c58b88e909d2 0x188c135822f12f2 0x13a458b422f8162) (w 0x253c4758623112e 0x2c4117862f04d6 0x14542548e8484db 0x26fc405826d0d5e)) (q (w 0x2c4311805d166e 0x4c202ec22f0c5e 0x2e2c1d2895d112e 0x18bc475894f00ba) (w 0x8bc3118b3704d6 0x35c092405d8162 0x247c238890a8163 0x253447a8945046e))) (q (q (w 0x25c206bc94f128e 0x1a6a092c9730c5e 0x4c62ba86cf00ba 0x35e2117c33f1d35) (w 0x18643c880a302c2 0x118a11bc6630c2e 0x9ae53e80af117e 0x9b61b181611bf1)) (q (w 0x63c00282030455 0xd7c1ad87a9071e 0x1cc4cc82770e8a 0x9b42908d7904e2) (w 0x8dc13581250a3e 0x203c3ac86eb109a 0x1b5c19f822f1012 0x215c44986390c76))))) (q (q (q (q (w 0x1a8416d80e71192 0x174317813112f2 0x2e1428f89e2831f 0xe0405181e51af2) (w 0x1aa45c2420384ee 0x185c28f86b112e2 0x215c159852c8457 0xd0c74d422f9192)) (q (w 0x8dc5c3822e846f 0x1dcc50989fd0456 0x240413c82030eea 0xc1c185892b1dca) (w 0x39c31c863b031e 0x4c435082db0926 0xe12098c05d0c5e 0x1bac58482c701de))) (q (q (w 0x3be40787370ec6 0x69c59b86af1012 0xb6c073862b0b8a 0xc1c4958ee50262) (w 0x1a84185890104f2 0x63e02e8ec10c5e 0x80e0c78f3b0dad 0x2194115c0eb1bf1)) (q (w 0x80c3d4835f0266 0x1b5c1a6880f0dd6 0x1a8416d8131031e 0x232442b889300ba) (w 0x24aa098c62f01ce 0x215c44981331e06 0x3b0448080c11192 0x4c458b80e70c5e)))) (q (q (q (w 0x26620c7c6d71e76 0x9e43bb822d03ca 0x16144b3420385fa 0x36b4274854f129a) (w 0x1aa430b8529024a 0x28c13b80131af2 0xbf413c81e51176 0x39c0988b171dca)) (q (w 0x63c495863b0c72 0x118a0f2cec10c5e 0x155406a8971196e 0x8b45c38d78845b) (w 0x27f46cd8d271dda 0x7943ba87731426 0x24ac77282030ec6 0x215c44986390c76))) (q (q (w 0xbf40988b171192 0x63c64e862f01ce 0x355448040e780ba 0x18bc760818f01ce) (w 0xa7c0d1830c81cf 0x39c02e86a1067e 0xf8c3978e328263 0x2f43ac865f0372)) (q (w 0x4cc11183cb12d2 0xc244968ecb0022 0x174350813103ae 0x216444a8ec10b5e) (w 0xcfc4c28643119a 0x4c607388eb05e6 0x4c19788711591 0x1b5c64e892d130a)))))) (q (q (q (q (q (w 0x3b0402e80e70262 0x37c25f418f8d52 0x205c3b187a5058e 0x494244854f10b6) (w 0x23ac31580d9031e 0x24b476086a105b6 0x1b5c02e8c9d1d96 0x6206fc0e70262)) (q (w 0x1b3c06f89691122 0x17409886d70d36 0x381a02ec0e71d82 0x23ac760858509d2) (w 0x37e073805d162e 0x25a402e84d3162d 0x37e07388eb01be 0x3740c98f031205))) (q (q (w 0x4946a488090eb2 0x1b9419f893f0d52 0x216444a8ec108fe 0x23ac06f86d7119a) (w 0x17602e8b1701ce 0x252206fc1dd095d 0x134c47140e79cda 0x4c60038504824b)) (q (w 0x63e1af859f1ce5 0x68e04280810ae5 0xea0f2c6a70025 0xee26184c702b2) (w 0xa3c3ac850f1a99 0x29b4404861d0522 0xbc419f8ab51b2e 0x2f4c4a9422d8326)))) (q (q (q (w 0x8de2bf8e8c845f 0x23ac4968af112d1 0x9c65478d7084d7 0xa264ae8b6312b5) (w 0x35d4252809d13b1 0x10641d0840c8563 0x4fc4cc87530562 0x1af436082550c72)) (q (w 0x200c4fe88090f3e 0xace28386110d5e 0xb3e68188030e3a 0xe8c3088e110d5d) (w 0xcc61d1876a862b 0x1e2c1aa83b905dd 0x4c1838a6f0fc6 0x3b9c158434d9da2))) (q (q (w 0x1041d384170b62 0x18ec37e89990f2a 0x2db438e8aff169e 0x202440588030f3e) (w 0x15542a98611062a 0x25bc42988c5111e 0xf941d18e1111fe 0xac6646824b0aea)) (q (w 0xdce0b283430599 0xa7630d8aaf0539 0x1824323836113d5 0x3b2c35d834c875b) (w 0xeb437e86f106e6 0x154c28d8ba1053a 0x164c17e854f0aaa 0x23ac4b989811526))))) (q (q (q (q (w 0x225442c88cd1206 0x323412585430562 0x4c6c284368563 0x1a9c02e434d99be) (w 0x146c66f8013069a 0xd36646824b12e6 0x223c30882cf0629 0x38444b78853118a)) (q (w 0x323431786331dce 0x20545098314859f 0xac41a682cf0d7a 0x2a02158c24b191a) (w 0x4c2f088151426 0x2bfc2a342cf8d52 0x20645098b6d0c22 0x8dc35f4315902a))) (q (q (w 0xb3c18a834d8d7a 0xac42c285d3193a 0x24840388ccc859f 0x210c47b895312aa) (w 0x1a9c5ed4315916a 0x496092854f076f 0xd7c6b880ef0405 0x2584491861104f2)) (q (w 0x22e444188f911c2 0x212c53040ef908e 0x2db43088d710a8e 0x49440a88191426) (w 0x17140d3888101de 0x32742ba83e5062a 0x18ac15885850ba6 0xb3c31c863b00ba)))) (q (q (q (w 0x263c167805d0d4a 0x3492077c2b10b0a 0x13946ce41258ffe 0x1b3c60b8c8d019e) (w 0x18c40ff40ef81de 0x1b641c58a590bf2 0x165437c86f50e8a 0xac614c87e68407)) (q (w 0x2d1a167c32f168d 0x13ac44e43158a42 0xfbe78188a887c3 0x92c17b82391142) (w 0xa34154889d0926 0x30444e4239866a 0x22f41f088d10472 0x284c59e87570a36))) (q (q (w 0xf8666d86b28473 0xffe11c8d071169 0x164c206c4ff0e91 0x311c3a083248833) (w 0x1d2435288bd09fe 0x1acc56480030b46 0x208c38f8a131156 0x124156818d10c2)) (q (w 0xcd414683ff015e 0x11f456740038eae 0xaa43d782db1152 0x22842ed84ad015e) (w 0xa3455a85150fde 0x2343ab8a13066a 0x8e445a800311a2 0xc4d188cc8007))))))) (q (q (q (q (q (q (w 0x268c47540039426 0x1d5c66e82a905e6 0x284c55a828d066a 0x257455988ea8473) (w 0x1d5c19a82391346 0x1e1211cca13051a 0x2acc3528a13066a 0x1d5c19a828d0926)) (q (w 0x28343fb83de87ff 0x1b2460381eb166a 0x109c12c86810506 0xb8c22b80630422) (w 0x31542fe86a50732 0xc4c2e6864b0f56 0x1bc40ba848c83d7 0x27c44f08c9b10a2))) (q (q (w 0x1d5c19a86a105b6 0x1b8c1468cc30006 0x29ec08d89a1084a 0x284c55a871f06b6) (w 0x2b3c5f388170ec6 0x284c55a8c03038e 0x1bb20e3c2390bb6 0x27940e342118bb6)) (q (w 0x8e418985db0422 0x1dfc20c8e3c838f 0x1d5c146829f0626 0x1b40f58a7b038e) (w 0xd6c37181fd0472 0x2ad44d085ff0e3e 0xb6c5db41c79426 0x176c108c6a1095a)))) (q (q (q (w 0x145411c8757066a 0x966509828d156a 0x20bc29685751e49 0xc4c0e384f504b2) (w 0x10946618003053e 0x1d5c3f78a7b0236 0x1c7c1ad806d07fe 0xa345098ab51342)) (q (w 0x164c2068954838f 0x7ac0e389590496 0x7f411c806d07fe 0x2ad42ff86e314f6) (w 0x284c14689a106b6 0x1bc08241c78e3e 0x8e622d83ce83d7 0x96644c885d1335))) (q (q (w 0x872141c1bb0dc5 0x4fc3718a7b03d6 0x126405d8749020a 0x1acc455871f051a) (w 0x146c50983c9066a 0x1c343a28111064a 0xf9c36f86f90e36 0xc38f828d07d6)) (q (w 0x48445584250042 0xab450983350d66 0x1b42f58757066a 0x4461468a131156) (w 0x2cc44c81fb160d 0xc3a4811105f6 0x10940108541038e 0x284c35981211156))))) (q (q (q (q (w 0x1d5c1468335055a 0x1c341f586de8223 0x1acc45584250006 0x3120f5ca13066a) (w 0x126405081eb01ea 0x48401085410222 0xcd41568a130d66 0xa0a050c757051a)) (q (w 0x294082806f027e 0x1c7c1468ac9064a 0x1be43a286df0e36 0x1acc21280030046) (w 0x284c4558227066a 0x168c3a484ff0142 0x1b8c53d81750236 0x28438f828d06b6))) (q (q (w 0x284c45583350d66 0x29636781ce8143 0x1a941c84105818e 0x6141948e3a8223) (w 0x1ee440185a70d62 0x1946e58a3a827f 0xd0c30d86f8839f 0x1be20f5c6b30d5e)) (q (w 0x7ae0f585210a3e 0xb5a0fdc07b0959 0x227210ec5cb1bea 0x3c444cf422789be) (w 0x227427988b113de 0xa0e15e82271172 0xd9434b8cab168d 0x22b43528293117a)))) (q (q (q (w 0x28b460f42ad8d4e 0xca415643c98d2e 0x31d40c282830576 0x2272141c1d71366) (w 0x173c45882ad89e6 0xf7e0728df4879f 0xf9e1ea85cb098e 0x17a41f382271171)) (q (w 0xa0c0d388a9079e 0x1a5c3fc873903c6 0x75c047808b0d2a 0x1cdc3ef83668507) (w 0x23442e688cd1366 0x22a21b3c1d70506 0x614194835f15ba 0x1bac63a86b1070a))) (q (q (w 0x1f743f287371426 0xd9c308866f0fbe 0xa0c46885cd119a 0xa0e047808d0122) (w 0x362c1b3c6a71159 0x184433787dd1426 0x23c04885cd119a 0xc0e181889c879f)) (q (w 0xa0e14183cf11a2 0x78c1e7c1a70f55 0x78a1f3c7f90e72 0x1cdc5b6866d1146) (w 0x23c04587770ef2 0x27d463a43ff8506 0x104462a440d8d2e 0x192c35285fd0852)))))) (q (q (q (q (q (w 0x106614187aa8823 0x64c047808b03bd 0x1cd4001836683bf 0x229420c81a703be) (w 0x18445c187de8007 0x19bc4528003119a 0x24400188cd0c22 0xcbc1b34003811e)) (q (w 0x23341ff81df983e 0xd9e1418a911a8a 0x22b41ffc6a91179 0x1f745098a81050a) (w 0x1dc46686110cde 0x23c04883671182 0xf9c04440038006 0x234417f808b0506))) (q (q (w 0x2332141c08f0006 0x1fe45b68283063a 0x234404780910112 0xca41e440038006) (w 0x3444f740898576 0x1fec389889d01ee 0x22e415688b10d2e 0x23404480af044e)) (q (w 0x19aa044c3030116 0x17404780910c02 0x11c0338d790cc2 0x124035804b00d2) (w 0x22a415f81e2844f 0x307c4c8832915ba 0x22c04682fd01ee 0x1f7c39b8711011e)))) (q (q (q (w 0x233411387e50dd6 0x2bc44e800300ee 0x2332141c08911a2 0x1de45b68077044e) (w 0xaec16d8329183e 0x22446882830572 0x1e7460f40898006 0x35e4303833f05e2)) (q (w 0x12c034804700ce 0x224452804900d6 0x2b9433440898006 0x1734466805d0c02) (w 0x61404780911522 0xc6bc85950112 0x12c034804700ce 0x35ea048c04900d6))) (q (q (w 0x35e463a87351486 0x12c034804700ce 0x614048804900d6 0x1032001c0030112) (w 0x234404481850606 0xf6c11e40038006 0x1ddc39b89b28113 0xa7c178833f183e)) (q (w 0x3dc44e409183ae 0x279c15c80d1015e 0x69c0d888a9060e 0x23463a81e3030a) (w 0xc550808f0116 0x12403580470096 0x1c44452806700d2 0x89e04887770e6e))))) (q (q (q (q (w 0xc9c3548129002d 0x7441fc8bf304be 0x1f43c58a1b02fe 0xd7c454401795ba) (w 0xcbc1aa88ad002e 0x89c60f89910652 0x244452800303ae 0x24417e889c8123)) (q (w 0x4a619f8c1e8123 0x7a4464820f0305 0xf440728a4901c6 0x131445883bb079a) (w 0x10340c284f30986 0x291c2a181a71386 0x1ce40f181b11152 0x24446886970ff2))) (q (q (w 0xc550808f0116 0x12403580470096 0x22e444e806700d2 0x227404888d109be) (w 0x18f40ef88c8811f 0x1a5c3fe86eb011e 0xc550809111a2 0x12403580470096)) (q (w 0x2344181806700d2 0xc0444e40038122 0xae409a82b6811f 0x1c4407b80af095a) (w 0x1e8c06889910eee 0x2cc46f481c106aa 0x22e42768dbd001e 0x137c46088b51162)))) (q (q (q (w 0x227427884eb09e6 0xc14047808b011a 0xf5a045c0031142 0x1a5a004c1c10012) (w 0x1bac0944091811e 0x229404780910ffa 0x28b44c8408b8116 0x22c454808f05d2)) (q (w 0x22e04588a906be 0x145429182111169 0xcfc3bb82cd0eb2 0xa2c1af82dd0252) (w 0x3c0c50188a9114a 0x22c46885d5011a 0x2002047c0031142 0x1a9c464409185ba))) (q (q (w 0xf8c09488050c06 0xa2c6a2816f119a 0x3c0c50188a9114a 0x23442ea808f1182) (w 0x23e00188a10116 0x27f4456885b07fd 0x37e43ba8773038e 0x2344046835f05ba)) (q (w 0xfbc04788b90116 0xc450808b11a2 0x23450188a4811b 0x228404588d10baa) (w 0xe8c466408d8006 0x22c34f88d0811f 0x2a84364808e81ef 0x1ac023804b011a)))))))) (q (q (q (q (q (w 0x234403380690092 0x22845d680f70116 0x11e04588d10006 0x2acc05783e11169) (w 0x1dd43ac8a130552 0xb6c19f81290eee 0xc24454828b113a 0x2344023830b114a)) (q (w 0xe00188a10116 0x11e6bf8a291879 0x3642024ce411225 0xa54344404b838a) (w 0x1a626f886680cf 0x21ac66482f710cd 0x22e26c886680d7 0x222a046c3a31129))) (q (q (w 0x1a444c408b8116 0x1514354888680d3 0x20645b586bd0026 0xcc01a85b91386) (w 0x24c64e408f8b26 0xb242a1888710e6 0x1a9c43b8be715de 0x1f344e187671032)) (q (w 0x298c2d780330062 0x222c047863d1126 0x21bc1d188950d92 0x21ca047c033006a) (w 0x784453886b159e 0x298c3e6873b0ece 0x1b24019802f006a 0x219a046c08d011e)))) (q (q (q (w 0x219a047c8990602 0x23c517409389e6 0xd644c8033006a 0x13c4433408d811a) (w 0xc41758b0a811f 0x3de43387670066 0x21ac07b8a4f10e5 0x21bc2be87cd011a)) (q (w 0x2344378825006a 0x23434f40f7806a 0xc24428408d806a 0x1d9c01a808d05b6) (w 0x1ac07b857d0f9a 0x15f43e6873b01ee 0x2f9439940358b26 0x21f44398b0906be))) (q (q (w 0xc479d886f193a 0x21ba035c033005e 0x3c0c6aa887315ce 0x23601a888f0062) (w 0x21ec43f84e910cd 0x1ac43785d3002a 0x1844046886b1e76 0xd444786c9112a)) (q (w 0x1ae277888a802b 0x21ea00ac867002a 0xd4447801503de 0x294c00c806a802b) (w 0x305c43d84e910fe 0x219c01a888f002a 0x1ae584886a802b 0x5444184dd10cd))))) (q (q (q (q (w 0x374c79d889481ef 0x4a607b887b10d6 0x21bc09484d91115 0x220c6f18c9d10ce) (w 0x3dc43d85d3002a 0x14b2094c035111e 0x356c21282a9093e 0xcfc048854f023e)) (q (w 0x2ad44d0828b05ba 0x200c018881f17fe 0xd7c44187550ee6 0x1ac44a40918006) (w 0x21bc6a28a291102 0xcc01785750122 0x223c07b887b002a 0x4a44398733006a))) (q (q (w 0xbe00a88830116 0x5600a808b1105 0x21bc64e8b0b10e5 0x1844046886b1e76) (w 0x1fdc6a282db112a 0x21ec2e980330062 0x26a401a888f01ee 0x281a00ac015005e)) (q (w 0x3c1c447402f8ca2 0x137c44c406b806a 0x1ac4338883002a 0x1ac049887a80d7) (w 0x21ea035c0151132 0x54034408b89e6 0x54047889880d3 0x7343d38a46811b)))) (q (q (q (w 0x267c6de8543001e 0x223c00a889907aa 0x219c04584ed006a 0x1a4441808d1116) (w 0x2264035886b05fe 0x22643af8035802a 0xd7c6504069802a 0x21cc019803100d2)) (q (w 0x5600a8899006a 0xaca018c5631ae5 0x200c4fe871d15f2 0x120c3088d030d5e) (w 0xce00180150a36 0x24ba01ac155064d 0x1a64a08983099e 0x2ff2035ccc71281))) (w 0x25c169408b9b96 0x173c083408d85ae 0x17f421582e2811f 0x123))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,17),(3,30830375736082308503060484),(4,68010010277526237934272670),(5,1153058409979240617),(6,968378385838825631),(7,13825851550),(8,26296165957170817820311556),(9,16711630906),(10,7),(11,616563659809356745633504338088),(12,9187559536327413899464),(13,8560068465856640999560),(14,208913316880437),(15,145140366901257),(19,210470662604424519479910858758),(20,486439340982312980),(21,100067639099444),(22,1085498367583641769),(23,8892375605648637223070),(24,127008694264015),(25,508958441046974468),(26,8228103644170304176287),(27,126941675450854216084537348),(28,7158160948402228273300),(29,7933059330579346538678),(30,487301464823420983661580900075798882467844),(31,544997683426353208),(32,12396644407632502292552),(33,1376393),(34,1638537),(35,9187559539073104805940),(36,1008923976355536948),(37,1044962119425368233),(41,229260523905131),(42,2121217031292210508619400947748094243642788652831612125188),(43,1067474619869798548),(44,60480052191273),(45,508967238280658985),(46,136905305702511),(47,131948912320597),(48,1071983718397567145),(50,13691617436),(51,14647012062340782800900),(52,74961887156150509528399954),(53,1116994974384062515),(54,1917037),(56,7768442681664898050875803968864260),(57,14942214005766452543494),(58,60479314051132),(59,136905372786869),(60,102816417660980),(61,959373385405841557),(62,1121499673590669460),(63,25636331551),(67,5213176025363635754041924124074120),(68,1040455223410712758),(69,1013427027637084332),(70,963871487609323683),(71,1085494518890553545),(72,8781713157805254959274),(74,900818892795773000),(76,208914390720603),(80,27984879669),(81,1441182670305599513),(82,9187559539626552500393),(83,136354945728693),(84,15786103801519406409080031750452805638),(85,9187564044874709123126),(86,1121524965579645097),(88,1072084487135599528868707557401),(91,1711499812279844956),(95,130869614557032126341136409),(98,10182981046451145187346),(99,1121528813870284981),(101,616566985609860894360715313321),(102,116559172567189),(103,131956832206944),(105,126941675419329018692943876),(107,4868357726709139735996823921557576),(109,17115656360425031417788349211924889604),(110,1387155418031357977),(111,995412629060599956),(112,968380583385489559),(113,968380584794800279),(115,123159665246280),(116,27985281083),(119,9187559529179648532648),(120,136905305686240),(124,107603585271028051312738372),(130,9187519003380810162345),(131,1044962122244219081),(132,93700237423229859704143944),(133,873801142920011931),(134,1008923976489754678),(136,136904298946729),(137,11437373171306854801433),(138,1121527164602605737),(139,237708063293524586463538315270),(142,1441185969377509405),(146,1080966177364885596),(147,1319067),(149,195720250826793),(150,72543851211623300177567893),(151,1153045214564843678),(152,470967745382299402327263496606319045132292),(153,2029380549884491382788),(156,136347495374903),(157,25635856415),(159,15201238612561030381666),(160,209463475396663),(161,59379936624695),(163,1720475120797704279),(164,11806195461140892614685),(165,9445746397715669581983),(166,100616455331999),(167,1153045214430625948),(168,229262469464162),(169,123709756711108),(175,767553957222304602344709472260),(180,7933059277796546502754),(181,10625756950164884652056),(182,10805821596),(183,12215287865),(185,1720571884666183783),(188,1342104577746755623),(190,131952670515240),(192,819750801170038951),(199,508967238213492789),(203,10773132750418941878306),(204,1878057675569782834),(208,1044962119492493478),(209,122610177982639),(210,1080962877890191412),(212,170427993628707),(214,1720571877149917263),(219,10846928735012546469922),(220,10847144907794660253730),(221,1342130966160039973),(225,117582129751930192332455942),(227,229264884981813),(228,68010010412653470423761078),(231,1013427027637010588),(233,126455112409141),(234,210570771791970),(237,123157383282747),(238,121509458256066),(242,16712032314),(243,571996308160109676049000472628),(245,14943574117593869582340),(246,8892375605648435757214),(247,136904701567177),(251,8855473083357686644789),(252,1121528264315855017),(253,990909029030469794),(257,270890882529158414176164976298085683268927740102885380),(258,102266796671027),(259,8486493184036211065014),(260,7010605020657361379482),(262,1603340848153141321),(266,8892380105951139299488),(269,131952670105653),(270,71032915189935411398230174),(271,1441185969377484837),(272,11216124833512066236456),(273,126939498708031920593223684),(277,96716353217666191829688341),(278,27808430036342322954813444),(279,981902380738797652),(283,981902378725531711),(284,127558852796607),(285,1720550983542964255),(287,1035927976698880041),(289,1342104578082299938),(290,1914091971288031279),(291,100067638190121),(293,136904634491092),(296,210030746722351),(298,25636356143),(299,1878054926387961875),(300,5030334710891531416292169246457872),(302,126450683093079),(304,1121496924676776039),(305,127558852403371),(306,16644751572),(307,8855491125252242129094),(308,131405465510039),(309,11438062307270449823803),(310,1441182670641160217),(311,117661167419444),(312,210563725221973),(314,1053968770064572488),(315,1441214007326736429),(317,11216124826914795126824),(318,1612345298024710191),(322,208914793373787),(323,10921215647701876940825),(324,8855491114247931002964),(334,53882244472909),(341,119860189995098),(344,1860040527677186083),(354,11437233557519181594646),(358,414365254605537312),(359,66526627979320),(360,8781690619464139595927),(367,126450683011145),(368,11363577188362450542617),(369,8781713157804114108586),(374,1720503715952509022),(375,60480388038718),(380,12483739711),(394,544985586717884445),(396,9187532511428026949739),(402,6369414459848786694579663816376346),(408,1035947775424864351),(409,12765570287955625025562),(411,1049465171914481850),(413,3113005),(422,1720494918785745006),(423,8634112170970813104212),(425,13758865588),(430,69520835587228884977041559),(438,14094708618988599263263),(441,414365254336880665),(442,14429970591),(451,128649974702153),(452,228712847859815),(455,534975057619179537808024170889405196713988),(456,1121524965176991913),(457,129660910084843282132140099),(459,6288071919930440816244659912687672),(463,7971157823259966379557825250639876),(465,925799),(468,1459212463790161989),(469,8560329698827103183043),(470,6912598057),(472,14362935417),(473,112163609419970),(474,1053968771675185248),(475,210022492979294),(476,16107659373),(478,229255422951492),(479,463924643997802569),(482,1612349146651091011),(483,1612345298024849487),(485,18740379584586532303978500),(487,1085496718383702055),(492,574474001627504401696860594226),(495,8818602140153620652183),(497,968333297271103541),(500,1008908583192756275),(501,25501802541),(504,114855811424092289503379460),(505,227056735150159),(506,153521491788441830482801377284),(509,1121528263644618921),(510,9187559539625948684424),(520,72846488553457669969060010),(521,11437990234283248975959),(527,38094489911156171706324259306025926593078125182980),(528,486421748863377444),(536,633898146676441619514552549552),(539,131953945608298),(542,13578415989046484197455),(543,1657386792527847503),(545,69786193976666011504801958245710217220),(549,119859317653594),(551,136351522422845),(553,633897843965317318498810658965),(555,127558852665547),(556,1044962120969011358),(557,127558852796623),(558,8855491125252241866918),(560,14362935381),(562,62129588125737),(564,1657386792662081613),(569,8892375592454497812616),(573,1121528263644471477),(575,1080980471016751216),(576,18740379584588181571420164),(587,1711563578718986323),(593,72846488539946319787458718),(600,7181082669),(604,1878059873988960291),(605,25502163021),(606,1040455223679312073),(613,72846340961485183151268008),(619,15034138745),(625,16644833492),(627,1080980472224227440),(630,123709488029855),(648,9150639029328660070468),(652,60480388079707),(662,1947341606001797778061369811271684),(664,131955758268528),(665,1080981565830078559),(666,1044962120968954014),(669,99517682000020),(670,1008927827197264045),(671,59380138205239),(683,210014304919631),(684,25636298783),(685,11806461176817845182512),(687,25703571516),(691,1441185969377484841),(693,596757225156455086381635920023),(694,1441184869865873447),(700,1873598612337680487),(710,1720507014756220990),(718,3579078210305095295001),(734,1121528264114569417),(752,210019204644974),(753,4169378538558220312617),(755,27985240141),(759,207262103044125),(761,14765695045),(765,195719647174733),(770,1657386792662163497),(777,115465402717925824784883744),(778,13134590733973237112873),(783,1117024657037189227),(784,132507057873052),(785,16108069098),(787,52178243255081260602010120081843200026),(788,210013231210551),(794,100067638239284),(795,1711491016186134620),(799,13208350698567593484326),(806,29621708094313620784070660),(808,132507192058014),(809,131407411994782),(811,3568225412492302653364547103683238041672007684),(812,1032474335071835034255357952004),(813,1040424983753687203),(829,59380809392187),(830,13135135721761327120452),(833,136905372401833),(835,123158724780056),(837,441404446032224311),(841,231453774987314),(846,1153058409375260853),(849,1121519465001287848),(860,14462675240287337824262),(865,136905372377257),(867,4058725100662133604402),(872,14351864145614343290884),(873,1603340847549161545),(874,14499438098204019703812),(876,14647012050793696116740),(877,3434429106416349445111423792840035259767635972),(878,14942159955973048942596),(879,14794631044877875544068),(880,7707555838470048453009705858547716),(882,25691850621316092909371396),(883,1720507014487425118),(884,3514709),(885,3547457),(888,14315015698961427202052),(889,968391031296278676),(890,14610163604140780027908),(891,136353803739161),(892,14942204997467551956996),(894,14351918195407746891782),(895,123156577083445),(896,14610172612439680614406),(899,15089787958356128956422),(900,3219733),(901,3252501),(903,136355146301539),(906,3186971),(907,3219739),(910,3383643),(911,3416379),(912,3416411),(915,579416390875153676116215636027),(916,3252517),(917,14315177848892333588552),(918,2760997),(919,3252519),(923,3449129),(924,3481897),(926,3186987),(927,3219755),(931,66526963499037),(939,3416373),(940,3449141),(941,107603253436809653315608630),(942,3547445),(945,3449143),(946,436899745349697561),(948,3383611),(949,1035947775424774239),(952,792349635411341904005961285680),(957,98959737905176),(958,123710025162926),(961,3219781),(964,1720477324317278260),(966,3187019),(967,11437990232084091502614),(972,486422848576331818),(973,66528037535800),(975,3449173),(976,1121528813870047413),(978,3449175),(981,1085496718383702182),(982,100061262979126),(986,3514721),(987,98967321255991),(989,544994935116832809),(990,231460418977890),(991,25636380703),(994,210014103625815),(996,120960574890179),(997,210013633863759),(999,3383659),(1000,3416427),(1001,3481963),(1002,109963377287222),(1003,7748157799204035661956604951134214),(1005,11363640238757300838436),(1008,128656686538949),(1011,227055728476210),(1012,1603340847884378153),(1013,3800299527601094262825),(1014,11806186455591039664169),(1015,169328750534697),(1018,140754200436905),(1019,136904701452472),(1026,11843778071499756724274),(1027,1042367577930015173592267931652),(1032,8377598313280522735265044985069572),(1033,8634112146776724946999),(1040,414363605069635620),(1043,136905372737705),(1044,32644797429120939409686569),(1046,208913316618269),(1048,792373507637275007030577659936),(1050,128649974784087),(1052,486422848643465264),(1054,199019188805706),(1055,6491123774565774360724352868352029),(1056,508967238280585257),(1060,486419549638770708),(1062,11363464596172608577555),(1069,210012828524606),(1071,3984938123268387938354),(1073,855785096552456355),(1076,16644833494),(1078,3137899),(1082,1008926177594278084),(1084,8043600130649214345269),(1088,12215189561),(1090,1720477324317409332),(1092,69823399142077063520346248),(1094,16644833480),(1096,9187519003930767466677),(1099,1062977620265361621),(1101,8634112172070324731990),(1111,210013633912911),(1113,3468267142023332929561),(1115,423371354013081625),(1117,1441214007125401641),(1119,486421199107563540),(1125,6247665526216056093914274134720536),(1127,107603253139523694431625269),(1178,1121519467215880360),(1221,131955757547605),(1222,1414162722144469018),(1225,508966138702020670),(1226,3121509),(1227,1071983718397690025),(1228,14462598659850004201478),(1230,2089281327771555914135819929124868),(1231,127008492937417),(1232,25502253109),(1233,25502294069),(1234,210014103363639),(1236,3383607),(1237,1720491618371223636),(1239,65305546098163960627262069445190795268),(1240,14499483139698522718212),(1242,1603410125640269892),(1243,616563660731806546457364209847),(1244,14905428604010761609250),(1245,93695551328666912121307177),(1246,93694961032856553415655449),(1247,3481957),(1248,14094352926437996282007),(1249,3481959),(1250,13245154092179591176217),(1251,1008905279020638229),(1252,3088741),(1253,210013029621815),(1254,8523364145387386757278),(1255,60480320667690),(1256,60480320782389),(1257,199018987479114),(1258,1630365194897940522),(1259,14130485216627453763609),(1260,1769969080590188548),(1261,195720318345252),(1263,3383655),(1266,136905372795105),(1267,1121496924677259414),(1268,1040449724912836771),(1271,127008023060630),(1273,131953609990198),(1275,195719982514212),(1276,11275280441),(1277,544996034964029478),(1278,3383679),(1279,25300811838),(1280,15705358435),(1282,132506654728361),(1284,8744594461086480408740),(1285,210013231210558),(1286,75264524570045224486092969),(1288,3579078211954564071449),(1289,3416445),(1290,120960574922947),(1291,1153054010859167941),(1292,25502122043),(1293,1121500773102297238),(1294,62129588387888),(1295,16644735176),(1298,25636233278),(1299,122608365781166),(1300,136902688022697),(1301,8121098293),(1304,12215083159),(1305,25703686200),(1306,66526762221624),(1307,3449209),(1308,14020606462190919835706),(1310,25636487215),(1311,1040453574143320214),(1312,140754200436937),(1313,3416421),(1314,123709756727446),(1315,66527836225592),(1317,25636249679),(1319,140754199961781),(1320,1720433887635169342),(1322,1873531533873578016),(1323,1121523862779363496),(1324,1630365194897940554),(1325,25636511791),(1326,210013231177790),(1329,196819494158374),(1330,1612349146651091017),(1331,508967238213476393),(1332,3121461),(1333,23891599365),(1334,3394471156330082484260),(1337,25502294108),(1338,69521167628622212755800213),(1339,23892639749),(1340,123157785550906),(1342,123709756711060),(1343,195717969240100),(1344,25502294075),(1345,567654465922281764120907733180201348153348),(1346,53332488708155),(1347,7158165462447820128407),(1349,25636356151),(1350,210013231177783),(1353,6912581673),(1354,27918278712),(1355,1720507014756220983),(1357,1720428389808431159),(1358,1085495069049020623),(1359,4371425195095786384578469203107781320043003910),(1362,117572131562575955409108998),(1364,1085495069048692899),(1365,70126220762173494508462216),(1366,1153045214430625941),(1368,824258248953856148),(1369,11363577188362316300313),(1370,25502122037),(1371,25502244956),(1372,9150512907099087233144),(1373,1441184320042999840),(1375,981894676439842841),(1376,58830784872510),(1377,1711494314721067100),(1379,4058562950183015301158),(1380,25502244924),(1381,13208332681418425950249),(1382,1396148323769294870),(1383,136904231542953),(1384,123159665082420),(1385,195719647043657),(1386,1711484969543696437),(1387,196819762864166),(1388,4169450602749328056368),(1389,13577312605488510935113),(1391,62129588174889),(1393,9187460434592535363656),(1395,59377319321622),(1399,210013231210555),(1400,1396163717200535577),(1401,1044962120432017571),(1402,1071983718196240547),(1403,1080992561550032952),(1404,210014305083486),(1406,8892393620597372223599),(1407,1657386792662171689),(1408,3800470670434516787241),(1409,1396163716932059161),(1410,11363865416539444756521),(1414,50581226299414),(1415,11363464596172608708628),(1416,1860104847563882551),(1417,15533194430343963000885),(1419,1080992567657357396),(1420,1612349146650828835),(1421,3449189),(1422,202317723713581),(1423,58830785069094),(1424,210014305050718),(1425,1153058409979232436),(1426,1603340847884443689),(1427,3449191),(1428,1720503707428962328),(1430,170986541858910),(1432,842274297670394025),(1433,17833685219866764329926660),(1434,123159933780061),(1436,126450683093077),(1438,208913383776309),(1439,8560329704325131124887),(1440,918837140670292132),(1441,126458870415445),(1442,60479448514620),(1443,66526627987512),(1444,66527701991480),(1445,25569378398),(1446,60480388055132),(1447,1657386792527724585),(1448,62129789435952),(1449,195720318345284),(1451,968387181864665239),(1452,209464347910182),(1453,28186476604),(1454,11806753976772442464308),(1456,1153058409979224233),(1457,62129588387932),(1458,842274297536159913),(1459,10182981076687983411221),(1460,1603343596931948585),(1461,25636487227),(1462,3481969),(1464,1396148323836420134),(1465,100066832883765),(1466,14899929159),(1467,1071984270166532259),(1470,1396172513293557801),(1471,3394471156330082484244),(1472,202317723713616),(1474,128655343566909),(1477,195720318378052),(1479,770029837485410358727807205380),(1480,1040435979809480854),(1481,1414163272303042586),(1482,1085494516138827945),(1483,209464213651524),(1484,508967238280642608),(1485,13355951675504417628234),(1486,119861130461267),(1489,1153058407294886057),(1490,25502916716),(1491,136902688047273),(1493,208919692279832),(1494,136904231551145),(1495,210013902397534),(1496,486421199107579942),(1497,59379936641084),(1498,208914457829467),(1501,486442642000461874),(1502,767592345487607844760214749240),(1503,131956428710000),(1505,8634085132879434408032),(1507,6288116494234482923782149209735209),(1508,210013230948383),(1512,208913719271453),(1515,837769594369982520),(1516,11806353090426855399449),(1517,210019204644958),(1519,126458870571110),(1520,126455917600820),(1523,25636356155),(1525,13577884594527024054296),(1526,12986944728738600452121),(1527,1720477324451495960),(1533,1441184320110125104),(1536,11437260581316170539046),(1537,123159933796447),(1539,1085496718316200105),(1540,3858156880637391879129872562009310750438457350),(1541,170980971003954),(1543,15034138709),(1544,15034138836),(1545,1878054926186668085),(1547,140754200355017),(1548,15121510078609214046209153087049875460),(1549,27918057531),(1550,98962556772404),(1552,1582216135013560243774555336785924),(1554,131957033492677),(1555,1441214007125385257),(1556,67707741942652379801043030),(1557,3579060197556121673753),(1558,1008926177526276180),(1559,126458065264742),(1560,963870382325669942),(1561,6004321182253668927820097734909960),(1562,108207494895616089901555752),(1563,8560329704875088339145),(1566,131956832010312),(1568,117659824463924),(1569,126458199482470),(1570,1080995317913739438),(1571,14647124667723489001476),(1572,14429184023),(1573,562165081495519316631958159016609311752198),(1574,116561655111764),(1575,119853277724757),(1576,1711496516295360698),(1577,123709353795741),(1578,1085496718383702214),(1579,1085496718316462281),(1580,98962556756020),(1581,136904701313193),(1582,14765694997),(1583,50581226299412),(1584,8302034753246813479063),(1588,756652569845366807),(1590,14463967762934093062150),(1591,128657222557782),(1593,8043739782374401204373),(1595,544997684500004920),(1596,15348659377334850609202),(1597,14499523693536048365572),(1599,1071983719337238694),(1600,1085498367583903945),(1601,128654940856372),(1602,210014305083454),(1603,209463542431794),(1604,1724175665335251888982071854546948),(1605,120960574906568),(1606,131956832108628),(1607,231451157504041),(1608,1117021365884354671),(1609,1044962122109862046),(1610,3121463),(1612,15348659377335051943991),(1614,136904768413877),(1615,23958749244),(1616,11437526295343385591830),(1617,113945427872699460832247812),(1618,14057387292175181996082),(1620,1711499812279287916),(1623,25501851693),(1624,6369374840931900075437192479227932),(1625,25703448635),(1626,15034122440),(1627,1396148323836420118),(1628,1040432131384615062),(1629,195719982325801),(1630,2213875031462952386601),(1634,12080865429),(1637,1071983718196240559),(1638,210012828524599),(1639,1053954476615459010),(1640,11806353090426788290585),(1641,1441205211032363033),(1642,16644751560),(1643,128106796474565),(1644,231454110531634),(1647,6308986939),(1648,1044962121573056710),(1649,208913719320605),(1651,136905372786872),(1652,107603032030833776471711840),(1653,1603343596932210761),(1654,210014304690223),(1656,196270409736286),(1657,136905372393641),(1659,23891640325),(1660,1720503715951943774),(1666,1040435979876753583),(1669,7748118180286484955518932774682630),(1670,210013902397502),(1671,8892375602350102446216),(1672,1541591888941272553707278082113540),(1673,1396146674501828646),(1676,11363446580123690835993),(1677,14094708618988599263279),(1678,1044962122244219075),(1679,131955757621360),(1680,1441185969377550384),(1681,8634112164373743337544),(1682,208923316928604),(1684,1058473471284469929),(1685,1724912745834782745),(1686,1116994970223231068),(1687,409875400551284789),(1688,100062068383798),(1689,14352066847730554765318),(1691,199019188805674),(1692,7248527419),(1693,968378385771577503),(1694,27807323231697900381716484),(1696,128650981490745),(1697,59377587773466),(1698,136905372786913),(1699,210012828319775),(1700,208913316880444),(1701,1053968770869878868),(1702,15532464787827211018276),(1703,13135135732752416677924),(1704,136901614280841),(1705,12214804537),(1706,136904701288617),(1707,1067465274222354596),(1709,1441211808303480877),(1710,65894353330324026350731316),(1712,15348659377334783483954),(1713,1004412131129745566),(1714,102266795696182),(1715,107605761446326966176481300),(1716,176475576115241),(1717,136904231690424),(1720,208914457780309),(1721,127008492937423),(1722,62128984391748),(1723,208914457780301),(1725,23891632164),(1726,11806195463340117188633),(1727,131956831846452),(1728,9150431837357589463204),(1729,954864288220348567),(1730,60480320946268),(1731,1071984270166646959),(1732,12080971833),(1733,25502253115),(1735,1711570176124502061),(1737,98961751351348),(1738,131956831862838),(1739,7248191529),(1741,25502064669),(1742,16108011544),(1743,1612410726818603111),(1744,1387139475247112212),(1746,7382859835),(1748,131956832125014),(1750,59379936886839),(1751,1008908583193346100),(1752,228705801035831),(1754,98964167368756),(1755,88255385108873683681992741),(1756,1053968768722395188),(1757,122060220784841),(1758,123709488226505),(1759,10805821589),(1760,117660831694999),(1761,963880284776161431),(1763,1121527164602491046),(1764,210563859537958),(1765,123709890928812),(1767,999917326991343765),(1768,486442090029842457),(1769,136905372737737),(1770,8486511180289757937703),(1771,1387141674135920659),(1772,17780270328602092265278209970992627716),(1773,1058459173606678686),(1774,66527701729336),(1777,136902688039081),(1779,229255422943323),(1780,855784546662473897),(1781,8523364145386782736542),(1782,13355938164705535516714),(1784,1040435979809628329),(1785,1008859098928046103),(1787,1071983719337189542),(1788,1441185969377550368),(1789,1080956276928471095),(1790,4058770143806306730046),(1793,62129588224062),(1796,75264192600716090231300265),(1797,8892375605648972603550),(1803,1947341606001797800579367948124164),(1804,8486470664937690136756),(1807,767595366769121160316886384678),(1809,126456320278591),(1812,140754200109225),(1813,195724143591492),(1816,1117015867252473951),(1818,1080987070233444447),(1819,1035951073959657567),(1820,126458871218278),(1822,11364230279586041364582),(1823,136905305620664),(1824,963869282814124084),(1827,136351656124469),(1828,963870380714803225),(1829,109957673050136),(1831,13893099706),(1832,14094393464880950100040),(1834,1049460773398061253),(1835,963870382325415961),(1836,963880283634671670),(1838,102265185853589),(1840,131956831895610),(1841,1008916274136932377),(1842,436900844861202457),(1843,117660227412026),(1844,116560715784250),(1845,1080973869248602137),(1847,14094393462683537686590),(1848,210012828524603),(1850,14362091593),(1851,1724937488067649577),(1852,25234423929),(1854,126455112409128),(1855,117659019255848),(1856,15385080012813586153514),(1860,131956429471856),(1861,1080966177231274096),(1862,119858981978175),(1863,11806353090426855424029),(1864,136355549855864),(1866,8781690621113876734121),(1867,136355146301549),(1868,1720503715952541790),(1869,208923317321788),(1873,11806970172644703666282),(1875,116561655029844),(1876,14094276341596508635188),(1877,1053944574970290237),(1879,1049456374747553989),(1882,126456051843135),(1883,119859250413631),(1884,15385665550039678566474),(1886,108207125960685133325140041),(1891,12483723325),(1892,1008908583326974015),(1895,1008923970047123481),(1896,7382728763),(1898,119860995186712),(1899,842268249215500451),(1901,74960263815616339657555988),(1902,8523323606392395554974),(1905,127008559980710),(1906,128655075131455),(1908,1720507014756221022),(1909,1053968767917088808),(1910,1720503712730660958),(1911,136351656640575),(1912,1720507014755827806),(1915,954862088324022309),(1918,131956025909338),(1919,131956832157786),(1920,109962437763112),(1921,136904701305001),(1922,15532667449810442690601),(1924,8486502191234996043973),(1927,128657491075162),(1933,123158725574710),(1935,117661167435830),(1937,981877084119556136),(1940,963869281203159065),(1941,117659824365620),(1944,1080990367828582425),(1945,116560312827965),(1946,131948912222281),(1948,116561655840826),(1949,7583735849),(1950,1080990367828680789),(1951,1071984270166909123)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2473765 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24e48a823f11fd 0x243c47c8d3d1245 0x25e0018015108e 0x3de40b8b2714c9) (w 0x1bc2094c0031339 0xc4d841358006 0x60e00186f482ff 0x1b7a0e0c0030df1)) (q (w 0xc03941d18006 0xc3834073802a 0x5437e41df802a 0xc38041e18006) (w 0xc4cc41e3802a 0x5436841e9802a 0x84600a86d8841f 0x1b72113c0150da9))) (q (q (w 0xc296423d802a 0xc00a8c20847f 0xab600a89d88507 0x1c2159c01518f5) (w 0xc40340718006 0x5435c42b9802a 0x540018026857f 0xb2600a8c6c804f)) (q (w 0x3022169c015188d 0xe3a174c0150006 0x312a17bc003002a 0x328a181c0150006) (w 0x34ca18ec003002a 0x88a1b3c0150006 0x3062111c003002a 0x1f5a1c7c0150006)))) (q (q (q (w 0x1b821e4c003002a 0x2a7a1e8c003002a 0x110a1ebc0150006 0x20421f0c0150006) (w 0xc37243e7802a 0xc0af43ef802a 0x54326415f802a 0xc59943f98006)) (q (w 0x5436d43ff802a 0x10660018b8e881b 0x45a211c0031a21 0x4208bc0150006) (w 0x1962008c003002a 0x195a213c003002a 0x4ca214c0150006 0x3222099c0150006))) (q (q (w 0xda215c0150006 0xf201bc003002a 0x107a01ec003002a 0xe7a20fc0150006) (w 0x2a21cfc003002a 0xfc2054c0150006 0x36a1f8c0150006 0x541fa40db8006)) (q (w 0xc1e543f58006 0x5424043cb802a 0x54541442f8006 0x5455244358006) (w 0x544d744438006 0x546ec44458006 0xc02a44498006 0x541164055802a))))) (q (q (q (q (w 0xc0e1422d8006 0xc68541c3802a 0xc70b4451802a 0x5400180d288c7) (w 0xc00a820281a7 0x96600182588407 0x19a001c00303d5 0xcc44b94015802a)) (q (w 0x243a033cda90a9e 0x36a0f5c8470266 0x1374471835f075a 0x2b2c3e38a4314d6) (w 0x164c0d888810782 0xcc60f0813481b7 0x3a3a235c20f0269 0x183409a433d867a))) (q (q (w 0x187c4c3446d8c1e 0x11c603686ae88df 0x89423ec123047d 0x214c31e88568903) (w 0x11be02e846e890b 0x361c00744878d4a 0xf5a246ca9d0ca2 0x105c21d84ef02fe)) (q (w 0x3643c743d797da 0x105e4728963124e 0x2b0221dcc1d121d 0x18c29e449986aa) (w 0x12be2b78f088937 0xea25bc32f1979 0x293a01dc43319ae 0x56c6b144338d92)))) (q (q (q (w 0x13144f38a1b098e 0x132626c8e4a82b7 0x7a2267c6a51255 0x193c59f44ff8f06) (w 0x32044cf89ef0b9e 0x143e22181348a17 0x6da175c2eb1375 0xfc20dbc1e30e5e)) (q (w 0x29cc4b943f1994a 0x3c0c3648efe8a5b 0x25b409989251746 0x30427484e5128e) (w 0x28a44a345399096 0x372435f453d89d2 0x14e429e89108a83 0xe8c62d896e8a73))) (q (q (w 0x14e629c88e28a7b 0x1b0c185853d12e5 0x4cc1158ae68a7b 0x3c0c17989251d1a) (w 0x238c296880f0dd6 0x212c3088efd12de 0x14b64b9853d1222 0x238c5ec8acf1d19)) (q (w 0xcfc55a880f0dd6 0x244429686c912da 0x151e3fa852d8a7a 0x2afa2b8c52d0d35) (w 0x15ce29688e31c52 0x29944928e8d1389 0x1a7c4b086330612 0x25bc2b9896d0032)))))) (q (q (q (q (q (w 0x151c4b985710baa 0x14b4714894711c6 0x14e44aa853d1222 0x2c0c1e084188a5b) (w 0x644b7828b12c2 0x176c2ea89251222 0x1a6c4a383090616 0x10664258e290d3e)) (q (w 0x275c06a8a5b08a1 0x3a3419f887915ce 0x35547818911124a 0x25cc30883a312de) (w 0x10664b684190d92 0x2bc56781331249 0x14b428a884b095a 0x1062228c4190aea))) (q (q (w 0x24441858ae309de 0x1ef4254441988a2 0x106620c88e288a3 0x106620c853912a9) (w 0xaaa296c63903d1 0xe8c4b786cf182e 0x2492155c5750cc2 0x23ec31e826100b2)) (q (w 0x25bc22582618832 0x112e155897300ee 0x24443538f0f1b2d 0x112e20c88fb0896) (w 0x153429285270661 0xbf429cc7650a96 0x212c7328a93075a 0x112c009841911f6)))) (q (q (q (w 0xaac4b9807712de 0x112c00981db11c6 0x2682155c5750832 0x23ec09589bf1016) (w 0x112e78789710832 0x249423e82570405 0x1abc18381890bf6 0x284c3e880531af6)) (q (w 0x1f741a083431636 0x2b7c57f8b510fbe 0x35144b9805d04f2 0x23ec425826112de) (w 0xc4c155896d0832 0x24444b885951e1e 0x251a101c6a70896 0x35146e9896f01b6))) (q (q (w 0xaac4b6841911f6 0x20e206dc961124a 0x251a130c61104f2 0xcbc130444b89d2) (w 0x106447d8eb705fa 0x14f647182030026 0x25b44718dd30895 0x112e29e89730556)) (q (w 0x81c1dd85370391 0x10cc49280db1602 0x25bc2c9844b12aa 0x80c00988fb1a8a) (w 0x106429e89731ba6 0xfd206dc2ab12da 0x24440c9828d05e2 0x23ec4258eb701b6))))) (q (q (q (q (w 0x36e10180130832 0x11a433380550751 0x1563168b9b1bda 0x2bc2d4839b15a9) (w 0x72619f82af0fb6 0x1d42101c3d308e5 0x27242d642ab8382 0x23a21e9c1850d2e)) (q (w 0x347c63b896709be 0x324a20cc4a90736 0x112e4cf83d50ad2 0x11a64a48ebd12ed) (w 0x9841728a4f0219 0x175471a88fd03b6 0x300c19b835b0b9a 0x11ce2a18013065e))) (q (q (w 0x11cc29ec6a91805 0x1734354833688e7 0x2b622a3cc030a86 0x174c47c894504f2) (w 0x14f400983370baa 0x14cc2a48c030a86 0x11cc2a385330c22 0x14ce308853288e7)) (q (w 0x14ce299861112f5 0x151e4bc854912cd 0x152e2a386a51805 0x369211ec23d1371) (w 0x17429e80130a66 0x23e2299c54b0bd6 0x1a4a2a6c8fd0a92 0x362c6a188090a06)))) (q (q (q (w 0x390469588e08ae3 0x205c3b184170a92 0x1afa2a4c10d06be 0x2d842f585490632) (w 0x14f4009835b0a66 0x14f6299800b1806 0x1a74024806d1b2d 0x14f42a685eb08e6)) (q (w 0x14f414f893488e7 0x38dc73b8d0c8a93 0xd7c2a4804900ee 0x43429e854d0a66) (w 0x11ce2a58c0308e6 0x176c55586750229 0x157c68641158612 0x151c08a85339c6e))) (q (q (w 0xcbc3528de3008a 0x1b3c354801306b6 0x1bfc024411588e6 0x4c23986cf0f42) (w 0xcbc29981150d52 0x126354801306b6 0x12602486a50a8d 0x1ddc352863d1d45)) (q (w 0x6c45be8ac70ec6 0xb940ed80771c6e 0xd6c23986cf0a9a 0x4c024810d0526) (w 0xc646d240498d52 0x4c352854700da 0x12660180490d52 0x4362da8b1d1b6d))))))) (q (q (q (q (q (q (w 0x60208ac73f03d1 0x12f4125418184be 0xc660f7801884bf 0x11ce52581e10e55) (w 0x7a225ecf030495 0x20f2299c07f04aa 0x14063e787e70a02 0x10b6556842d08a5)) (q (w 0x4ca229c4931969 0x249c427829f138e 0xd7c60582ea8a7b 0x23f44bb88e5124e) (w 0x36c24186a10616 0x14f448980c70496 0xbae24984530bb2 0x31c4bb86a71785))) (q (q (w 0x14f4489830b0926 0x4c22985d90d42 0xbae49382eb0526 0x1d6429ec19301b9) (w 0x239406d801d1012 0x23f435083071226 0x114c2ec82eb159e 0x151e0f7824a85d7)) (q (w 0x114c2498c0f05d6 0x114e2de845285d7 0xbae17580cf05d6 0x148c55a81411a61) (w 0xbac5148c588283 0x1244e58c308a93 0xbac2a481c7102a 0x15142a38c4e8a97)))) (q (q (q (w 0x71c40a854b17b6 0x152417584930026 0x15240a082ea8a8f 0x5062a386a901b6) (w 0x31c04bc4cd012d 0x25a266c4930a46 0x124c29184cd01de 0x25e0f7814105d6)) (q (w 0x205450986a708e1 0x34c417541418a46 0x151e353806c899b 0x133434580130a7e) (w 0x36c2a284830b26 0xbac04b84930496 0x25e17580971672 0x2b0a266c4090029))) (q (q (w 0x205c189831b19b2 0xc6e40a8a130d66 0x151466f81410025 0x31c69241418a46) (w 0x1acc12586a91d8e 0x50406d45498926 0x148c40a8a130a92 0x1384314891e8283)) (q (w 0x1384175454b8282 0x23d4082890a8a9b 0xa4c63c82e505ba 0x4c125891f128a) (w 0x29742a686a905f2 0x1aa42a482f91426 0x148c0a0854b189e 0x25e04b82eb0926))))) (q (q (q (q (w 0x41602e8b4b08e1 0x27604e81190205 0x2da0a0c4e50d0d 0xbac29184710d4e) (w 0x15145908b42816f 0x124c12580db00be 0x2dc40189fd05d6 0x17c2de814080bf)) (q (w 0x179464e405f85d6 0x2e9c79e40b781de 0x17c1838453016e 0x17e04b82eb0926) (w 0x31c00984bd03b5 0x25c249824b0d52 0xcfc62c40b780be 0x5062a28523168a))) (q (q (w 0x20545098ab518b1 0x316417544538a46 0x89c02681028a93 0x7a4148828f0e2e) (w 0x17c420484071776 0xc0c03685050a0e 0x2ad440186a70e3a 0x114c12a807f0a92)) (q (w 0x17c33085af0282 0x151466f80130906 0xbac29180b701b6 0x27f459488e6809b) (w 0x2ad427288030d4e 0x36c2a28cdf0026 0x1341758523016e 0x2372026c2eb18b2)))) (q (q (q (w 0xc1c27084e51ad6 0x13604b82eb009a 0x129202fcf0511a9 0x3ba04bc0250042) (w 0x240a05bca291ba6 0x1d640e988eb0a7a 0x146c6bf8ab51012 0x13405b86a901b6)) (q (w 0x41a0a0c1ef0926 0xb846ce42eb8bbe 0x3582181cde31b2a 0xc0a229c28b06be) (w 0x2ad419f88090eb2 0x146c0a082eb1afe 0x13405b86a901b6 0x2de0268dd30926))) (q (q (w 0x23e202fc05f11d5 0x17c26980dd0326 0x2ad419f88090eb2 0x37651480ee80bf) (w 0x3be4878f3b11f1 0x3bc2a786a70209 0x50635480db0a36 0x5046c4805f1231)) (q (w 0x37435480db0a36 0x13424980b71ba6 0x367478188d880bf 0x5062a784d31516) (w 0x238478182e11245 0x50619f81411b52 0x35fc78186111ab9 0x36a170c98b0926)))))) (q (q (q (q (q (w 0x1d644fe82e10282 0x262c53988091006 0x1aa406d851b00be 0x13405b8dd301ba) (w 0x86c009405f8926 0x21641f788ea816f 0xfbc26988468283 0x289408b8df885c3)) (q (w 0x5bc46c8ced1a86 0x3674781861106b6 0x1dd4026857505c2 0x2dc0a081c7102a) (w 0x124c06e805f0026 0x69c5b88906822f 0x36c47785c5097a 0x18ac2a7876304c2))) (q (q (w 0x369469c880905b6 0x1844540835b0d42 0x35fc48c890f0ba6 0x17c0098ec7022e) (w 0x241a08bc49301ba 0xd6c0b7820518f2 0x4c0d28d7f1e06 0x17c7638d491426)) (q (w 0x45c12f80db01ba 0x2fba0a0c04d0926 0x267c78185431566 0x1d641818013051a) (w 0x352440189fd1012 0x97c06d80dd1d8e 0x5040268493022e 0x4c0a0821b00be)))) (q (q (q (w 0x17e0268dd300be 0x30462f84d31245 0xd7c69740dd8a36 0x310406e88e111b2) (w 0x45e3648b2281bb 0x50631581a71b8d 0x69602f8d931215 0x37450984530fa9)) (q (w 0x37602f80db1346 0x236430880c11091 0x26940a0821a8183 0x1d8440a80c10582) (w 0x4c10282f9038e 0x5bc06e824b0d52 0x45c0d2849308fe 0x351412540c1809a))) (q (q (w 0x367206ec493009a 0x30478181419e62 0x178c475425f80be 0x97c27488d711aa) (w 0x252160c0db0a36 0x97c160894f0c22 0x174393409580be 0x4c74586a500da)) (q (w 0x17c12f80950d52 0x79206ec0dd012b 0x36c28d8471167a 0x3c0404b822c84bf) (w 0x17c12f88090f3e 0x30402686c90016 0x36c28d8483012a 0x118204ac1a501ba))))) (q (q (q (q (w 0xc6c00940c180be 0x1c8423885070d4e 0x146c24188151426 0x376249824b01b6) (w 0x37606e83b705d9 0x150c261835d0989 0x17c0608a4f01ba 0x2540268d450d92)) (q (w 0x4ba06ec081010a 0x52a097c00f0ac6 0x17c230812f0aca 0x4be06e804d0d92) (w 0x11c4353832f0025 0x36c28d88091a92 0x1346a284930496 0x1a4c14988d88297))) (q (q (w 0x4c084859309d2 0x92c06d848300be 0x1f6432487630926 0x2d846a2866103be) (w 0x52c02680950d92 0x24a20d2c06d0bd6 0x92412788ff096e 0x2d846a281a50c8e)) (q (w 0x4c04a804d0d92 0x69617c8a250bc2 0x205450984e91755 0x1b43538109034a) (w 0x146c3648b6100be 0x3514249824b01b6 0x52c3b18095009a 0x42464c87ac834b)))) (q (q (q (w 0x2d8402f801305f2 0x284c3b1869f05b6 0x3040a581a51ae2 0x37423a800f026e) (w 0x36c3648a4f025e 0x124c04a8d450496 0x1b4c6914109809a 0x69408486a71402)) (q (w 0x3c09b814b1636 0x3514527812f08ea 0x25402686c916c2 0xc9a06ec0dd00be) (w 0xb0a084c53504c6 0xb94130409b8136 0x4be49188f9065e 0xab209bc27110b5))) (q (q (w 0x7840f481350172 0x185457f84670882 0x12945f58a5b00fe 0x1e7c5b689fd11aa) (w 0x202c4018d551636 0x35d44158d9d1012 0x25430884e91ae2 0xe9428d848301ba)) (q (w 0x11c43538d248173 0x3cd20a5c51b01ba 0xca05cc0dd0172 0x3cc1568385057e) (w 0x25c2528d75016a 0xbf413c851b0906 0x5fc1b182768067 0x1043ca879703c2)))))))) (q (q (q (q (q (q (q (w 0x18ec31c8033074e 0xbf457f8b4f0146 0x253c47a861104f2 0x25c2ba80b911ba) (w 0x120c28d81411aaa 0x17c06e8095009a 0x203c3cf8b6d0dd6 0xce0a588091016)) (q (w 0xb6c1838cb70eb5 0x1d8c6a781851b06 0x25402f84931636 0x25e03680d101ba) (w 0x38c03e812d0199 0x3a6c4d283291aca 0x17404b8809102e 0x130c6b986a507b6))) (q (q (w 0x1aa4522855d0026 0x30401980db0496 0x25402f8493009a 0x8ac76a403381ba) (w 0x2c3462f835f05ba 0xcc421892102be 0x203c37588090ec6 0x29fc01e404d956a)) (q (w 0x23dc77b82f114da 0x374c4a1804d0016 0x1fc3e58c8d0d92 0x200c58d8b2713fa) (w 0x210c14f8ab51012 0x25641258955067e 0x1f2c0f0403d8066 0xae4465404d80fe)))) (q (q (q (w 0x1c3402688170eb2 0x2a4c4a181d1026a 0x3bdc6e982f1075a 0xcfc421829f11ee) (w 0xf428f852112b2 0xcc646824b12aa 0x1f6364800a80bf 0xfe41af84f71165)) (q (w 0x17c46f807d1242 0xcfc4218c8d0b26 0xcc4ac824b12aa 0xd7c1e5403d807a) (w 0x1f662e813280bf 0x2566ca8de30031 0x26043e2818f1b52 0x268440189fd00ba))) (q (q (w 0xe4406d897f00da 0x1b240058116812f 0x2c4c01e829f012e 0x25e03689a11012) (w 0x2c9448081731869 0x374c1d188ce8147 0x20245938b1b0146 0x1b44d0880313fa)) (q (w 0x2540334097812e 0xe442c68ee906be 0x27f404b8827012b 0xf403689a11006) (w 0x1b9c0e38814812f 0x1a9403386a70026 0xf441380970032 0x441f88da88147))))) (q (q (q (q (w 0x275c35f863310b2 0x36740b7828b06be 0x209c0518de31b2a 0x4619f803d053e) (w 0x25c008821b03c9 0x150c0e38c1a8147 0x335c35384c30026 0x25c14f8e19142e)) (q (w 0x1b2401e869b1ba6 0x64c1fa40b58146 0x205442d88f9108e 0x36c1ad81c7051a) (w 0xb6c35280b503ca 0x4405186c90d3e 0x1a9c04b4011812e 0xb6c3ac82228147))) (q (q (w 0x1b24005869f1c7a 0x205442d89650032 0x28c0098e23038e 0xf414f86a501b6) (w 0x2e0088853012e 0x378c0e98dd31301 0x1daa005c0110016 0x7dc0688543098a)) (q (w 0x2bc3088a7d15ce 0x24a441381331302 0x44429800b0126 0x2f6a005c03d053e) (w 0x76c0e38acf102a 0x2aa008c29f0626 0x2834353806d07c6 0x1b3c5678bad05b6)))) (q (q (q (w 0x25e00585df0d36 0x1a9c03681430155 0x25c02480110026 0x1a6c3678acf067e) (w 0x22da008c00b0bbe 0x92c46f8921185a 0x28e27788d8812f 0x2d60058a8b1e35)) (q (w 0x105c0578da11cb1 0x2ad428a8207095a 0x20543ac87631426 0x25c14f80b5102e) (w 0x2d6019800b067e 0x3864103839503b9 0x2d42a180490986 0x2b3c16d80970022))) (q (q (w 0xcfc14f8033175a 0xa4408140118016 0xb4c283809d16fe 0xcfc29981e30e2e) (w 0x1c74360836304aa 0x25fa04bcab51006 0xf5a05ac8af0c82 0xa9c28480c50316)) (q (w 0x414781030552 0xd8c12a833f012e 0x1c7440487590d82 0x2ad440687b51006) (w 0x629987090e2e 0x1b450081930b55 0x20c42c0847307da 0x4027805102ce)))))) (q (q (q (q (q (w 0x121405a81e10e96 0x95419f803319f2 0x2c6c35e86c106c6 0x1bac40687b51012) (w 0x1a9c1da8ab5101e 0x76c0098d8901b6 0x2c35e829f0022 0x146353897e809f)) (q (w 0x2bcc68e80e3098d 0x5fa05ac3d50b9e 0x28c48f40b98a52 0x46422380968147) (w 0xa3c2838505168a 0x29b441082af0d22 0x25e55a8a69067e 0x241a060c0331241))) (q (q (w 0x13bc48f8a290022 0x209c6ca40c591b2 0x1692062c0c5124e 0x7a411382ad073a) (w 0xae452d818d07e6 0x20dc48f80191246 0x2c6c30880331242 0x1d646eb880313fa)) (q (w 0x236449689a31012 0x1a9c05640cd867e 0x45e1a685e101bb 0x20dc15684b50d25) (w 0xcfc40487591bae 0x1a9c5ed82051246 0x27f408b805d11b2 0x355448389a31006)))) (q (q (q (w 0x7a40628d45125a 0x27f44918a5b0aae 0x203c375826d1006 0xb6c6a2892d1346) (w 0x355448388d918b6 0x9b406681ef018a 0x241c4d1880f0dd6 0x316c6aa892d05b6)) (q (w 0x33606288d91a8a 0x3142ea866101e1 0x315c0554117819a 0x248406680c50196) (w 0x395c08b892d0066 0x31646c80cd124e 0x3142e6807714ad 0x249c2de80a2822f))) (q (q (w 0x2b7c26740a3822e 0x51c06d81530736 0xf941fe892300e2 0x31402188f1106e) (w 0xcc4908575125a 0x1c400c8f1f00e3 0x45c05180331242 0x79429c8e6480e3)) (q (w 0x249c4408a93075a 0x31447888d9106e 0x1c449489f30156 0x2b4c21440a38182) (w 0x203c09e8b1b0dd6 0x286416686451012 0xbe466f8ed11aca 0x20dc54986a7123a))))) (q (q (q (q (w 0x314478859311b2 0x30434f82db0156 0x27cc3648a41123e 0x2ae05180711252) (w 0x2ac28a82071c91 0x290448f88d90182 0x1c449489f30d92 0x9f40db40718146)) (q (w 0x3182051c59314c6 0x192c34240ab82b2 0xc9c13182128183 0x45e18088e2818b) (w 0x4b606d89750d2e 0x268209ec4eb11c5 0x1d2c13d414180da 0x51e27888e28287))) (q (q (w 0x43420e872d0081 0x10d2020c5931702 0x25d2086c593035a 0x7ea08bc0db022e) (w 0x137c4b0414b942a 0x36c4ba815391c6 0x5ce30d817e82bf 0x6164a384f311c5)) (q (w 0x4b20c5c6a7126d 0x4b61aa854313fe 0x69606d8a3512e9 0x25bc0e689c105b1) (w 0x27f435389710c7a 0x6943f88e8d1d6e 0x4b42a18697148e 0x45c06d89750efa)))) (q (q (q (w 0x1b46c5412d82be 0x6963e481fa82bf 0x25d4096899f02a5 0x17ec240412d81b6) (w 0x25c42388d7b1592 0x1fcc5098a431096 0x36c4ba81170d2e 0x54c197818a82a7)) (q (w 0x15d4096896f0b26 0x17bc3538eb68317 0x2d1c30e861b047e 0x284c0a9818b0d62) (w 0x212c2c986970fe6 0x25d4096896f0aea 0x25d40c2811701b6 0x36c4ba813d01b6))) (q (q (w 0x45c0a3896c822f 0x7b206dc0db12ea 0xa44108411787ba 0x5fc10c8cb0825b) (w 0xd6c164837f0e2e 0x26e04f809a827b 0x27e204840308d5 0x1d020a3c0131281)) (q (w 0x5d43638243002a 0x27542d384fd0812 0xaba0a9c5951326 0x3af20c2c0210046) (w 0x62e59384b309aa 0x244c4bc8a6711f9 0x3c0c64641d392f6 0x89a0eeccf30066))))))) (q (q (q (q (q (q (w 0x14cc07d8409030e 0x42838505012e 0x2d144fe871d0c82 0x2ad419f82f11006) (w 0x352c6c2400196c6 0xa24000890d00ee 0x210c06d8b3512ae 0x8bc5ce895b11ee)) (q (w 0x290475340018066 0x9e450e40fb8d92 0x256c47b80fb12ba 0x40198953045e) (w 0x618986a903ba 0x352c64e8f331689 0x257465a81ef0bb2 0x30b4019895b16c6))) (q (q (w 0xad207dc033166a 0xca439b8307050e 0x21045cc87df121a 0x180c13c88df15fe) (w 0x250c4ad895d162e 0x2c48641878066 0xcc3648d45149e 0x61c0f78c8c83cb)) (q (w 0x1aa400080fb03ca 0x1a9c0ee803311ee 0x3ee678812a8003 0xc62095c9fd027d) (w 0xc1c02941879a8a 0x259c57f80ef0fba 0x174036896911f2 0xca407c867c81df)))) (q (q (q (w 0x284c25486b10736 0x205c40a85151636 0x1b42a787c5020a 0x61c07780f980ba) (w 0x5a077cf031a8a 0x36f41a4800f06de 0x36a42f284ed0116 0x2c6bf80f9193a)) (q (w 0x5e00086a701de 0x242c46b81691e51 0x10cc6e98915122e 0x2804005806d002e) (w 0x1a9c00080db01de 0x35fc0958094802f 0x2c5008017104e 0x36c353806d01de))) (q (q (w 0x1e8471f40178002 0x412077c017060e 0x74c07cc5170a8a 0x36c78186a700ba) (w 0x312095c01701de 0x21d424d81d386a6 0x74a0eec0010952 0x42c0ee83b300c6)) (q (w 0x21c24685c50396 0x3c0c021869b0d42 0x3a043c5cd1e7e 0xdc41b782cb022e) (w 0x3382085c5cd0d42 0x19443278d3b0b82 0x21e2e6810b010e 0x2ed4358833f1225))))) (q (q (q (q (w 0x25c0c98e7e8217 0x10ec28b833f030a 0x74e38e89fd1b12 0xba428f838b05ed) (w 0x25c2d58d190a66 0x216c32085950c86 0xcfc0c9884d0912 0x23f4472896312f2)) (q (w 0x1af40e98913109e 0x362418980870092 0x1d6458d812b1e06 0x200c38e89fd1012) (w 0x5c2a380ef0216 0x36e2043c6a701b6 0x36c28b86bd009e 0x35ac73a8274812f))) (q (q (w 0x1af41da8097060e 0xc1c6b540978092 0x2ed41da84690216 0x205c40a8b271426) (w 0x25e03680db012e 0x1b44bc816912ed 0x13c48a40ef9402 0x13bc4a58d6b060e)) (q (w 0x200c4fe8baf11ce 0x4ae06d8517156e 0x23a46b584ef04e9 0x13c6dc812b060e) (w 0x379c40a85170d7a 0x3bc2a280db00da 0x36c00086a7012e 0x63548017010e)))) (q (q (q (w 0x162200bc519019d 0x7a2027c45f08aa 0x14043dc4087873e 0x3be07d8595012f) (w 0x2db46aa8aff11ed 0x180c0c78819121a 0x256c02e895d0d7e 0x4038835f0d4e)) (q (w 0x2ad448640fb9a8a 0x20544ae8a13018e 0x2cd4616862916c6 0x403880fb12ae) (w 0x1a9c4ad86a901b6 0x165447440c78066 0x3ee24484d90d26 0x3ec47080ed0051))) (q (q (w 0xa2c03680db0a2e 0xa46f989628053 0x2b443b182c50053 0x1b4085880902de) (w 0x1a9c000807101b6 0x1b429f896281db 0x1a9c000807101b6 0xeec01484be81f7)) (q (w 0x175407d84890b8e 0x69c40487a50092 0x36c036810b01da 0x2b4400080710d4e) (w 0xeca014c6a7015a 0x6fc70480c500c6 0x422e800f06f2 0x18e6a285d50d4e)))))) (q (q (q (q (q (w 0x175403180850211 0x344c06c877a80c7 0x11741dd81a7097e 0x206041808104ce) (w 0xe542e1804f08b1 0x153c0408dbf00c6 0x2bc66281eb0912 0x175403884ad0952)) (q (w 0x1e943b180db02de 0xca42388515102e 0x2054509806d0d62 0x351402e80dd069a) (w 0x401486a7018e 0x406586ce8053 0x13e06385d50d36 0x13c031cd450031))) (q (q (w 0x355401481ef018e 0x20540368de68053 0x1dc35385451de2 0xd7c02d404f8002) (w 0x25e44bd88fd0c06 0x20635480da80b7 0x1dc02e805b009e 0x401486a700e2)) (q (w 0xd341fe8018809f 0x1a9c02e80290086 0x402780c71a8a 0x31c031804e80b7) (w 0x23e457f896880c7 0x1a9c02e802900c6 0x25a2031c04f1a8a 0x8dc4b388f908ca)))) (q (q (q (w 0x20645b680631122 0xa4353854f00b6 0x13d40278d450002 0x20e3b8866a80b7) (w 0x34dc00187450485 0x20c13c882f1202 0x2db43e8805d0626 0x5c440e86eb1032)) (q (w 0xd7c0828515034a 0xa444086b10682 0x16c77888151426 0x13c6a2800100e2) (w 0x274a042c6a7018e 0x23ac0c18b03099a 0x2144c2885912d2 0x205c3b1805d0682))) (q (q (w 0x205450986b10fa2 0x414290851f1de2 0x1c4353805b1122 0x2160278d450002) (w 0x117400781810069 0x2140d1823908b6 0x22442e986b10652 0x205450984f50052)) (q (w 0x3514000805b1de2 0x3aba01ac6a7009e 0x12a42e285cb1dc6 0xa400083270302) (w 0x31cc2564085818e 0x1a9c622808502aa 0x351400c81a3144e 0x2e94000804f018e))))) (q (q (q (q (w 0x477888151426 0x216353804f1a8a 0x20c57f81531201 0x207437587d11102) (w 0x33dc27a8515010a 0xd7c40b8b1b006a 0x205440c8b6d169a 0x351402e805b1de2)) (q (w 0x13c18986a70052 0x23aa041c00100e2 0x2db403180831cd6 0x402d8ef11032) (w 0xd4353804f1a8a 0xd6353806d0102 0xd4027c02914ad 0x2c14255405b8002))) (q (q (w 0x19f4213839b1202 0x284c67b86af0a2a 0x205c40a8b1b0eb2 0x2da2031c28b0926) (w 0x259c47c8969012e 0x18c35e87c518de 0x18e79580db0516 0x91c477408396e6)) (q (w 0x174c06b80630106 0x4038818700b6 0x1742ba80350052 0x1aa435380c71a8a) (w 0x33a414580ee80b7 0x25e44bd891311fa 0xa4000807101f2 0x204353805b006a)))) (q (q (q (w 0xa42e6804e8053 0xa62a38001006a 0xf8c6dc85191225 0xa400086a700e2) (w 0x1c4036853e806b 0x36c4ab86a70002 0x3232027c0330d52 0xf601e890d0d86)) (q (w 0x13e0148033009e 0x641f2800b008d 0xd4040405b904e 0x1b400086c302de) (w 0xa4027805b0d4e 0x1b40148016806b 0x7e406d86a700ba 0xa402d80350d4e))) (q (q (w 0x41a78017809e 0xd635380330052 0x280475a81d50d7d 0x1a9c03680290002) (w 0x5d4211404f806a 0xcec2fb85ab0246 0x284c3e8839b0d62 0x106c254807d1636)) (q (w 0x20bc28a8817102a 0x204c17786bf1bfa 0x2804038835f00b2 0x1b40148001002e) (w 0x13e02780350d4e 0x20541638c491dd9 0x3b940a882e50ec2 0x2804038863d0362))))))))) (q (q (q (q (q (q (q (q (w 0x3bac01a806d0002 0x5c3538029009e 0x47409d808680b7 0x169c2d281d9070a) (w 0xdd4104806480c7 0x373c51883af034a 0x12b425480c914ea 0x26fc40586af0a2a)) (q (w 0x130c06882c700c6 0xbb414b8543098a 0x205463c81a90ace 0x28040a887610eea) (w 0x24c242803500da 0x25fc32086431d6a 0x4038805b05ca 0x1a9c014804f1dd6))) (q (q (w 0x9744bb4017802e 0xa401ac01712ca 0x290416f8d22809f 0x402786c9104e) (w 0x5c01489650d4e 0x119409f88fe809f 0x2a5c6bf835f13fa 0x280400080710016)) (q (w 0x25fc02789810c02 0xa401a86a70052 0x46fd8070806b 0x13e353805d006a) (w 0x7fa02dc0171d11 0x15448b4063822a 0xa2c58e843d0082 0x276c5a983c51632)))) (q (q (q (w 0x1f4c122871d14d6 0x2c9c0c5869316da 0x202440588031636 0x11a2020c4890216) (w 0x28a409f89df0992 0x400b80710082 0x17424980291402 0x7e402d83b901b6)) (q (w 0x10601a86a7009e 0x5c02080291b51 0x36a407b80468083 0x13c020800b012a) (w 0xa400b86a700ba 0x2b041c34041806a 0x348c1af889b0782 0x403888271ba6))) (q (q (w 0xd400b80290d4e 0x145422840418082 0x2f0c5468dad102e 0xa4500800100e2) (w 0x124353806d006a 0x2b42023c0170082 0x39c5d98a29067e 0x1b4000807106be)) (q (w 0x5c02080490d4e 0x25e2023c047009f 0xf041af8ac1106a 0xd40008071008e) (w 0x3b3a01ac0410d4e 0xd400b88e10082 0x401a889b009e 0xd600b80290d4e))))) (q (q (q (q (w 0xa40008033069d 0x2cd2000c0350d4e 0x352c1178d85104e 0x256c00086a9002e) (w 0x323435380350052 0x601980350052 0x5e48980a10ec1 0xc2c103803b1c31)) (q (w 0x4a014c69f0d36 0x81c28a80011432 0xd9463c8a13057a 0xd600080130526) (w 0xd201dc2bd1102 0x10a201acdd31a8a 0x207428f86eb1afa 0x150c3608cdf077e))) (q (q (w 0x242c2618a9306b6 0x2f8476388ef1066 0x285c66b88d7122a 0x1a944db8a4f01b6) (w 0x2c34f803500e2 0x27946e986c9104e 0x6400080131a8a 0x11e0058d7e8083)) (q (w 0x23bc027c35b04c1 0x1fdc16d80b700ab 0x4c7638e8b008e 0x3254540405b8002) (w 0x1f613088d50226 0xff440288bb1cf9 0xc1c03882931aa2 0x20e000801300b6)))) (q (q (q (w 0x20c03ec07d025d 0xc1c17c80710026 0x4f2041c00100b6 0x156442d8425023e) (w 0x362c69287ed0706 0x284c38f8777102e 0x25a413587610ec6 0xcbc42c807105f2)) (q (w 0x10a2042c0010026 0x362c6928645084a 0x159c5098dfb02c2 0x201463c89810706) (w 0x240c197808507fa 0xbe46a888eb10b2 0x16c18380710526 0x36a042c0010026))) (q (q (w 0xcbc04140878d4a 0x20e0008013010a 0xcbc1ad82611cf9 0xc8c1e1838e810b) (w 0x5c432282010b66 0xc0d284290e8a 0x3bfc212851502c2 0x362c69283830d4a)) (q (w 0x1c7c3758ac91d36 0x205440e8b271426 0xcbc1ad805b102e 0xeb42c9885911d6) (w 0x21448189811526 0x20c3fb80010026 0x82c6ab82e2810b 0x12a46e58537033a)))))) (q (q (q (q (q (w 0x131472a83cd150e 0x150c19b80670986 0x1afc2c686c10c56 0x1fdc350835b010a) (w 0x16c00080130106 0x23ac17e890280b7 0x39f417e8d9c80cf 0x16c16d87f700ce)) (q (w 0x11bc2a7808680b7 0x23843088b511766 0x6434a82fd04f2 0x4009832f06b6) (w 0x36942438f228107 0x20c47c817d1766 0x4c34a835b065e 0x19c02d80190002))) (q (q (w 0x16c00c853080cf 0x327403e80708107 0x188c45f889700aa 0x29f405786a500da) (w 0xcbc1ad805b0032 0x400980670106 0x153c3088d3880ab 0x1f413088f880fb)) (q (w 0xd6c197805501b6 0x16c00c80010026 0x235a02ac08300ce 0x20543b181c7137a) (w 0x44406d885b102e 0x1c417c820505b6 0x4c0238f0318b6 0x367202dc0550002)))) (q (q (q (w 0x35545148c3d09ba 0x36a202dc05500b6 0x19e6aa8a290032 0x71c1ff80eb14a9) (w 0x211c48788e103d6 0x1f60008ec70026 0xb6c03e83d90031 0x175403882f9040a)) (q (w 0x40238f0318b6 0x6602a805b00ce 0xb6c03680411e55 0x1b24520890b0d3e) (w 0x11e00c8d450016 0x36946dc804104dd 0x2c0008013008e 0x1a7c16d8a411a8a))) (q (q (w 0x2ef2020c0190d92 0xa4c5e38cb718d2 0x11e000801300e2 0x2384569832f0851) (w 0x164c47c8847128a 0x1dac2a78555195e 0x28942a1833701b6 0x284c3bb881717ce)) (q (w 0x11c3b087631486 0x10cc03882f9006a 0x1a7c52082db0082 0x351436488270d36) (w 0x6600080130032 0x10a201ac26112b9 0x1ddc40b861b00fe 0x2a4c3b186451762))))) (q (q (q (q (w 0x36c1cb80590362 0x794125895900e2 0xcbc1ad884300ee 0x237c17e80010026) (w 0xd400c803311ee 0xcbc1ad88df05fa 0xcc47b80010026 0x3bdc1fa40358032)) (q (w 0xd4486828d05e2 0x641ad884311ee 0xd600080130066 0xbcc65b80eb0265) (w 0x10478180cc8083 0xcbc1ad82f30706 0x4c0e387750ec2 0x210c00588df0002))) (q (q (w 0x2e01a80330032 0x24346aa80330079 0xcc00c80350016 0x6600086a28017) (w 0xec03840358016 0xf601a83070077 0x1060368a0102a1 0x6ec0f080ff0645)) (q (w 0xe6c25785a90872 0x14843a284a9026a 0xeb419780030a2a 0x1c7c00588fd0c6e) (w 0x32bc5218a6b01b6 0x164c0a8861b1426 0x286202ac0010026 0x36c07280550a2e)))) (q (q (q (w 0x1042f586a502b6 0xd6c50980010026 0x4a020c0010026 0x21d202ac00115de) (w 0x10a4261841519ae 0xcbc1ad807f0a86 0x23f44728be71526 0x36c3e58055109e)) (q (w 0x20541c48ea30d4a 0x1a8401d80410eea 0xd40008013007a 0xd60058e390016) (w 0x2c01a8c4d12ad 0x2c65a40358066 0xf63f789128077 0x292020c00b11c9))) (q (q (w 0x28420989130f42 0x2f9c40b88150ec6 0x258c00080130092 0x205c73740558016) (w 0x476484130ec6 0x15602a800b12c6 0x10426e8de31291 0x1a0c005805512c6)) (q (w 0xc2c00b841280ab 0x258c00080130612 0x28440a40178016 0x5e00b805480b3) (w 0x2aec45f80eb1599 0xb6c020897b0c22 0x1dd43b0830900e2 0x4c18589130142))))))) (q (q (q (q (q (q (w 0x255c506800b0002 0xc2400b80010066 0x2c5d640178016 0x13a00bc01700ab) (w 0x13e0008013065e 0x23f44bd804105fa 0x16e673800b002e 0x16c0058d6b0069)) (q (w 0x35ac731405b802e 0x104005805b12c6 0x104c183803c80b7 0x5c47e87590ec6) (w 0x258c000801300b6 0x2f9c009403d8016 0x12401e88170002 0x1044254403d8016))) (q (q (w 0x17b42ff851512f2 0xc7c4d08ab503fa 0x255c197876d1012 0x4009835b0066) (w 0x40098c8f0b9a 0x130c2b584c480cf 0x19c36285430996 0x244c18680a1102a)) (q (w 0x23f42e6807707d2 0x5c01e835b00b6 0x19e00080130016 0x19140b0861b0851) (w 0x2b1c13983831762 0x375414987eb100a 0x25dc0ed830700e2 0xcbc01e835b00ce)))) (q (q (q (w 0xbf442780010026 0x104005801711fa 0x20145fd403d80b6 0x25ec13c804105fa) (w 0x2c00b88fd007a 0x1c400080130526 0x309a020c05b060e 0x25ec00080131ad2)) (q (w 0x2c48988fd007a 0x62020c0170082 0x22ea033c00b002e 0x258c20987630eee) (w 0x4c00b88fd0082 0x2c01e897b0002 0x16c033830700e2 0x1dc00580f0802f))) (q (q (w 0x145c2a28124807b 0x106000801701b6 0x27f45b586a500b9 0x16e00080131006) (w 0x314202ecc250951 0x349428a805d0d4a 0x4005804100b6 0x2c23d803d00ee)) (q (w 0x2cb4023403d80ee 0xd417c80490083 0x2c16d830b060e 0x102023c001007a) (w 0x10600082f91102 0x145c0008cb30025 0x36c577801701b6 0x400980170d4a))))) (q (q (q (q (w 0x2c024804080b7 0xa4c0748c788083 0xc1c03882f90082 0x28a46b5806d05b6) (w 0xf400580010026 0x14c751404180b6 0x3a6440a881d0dd6 0x2c02380010092)) (q (w 0xf402d8041006a 0xd41858054806b 0x660058019006b 0x2f9a01ec00b159d) (w 0x4c024843b00b2 0xd400b800b0002 0x20140088b5c8083 0x1c4102816f0082))) (q (q (w 0xd400b8019007a 0x283402040118002 0x460088f030002 0x2843ba8cd311bd) (w 0xd400b8011121a 0x76c01980010026 0x400980350016 0xce1ad8c2a8023)) (q (w 0xfea01ec03d0031 0x4c0ed80110016 0x10601a800b0002 0x40098b110ea9) (w 0x1bca023c03d00e2 0xb7402382a9015e 0x81403880130656 0x10401a8001007a)))) (q (q (q (w 0x1edc02788ee808f 0x4448c803d00e2 0x1754078404f806a 0x2c0238915009e) (w 0xa2023c011006a 0x11c2d780190d9e 0x10401e80110016 0x44020803a8023)) (q (w 0x4421d80168023 0x165c6094019806a 0x3044249840d0916 0x205440e86eb067a) (w 0x4400580331536 0xaa404d8185002e 0xd5c3b18035040a 0x4009832b0eb2))) (q (q (w 0x6401e807105ba 0x40058c288053 0x44014803d006a 0x2e008800b0092) (w 0x2aec5f3857b0d65 0x2c3bb8809102e 0x4009832b002e 0x601e80710032)) (q (w 0x1bda005cc8b0bf9 0x1b2c21640118002 0x77c3ec40138002 0x661cd83bc802f) (w 0xa600089cf130d 0x17dc48087bb122d 0x280434b87f30fa2 0xd600085108067)))))) (q (q (q (q (q (w 0x335201dc06d0215 0x4e4497403d8002 0x138a020c0011aa6 0x284447640478002) (w 0x126000897d1282 0x13e03d80df03f5 0x244a02ac00110d1 0x44c140598a2e)) (q (w 0x17600088ec80b7 0x257a033c0011235 0x44b540718002 0x1f6000895080ef) (w 0x2622041c0010d99 0x449740858002 0x25600089868127 0x25f204bc00110b9))) (q (q (w 0x448240a58002 0x2be00086ca815b 0xc3a05bc0010621 0x444640c58002) (w 0x32e0008d80818f 0x3a42066c00104c9 0x472340d78002 0x37e000844e81bb)) (q (w 0x2ae2073c0011ddd 0x474b40e98002 0x3b60008eda81d7 0x29a077c001143d) (w 0x469640a78002 0x3de000870e81e3 0x962034c00100d1 0x403540f98002)))) (q (q (q (w 0x3ee0008e3080d7 0x235a000c0011921 0x36a082c2f50602 0x350404a41098a26) (w 0x446621805a8217 0x108a089c5cf0405 0x9421541158046 0x2c62a880b0823b)) (q (w 0x167208fc44b186d 0x145c542412585ce 0x4be67b84448257 0x36a09cc40f01b5) (w 0x157406d413d8a5e 0x5462b080da827f 0x36a0a9c56901b5 0x13d42b740db821e))) (q (q (w 0x55627a86aa821f 0x3a058c1610161 0x45a0adc77d1b76 0x68208bc5d1038a) (w 0x321c6a441618b9e 0x15b431f41698906 0xb4056416f8b36 0x37603380dd05e2)) (q (w 0xcc20bec50b018d 0x1afa0b1c16702c6 0x5220b3c7bf06ce 0x190c0b1813501ba) (w 0x1afc51281670c56 0x18a06ec067012e 0xe646674063849a 0x58e04081468293))))) (q (q (q (q (w 0x332a0b3c2b107cd 0xb520c0c00f0ca2 0x13fa0c2cd0516ae 0x275421f83a9049a) (w 0x165430085a5107a 0x18bc35f8af9028a 0x1f44521849307ca 0x27f43fc8b6d0fe6)) (q (w 0x1a9c48441878fe2 0x166411281148317 0x21a0c7c5a50b5a 0x18ec29641a190b6) (w 0x6a60508db08347 0x6c625d899515a5 0xdac32381b50a81 0x71e3538094836b))) (q (q (w 0x1120e9c51b10bd 0x7560f881f30bba 0x17e42fb86410815 0x7762a28a4683b7) (w 0xdda0efc1cb0119 0xb5c0f8815704b6 0x1920f0c1bd10c6 0x6f404640658296)) (q (w 0x52e17e805c811b 0x32120f0c19b03c1 0x259c491896906be 0x7ae2a78ef083cb) (w 0x7920f6c26b127d 0x216c4b441e583d6 0x238473888da83d7 0x7c61ad893883df)))) (q (q (q (w 0x3aa2031c06313a9 0x153c3c441f38c6a 0xab460941f7921e 0xe0c08085030592) (w 0x27f437583210ab6 0x1fcc3f887fd0e3e 0x244c0f8832b0d2e 0x151442783e91272)) (q (w 0x7c60828bd7020a 0x17d20fcc2f300b9 0x22220fdc2e90c82 0x265c08780e30086) (w 0x267c1ea80e515ea 0x15b411e410f93de 0x80e13f843083ff 0x8161e184050725))) (q (q (w 0x18a096c28f0259 0x3214317843f028a 0x5c324406395f2 0x51615681a2802f) (w 0x267a103c6a71265 0xf5474a82098efa 0xe1411083828417 0xf5466582088423)) (q (w 0x8241ef8a3e8413 0x84c32a877c8427 0x4fc26142098412 0x86620480f88427) (w 0x1afa10dcd1b0791 0x359c419422181ce 0x8601280210046 0x165430581910b4d)))))))) (q (q (q (q (q (q (w 0x962eb811e8047 0x47e46f82fb1219 0x101c528886d0be9 0x4fc4cf41918c82) (w 0x33404780ee8457 0x8b60698922811f 0x109c050820712b5 0x10ba103c6970fe6)) (q (w 0x8be049809701ce 0x164c0d685e707c1 0xfac27588e7046f 0x284c4e189fd14ee) (w 0x1fe43f88a371486 0x23c08286970fe6 0x15d4103423d9b6a 0x47e486811f1086))) (q (q (w 0x6542104207847a 0x30c5bf423d868a 0xa72121c3470a56 0x35345ad42458a52) (w 0x91e24f82a50546 0x51c125c6a701d5 0x93e033824d851a 0x1ba4252851b0101)) (q (w 0x91c12785a50f82 0x1a4402d859300e2 0x91e033828d028e 0xabc68c83450239) (w 0xa3c4ed87c30eba 0x1bac418424f8522 0x9c35b880f02ca 0x93c0c981950542)))) (q (q (q (w 0x1284148866100ba 0xe84096874f093a 0x16c126809700e2 0x23c1038067048e) (w 0x5a40438034804f 0x16c2c9807101be 0x4b60138207011e 0x12743f388031569)) (q (w 0x1c4033812d092a 0x81c047805b0b26 0x327c2d54027804e 0x4b60fc8066811f) (w 0x9e0238027040e 0x146c26881e7121d 0x41401389190f36 0x139c00e822a83cf))) (q (q (w 0x284c51584d112d2 0x79c08286970fe6 0x8dc4c0401d804e 0x29dc5158a1307d6) (w 0x28dc52189c313fa 0x1a5c3f987f90fe2 0x9c00e8d7f020a 0x58a00ec047023e)) (q (w 0x19c50980a11ae2 0x9c042861100e2 0x292c5c0411f803a 0x12920b1c1e90346) (w 0x5fc09783a70176 0xe8411340b98172 0x30c12184a50522 0x2e615980b90a56))))) (q (q (q (q (w 0x2ee52d823b02c5 0x65458d879f0172 0x268c2108809031a 0x1dd43ee881501be) (w 0x1c40338097023e 0x7401380850c22 0x9c00e812c804f 0x17ec112823e803b)) (q (w 0x7da013c1230b4e 0x242205cc0b50d4e 0x90435383c906b6 0x243c01884ed001e) (w 0x1fc05c890b09b6 0x21c4fe89190b5e 0x1a5c3f8806d0c0e 0x30cc26f801e8173))) (q (q (w 0x243c42d836106f6 0xaf42d783e5016a 0x1e200fc6ef13fa 0x13b400782410386) (w 0x242c26d890f0062 0x5fc09a8731003e 0x2464419851f0006 0x3b1c477833b13fa)) (q (w 0x1ac476380810246 0x284c3f880b91692 0x1a5c3fc87390fe6 0x5c1be8612803f) (w 0x282c04c8b4704aa 0x284c02c854503ba 0x1efc3fd87b50fe6 0x1a5c3f889fd1226)))) (q (q (q (w 0x16bc00f8daf0102 0x76c27e85f8803f 0x140bb81750fce 0x48c09a81150f1a) (w 0x11c46bd8ac90bf6 0x301c48b8c8300da 0x1f4419d801f03ae 0x1fcc3f88a431426)) (q (w 0x1648c88330d2e 0x296c03f817f02c5 0x284c419851f0676 0x27f43fc8b6d0fe6) (w 0x204763401f8fe2 0x284c3588123003e 0x18443cd86970fe6 0x7e0158005800a))) (q (q (w 0xae1b2836d0435 0x242202cc08700d9 0x38432840798102 0x5ec0dc409993de) (w 0x34465082c304a6 0xc2a18731098a 0xcec0f98a8b0d7e 0x1fc450989fd1352)) (q (w 0x20cc2d786970fe6 0x75c0028635120e 0x362c03c4005803e 0x1a5c3f98a1300b2) (w 0x48c1574005800a 0x173c687401f8242 0x2d635388f280f3 0x2e61b38a3d0385)))))) (q (q (w 0xa9c04e86910a19 0x23e204ec193161e 0x40c0c2850d0912 0x20c40b5884d016e) (w 0x291c223809d11e2 0x145c0f484390aa6 0x1fc069835506c2 0x1c5419f8223156a)) (q (w 0x5fc09a87510e4a 0x1bac41680210382 0x1d5c39080a113fa 0x1ff451b8a431426) (w 0x187434b87f30fe2 0x4ec0050c36 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,128658296471663),(1,1824166762401595396),(2,1040430478089715764),(3,30830375736082308503060484),(4,68010010277526237934272670),(5,71939794188740099810328746),(6,968378385838825631),(7,13825851550),(8,14361894937),(9,8855450586256445579413),(10,1787965339641208836),(11,33854018603831621241389086),(12,229261395722338),(13,8560068465856640999560),(14,1736884),(15,11363613214960311894045),(16,1603450804214628357),(17,195720250761257),(18,1040454673654948009),(19,7220805243570705087369415689216004),(20,1053908290884829226),(21,7748648025273129156071132108349490),(22,1085498367583641769),(23,8892375605648637223070),(24,127008694264015),(25,4746653354080422687793224968765482),(26,1053968768722468932),(27,1891578368110272516),(28,7158160948402228273300),(29,1711496516295098459),(30,1753288),(31,544997683426353208),(32,1491001),(33,1376393),(34,1638537),(35,1835220),(36,8264979080529375117368),(37,1044962119425368233),(38,1752110268680986670),(39,959376684813295778),(40,126456387420262),(41,229260523905131),(42,1835222),(43,1067474619869798548),(44,893018),(45,15436021862),(46,983064),(47,30240126844932),(48,1071983718397567145),(49,7748791701875808267562361937035298),(50,8117526758670178992284),(51,12080578612),(52,8486340043500696617042),(53,102266796179507),(54,1917037),(56,14228062292),(57,222656339492894),(58,60479314051132),(59,14362280022),(60,8892371098750475075720),(61,959373385405841557),(62,13422755912),(63,25636331551),(64,1531994),(65,2105568),(66,16107110512),(67,1925210),(68,1040455223410712758),(69,1013427027637084332),(70,963871487609348259),(71,486442640389668900),(72,8781713157805254959274),(73,12214796342),(74,15704457322),(75,983045),(76,72846599215898365854761122),(77,11437260579666835709971),(78,571982706010379351217545109560),(79,264946674236677399775751061508),(80,27984879669),(81,886396200846194710691126198302),(82,15033368672),(83,15503884469),(84,235231277369251942769885536290),(85,1013430876397363351),(86,11275272232),(87,2105584),(88,15975290243231277899801),(90,129203891028008),(91,12416614568),(92,1752110268949422110),(93,118488825292206565535219768),(95,130869614557032126341136409),(96,72846488553457669969150128),(98,12416630952),(99,1835208),(101,846776797651861668),(102,1753300),(103,131956832206944),(107,16108011640),(109,102815008776282),(110,520004630663658065991244553470938693746732),(111,12080578621),(112,968380583385489559),(113,968380584794800279),(115,12214796351),(116,927846539149631608),(117,15704457325),(118,6862999509330825773076),(119,1736904),(120,102262635348060),(123,15704457315),(124,36270652577777240387076114),(125,123159664590943),(130,12080586809),(131,1044962122244219081),(132,999920077112557658),(133,15704342585),(134,1032557458388112998080981467140),(135,589329282431033491740064931931),(136,15436791910),(137,1085494517682479240),(139,72846303995931193209331870),(142,3136257265096450080786),(146,436899195593875481),(147,1319067),(148,255039224581488759049782706180),(149,6510305339),(151,118790096345335697382801426),(152,470967745382299402327263496606319045132292),(153,30240126697476),(154,1747438439814627332),(155,486438793374244926),(156,113813212455002),(157,25635856415),(158,123709890928730),(159,123710025162842),(160,25503285301),(161,14315177831297999798312),(162,4169464114644835778564),(163,12483231802),(164,128656552321223),(165,8053530665),(166,100616455331999),(167,1153045214430625948),(168,123710024704090),(169,122609976205402),(170,15704997979),(173,1013428127148654750),(175,25503285307),(176,8892371085555194585254),(179,1022656044101626319253721800708),(180,441402796966117426),(182,10805821596),(183,108210667253658274253701167),(185,1769974579893338116),(188,1342104577746755623),(190,132506655129815),(191,1769956437951479812),(192,8892371088304913178782),(193,1783467236833591300),(194,8523364149236147355831),(195,1697974170996842603),(197,129204696334388),(199,881445951772531728233001189404),(200,3984978658963569107006),(203,10773132750418941878306),(204,1878057675569782834),(208,210022492201022),(210,990909029500231842),(212,60477099401269),(214,1720571877149917263),(216,53882579951689),(218,6912663599),(219,23576045938032805247467550),(221,1342130966160039973),(227,12550340714),(228,114861088332396039774838820),(231,1013427027637010588),(232,1805985234970443780),(233,486442641933377586),(234,8892159402627806052516),(239,1040449174016286883),(240,56221839838157630692679816),(241,217708537167902),(242,14094393464881889591387),(244,215509513912350),(245,14094393453879927463998),(246,11438062307270718832752),(247,1720492717882695704),(248,8264979114620208750683),(252,8053530677),(253,33070332720550787244359795876782338916635812151314),(255,53171188800602428525715442438473138180),(257,5192893617573409747063214485921961),(258,1062183687162683063663138996291),(260,8671010169866900021431),(261,8781690634309157331113),(262,1603340848153141321),(263,1751936541212688388),(264,792373507637284014229966618656),(265,123709488152666),(266,8892380105951139299488),(268,2434154099112547948356074083696658),(270,71032915189935411398230174),(271,1441185969377484837),(272,210018935701614),(273,1891545932114599940),(278,126945107085721269438947332),(279,100063611625513),(284,127558852796607),(285,1720550983542964255),(286,59377386430509),(287,237712598388891330329757057028),(290,6577365069),(293,12550340717),(296,210030746722351),(298,25636356143),(299,1878054926387961875),(304,508940846780317737),(308,131405465510039),(321,23576857671343687828996100),(322,208914793373787),(341,1373639670742876164),(356,1765621064811290657),(358,414365254605537312),(359,66526627979320),(360,8781690619464139595927),(361,1787979085415464964),(375,60480388038718),(380,12483739711),(394,544985586717884445),(398,1697919188033036292),(402,6369414459848786694579663816376346),(408,23576857594774246886965252),(409,12765570287955625025562),(413,3113005),(441,414365254336880665),(455,225328059175747842285173432324),(457,129660910084843282132140099),(465,925799),(469,8560329698827103183043),(470,6912598057),(472,14362935417),(475,210022492979294),(479,463924643997802569),(483,1612345298024849487),(487,1085496718383702055),(488,114851531959623820379521028),(489,743160466217926712),(501,25501802541),(506,2287648495859531022340),(508,441397847150469124),(524,72544183244013826613387320),(527,567652134763541396056477119118361571328004),(528,486421748863377444),(531,15385066495416090402820),(532,53170702047531346281834648604441255940),(538,8458710699115421833409484225216516),(539,131953945608298),(545,1751961284318208030),(548,264946674236686412472698241028),(555,127558852665547),(561,237712598388891333078536126468),(562,62129588125737),(566,1747456585984344068),(567,131957099790447),(568,25503285340),(574,237712598388891330330898038788),(582,8892375605649576747166),(587,1711563578718986323),(588,105010541944902),(593,72846488539946319787458718),(600,7181082669),(604,1878059873988960291),(619,15034138745),(630,123709488029855),(645,132506655056073),(647,274851403513696068247367155716),(652,60480388079707),(669,99517682000020),(696,32644613119325431128318002),(700,1873598612337680487),(752,210019204644974),(755,27985240141),(759,207262103044125),(761,14765695045),(770,1657386792662163497),(784,132507057873052),(787,52178243255081260602010120081843200026),(808,132507192058014),(809,131407411994782),(813,1040424983753687203),(829,59380809392187),(841,231453774987314),(885,3547457),(901,3252501),(910,3383643),(911,3416379),(912,3416411),(916,3252517),(926,3186987),(927,3219755),(931,66526963499037),(939,3416373),(940,3449141),(945,3449143),(948,3383611),(958,123710025162926),(972,486422848576331818),(975,3449173),(978,3449175),(981,1085496718383702182),(989,544994935116832809),(991,25636380703),(994,210014103625815),(1000,3416427),(1001,3481963),(1008,128656686538949),(1012,1603340847884378153),(1044,32644797429120939409686569),(1055,6491123774565774360724352868352029),(1069,210012828524606),(1090,1720477324317409332),(1222,1414162722144469018),(1231,127008492937417),(1232,25502253109),(1233,25502294069),(1236,3383607),(1237,1720491618371223636),(1242,1603410125640269892),(1248,14094352926437996282007),(1249,3481959),(1254,8523364145387386757278),(1255,60480320667690),(1256,60480320782389),(1257,199018987479114),(1268,1040449724912836771),(1271,127008023060630),(1275,195719982514212),(1276,11275280441),(1277,544996034964029478),(1278,3383679),(1280,15705358435),(1282,132506654728361),(1284,8744594461086480408740),(1289,3416445),(1292,25502122043),(1298,25636233278),(1301,8121098293),(1305,25703686200),(1307,3449209),(1308,14020606462190919835706),(1313,3416421),(1315,66527836225592),(1324,1630365194897940554),(1325,25636511791),(1334,3394471156330082484260),(1339,23892639749),(1340,123157785550906),(1344,25502294075),(1349,25636356151),(1353,6912581673),(1354,27918278712),(1364,1085495069048692899),(1368,824258248953856148),(1377,1711494314721067100),(1379,4058562950183015301158),(1380,25502244924),(1387,196819762864166),(1389,13577312605488510935113),(1400,1396163717200535577),(1403,1080992561550032952),(1404,210014305083486),(1406,8892393620597372223599),(1409,1396163716932059161),(1421,3449189),(1423,58830785069094),(1427,3449191),(1432,842274297670394025),(1440,918837140670292132),(1443,66526627987512),(1444,66527701991480),(1448,62129789435952),(1449,195720318345284),(1452,209464347910182),(1458,842274297536159913),(1459,10182981076687983411221),(1461,25636487227),(1462,3481969),(1466,14899929159),(1467,1071984270166532259),(1471,3394471156330082484244),(1474,128655343566909),(1477,195720318378052),(1480,1040435979809480854),(1481,1414163272303042586),(1482,1085494516138827945),(1483,209464213651524),(1495,210013902397534),(1503,131956428710000),(1508,210013230948383),(1512,208913719271453),(1517,210019204644958),(1519,126458870571110),(1520,126455917600820),(1523,25636356155),(1536,11437260581316170539046),(1539,1085496718316200105),(1559,126458065264742),(1577,123709353795741),(1578,1085496718383702214),(1596,15348659377334850609202),(1599,1071983719337238694),(1602,210014305083454),(1606,131956832108628),(1616,11437526295343385591830),(1620,1711499812279287916),(1623,25501851693),(1628,1040432131384615062),(1629,195719982325801),(1637,1071983718196240559),(1638,210012828524599),(1640,11806353090426788290585),(1647,6308986939),(1649,208913719320605),(1653,1603343596932210761),(1659,23891640325),(1670,210013902397502),(1678,1044962122244219075),(1679,131955757621360),(1680,1441185969377550384),(1682,208923316928604),(1684,1058473471284469929),(1692,7248527419),(1697,59377587773466),(1699,210012828319775),(1700,208913316880444),(1707,1067465274222354596),(1709,1441211808303480877),(1714,102266795696182),(1720,208914457780309),(1723,208914457780301),(1726,11806195463340117188633),(1727,131956831846452),(1730,60480320946268),(1731,1071984270166646959),(1733,25502253115),(1735,1711570176124502061),(1739,7248191529),(1741,25502064669),(1742,16108011544),(1743,1612410726818603111),(1746,7382859835),(1750,59379936886839),(1756,1053968768722395188),(1760,117660831694999),(1761,963880284776161431),(1765,123709890928812),(1768,486442090029842457),(1771,1387141674135920659),(1773,1058459173606678686),(1774,66527701729336),(1780,855784546662473897),(1781,8523364145386782736542),(1784,1040435979809628329),(1787,1071983719337189542),(1790,4058770143806306730046),(1793,62129588224062),(1797,8892375605648972603550),(1807,767595366769121160316886384678),(1809,126456320278591),(1813,195724143591492),(1831,13893099706),(1832,14094393464880950100040),(1838,102265185853589),(1840,131956831895610),(1843,117660227412026),(1844,116560715784250),(1852,25234423929),(1856,15385080012813586153514),(1869,208923317321788),(1877,1053944574970290237),(1884,15385665550039678566474),(1891,12483723325),(1899,842268249215500451),(1902,8523323606392395554974),(1912,1720507014755827806),(1948,116561655840826),(1949,7583735849)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2473765 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1a5c3f98a131341 0x2e603f80b88187 0x276002809d0185 0xeac4f480990415) (w 0x8b204cc5d108f2 0x1b460383b70a9e 0x290c01089fd1342 0x1312010c7571426)) (q (w 0x2ddc6f5877d01c2 0x34743258c551a52 0x284c01081410ba2 0xcfc3538e9a8043) (w 0x1a9c0f840c3927e 0x30c010803b180e 0x1fc451b8a130142 0x1a5c04e80050fe6))) (q (q (w 0xdc40a6815c8043 0xee06d80e502a6 0x21c22b87e10951 0x4f42c481270212) (w 0x21c0368ddc813b 0x135a061c0811d8e 0x80c00740d38a16 0x71401d8651022e)) (q (w 0x84061403b8ba2 0x185c28f8b488043 0x8451580048187 0x1afc18b80a8800b) (w 0x2d4c3f486b113a6 0x290c50987d113fa 0x1fcc3f881af0356 0x1a5c4fd8a470066)))) (q (q (q (w 0x245448b88ef1b72 0x2402010c06d000a 0x1eec3f9882f084e 0x840368a010d2e) (w 0x142ba801d0926 0x8ec2f7841e8043 0xc4c763888506b6 0x2db441980210bd6)) (q (w 0x290c65d87fd0dd6 0x6b412888ef0fe6 0x1fe44e187f113fa 0x145f089150d2e) (w 0x4d41a183148067 0x1a5c3f889fd009a 0x84019818a81b7 0x290c0c981c88067))) (q (q (w 0x7405a87571426 0xcc34b87f30142 0xa0c6a340218042 0x164c0d685e7086a) (w 0xc52019ca13195e 0x270c3f980330672 0x1a5c3f889fd0ff2 0x1ac411285a6816b)) (q (w 0x14449d40e18c3a 0xcfc50980a11592 0x45654a8005122a 0xd0c3a8883f168d) (w 0x6b4128810d00e6 0xaac10841178b26 0x45c09d83630bde 0x284c07087fd0dd6))))) (q (q (q (q (w 0x1fcc2f385931486 0x27f43fc89c304a2 0x75c08bc6970fe2 0x1fcc5218a770cc2) (w 0x8400281150d2e 0x2840288e608043 0x1fcc5218a77084e 0x14624985750d2e)) (q (w 0x28473083a3086d 0x1fcc5218a77084e 0x14424985750d2e 0x1400e80211afe) (w 0x4341b180368043 0x27f43fc89c3146e 0x164c52180e10fe2 0xde34b87f31426))) (q (q (w 0x2d1c08b8193003d 0x1a5c3f98757068e 0x43200fc661006e 0x244c07087bf0e8e) (w 0x284c5218593003e 0x27f43fc89c30fe6 0x290c53b86970fe2 0x8400286970fe6)) (q (w 0x7e010800517be 0x284c1f58bd10869 0x33c2c981ad0f7e 0x27f43fc89c31afe) (w 0x1fcc5218a770fe2 0x1400f80210d2e 0xa140408e60806f 0x284c01b89810142)))) (q (q (q (w 0x33c6bf86970fe6 0x160108005003e 0xa3429380bd16fd 0x18740b9401f866a) (w 0x65458d812e8043 0x3b421088090166 0x25c00f80210d62 0x7e0338147066a)) (q (w 0x29b43b481190c4d 0x2f44293880316fe 0xcd4146861d0042 0x263408c8b66806f) (w 0x200c0dd86930ed2 0x1ac407684211012 0x1c2c3a2801f006e 0x2f240f1807303d2))) (q (q (w 0x1f1c40a81ad04a2 0x51c14680a1066a 0x7e2c98067012e 0x9445e4818d036d) (w 0x205421081ad15ae 0xcd40d488290f8e 0xde2c9828d0142 0x2c7c40a81791d01)) (q (w 0x18f401b4051975e 0x19c0a3801f0c0e 0xde0548bae803f 0x63459389fd04a2) (w 0x27444e788091006 0xd44d084210962 0x1a9c07580950002 0x124c02d801f0626)))))) (q (q (q (q (q (w 0x1406f8067003a 0x1dd4668805c803f 0xb2054c0a106b6 0x2a2c35e80930c56) (w 0x6c407380dc805b 0x15144cf807d0076 0x203c375802d0a86 0x365c4d084b1015a)) (q (w 0x1a9c075809501ee 0x7c03380a9028e 0x7e00280a50106 0x28456481c7028d) (w 0x205400f402d9426 0x1406f8067005a 0x94063401f80aa 0x31a012cf3b015a))) (q (q (w 0x1af4049862b00c2 0x2b401280fb1516 0x268c40189fd1e76 0x7c06b8067010a) (w 0x6540a1401f800a 0x8ec22182490326 0x1b0469086bf07ea 0x2841ad8775102a)) (q (w 0x92c6cb4025851a 0x5bc01b402d815a 0x6343ba87c7102a 0x108421389d10052) (w 0x2540008035047a 0x25c00e849301d6 0x37c00f857500ce 0x51c353800500b6)))) (q (q (q (w 0x25c06f8661004a 0x2da014c00500ce 0x3a40c2800f140a 0x7ea01ac03109da) (w 0x1f1412a86410432 0x2042a7848910b6 0x1c7411d805d1bae 0x1dd440a87590fa6)) (q (w 0x20244058803031a 0x3dc4d08421084e 0x124c60380eb012a 0xa401a80770aea) (w 0x37c3308025028e 0x7400f809700ce 0x940a3802d000a 0x25c03380df0cc2))) (q (q (w 0xf3c02f4025800a 0xe340ff402d812e 0x169421383f90eea 0xb4075809501ee) (w 0x1d8c2e8818d0136 0x88c05683f51636 0x8bc145805f0266 0x16bc012809301ce)) (q (w 0x25c00e84930052 0x37c00f857500ce 0x3214100401d800a 0x7e52d835b0f32) (w 0x51c3e98063038d 0x2db405d873f003e 0x27f440786eb1016 0x10840c689a31006))))) (q (q (q (q (w 0x214308823d01be 0x7600e800500ce 0x7e2368d770269 0x432006c3710019) (w 0x965098ce31792 0xcc2014ca391271 0x351a016c03f0186 0x1cf4192403586d2)) (q (w 0x160828004806f 0x148409a838f006d 0x7e400e40378a3e 0xa7c002c00500ce) (w 0x20ec3308116803b 0x362a01dce611276 0x1a5c3f98a1300b2 0x25dc4278032807f))) (q (q (w 0x145c29089c313fa 0x2d1c3f987f90fe2 0xfc53c40338d2e 0xce53c832f0066) (w 0x52201fc17f0591 0x42404387e10272 0x4fc27682131cba 0x21c03689b480bf)) (q (w 0x18609e84a90736 0xcc34b87f31486 0xee0eb803a80c7 0x148428f8d5b007d) (w 0x362c1ad83810706 0x284c1978a19007f 0x1bac3f889fd0fe6 0x1fcc5218a770ffa)))) (q (q (q (w 0xee01d80630d2e 0x67c0cd8dcb00c9 0x17c2544063800a 0x36a02fc13d095a) (w 0x23cc2f382511976 0x27f43fc89c31276 0x1fcc5218a770fe2 0xcbc01f82ce80cb)) (q (w 0x1fc44fe8a1300ca 0x290c53b87fd0dd6 0x17c01d86970fe6 0x13ec5c9403f8066) (w 0x2d44948ac3065e 0xcc5ed806100ca 0x1fc44fe871f1426 0x1a5c3f98a4314ee))) (q (q (w 0x11c019c03f0076 0x4d424b81668077 0x2d4c19c847d0742 0x3843f88b490d62) (w 0x1fcc52185931426 0x2d401fc0590d2e 0x1840198e6880c3 0x1fcc52185e714ee)) (q (w 0xee01d85750d2e 0x2dac11d850f0701 0x27f43758caf17ce 0x1ff42f785291426) (w 0x1a5c16787f30fe2 0x24ec7118959065e 0xce019803b10a6 0x9401f403b9cce))))))) (q (q (q (q (q (q (w 0x284c07087f91386 0x179c3f889fd0b26 0x1fcc5218a77016a 0xcc088803b0d2e) (w 0xce0d28004804b 0x35f201dc29b041d 0x834498403f86b2 0x14c49e40619266)) (q (w 0x3540944065800a 0x19e1498c010586 0xa428b8a8112f5 0xc1404640299a4a) (w 0xcb405f4083800a 0x92046c0fd0a3a 0x29c002409b81a6 0x188429d80c08143))) (q (q (w 0xcc03d80391b96 0xeac3d5802f0396 0xbe00284790b9e 0x140e2830502c1) (w 0xcc0a88e0a8073 0x11e42e7813d013a 0x162411c8b908153 0x72c705814d0156)) (q (w 0x2ae23c85cf0066 0x10c08981550151 0x29c054c039005e 0x2ce00280250136) (w 0x372c29d80570181 0x192c5bb803300f6 0x1423c85cf0756 0x284c6c58e66816b)))) (q (q (q (w 0x2ddc01940b7902a 0x196c03d40bb8b9e 0xa04342823100ae 0x18ac05d8dcb033e) (w 0x2d403680b70bc2 0x173c1d580b30132 0x14012809b08f2 0x146298620816b)) (q (w 0x8d411980ca816f 0x173c05b80c10116 0x128a045c00508f2 0x32c6ab8151046a) (w 0x674062809d075e 0x314c01984a9039e 0x1423c85cf027a 0x2cc05a808b02aa))) (q (q (w 0x9405380250136 0xc744ae408b800a 0x394329810e8137 0x399a04ec9ef0412) (w 0x145401940a7863a 0x26e04d89328167 0x2d667b80a71a3d 0x106402f8187177d)) (q (w 0x14540438af7170a 0x1a5c3f98a131a4a 0x175c02540b78116 0x184468f40bb800a) (w 0x9405b809d0116 0x2dc521809d016a 0x9404586970fe6 0x9405080b702aa))))) (q (q (q (q (w 0x387c540891c813b 0x69c50989a91942 0x1a5c63f87f30fe2 0x27bc06881590ca6) (w 0x27417c808b133e 0x211c05340b5804a 0x27f40f781eb09be 0xbe40458e790fe2)) (q (w 0x29e04380b5013a 0x267c2a18a331de1 0x29c04e808b004a 0x178475581ec816b) (w 0x284c4fe89a91d36 0x2d473c87f30fe2 0x22e045809d014e 0x31a015c2930055))) (q (q (w 0x184467b409d8116 0x376c048800a814f 0x18840c083db009e 0x192c0188c5309da) (w 0x9404e8091800a 0x35941c040b58116 0x94c12480d1058e 0x1fc2a18017098a)) (q (w 0x1bac2f08bdb144a 0x1fc43fe89fd1352 0x16bc05a82f90d2e 0x9433080870bd6) (w 0x11341248016816b 0x26ac1ad8be70702 0x286401a851b0d5a 0x19842f580250b5e)))) (q (q (q (w 0x1ff437587f113fa 0x284c05a8f391b16 0x21c04586970fe6 0xda00bc08b007a) (w 0x148428f81350076 0x12b400984a8806b 0x4c421809a8027 0xa469285150a36)) (q (w 0x1a5c3f98a13010e 0x24aa00bc0170116 0x15d406340298056 0x1fcc5218595004e) (w 0x942d780290d2e 0x1fc44d489fd0116 0x1a5c3f98a4319ee 0xf42014c01700da))) (q (q (w 0x2f6c19d85250c86 0xa2015c9390bc2 0x284c3588b490cc2 0x5c03686970fe6) (w 0x16542ba80268053 0x2e1402580290056 0x284c4fe8cf70d62 0x2d243f987f11486)) (q (w 0x124c00b806d0d2e 0x9600280250ba2 0x17c062802900c9 0x9434b87f3013a) (w 0x22c01e8493002e 0x182012c01702aa 0x284c3588b85065e 0x2a54013c06d1486)))))) (q (q (q (q (q (w 0x9600b808b004a 0x2b6c33284f908c5 0x2be42498eb91b1e 0x9c6548e510c5e) (w 0x2db44fe8cf7170a 0x1fe43f88a431426 0x1a5c5a481230fe6 0x1b4045802515ee)) (q (w 0x314c26b4017802e 0x1fc0164025800a 0x1140f080e2804f 0xc140e28cb91bee) (w 0x56c0774029800a 0x239c33d88da8057 0x21c036810b0602 0x4ac472402d802e))) (q (q (w 0xb400b830111b6 0x7540de8008805b 0x18c15a83510502 0x2600284ed18a6) (w 0x6f401bc28103a9 0x940d281cf00c6 0x73a01dc005007a 0x314c0de819b006e)) (q (w 0x239a01bc005034a 0x18ac5ac404b8602 0x75434286b3034e 0xad450482810652) (w 0x177423c81cf0a2a 0xf4012803b00c6 0x1400b82db0012 0x9600b802d0096)))) (q (q (q (w 0xeec08584991bd1 0x13b4109808702b6 0x5c025800501de 0x2c9c5ba80a28077) (w 0x202414c85430aaa 0x1acc0b48cdf0c8a 0xcbc2c9851b00ea 0xc0446d88df06b6)) (q (w 0xec00b81d7057a 0x5c016804b004a 0x23da012c025019a 0x944fc402d85fe) (w 0x10400b4025802e 0x5c01280408077 0x945ca89f8804b 0x9601d801705b6))) (q (q (w 0x367201dc4eb1919 0xa401e405f8602 0x32e405d8e4f04d2 0x104012805f1be2) (w 0x5c4fc8005002e 0x2162012c081002f 0x11dc2c4405f814e 0x7e05c801e80c3)) (q (w 0x256454983ad01b5 0x147c42188f7005a 0x1fc086402d8a36 0x1d6182800480cb) (w 0x12045c19b0009 0xd2c002409b833a 0x28e15b8004813b 0x65a053c2bb0009))))) (q (q (q (q (w 0x32400240b5803a 0x2e65a08004816f 0x1205ecdf10009 0x32c00240bf9972) (w 0x30e55880048183 0x12063cb650009 0x15c002405380a6 0x32629d800480af)) (q (w 0x12065cc530009 0x13c002407b80f6 0x7600e818e800b 0x1a5c3f889fd004d) (w 0x13e3538016804f 0xc0408b40cf80da 0x762f9801c81a3 0x14543f980190951))) (q (q (w 0x15e200ccb490d2e 0x64085804b00a6 0x10400c404b80ea 0x33c0278a010096) (w 0x3401580468097 0xae00b80751662 0xaa023c0d112b1 0x11c46f402b8096)) (q (w 0x13ac08b88e6808f 0x1fcc5218a77008e 0x198401580411cf2 0x3672015c04b03ae) (w 0x334025802b0076 0x194617402b8096 0x27f43fc89c30686 0x1fcc5218a770fe2)))) (q (q (q (w 0x2d1c5a482290d2e 0xb601589f9005a 0x1b401589f90031 0x9200cc04f1402) (w 0x135a00cc019005a 0x73a015c01902fa 0xca40538ed7016e 0xcc358808b037e)) (q (w 0x2d243f985151426 0x5c01c80411cf2 0x19d433b8586805b 0x6c0fa877d1b96) (w 0x18c0df8b771552 0x174468e80cb000a 0xb402283b10037 0x13c03680190056))) (q (q (w 0x25e4011801e8057 0x33dc3f889fd11fa 0x284c35881231486 0x9428b86970fe6) (w 0x1b401589f91692 0xf4c060401f809e 0x1e4089839b0156 0x2d2428a80430032)) (q (w 0x1fcc50986b10652 0x1b401589f90d2e 0x2e42011c01f009e 0x8541b780051382) (w 0x3c0b683db139a 0x5c2768181091a 0x302016c0cb0062 0x12a41cd802d1c56)))))))) (q (q (q (q (q (q (q (w 0x1fc44fe85150032 0x284c35883291486 0x27e45a486970fe6 0x7c027806d0056) (w 0x284011803d0046 0x296c013401f8032 0x25e402988148047 0xb4431585190d7e)) (q (w 0xd5400783dd0062 0x2fc05e8b31001a 0x13c036801700ea 0x72006c019004a) (w 0x1454290851f1486 0x39e45a48af70fe6 0x1b400f800d0082 0x360eb8025009e))) (q (q (w 0x28c04e806309ad 0xdc46e0807b0186 0x1d405f80bd0106 0x27f40f24017802e) (w 0x3400b8e790fe2 0x94027801f0032 0x5e011897a801b 0x32c0a783f7020d)) (q (w 0xd0400b80130952 0x145c52189fd00be 0x1fcc3f885150a42 0x27e434b8b4915ee) (w 0x1b400f8019015e 0x4e0068025009e 0xd044fe80231a3d 0x1fc42908a4300be)))) (q (q (q (w 0x1a5c5a48af70fe6 0x13c036801f13f2 0x284009800d004a 0x4e04b800d8032) (w 0x361200bc08701d5 0x6600680950002 0x51c052812b010d 0x46d2401d801a)) (q (w 0x7400fc00d01d6 0x7a00ec00d028e 0x34011c147010e 0x2603a8008804b) (w 0x6cc38f81990069 0x3c42f08ac7102a 0x85c14086850c56 0xcbc23c85dd039e))) (q (q (w 0x1ac049814706b6 0x19a013c00d0026 0x205c248848f0ec6 0x164c5ed8069077e) (w 0x16c049814706b6 0xb32015c00d0026 0x7a4010852102ca 0xac2b885550aa6)) (q (w 0x104013807d036a 0x1884004809300d6 0xcbc02d85930196 0x7402e85eb06b6) (w 0x4c0128147003e 0xdc01e4009801a 0x337c034851500ea 0x2403b84890a9e))))) (q (q (q (q (w 0x3400e8147004a 0x2d407a821e8013 0x841d0808f094a 0x78c0f480f90e52) (w 0x15543cf86eb011a 0x202440786450c8e 0xa6c14c80f119be 0x5a428d84831a92)) (q (w 0x51c1ad832f0b26 0x8c009800d00e2 0x16c0eb800900ba 0x81401a4009801a) (w 0xfc0c4842905a6 0x2c6c38f86eb13ee 0x205c40a881b103a 0x4d40c1839b009a))) (q (q (w 0x1454290851f0952 0x2a4c1ad832f0b26 0x7600982fd075a 0xe042d381d90b6d) (w 0x2c9c37580210776 0x59426181e91636 0x150c2aa8809101e 0x337c50c82cd0c8a)) (q (w 0x164c043801d01e2 0x17ac0a3835b065e 0x4c02e82fd075a 0x2e5c6c5401d801a) (w 0x155437584288047 0x3c466f880f0c8a 0x914012851b1a92 0xcbc2c9801d00e2)))) (q (q (q (w 0x2a4c0a3801f06b6 0x17402d8009015a 0x7a200ec00d0026 0x2c9c058817f078e) (w 0x205c40e861b0a42 0x153c42d8d3919be 0x17400e8077004a 0x240568a93075a)) (q (w 0x16c2c9814706b6 0x204004c00d0026 0x15143538018803b 0x24052801d0a2e) (w 0x2cc40ad401f801a 0x842012c07509da 0x1c6c079810300de 0x1d4408e81d1094a))) (q (q (w 0xa540018d9b0666 0x284c39082570dd6 0x187430d879f0d26 0x36b440b8815103a) (w 0x4c28d84831516 0x12940798210804f 0x203c1d0879f0dd6 0x74c6b880151012)) (q (w 0x1cc0f487510042 0x146c1b9848303c6 0x15542a981b50026 0x24c02080e7004e) (w 0x164c03880ef004a 0x340eb805d0626 0x372c3be8060802b 0x31c59880b902da)))))) (q (q (q (q (q (w 0x32c031807509da 0xa5c19d809e8043 0x13f43498a130972 0x9e40b88150a42) (w 0x468682ef1bfa 0x39c353809501d6 0x198400a80210126 0x7c004805b0b26)) (q (w 0x560068013003a 0x7a439e855300a1 0x148428f817f026a 0x2c9c6cf401f8026) (w 0x11c400c88090a86 0x66006809500b6 0x4d42aa873d00a1 0x64290851f003e))) (q (q (w 0x1a9c04a80eb0002 0x4c189805b0b26 0x2a4c00e8009001a 0x16c00a80ad075a) (w 0x1d140284015801a 0x2054509833b0006 0x2540758001175e 0xc4c02d85930d4e)) (q (w 0x1dc00e854f0012 0x60068013002a 0xe00080751729 0x10409280171ba1) (w 0x51c02e80030126 0x162004c00d014a 0xd6c17e8dd10092 0x1740528009015a)))) (q (q (q (w 0x6a004c00d028e 0x560008099008a 0x284c40b81a102bd 0x1dc57887610ec6) (w 0xc1ad8093002a 0x34004814700ba 0x12a40aa813c8007 0x3ac07b80230736)) (q (w 0x2405481470122 0x2a401e800d0002 0x2a00bc0090002 0x17fc325851503fa) (w 0x362c0af8a19063e 0x142c63c8a130e3e 0x24c1ad832f0002 0x46c11f400b801a))) (q (q (w 0x28645c9885b0c36 0x1c7c40b8d8b0676 0x2bc43b087631426 0x24c035800b00ee) (w 0xcbc1ad82fd002e 0x242ba8003015a 0x4c02e8493028e 0x5f40004003801a)) (q (w 0x204001400980aa 0x32402b8afc8017 0x14546e584a71b0a 0x100404a854f0156) (w 0xbc02180770226 0x173c01c850b08f2 0x3400580090002 0x3b7404d8dca802f))))) (q (q (q (q (w 0xb642608005042a 0x7346658d871bee 0x32c328800f02da 0xc01884ed01d2) (w 0x3400b80010012 0x12007c017007a 0x24000850b0112 0xa540984005801e)) (q (w 0x2c0c25f8515052e 0x1d8c3d287210066 0x205c40a803d0022 0x153c24480d9199a) (w 0x42d7800500ee 0x3c049800b00ba 0x1f02002c00d0026 0xe741dd8b8b0726))) (q (q (w 0x150c07c84c30812 0x1fc34882970c86 0x205463c82211516 0x3ac07b819100a6) (w 0x1a9c03e80c5012a 0xc000850b002a 0x104049800b0012 0x140b8800f01ce)) (q (w 0x274c04a4003801a 0x1c2e4862b0c96 0x12fc14b81a70776 0x1f442e78b03058e) (w 0xf400887630f4a 0x3646668817102a 0xc03b854f0912 0x104073800502e2)))) (q (q (q (w 0x16bc005800f0126 0x4c006805d0002 0xc05080008007 0x400680848003) (w 0x3400080d68007 0x1e3088002800b 0x1400680e90179 0xddc0148dc28013)) (q (w 0x1d40ab821d0ca6 0x2ec05f80bd038a 0x5142b8400b800a 0x350c69c80ff0202) (w 0x1ac00180131b4a 0x21c003800b0126 0x2e353800d028e 0xd6c197814b04c1))) (q (q (w 0x340a3800b015a 0x252005c6a70006 0x3692007c00b001a 0x4005814708de) (w 0x204008c007001a 0x117c4cf807c802b 0xf7405282d109de 0x2f4004805d0062)) (q (w 0x260068005017e 0xd0c3e8844914b1 0x1f741b083630682 0x9e4302846516a2) (w 0x3c001846f015a 0x2c00680010026 0xbbc059803c802f 0x44237800903be))))))) (q (q (q (w 0x5c05e835500ea 0x140068007002a 0x292004c0010016 0x1b1403e8545004a) (w 0x1dc58d89fd19d6 0x35c409b88091006 0x2f41aa800900e2 0x442378015002e)) (q (w 0x14001800f001a 0x16000800b000e 0x88417780271c05 0x24c23780f701ce) (w 0x4c0078015000a 0x2c00680070006 0x2 0x0))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1030 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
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
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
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
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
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
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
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
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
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
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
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
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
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
  intro h32 h44 h50 h52 h58 h59 h61 h62 h63 h64 h76 h114 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u126 := (R u62 Z3158 62)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2473765 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3868,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1027 u5 5),(R Z1851 u108 108),(R u50 Z2754 50)⟩,⟨⟨(R u71 Z311 71),Z3958,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1202,(R u57 Z2067 57),Z2906⟩,⟨⟨Z599,Z4043,Z599,Z599⟩,(R u32 Z1394 32),Z2287,Z3385⟩,⟨⟨(R u65 Z830 65),Z4154,(R u65 Z830 65),(R u65 Z830 65)⟩,(R (R u32 Z1609 32) u64 64),(R Z2459 u64 64),Z3632⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3897,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u6 Z1071 6),(R u6 Z1923 6),Z2783⟩,⟨⟨(R u1 Z377 1),Z3981,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1274,(R u44 Z2132 44),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨(R u6 Z651 6),Z4066,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1451 u61 61),(R u62 Z2339 62),Z3467⟩,⟨(R Z894 u114 114),(R u50 Z1701 50),(R u57 Z2506 57),Z3712⟩⟩,⟨⟨⟨Z163,Z3916,Z163,Z163⟩,Z1110,(R u7 Z1968 7),(R u63 Z2820 63)⟩,⟨⟨Z437,Z3999,Z437,Z437⟩,(R Z1344 u59 59),Z2214,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u7 Z701 7),Z4087,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u62 (R u32 Z1496 32) 62),(R Z2381 u126 126),Z3521⟩,⟨Z929,Z1754,Z2639,Z3782⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3939,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1150 71),Z2005,Z2859⟩,⟨⟨Z513,(R Z4022 u76 76),Z513,Z513⟩,Z1378,(R u44 Z2234 44),Z3328⟩,⟨⟨(R u32 Z745 32),Z4123,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u63 (R u32 Z1543 32) 63),Z2412,Z3574⟩,⟨(R Z975 u52 52),Z1795,(R Z2694 u114 114),Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3876,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1035,Z1869,(R u50 Z2759 50)⟩,⟨⟨Z315,Z3962,Z315,Z315⟩,(R Z1215 u96 96),(R u57 Z2076 57),Z2910⟩,⟨⟨Z610,Z4049,Z610,Z610⟩,Z1410,(R Z2300 u61 61),Z3413⟩,⟨⟨(R u50 Z849 50),Z4162,(R u50 Z849 50),(R u50 Z849 50)⟩,(R u1 Z1644 1),(R Z2483 u108 108),Z3645⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3902,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u6 Z1077 6),(R u70 Z1938 70),(R (R Z2805 u114 114) u126 126)⟩,⟨⟨(R u65 Z399 65),Z3985,(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1292 u58 58),(R (R (R Z2164 u105 105) u108 108) u122 122),(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨(R u70 Z664 70),Z4071,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1481,(R u62 Z2346 62),Z3491⟩,⟨Z900,Z1715,(R (R (R u50 Z2565 50) u52 52) u58 58),Z3735⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3920,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u7 Z1120 7),(R u7 Z1976 7),Z2829⟩,⟨⟨Z466,Z4005,Z466,Z466⟩,(R Z1348 u59 59),(R (R Z2221 u108 108) u123 123),Z3307⟩,⟨⟨(R u71 Z714 71),Z4105,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1512,(R u63 Z2388 63),Z3534⟩,⟨Z937,Z1768,(R Z2645 u123 123),Z3787⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z3944 u76 76),(R u7 Z286 7),(R u7 Z286 7)⟩,(R u71 Z1156 71),Z2025,(R Z2882 u52 52)⟩,⟨⟨(R Z522 u76 76),(R Z4027 u76 76),(R Z522 u76 76),(R Z522 u76 76)⟩,(R u32 Z1382 32),(R u44 Z2238 44),Z3337⟩,⟨⟨(R u32 Z758 32),Z4128,(R u32 Z758 32),(R u32 Z758 32)⟩,(R u63 Z1550 63),Z2421,Z3589⟩,⟨Z981,(R u44 Z1801 44),(R Z2699 u114 114),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3880,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1051 u69 69),(R Z1900 u69 69),(R u62 (R u50 Z2764 50) 62)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3968,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u57 Z1226 57),(R u57 Z2083 57),(R u57 Z2928 57)⟩,⟨⟨(R Z627 u69 69),Z4054,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1427 u76 76) u96 96),(R u125 Z2316 125),Z3434⟩,⟨(R u50 Z858 50),(R u1 Z1655 1),(R Z2487 u108 108),Z3668⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3906,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u70 Z1093 70),(R u70 Z1947 70),Z2810⟩,⟨⟨Z422,Z3991,Z422,Z422⟩,Z1307,(R (R Z2168 u105 105) u122 122),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩,⟨⟨(R u70 Z676 70),Z4078,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1486,Z2359,Z3505⟩,⟨Z907,Z1741,Z2607,Z3758⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3924,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u7 Z1127 7),(R u71 Z1991 71),Z2839⟩,⟨⟨Z474,Z4009,Z474,Z474⟩,Z1365,(R u44 Z2226 44),Z3317⟩,⟨⟨(R u71 Z723 71),Z4110,(R u71 Z723 71),(R u71 Z723 71)⟩,(R (R Z1531 u96 96) u126 126),Z2395,Z3550⟩,⟨Z947,Z1777,Z2680,Z3803⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3948,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u32 Z1172 32),Z2042,Z2890⟩,⟨⟨(R u44 Z534 44),Z4033,(R u44 Z534 44),(R u44 Z534 44)⟩,(R u32 Z1386 32),(R u44 Z2242 44),Z3372⟩,⟨⟨Z792,Z4135,Z792,Z792⟩,Z1572,(R Z2433 u127 127),Z3613⟩,⟨Z998,Z1826,Z2712,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3884,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u6 Z1060 6),(R u6 Z1912 6),(R u62 Z2768 62)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3973,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u57 Z1234 57),Z2124,Z3096⟩,⟨⟨(R u6 Z638 6),Z4059,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1433,Z2333,Z3445⟩,⟨Z872,(R u65 Z1679 65),(R u57 (R u50 Z2497 50) 57),Z3696⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3910,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u70 Z1100 70),Z1958,(R u63 Z2814 63)⟩,⟨⟨Z428,Z3995,Z428,Z428⟩,(R (R Z1319 u89 89) u122 122),(R u44 Z2179 44),(R (R u62 (R Z3184 u58 58) 62) u64 64)⟩,⟨⟨(R u7 Z688 7),Z4082,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u62 Z1491 62),Z2368,Z3512⟩,⟨Z921,(R Z1745 u114 114),(R Z2620 u59 59),Z3775⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3931,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u71 Z1142 71),(R u71 Z2000 71),(R Z2854 u127 127)⟩,⟨⟨Z484,(R Z4017 u76 76),Z484,Z484⟩,(R (R Z1374 u89 89) u123 123),(R u44 Z2230 44),Z3321⟩,⟨⟨(R u71 Z730 71),Z4117,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u32 Z1537 32),(R u63 Z2401 63),Z3566⟩,⟨Z952,Z1784,Z2690,Z3825⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3952,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u32 Z1181 32),Z2054,Z2896⟩,⟨⟨Z580,Z4038,Z580,Z580⟩,Z1390,Z2278,Z3378⟩,⟨⟨(R u1 Z804 1),Z4142,(R u1 Z804 1),(R u1 Z804 1)⟩,(R (R Z1585 u96 96) u127 127),Z2437,Z3617⟩,⟨Z1002,(R Z1846 u108 108),(R Z2725 u61 61),Z3862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3873,(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z1030 u5 5),Z1860,(R u62 Z2755 62)⟩,⟨⟨(R u71 Z312 71),Z3959,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1210 u96 96),(R u57 Z2070 57),Z2907⟩,⟨⟨(R Z601 u5 5),Z4044,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1395,Z2289,Z3386⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4155,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R (R u32 Z1610 32) u64 64),Z2464,Z3633⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3899,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u6 Z1073 6),(R u6 Z1924 6),(R (R Z2800 u114 114) u126 126)⟩,⟨⟨(R u1 Z379 1),Z3982,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1275,Z2135,(R (R Z3103 u108 108) u123 123)⟩,⟨⟨(R u6 Z653 6),Z4067,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1452 u61 61),(R u62 Z2341 62),Z3469⟩,⟨(R Z896 u114 114),(R u50 Z1705 50),(R u50 Z2548 50),Z3713⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3917,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u7 Z1113 7),(R u7 Z1971 7),(R u63 Z2821 63)⟩,⟨⟨Z440,Z4000,Z440,Z440⟩,(R Z1345 u59 59),(R (R (R Z2217 u105 105) u108 108) u123 123),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R u7 Z704 7),Z4102,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u62 (R u32 Z1497 32) 62),Z2382,Z3522⟩,⟨Z931,Z1758,(R (R Z2641 u113 113) u123 123),Z3783⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3940,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1152 71),Z2011,Z2863⟩,⟨⟨Z516,(R Z4023 u76 76),Z516,Z516⟩,Z1379,(R u44 Z2235 44),Z3331⟩,⟨⟨(R u32 Z749 32),Z4124,(R u32 Z749 32),(R u32 Z749 32)⟩,(R u63 (R u32 Z1544 32) 63),Z2413,Z3575⟩,⟨(R Z976 u52 52),Z1798,(R Z2695 u114 114),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3877,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1037,(R Z1874 u5 5),(R u50 Z2760 50)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3963,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u57 Z1220 57),(R u57 Z2078 57),Z2911⟩,⟨⟨Z618,Z4051,Z618,Z618⟩,Z1416,(R Z2301 u61 61),Z3415⟩,⟨Z850,(R u1 Z1647 1),(R Z2484 u108 108),Z3651⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z3903 u76 76),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1079,(R u70 Z1940 70),Z2806⟩,⟨⟨(R u65 Z405 65),Z3986,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1293 u58 58),(R (R Z2165 u105 105) u108 108),(R (R (R u125 Z3155 125) u126 126) u127 127)⟩,⟨⟨(R u70 Z667 70),Z4072,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u32 Z1482 32),(R u62 Z2348 62),Z3495⟩,⟨Z902,Z1721,(R (R u50 Z2566 50) u58 58),Z3746⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3921,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u7 Z1122 7),(R u7 Z1977 7),Z2833⟩,⟨⟨(R Z468 u76 76),Z4006,(R Z468 u76 76),(R Z468 u76 76)⟩,Z1353,(R (R Z2222 u105 105) u123 123),(R (R (R Z3312 u96 96) u126 126) u127 127)⟩,⟨⟨(R u71 Z717 71),Z4107,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1513,(R u63 Z2390 63),Z3545⟩,⟨Z939,Z1769,(R (R Z2646 u113 113) u123 123),Z3789⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3945,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1158,Z2028,(R Z2883 u64 64)⟩,⟨⟨Z528,(R Z4028 u76 76),Z528,Z528⟩,Z1383,(R u44 Z2239 44),Z3339⟩,⟨⟨Z761,Z4129,Z761,Z761⟩,(R u63 Z1552 63),(R Z2429 u127 127),Z3591⟩,⟨Z982,(R u44 Z1804 44),Z2700,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3881,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1053 u69 69),(R Z1901 u69 69),(R u50 Z2765 50)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3969,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u57 Z1229 57),Z2117,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R Z628 u69 69),Z4055,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1428,(R Z2324 u105 105),Z3437⟩,⟨(R u50 Z860 50),Z1661,(R u57 (R u50 Z2490 50) 57),Z3670⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3907,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u70 Z1095 70),(R u70 Z1949 70),(R u63 Z2811 63)⟩,⟨⟨Z424,Z3992,Z424,Z424⟩,Z1309,Z2170,(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64)⟩,⟨⟨(R u70 Z677 70),Z4079,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1487,Z2360,Z3508⟩,⟨Z913,(R Z1742 u114 114),(R (R Z2615 u52 52) u59 59),Z3759⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3927,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u7 Z1129 7),(R u71 Z1993 71),Z2844⟩,⟨⟨Z477,Z4010,Z477,Z477⟩,(R (R Z1370 u89 89) u123 123),(R u44 Z2227 44),Z3318⟩,⟨⟨(R u71 Z726 71),Z4113,(R u71 Z726 71),(R u71 Z726 71)⟩,(R (R Z1533 u96 96) u126 126),(R u63 Z2396 63),Z3555⟩,⟨Z948,Z1778,Z2681,Z3806⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3949,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u32 Z1174 32),Z2043,Z2893⟩,⟨⟨(R u44 Z540 44),Z4034,(R u44 Z540 44),(R u44 Z540 44)⟩,(R u32 Z1387 32),(R u44 Z2243 44),Z3373⟩,⟨⟨(R u1 Z795 1),Z4136,(R u1 Z795 1),(R u1 Z795 1)⟩,(R (R Z1582 u96 96) u127 127),(R Z2434 u127 127),Z3614⟩,⟨Z999,Z1828,Z2713,Z3859⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3885,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u6 Z1063 6),(R u6 Z1914 6),(R u62 (R u50 Z2770 50) 62)⟩,⟨⟨(R u1 Z370 1),Z3974,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u57 Z1235 57),Z2126,(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨(R u6 Z642 6),Z4060,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1434,(R u62 Z2335 62),Z3446⟩,⟨Z873,Z1693,(R u57 Z2499 57),Z3707⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3911,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u70 Z1102 70),(R u7 Z1962 7),(R u63 Z2815 63)⟩,⟨⟨Z431,Z3996,Z431,Z431⟩,(R (R Z1320 u89 89) u122 122),Z2181,(R u63 Z3231 63)⟩,⟨⟨(R u7 Z694 7),Z4084,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u32 Z1492 32),Z2377,Z3515⟩,⟨Z924,Z1746,Z2626,Z3776⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3932,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u71 Z1144 71),(R u71 Z2002 71),(R Z2856 u127 127)⟩,⟨⟨Z493,(R Z4018 u76 76),Z493,Z493⟩,Z1375,(R u44 Z2231 44),Z3323⟩,⟨⟨(R u71 Z732 71),Z4118,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u63 (R u32 Z1538 32) 63),Z2404,Z3568⟩,⟨Z953,Z1786,Z2691,Z3826⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3955,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1186,Z2059,Z2897⟩,⟨⟨Z587,Z4039,Z587,Z587⟩,Z1391,Z2280,Z3380⟩,⟨⟨(R u1 Z806 1),Z4143,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u32 Z1589 32),Z2439,Z3619⟩,⟨Z1003,(R Z1847 u108 108),(R Z2726 u61 61),Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3874,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1031,Z1863,Z2756⟩,⟨⟨(R u71 Z313 71),Z3960,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1213 u96 96),(R u57 Z2072 57),Z2908⟩,⟨⟨(R Z602 u5 5),Z4045,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1403,(R Z2297 u61 61),Z3388⟩,⟨⟨Z845,Z4158,Z845,Z845⟩,(R (R u32 Z1612 32) u64 64),Z2469,Z3641⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3900,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u6 Z1074 6),(R u6 Z1925 6),(R (R Z2801 u114 114) u126 126)⟩,⟨⟨(R u1 Z386 1),Z3983,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1277,(R Z2142 u58 58),(R u125 (R u121 Z3148 121) 125)⟩,⟨⟨Z656,Z4068,Z656,Z656⟩,(R Z1453 u61 61),(R u62 Z2343 62),Z3470⟩,⟨(R Z897 u114 114),(R u50 Z1707 50),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3719⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3918,(R Z189 u76 76),(R Z189 u76 76)⟩,(R u7 Z1116 7),(R u7 Z1973 7),(R u63 Z2823 63)⟩,⟨⟨Z443,Z4003,Z443,Z443⟩,(R Z1346 u59 59),(R (R (R Z2219 u105 105) u108 108) u123 123),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨(R u7 Z706 7),Z4103,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u62 Z1499 62),(R u63 Z2385 63),Z3524⟩,⟨Z933,Z1760,(R (R Z2642 u113 113) u123 123),Z3784⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3942,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u71 Z1153 71),Z2017,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z519,(R Z4024 u76 76),Z519,Z519⟩,(R u32 Z1380 32),(R u44 Z2236 44),Z3333⟩,⟨⟨(R u32 Z751 32),Z4126,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u63 Z1547 63),Z2415,Z3577⟩,⟨(R Z977 u52 52),Z1799,(R Z2696 u114 114),Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3878,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1041,(R Z1875 u5 5),(R u62 Z2761 62)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3964,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u57 Z1223 57),(R u57 Z2080 57),(R u57 Z2926 57)⟩,⟨⟨Z619,Z4052,Z619,Z619⟩,(R (R Z1422 u76 76) u96 96),(R Z2302 u61 61),Z3417⟩,⟨(R u50 Z854 50),(R u1 Z1649 1),Z2485,Z3661⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z3904 u76 76),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u70 Z1086 70),(R u70 Z1944 70),Z2807⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3987,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R Z1294 u58 58),(R (R (R Z2166 u105 105) u108 108) u122 122),(R u62 Z3178 62)⟩,⟨⟨(R u70 Z670 70),Z4073,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u32 Z1484 32),Z2351,Z3496⟩,⟨Z903,Z1724,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3756⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3922,(R u6 Z258 6),(R u6 Z258 6)⟩,(R u7 Z1124 7),(R u7 Z1978 7),Z2836⟩,⟨⟨(R Z469 u76 76),Z4007,(R Z469 u76 76),(R Z469 u76 76)⟩,Z1354,(R u44 Z2224 44),(R (R (R Z3313 u96 96) u126 126) u127 127)⟩,⟨⟨(R u71 Z720 71),Z4108,(R u71 Z720 71),(R u71 Z720 71)⟩,(R (R Z1529 u96 96) u126 126),(R u63 Z2392 63),Z3546⟩,⟨Z942,Z1774,Z2678,Z3792⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3946,(R u7 Z292 7),(R u7 Z292 7)⟩,Z1163,Z2033,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u44 Z531 44),(R Z4029 u76 76),(R u44 Z531 44),(R u44 Z531 44)⟩,Z1384,(R u44 Z2240 44),Z3341⟩,⟨⟨(R (R Z786 u76 76) u96 96),Z4132,(R (R Z786 u76 76) u96 96),(R (R Z786 u76 76) u96 96)⟩,(R u63 Z1553 63),(R Z2431 u127 127),Z3593⟩,⟨Z985,(R u44 Z1810 44),Z2704,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3882,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1055 u69 69),Z1905,(R u50 Z2766 50)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3971,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u57 Z1231 57),(R u44 Z2119 44),Z3052⟩,⟨⟨Z633,Z4057,Z633,Z633⟩,Z1429,Z2329,Z3441⟩,⟨(R u50 Z863 50),(R u65 Z1670 65),(R u57 (R u50 Z2493 50) 57),Z3689⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3908,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u70 Z1097 70),(R u70 Z1950 70),Z2812⟩,⟨⟨Z425,Z3993,Z425,Z425⟩,(R (R Z1317 u89 89) u122 122),(R u44 Z2171 44),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩,⟨⟨(R u70 Z679 70),Z4080,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u62 Z1488 62),Z2362,Z3509⟩,⟨Z916,(R Z1743 u114 114),(R (R Z2616 u52 52) u59 59),Z3762⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3928,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u7 Z1130 7),(R u71 Z1994 71),Z2845⟩,⟨⟨Z480,(R Z4015 u76 76),Z480,Z480⟩,(R (R Z1371 u89 89) u123 123),(R u44 Z2228 44),Z3319⟩,⟨⟨(R u71 Z727 71),Z4114,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1534,(R u63 Z2398 63),Z3563⟩,⟨Z950,Z1780,Z2682,Z3823⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3950,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1176,Z2045,Z2894⟩,⟨⟨(R u44 Z543 44),Z4036,(R u44 Z543 44),(R u44 Z543 44)⟩,(R u32 Z1388 32),Z2276,Z3375⟩,⟨⟨(R u1 Z798 1),Z4137,(R u1 Z798 1),(R u1 Z798 1)⟩,(R (R Z1583 u96 96) u127 127),Z2435,Z3615⟩,⟨Z1000,Z1829,(R Z2721 u61 61),Z3860⟩⟩⟩,⟨⟨⟨⟨Z35,Z3886,Z35,Z35⟩,(R u6 Z1067 6),(R u6 Z1918 6),(R u62 (R u50 Z2771 50) 62)⟩,⟨⟨(R u1 Z373 1),(R Z3979 u76 76),(R u1 Z373 1),(R u1 Z373 1)⟩,Z1237,(R u44 Z2128 44),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u6 Z647 6),Z4063,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1440,Z2336,Z3456⟩,⟨Z876,(R u50 Z1696 50),(R u57 Z2502 57),Z3708⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3912,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u70 Z1103 70),(R u7 Z1965 7),(R u63 Z2817 63)⟩,⟨⟨Z433,Z3997,Z433,Z433⟩,Z1322,Z2183,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u7 Z695 7),Z4085,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u32 Z1493 32),(R Z2379 u126 126),Z3517⟩,⟨Z926,Z1749,Z2627,Z3778⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3933,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u71 Z1146 71),(R u71 Z2003 71),(R Z2857 u127 127)⟩,⟨⟨Z496,(R Z4020 u76 76),Z496,Z496⟩,(R u32 Z1376 32),(R u44 Z2232 44),Z3325⟩,⟨⟨Z735,Z4119,Z735,Z735⟩,(R u32 Z1540 32),Z2409,Z3570⟩,⟨(R Z973 u52 52),Z1789,Z2692,Z3827⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3956,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1193,Z2060,Z2902⟩,⟨⟨Z590,Z4040,Z590,Z590⟩,(R u32 Z1392 32),Z2281,Z3382⟩,⟨⟨(R u1 Z811 1),Z4144,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u32 Z1590 32),(R u44 Z2442 44),Z3620⟩,⟨Z1004,(R Z1849 u108 108),(R Z2749 u113 113),Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3875,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1032,Z1866,(R u62 (R u50 Z2758 50) 62)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3961,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R Z1214 u96 96),(R u57 Z2074 57),Z2909⟩,⟨⟨Z607,Z4048,Z607,Z607⟩,Z1405,(R Z2299 u61 61),Z3390⟩,⟨⟨Z847,Z4159,Z847,Z847⟩,(R (R u32 Z1613 32) u64 64),(R Z2482 u108 108),Z3644⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3901,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u6 Z1076 6),(R u70 Z1935 70),(R (R Z2804 u114 114) u126 126)⟩,⟨⟨(R u65 Z396 65),Z3984,(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1291 u58 58),Z2161,(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨(R u70 Z661 70),Z4069,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1475 u89 89),(R u62 Z2345 62),Z3472⟩,⟨Z898,(R u50 Z1710 50),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3733⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3919,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u7 Z1118 7),(R u7 Z1974 7),(R u63 Z2824 63)⟩,⟨⟨Z457,Z4004,Z457,Z457⟩,(R Z1347 u59 59),(R (R (R Z2220 u105 105) u108 108) u123 123),(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩,⟨⟨Z709,Z4104,Z709,Z709⟩,(R u62 Z1500 62),Z2386,Z3525⟩,⟨Z935,Z1763,(R (R Z2644 u113 113) u123 123),Z3786⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z3943 u76 76),(R u7 Z285 7),(R u7 Z285 7)⟩,(R u71 Z1155 71),Z2023,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R Z521 u76 76),(R Z4026 u76 76),(R Z521 u76 76),(R Z521 u76 76)⟩,(R u32 Z1381 32),(R u44 Z2237 44),Z3335⟩,⟨⟨(R u32 Z755 32),Z4127,(R u32 Z755 32),(R u32 Z755 32)⟩,(R u63 Z1549 63),Z2419,Z3579⟩,⟨Z978,Z1800,(R Z2697 u114 114),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3879,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1043,Z1880,(R u62 Z2762 62)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3967,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u57 Z1225 57),(R u57 Z2081 57),(R u57 Z2927 57)⟩,⟨⟨Z622,Z4053,Z622,Z622⟩,(R (R Z1426 u76 76) u96 96),(R u125 Z2305 125),Z3425⟩,⟨Z856,(R u1 Z1653 1),(R Z2486 u108 108),Z3663⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3905,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u70 Z1091 70),(R u70 Z1946 70),(R u63 Z2808 63)⟩,⟨⟨Z421,Z3988,Z421,Z421⟩,(R Z1295 u58 58),(R (R (R Z2167 u105 105) u108 108) u122 122),(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64)⟩,⟨⟨(R u70 Z674 70),Z4074,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u62 (R u32 Z1485 32) 62),Z2356,Z3501⟩,⟨Z905,Z1730,Z2594,Z3757⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3923,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u7 Z1126 7),(R u71 Z1988 71),Z2838⟩,⟨⟨Z472,Z4008,Z472,Z472⟩,Z1356,(R u44 Z2225 44),(R (R (R Z3314 u96 96) u126 126) u127 127)⟩,⟨⟨(R u71 Z721 71),Z4109,(R u71 Z721 71),(R u71 Z721 71)⟩,(R (R Z1530 u96 96) u126 126),(R u63 Z2394 63),Z3547⟩,⟨Z945,Z1775,Z2679,Z3801⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3947,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u32 Z1168 32),Z2034,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z532,Z4032,Z532,Z532⟩,Z1385,(R u44 Z2241 44),Z3352⟩,⟨⟨(R (R Z791 u76 76) u96 96),Z4134,(R (R Z791 u76 76) u96 96),(R (R Z791 u76 76) u96 96)⟩,Z1571,(R Z2432 u127 127),Z3596⟩,⟨Z986,Z1812,Z2707,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3883,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1057,(R u6 Z1909 6),(R u62 Z2767 62)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3972,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u57 Z1232 57),Z2122,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u6 Z635 6),Z4058,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1430,(R u62 Z2332 62),Z3443⟩,⟨Z866,(R u65 Z1673 65),(R u57 (R u50 Z2496 50) 57),Z3690⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3909,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u70 Z1099 70),(R u70 Z1951 70),Z2813⟩,⟨⟨Z427,Z3994,Z427,Z427⟩,(R (R Z1318 u89 89) u122 122),(R u44 Z2175 44),(R u62 (R (R Z3183 u58 58) u61 61) 62)⟩,⟨⟨Z686,Z4081,Z686,Z686⟩,(R u62 Z1490 62),Z2366,Z3510⟩,⟨Z919,(R Z1744 u114 114),(R (R Z2618 u52 52) u59 59),Z3763⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3929,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u71 Z1139 71),(R u71 Z1997 71),(R Z2853 u127 127)⟩,⟨⟨Z481,(R Z4016 u76 76),Z481,Z481⟩,(R (R Z1372 u89 89) u123 123),(R u44 Z2229 44),Z3320⟩,⟨⟨(R u71 Z729 71),Z4115,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 Z1535 32),(R u63 Z2399 63),Z3564⟩,⟨Z951,Z1783,Z2683,Z3824⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3951,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u32 Z1178 32),Z2051,Z2895⟩,⟨⟨Z548,Z4037,Z548,Z548⟩,Z1389,Z2277,Z3376⟩,⟨⟨(R u1 Z800 1),Z4141,(R u1 Z800 1),(R u1 Z800 1)⟩,(R (R Z1584 u96 96) u127 127),(R u44 Z2436 44),Z3616⟩,⟨Z1001,Z1837,(R Z2722 u61 61),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3895,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u6 Z1069 6),(R u6 Z1920 6),Z2782⟩,⟨⟨(R u1 Z376 1),(R Z3980 u76 76),(R u1 Z376 1),(R u1 Z376 1)⟩,Z1269,(R u44 Z2130 44),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨(R u6 Z648 6),Z4065,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1450 u61 61),(R u62 Z2337 62),Z3458⟩,⟨Z882,(R u50 Z1699 50),(R u57 Z2505 57),Z3710⟩⟩,⟨⟨⟨Z161,Z3915,Z161,Z161⟩,Z1105,(R u7 Z1967 7),Z2819⟩,⟨⟨Z434,Z3998,Z434,Z434⟩,Z1339,(R Z2196 u59 59),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u7 Z700 7),Z4086,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u62 (R u32 Z1494 32) 62),(R Z2380 u126 126),Z3519⟩,⟨Z928,Z1752,Z2630,Z3780⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3934,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1148 71),(R u71 Z2004 71),(R Z2858 u127 127)⟩,⟨⟨Z512,(R Z4021 u76 76),Z512,Z512⟩,Z1377,(R u44 Z2233 44),Z3327⟩,⟨⟨Z739,Z4120,Z739,Z739⟩,(R u63 (R u32 Z1541 32) 63),Z2410,Z3572⟩,⟨(R Z974 u52 52),Z1794,Z2693,Z3828⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3957,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1196,Z2061,Z2903⟩,⟨⟨Z596,Z4042,Z596,Z596⟩,(R u32 Z1393 32),Z2283,Z3384⟩,⟨⟨(R u65 Z821 65),Z4153,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u32 Z1601 32),(R u44 Z2448 44),Z3629⟩,⟨(R Z1025 u5 5),(R Z1850 u108 108),Z2753,Z3866⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
