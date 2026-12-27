import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2294722 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3539321) (lf 286739) (lf 286739)) (lf 7315234853) (lf 14027432133) (lf 69826438291535)) (node (node (lf 30238650327059) (lf 139650460008506) (lf 30238650327059) (lf 30238650327059)) (lf 1387141674337452052) (lf 48933972287513) (lf 2072701)) (node (lf 12684861589) (lf 8389107741) (lf 1794255) (lf 3244303)) (node (lf 10847144912193109418018) (lf 112163609419970) (lf 136904835915977) (lf 3342661))) (node (node (node (lf 630813) (lf 3539327) (lf 630813) (lf 630813)) (lf 4228259887) (lf 1695947) (lf 140203773485231)) (node (node (lf 48930482233365) (lf 131955623329876) (lf 48930482233365) (lf 48930482233365)) (lf 855785096552431766) (lf 121510733373595) (lf 210015244632126)) (node (lf 1302683) (lf 11732412989545260630046) (lf 15101206689) (lf 3522841)) (node (lf 1384489) (lf 15503843527) (lf 61030076801099) (lf 3424597))) (node (node (node (lf 1812111379) (lf 116559507521576) (lf 1812111379) (lf 1812111379)) (lf 8781505959783715651750) (lf 132505178595529) (lf 13577312605488242360368)) (node (node (lf 50031738724379) (lf 139653010145376) (lf 50031738724379) (lf 50031738724379)) (lf 101717107875993) (lf 68725987057741) (lf 17249050865)) (node (lf 2885984291) (lf 17248542909) (lf 1892455) (lf 3408169)) (node (lf 128104984289447) (lf 1044945627757707400) (lf 1941613) (lf 3195235))) (node (node (node (lf 1946361877) (lf 126456051843126) (lf 1946361877) (lf 1946361877)) (lf 450611) (lf 12544200349672429731908) (lf 203416228479026)) (node (node (lf 1946378261) (lf 136355548954736) (lf 1946378261) (lf 1946378261)) (lf 105015911276715) (lf 139103322218653) (lf 3449251)) (node (lf 2751766563) (lf 13356277955) (lf 1071983720075411622) (lf 3522869)) (node (lf 129204361732267) (lf 981897982156300482) (lf 139104396091565) (lf 3408241)))) (node (node (node (node (lf 1335443) (lf 3391869) (lf 1335443) (lf 1335443)) (lf 11611234469) (lf 15906611405) (lf 140203907735787)) (node (node (lf 10268893331) (lf 1638472) (lf 10268893331) (lf 10268893331)) (lf 11437260579666835947558) (lf 66526963769369) (lf 1711436585126035516)) (node (lf 1302559) (lf 16980091067) (lf 17114554527) (lf 3490067)) (node (lf 100617059377319) (lf 1630279) (lf 136905372803241) (lf 3424585))) (node (node (node (lf 1679517) (lf 116558433779736) (lf 1679517) (lf 1679517)) (lf 4228243495) (lf 1958095) (lf 9372026984762366017710)) (node (node (lf 84628054252200188107194376) (lf 123159932829786) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 3825655833) (lf 53332555817045) (lf 17249067199)) (node (lf 1318945) (lf 17114325179) (lf 7181492323) (lf 3277083)) (node (lf 31339370061861) (lf 99135754527527676485877828) (lf 131407546245347) (lf 3277145))) (node (node (node (lf 82814444134824463330082835) (lf 126455112319016) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1369121227842879528) (lf 132506252353737) (lf 141303419347177)) (node (node (lf 10404368998033204142098) (lf 2031736) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 16711622825) (lf 105180088500219139439820828) (lf 17249018081)) (node (lf 6644129827) (lf 17248526513) (lf 13208364209916567371846) (lf 3195179)) (node (lf 128104447385737) (lf 50032947060803) (lf 68726792478797) (lf 3408231))) (node (node (node (lf 10182981046451145187346) (lf 138550679928886) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 3959873587) (lf 12544200349672429617172) (lf 206716307046488)) (node (node (lf 4093911069) (lf 139654620758136) (lf 4093911069) (lf 4093911069)) (lf 855787295844221098) (lf 8265136760400524181660) (lf 3383707)) (node (lf 94569275629730) (lf 15235342531) (lf 62129454243881) (lf 3473719)) (node (lf 102816082649251) (lf 5167996997) (lf 1135037413930401964) (lf 3359091)))) (node (node (node (node (lf 40134926082057) (lf 3506557) (lf 40134926082057) (lf 40134926082057)) (lf 12685025453) (lf 7449731147) (lf 132507192058063)) (node (node (lf 10671546515) (lf 136352864600136) (lf 10671546515) (lf 10671546515)) (lf 101717107957911) (lf 51133398278219) (lf 139104127525053)) (node (lf 4228112411) (lf 16980091037) (lf 1843297) (lf 3277077)) (node (lf 127005338427555) (lf 13490512067) (lf 1117024664621465768) (lf 3490127))) (node (node (node (lf 647199) (lf 126454038577176) (lf 647199) (lf 647199)) (lf 11879702695) (lf 62128917192783) (lf 9372022478413690945710)) (node (node (lf 101715631349911) (lf 136354072559706) (lf 101715631349911) (lf 101715631349911)) (lf 66524279136281) (lf 51133398294605) (lf 17249067261)) (node (lf 1297089471455674396) (lf 17114325167) (lf 7181459491) (lf 3178789)) (node (lf 89462576903014139050622984) (lf 128106595147973) (lf 130307900137643) (lf 3490139))) (node (node (node (lf 10403111059) (lf 138549740404776) (lf 10403111059) (lf 10403111059)) (lf 132503030849709) (lf 6107603027) (lf 9445818464107210014896)) (node (node (lf 102815008776339) (lf 131956831289446) (lf 102815008776339) (lf 102815008776339)) (lf 1531963) (lf 139103053766869) (lf 3187075)) (node (lf 15235063971) (lf 1153025970829394080) (lf 128108608643239) (lf 3178801)) (node (lf 8560081976655523119240) (lf 129206509478091) (lf 13429734148749316948012) (lf 3309929))) (node (node (node (lf 117108525703317) (lf 119859250413626) (lf 117108525703317) (lf 117108525703317)) (lf 12282388643) (lf 14295793812) (lf 1693419987324829752)) (node (lf 6241624093) (lf 855786745484361882) (lf 1843419) (lf 3178765)) (node (lf 1368103) (lf 46734143692867) (lf 66528037642313) (lf 3440955)) (node (lf 837765199746654370) (lf 7315529805) (lf 69826572574827) (lf 3539315)))) (node (node (node (node (lf 11275534473) (lf 3408255) (lf 11275534473) (lf 11275534473)) (lf 15906349229) (lf 14027448519) (lf 140203773485287)) (node (node (lf 1253401) (lf 123159530176596) (lf 1253401) (lf 1253401)) (lf 105015642742935) (lf 1558296054712582170) (lf 1153060608667254972)) (node (lf 12819112095) (lf 69823216705583) (lf 1585320401323032608) (lf 3375385)) (node (lf 1035923583082487970) (lf 15503794375) (lf 1925227) (lf 3227987))) (node (node (node (lf 1695903) (lf 138548666662936) (lf 1695903) (lf 1695903)) (lf 16040452267) (lf 62128917192777) (lf 62129856946225)) (node (node (lf 828746454143238280) (lf 128657893703776) (lf 828746454143238280) (lf 828746454143238280)) (lf 66524279021593) (lf 68725718605853) (lf 141304224751857)) (node (lf 123705863938201) (lf 140200551866527) (lf 15504007331) (lf 3227943)) (node (lf 89464347826477860678582280) (lf 128107132035269) (lf 1071986469458690218) (lf 3408225))) (node (node (node (lf 1220629) (lf 116560447045686) (lf 1220629) (lf 1220629)) (lf 11879686313) (lf 6107586579) (lf 9445818463007429755056)) (node (node (lf 837756402579759250) (lf 131957099724906) (lf 837756402579759250) (lf 837756402579759250)) (lf 11584825526706189451290) (lf 123709890928845) (lf 3260675)) (node (lf 12013887651) (lf 5033730115) (lf 1071984270166999238) (lf 3391797)) (node (lf 32438613270563) (lf 120410416439491) (lf 132507057873069) (lf 3309933))) (node (node (node (lf 1237015) (lf 128655343566906) (lf 1237015) (lf 1237015)) (lf 837769598262853778) (lf 53332287332425) (lf 17181909176)) (node (lf 14832345243) (lf 8389107771) (lf 2089185) (lf 3293453)) (node (lf 56628003282983) (lf 112713432342723) (lf 13282196226605860044872) (lf 3277119)) (node (lf 7315234859) (lf 14027432139) (lf 69826438324327) (lf 3424633))))) (node (node (node (node (node (lf 548883) (lf 3187075) (lf 548883) (lf 548883)) (lf 7315365933) (lf 14832771277) (lf 69826438291503)) (node (node (lf 1252017190694215698) (lf 116561655005256) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 1387139474911428628) (lf 66526426865689) (lf 208915598770268)) (node (lf 14832345237) (lf 11658900734477227884572) (lf 2089179) (lf 3260687)) (node (lf 96218610196643) (lf 116561655931074) (lf 136904835915945) (lf 3211591))) (node (node (node (lf 630829) (lf 92369177608216) (lf 630829) (lf 630829)) (lf 7449485359) (lf 16040714443) (lf 140203773452495)) (node (node (lf 84628054252200188107210772) (lf 136353669906516) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 855784546461073558) (lf 14698504347) (lf 25636626494)) (node (lf 12819095703) (lf 12819325111) (lf 17248821409) (lf 3162395)) (node (lf 26940786663461) (lf 1035941177416278210) (lf 61030076801067) (lf 3490133))) (node (node (node (lf 5570207763) (lf 119858042454056) (lf 5570207763) (lf 5570207763)) (lf 1450033) (lf 132506252353743) (lf 13577312604388730732592)) (node (node (lf 50031738740763) (lf 1884262) (lf 50031738740763) (lf 50031738740763)) (lf 136901614297257) (lf 68725987057693) (lf 17249050849)) (node (lf 6644080675) (lf 17248542905) (lf 61029942616163) (lf 3424553)) (node (lf 128105521160359) (lf 1044949476249747592) (lf 68727060930667) (lf 3309923))) (node (node (node (lf 46731190542357) (lf 128655075131446) (lf 46731190542357) (lf 46731190542357)) (lf 483379) (lf 12544200349672429731860) (lf 1859763)) (node (node (lf 4093878299) (lf 138554572243056) (lf 4093878299) (lf 4093878299)) (lf 105015911276699) (lf 139103053717709) (lf 3482023)) (node (lf 3020234789) (lf 13624713411) (lf 1908841) (lf 3359031)) (node (lf 102815948431523) (lf 1053955576194228418) (lf 1135039063399416012) (lf 3441009)))) (node (node (node (node (lf 1597587) (lf 3416479) (lf 1597587) (lf 1597587)) (lf 12684992683) (lf 8707854109071898132676) (lf 132507192090831)) (node (node (lf 100615985504407) (lf 126457259802696) (lf 100615985504407) (lf 100615985504407)) (lf 11437260579666835947542) (lf 66526426767385) (lf 1711436585126035516)) (node (lf 2214846491) (lf 139100906021037) (lf 2089167) (lf 3178773)) (node (lf 127005338443943) (lf 56630151028807) (lf 132506789159081) (lf 3457353))) (node (node (node (lf 1679533) (lf 119856968712216) (lf 1679533) (lf 1679533)) (lf 7449468967) (lf 1712209) (lf 8855513644349823500462)) (node (node (lf 88520954929301) (lf 1785946) (lf 88520954929301) (lf 88520954929301)) (lf 8120639543) (lf 53332555817037) (lf 17114718399)) (node (lf 53328528793625) (lf 12819292335) (lf 6913024067) (lf 3178785)) (node (lf 26940786647049) (lf 99135754527523827993837576) (lf 131407546245323) (lf 3359067))) (node (node (node (lf 10134659219) (lf 128654135607336) (lf 10134659219) (lf 10134659219)) (lf 1369155862660497452) (lf 1008921229322191048) (lf 132507057856689)) (node (node (lf 102815008792731) (lf 2064508) (lf 102815008792731) (lf 102815008792731)) (lf 16711622809) (lf 123709890978005) (lf 17248952545)) (node (lf 11208532131) (lf 855787295642878112) (lf 13208364209916567371814) (lf 3244331)) (node (lf 128105521225897) (lf 58829979607107) (lf 68726792478765) (lf 3424615))) (node (node (node (lf 86321931657363) (lf 139650191573046) (lf 86321931657363) (lf 86321931657363)) (lf 3691405347) (lf 121510330671253) (lf 206716307046456)) (node (node (lf 6241394717) (lf 139654889193596) (lf 6241394717) (lf 6241394717)) (lf 855787295844221082) (lf 9298167940976811344028) (lf 3178761)) (node (lf 11275640994) (lf 1017924579749298371) (lf 66527500755017) (lf 3522871)) (node (lf 129204361715875) (lf 7315497035) (lf 1135039063399170220) (lf 3391859)))) (node (node (node (node (lf 145140366901257) (lf 3539325) (lf 145140366901257) (lf 145140366901257)) (lf 15906250925) (lf 7449731143) (lf 132507192058031)) (node (node (lf 12282159251) (lf 138551887888456) (lf 12282159251) (lf 12282159251)) (lf 101717107859607) (lf 51133398278171) (lf 140754468831452)) (node (lf 4228112407) (lf 1135011022429847708) (lf 53332555800657) (lf 3211543)) (node (lf 127005875298467) (lf 127007083520195) (lf 1080992019110232232) (lf 3178833))) (node (node (node (lf 647215) (lf 128653061865496) (lf 647215) (lf 647215)) (lf 16040468655) (lf 53331750395977) (lf 1974385)) (node (node (lf 101715094462601) (lf 139652607492186) (lf 101715094462601) (lf 101715094462601)) (lf 3825541145) (lf 68725718605909) (lf 141304358969585)) (node (lf 10805829785) (lf 105015911309487) (lf 13060772241828601151522) (lf 3195173)) (node (lf 89464347826477860678582308) (lf 110514274869385) (lf 131407411962027) (lf 3277149))) (node (node (node (lf 12013723795) (lf 139649252048936) (lf 12013723795) (lf 12013723795)) (lf 11879702697) (lf 5704933443) (lf 8892402629997261095088)) (node (node (lf 120407194820755) (lf 136354877866086) (lf 120407194820755) (lf 120407194820755)) (lf 34638710399003) (lf 121510733455517) (lf 3195139)) (node (lf 11476983971) (lf 1153025970560958624) (lf 131407143526599) (lf 3211569)) (node (lf 8560118005452542083208) (lf 120410282221763) (lf 13429788193594314162220) (lf 3391851))) (node (node (node (lf 85772108734610) (lf 123157785346106) (lf 85772108734610) (lf 85772108734610)) (lf 12282388627) (lf 120960574849172) (lf 141303956185273)) (node (lf 10805813403) (lf 1548349) (lf 15101288655) (lf 3195149)) (node (lf 30239321546787) (lf 46734412128323) (lf 66528037642281) (lf 3506491)) (node (lf 1053937981860438178) (lf 6241755205) (lf 69826572574823) (lf 3252619)))) (node (node (node (node (lf 13423018121) (lf 3441023) (lf 13423018121) (lf 13423018121)) (lf 8707709976289488486564) (lf 1712335) (lf 131407411994831)) (node (node (lf 18143619768341) (lf 1736788) (lf 18143619768341) (lf 18143619768341)) (lf 855785096552530086) (lf 1558295504352788506) (lf 139104060407996)) (node (lf 1319071) (lf 69823216705567) (lf 1585320401054597152) (lf 3408153)) (node (lf 1035927981128999074) (lf 13893165251) (lf 61030211084363) (lf 3277139))) (node (node (node (lf 1695919) (lf 139648178307096) (lf 1695919) (lf 1695919)) (lf 12819226791) (lf 12396644407632502292552) (lf 62129856913489)) (node (node (lf 828750302635278472) (lf 131956428636256) (lf 828750302635278472) (lf 828750302635278472)) (lf 12416639145) (lf 53332555767885) (lf 141304224751841)) (node (lf 15100813469) (lf 140200551833775) (lf 15772442819) (lf 3309863)) (node (lf 89464347826477860678565896) (lf 128106595131529) (lf 1071986469458493610) (lf 3440993))) (node (node (node (lf 1677893651) (lf 119858981978166) (lf 1677893651) (lf 1677893651)) (lf 16174686381) (lf 12470404363979179180050) (lf 811091)) (node (node (lf 981871590655615122) (lf 136355146301546) (lf 981871590655615122) (lf 981871590655615122)) (lf 103916399648939) (lf 139103322218709) (lf 3293443)) (node (lf 15235113123) (lf 6644342851) (lf 1071984270166999206) (lf 3424565)) (node (lf 58827831877675) (lf 129206509461699) (lf 139104127639757) (lf 3342701))) (node (node (node (lf 17044108140563) (lf 131953878499386) (lf 17044108140563) (lf 17044108140563)) (lf 4094058517) (lf 66526963769429) (lf 16712007864)) (node (lf 10805813397) (lf 68723570860077) (lf 1843359) (lf 3326221)) (node (lf 56628540153895) (lf 117111478853827) (lf 136905372803303) (lf 3350935)) (node (lf 3288703013) (lf 13758980293) (lf 61030076833839) (lf 3449251))))) (node (node (node (node (node (lf 548899) (lf 3219847) (lf 548899) (lf 548899)) (lf 90673421238059478307651620) (lf 14832738501) (lf 110620845065368920025317422)) (node (node (lf 1252030385236402194) (lf 119860189937736) (lf 1252030385236402194) (lf 1252030385236402194)) (lf 1387141673934684180) (lf 66526963769417) (lf 208915598770236)) (node (lf 14832607389) (lf 12685107373) (lf 1794207) (lf 3293455)) (node (lf 100616656707747) (lf 116561924366530) (lf 128108608430249) (lf 3227975))) (node (node (node (lf 147339658756124) (lf 100065759117336) (lf 147339658756124) (lf 147339658756124)) (lf 3154468903) (lf 1695943) (lf 140203773452463)) (node (node (lf 84628054252196339615170568) (lf 138552693194836) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 1515577) (lf 120960977551514) (lf 210015244632126)) (node (lf 1302679) (lf 12819325103) (lf 1153045214430625952) (lf 3195163)) (node (lf 31338833174565) (lf 1646665) (lf 13355938164705535475786) (lf 3539285))) (node (node (node (lf 1812127763) (lf 123156577386536) (lf 1812127763) (lf 1812127763)) (lf 62125695688745) (lf 132505178579145) (lf 132507192107185)) (node (node (lf 50031738707987) (lf 1917034) (lf 50031738707987) (lf 50031738707987)) (lf 136901614297241) (lf 68725718556749) (lf 141303956250849)) (node (lf 2886000675) (lf 17248542881) (lf 57731273482279) (lf 3457321)) (node (lf 128104447402121) (lf 1044949476249731208) (lf 62129722712141) (lf 3342691))) (node (node (node (lf 5704458261) (lf 131953610063926) (lf 5704458261) (lf 5704458261)) (lf 417827) (lf 12544182333624451366932) (lf 1851570)) (node (node (lf 6241361947) (lf 139654083887216) (lf 6241361947) (lf 6241361947)) (lf 105015911211163) (lf 139103053717661) (lf 3514795)) (node (lf 1315075283132653602) (lf 15235326147) (lf 66528037642343) (lf 3408183)) (node (lf 129204227498147) (lf 1679437) (lf 1135039063399415980) (lf 3457393)))) (node (node (node (node (lf 1597603) (lf 3441021) (lf 1597603) (lf 1597603)) (lf 15906218155) (lf 1695823) (lf 132507192090799)) (node (node (lf 10671562903) (lf 128656283091016) (lf 10671562903) (lf 10671562903)) (lf 11437233557518980268054) (lf 12691900403601361141784) (lf 141304224653533)) (node (lf 4228128799) (lf 139100906021021) (lf 2089119) (lf 3195157)) (node (lf 127005875314855) (lf 1468216364308684866) (lf 136904835670185) (lf 3195211))) (node (node (node (lf 13691617436) (lf 123155503644696) (lf 13691617436) (lf 13691617436)) (lf 7449600047) (lf 53331750412365) (lf 9372026984762365821102)) (node (node (lf 101715094462613) (lf 126458467762266) (lf 101715094462613) (lf 101715094462613)) (lf 31339772715033) (lf 68725987057755) (lf 140754603065534)) (node (lf 53328528777241) (lf 12819292319) (lf 6913024035) (lf 3211553)) (node (lf 31338833158153) (lf 99135754527527676485877768) (lf 131407546245291) (lf 3391835))) (node (node (node (lf 10403094675) (lf 131952670539816) (lf 10403094675) (lf 10403094675)) (lf 97318524526761) (lf 1080987069898670284) (lf 141303419314353)) (node (node (lf 102814874558611) (lf 2080894) (lf 102814874558611) (lf 102814874558611)) (lf 136901614182553) (lf 139103322218715) (lf 9482770506747171700960)) (node (lf 11476967587) (lf 1153025970829459632) (lf 13208364209916567142438) (lf 3309867)) (node (lf 6789194545579406164104) (lf 12175256455500821782594) (lf 68727060930637) (lf 3457383))) (node (node (node (lf 117108257235091) (lf 109963645616186) (lf 117108257235091) (lf 117108257235091)) (lf 3691405331) (lf 14765695172) (lf 206716306915384)) (node (lf 4093878293) (lf 855787295844155546) (lf 9298167940976811278492) (lf 3227913)) (node (lf 11544076450) (lf 1613893) (lf 66527500754985) (lf 3359035)) (node (lf 129205167055019) (lf 5436448837) (lf 1957999) (lf 3424627)))) (node (node (node (node (lf 145140367032329) (lf 3359103) (lf 145140367032329) (lf 145140367032329)) (lf 12684992677) (lf 12322920481182758551622) (lf 140203907735759)) (node (node (lf 12282224791) (lf 139651399532616) (lf 12282224791) (lf 12282224791)) (lf 105015642841239) (lf 1558296054712647754) (lf 140754468831420)) (node (lf 10805829787) (lf 1564735) (lf 1585320401323098192) (lf 3227927)) (node (lf 127005875364007) (lf 13893181639) (lf 1117020816129196200) (lf 3211601))) (node (node (node (lf 148439304618014) (lf 131951596797976) (lf 148439304618014) (lf 148439304618014)) (lf 11745452199) (lf 62127843418185) (lf 62129856946281)) (node (node (lf 720660063086346376) (lf 1835104) (lf 720660063086346376) (lf 720660063086346376)) (lf 8120639529) (lf 51133398294557) (lf 17249067257)) (node (lf 15100813471) (lf 105015911309471) (lf 15772475619) (lf 3227941)) (node (lf 89464347790445215167578120) (lf 114912455614601) (lf 129207851638955) (lf 3318163))) (node (node (node (lf 12013756563) (lf 102266795671606) (lf 12013756563) (lf 12013756563)) (lf 132503030849705) (lf 5704933395) (lf 9445818464107209818288)) (node (node (lf 120409073901723) (lf 138553901154406) (lf 120409073901723) (lf 120409073901723)) (lf 11584834534455804051498) (lf 139103053766861) (lf 3219847)) (node (lf 12013854883) (lf 1153024871049330848) (lf 127008828350631) (lf 3309873)) (node (lf 8560118009301034123400) (lf 129206375243971) (lf 139104396091627) (lf 3178861))) (node (node (node (lf 116558702747794) (lf 1523770) (lf 116558702747794) (lf 116558702747794)) (lf 12550824099) (lf 1630359) (lf 17181909224)) (node (lf 10537361557) (lf 4094124077) (lf 15101288607) (lf 3244301)) (node (lf 56627600613411) (lf 46734412161093) (lf 62129453998121) (lf 3178813)) (node (lf 1417261) (lf 7315497029) (lf 69826572574799) (lf 3375481)))) (node (node (node (node (lf 13423149193) (lf 3473791) (lf 13423149193) (lf 13423149193)) (lf 1433647) (lf 16040730831) (lf 131407411994799)) (node (node (lf 48929945346057) (lf 126458065109076) (lf 48929945346057) (lf 48929945346057)) (lf 855785096552530070) (lf 14832853195) (lf 2089087)) (node (lf 10671579287) (lf 69823216672815) (lf 12986944727638820388896) (lf 3424537)) (node (lf 1035927981531660455) (lf 127007486173379) (lf 59930565173323) (lf 3375445))) (node (node (node (lf 13825851550) (lf 100066832859176) (lf 13825851550) (lf 13825851550)) (lf 16040452263) (lf 12396716465226540220488) (lf 13577312605488510992464)) (node (node (lf 828750302635262088) (lf 136354475212896) (lf 828750302635262088) (lf 828750302635262088)) (lf 12416639129) (lf 68725987057749) (lf 17249050873)) (node (lf 15100813465) (lf 140200551833759) (lf 15772442787) (lf 3326247)) (node (lf 101716168335525) (lf 1044949476249747652) (lf 1062978719843958954) (lf 3490145))) (node (node (node (lf 46730922074131) (lf 123157516910646) (lf 46730922074131) (lf 46730922074131)) (lf 16174686377) (lf 1744981) (lf 811059)) (node (node (lf 1286173) (lf 138554169589866) (lf 1286173) (lf 1286173)) (lf 103916399648923) (lf 123709890928797) (lf 3350935)) (node (lf 8338730055520019054755) (lf 5570650179) (lf 1044962122311188646) (lf 3473717)) (node (lf 10994736874783114616866) (lf 129207314800843) (lf 139104127639725) (lf 3285391))) (node (node (node (lf 30238247673875) (lf 136351925076026) (lf 30238247673875) (lf 30238247673875)) (lf 4093943829) (lf 53332287332377) (lf 140754200363192)) (node (lf 12684894365) (lf 68723570860061) (lf 17114603727) (lf 3162383)) (node (lf 56628540137507) (lf 117111747289283) (lf 132506789404873) (lf 3547567)) (node (lf 7315267629) (lf 14832738507) (lf 69826438324303) (lf 3473785))))) (node (node (node (node (node (lf 141841429446674) (lf 3375485) (lf 141841429446674) (lf 141841429446674)) (lf 11879686315) (lf 15906480325) (lf 132507192090855)) (node (node (lf 100615582834835) (lf 123158724870216) (lf 100615582834835) (lf 100615582834835)) (lf 1499191) (lf 53332287234073) (lf 208915598639164)) (node (lf 8117414157133615939732) (lf 12685107357) (lf 17114554575) (lf 3326223)) (node (lf 127004935774371) (lf 116561924391109) (lf 136905372803273) (lf 3408201))) (node (node (node (lf 1417373) (lf 109961363914776) (lf 1417373) (lf 1417373)) (lf 4228243499) (lf 16040714439) (lf 9372026984762366017742)) (node (node (lf 84628054252200188107210760) (lf 139652204838996) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 3825655849) (lf 1810525) (lf 17249067247)) (node (lf 1564831) (lf 12819325087) (lf 1859683) (lf 3244315)) (node (lf 57727112241189) (lf 57730333745161) (lf 13355929156955920744490) (lf 3178841))) (node (node (node (lf 5570256915) (lf 1376296) (lf 5570256915) (lf 5570256915)) (lf 62125695672361) (lf 132506252353741) (lf 141303419363561)) (node (node (lf 10404224882845128286226) (lf 1966192) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12416524441) (lf 68725718556701) (lf 17249018097)) (node (lf 6644097059) (lf 17248526521) (lf 61029808365607) (lf 3162411)) (node (lf 128105521160357) (lf 1663051) (lf 62129722712109) (lf 3359079))) (node (node (node (lf 5704491029) (lf 136351656640566) (lf 5704491029) (lf 5704491029)) (lf 417811) (lf 12544200348022960848916) (lf 2039929)) (node (node (lf 2214830101) (lf 138555109113976) (lf 2214830101) (lf 2214830101)) (lf 102816351084699) (lf 9298167940976811344076) (lf 3547567)) (node (lf 95119098552483) (lf 13624729795) (lf 62129454243913) (lf 3424567)) (node (lf 129205167038635) (lf 5436448843) (lf 1080994218401956012) (lf 3482023)))) (node (node (node (node (lf 13020446866) (lf 3473789) (lf 13020446866) (lf 13020446866)) (lf 11879686309) (lf 7449747535) (lf 140203907735783)) (node (node (lf 12282175639) (lf 131954818023496) (lf 12282175639) (lf 12282175639)) (lf 11437260579116744491030) (lf 1794139) (lf 141304224522429)) (node (lf 2080595991) (lf 16980091053) (lf 1144037465285836958) (lf 3227925)) (node (lf 100617059360931) (lf 1468229558448218178) (lf 1117024664621465800) (lf 3342667))) (node (node (node (lf 385055) (lf 1245208) (lf 385055) (lf 385055)) (lf 11879702699) (lf 53331750412361) (lf 9372026984762097385646)) (node (node (lf 88520954929289) (lf 131956025983066) (lf 88520954929289) (lf 88520954929289)) (lf 66524279136297) (lf 53332555816989) (lf 141304359002353)) (node (lf 1297054836638056472) (lf 17114325175) (lf 7181459523) (lf 3277089)) (node (lf 57728185999397) (lf 99135754527527676485861384) (lf 130307900334251) (lf 3440987))) (node (node (node (lf 12013707411) (lf 136350717116456) (lf 12013707411) (lf 12013707411)) (lf 11879702701) (lf 1080987069898670280) (lf 9445818464107210014928)) (node (node (lf 120409073885339) (lf 128658296356966) (lf 120409073885339) (lf 120409073885339)) (lf 1116994424628641944) (lf 121510733455565) (lf 3162371)) (node (lf 12013838499) (lf 1153025970829459616) (lf 128108608643271) (lf 3522861)) (node (lf 8560118009301034123428) (lf 12175328513094859710530) (lf 68727060930605) (lf 3539303))) (node (node (node (lf 117108525670547) (lf 116560715481146) (lf 117108525670547) (lf 117108525670547)) (lf 12550856883) (lf 14765695124) (lf 1693419987324829752)) (node (lf 6241361941) (lf 846779546229620890) (lf 9298167940976408625308) (lf 3293449)) (node (lf 11544101029) (lf 42336097181763) (lf 57731273269289) (lf 3391803)) (node (lf 129205167022243) (lf 6241787981) (lf 62129856929895) (lf 3506547)))) (node (node (node (node (lf 110512261243017) (lf 3383707) (lf 110512261243017) (lf 110512261243017)) (lf 15906218149) (lf 14027448523) (lf 140203907735727)) (node (node (lf 819742003801809042) (lf 119860995244116) (lf 819742003801809042) (lf 819742003801809042)) (lf 100617327796375) (lf 1558296054712647706) (lf 140754468700348)) (node (lf 10805829783) (lf 69823216705591) (lf 1585320401323098144) (lf 3277079)) (node (lf 819750800968704162) (lf 127007486189767) (lf 1117024664621220008) (lf 3342673))) (node (node (node (lf 1433759) (lf 136349643374616) (lf 1433759) (lf 1433759)) (lf 12819226795) (lf 62128917192781) (lf 62129856946257)) (node (node (lf 828750302635278484) (lf 126458870415456) (lf 828750302635278484) (lf 828750302635278484)) (lf 8120639513) (lf 68725718605901) (lf 17249067249)) (node (lf 10805813401) (lf 140200551866543) (lf 15504007363) (lf 3309861)) (node (lf 89464347826474012186542088) (lf 128106595147913) (lf 1071986469458690250) (lf 3375457))) (node (node (node (lf 801725406134829203) (lf 109963377180726) (lf 801725406134829203) (lf 801725406134829203)) (lf 16174686383) (lf 6107586627) (lf 9445818464106941382832)) (node (node (lf 120409073868947) (lf 139653412798566) (lf 120409073868947) (lf 120409073868947)) (lf 11584834534455804051482) (lf 139103053766813) (lf 3227907)) (node (lf 15235080355) (lf 1597507) (lf 131407143297191) (lf 3375413)) (node (lf 8560118009301034107016) (lf 129207314784459) (lf 132507057873101) (lf 3195245))) (node (node (node (lf 116558702772373) (lf 126456320278586) (lf 116558702772373) (lf 116558702772373)) (lf 12550824083) (lf 1622166) (lf 140754200363192)) (node (lf 12684861595) (lf 4094124061) (lf 1843407) (lf 3260685)) (node (lf 30239724216359) (lf 1459208065542299714) (lf 66527500509225) (lf 3277117)) (node (lf 3020251173) (lf 7315628109) (lf 69826572574767) (lf 3408249)))) (node (node (node (node (lf 368669) (lf 3506559) (lf 368669) (lf 368669)) (lf 3288719399) (lf 13893198023) (lf 140203773485263)) (node (node (lf 18143619751945) (lf 128657088397396) (lf 18143619751945) (lf 18143619751945)) (lf 828762948696850582) (lf 14832853147) (lf 25636626542)) (node (lf 12819095707) (lf 69823216672799) (lf 17248821469) (lf 3490073)) (node (lf 1035927981531652258) (lf 15503777987) (lf 59930565173291) (lf 3391829))) (node (node (node (lf 1204243) (lf 109962437656616) (lf 1204243) (lf 1204243)) (lf 16040583343) (lf 114912858317001) (lf 13577312605488510992432)) (node (node (lf 1269787) (lf 138553498501216) (lf 1269787) (lf 1269787)) (lf 16711622839) (lf 53332555767837) (lf 141304224686305)) (node (lf 1008894837821505688) (lf 12819341497) (lf 1053968771877191842) (lf 3375401)) (node (lf 128104447402149) (lf 936859236700815496) (lf 1071985919098699946) (lf 3514795))) (node (node (node (lf 5704425491) (lf 1490998) (lf 5704425491) (lf 5704425491)) (lf 1080961229026328744) (lf 51132995624981) (lf 679987)) (node (node (lf 2214830107) (lf 139653681234026) (lf 2214830107) (lf 2214830107)) (lf 103916399583387) (lf 139103322218701) (lf 3416479)) (node (lf 1351717) (lf 6644392003) (lf 1071984270166769830) (lf 3506485)) (node (lf 102816082665643) (lf 129207314768067) (lf 139104396091597) (lf 3309935))) (node (node (node (lf 30238650343447) (lf 138550948364346) (lf 30238650343447) (lf 30238650343447)) (lf 1387141674337452068) (lf 66526426865737) (lf 140754200363192)) (node (lf 14832378013) (lf 8389107757) (lf 17114603679) (lf 3211535)) (node (lf 56628540203047) (lf 117111747322053) (lf 132506789404841) (lf 3195205)) (node (lf 4094009381) (lf 15906480331) (lf 69826438324271) (lf 3506553))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x231a476c0f50059 0x23be46488c30aca 0x1572478c5650cd1 0x159433548f3831a) (w 0x23de047847691eb 0x16da47cc2c10175 0x1fd247dc36506c6 0x203247ec7e9102e)) (q (w 0x240634188ff8dc2 0x1bfa481c6ff0069 0x1c01a86d3100a 0x241e0be817f120b) (w 0x1a821ecc3d906d5 0x198c4794909862e 0x17742ed802c91e7 0x1bf440187929217))) (q (q (w 0x243640b87628f27 0x9436788030de1 0x2446033890f800e 0x16f2489c53d001d) (w 0x1a48ac53b07be 0x17bc2a549178d9e 0x1b5636a86f29233 0x247637f891b804a)) (q (w 0x16fc10c83ff0059 0x9dc007491f8b72 0xb2491c2751243 0x242a492c30d0616) (w 0x13540164927861a 0x24ae374879c9253 0x1f32496c17b0511 0x24be3b487cd8fce)))) (q (q (q (w 0xf2498c80b0fed 0xbb219cc339066e 0xffc349493383be 0x24de1ff84a4926b) (w 0xf249cc23f0079 0x160c2ae493b8c22 0x7bc2df493d830e 0x25062138938927f)) (q (w 0x1f1a49ac3fd1269 0xbe413f47c7902e 0x24c43ac494384c6 0x1e163f987849263) (w 0x206a4a2c3990ab9 0xe6423b49478ff6 0x252e15f86789293 0x1db24a6c6b10d25))) (q (q (w 0x253e16a876d8dd2 0x1ce24a8c2bf0ced 0x1f9c3fe47398fe6 0x12b434349538f16) (w 0x1fe43fd87e292ab 0x255e40b88148fc7 0x256e35089598fea 0x1e7a4aec5f30ce2)) (q (w 0x1e1e3c3895f9016 0x1d7e3d187bf0ebd 0x1af433c49618506 0x1b9637287a292c7) (w 0xb23d1c9590cd9 0x185c01e4965861e 0x19b24b4c50d12cf 0x1e7c4b5c6df0fee))))) (q (q (q (q (w 0x1b9e37387608f3f 0xd523b0c96b0eb1 0x1b7c3e4496b84ba 0x1f2636486748dbf) (w 0x1fdc4b6c80b1011 0x1a4a4b8c68712df 0xb2433b497389c6 0x205c3f449758b06)) (q (w 0x1d124bbc6610eae 0x9bc14e46e38dc6 0x25e612e83528e8b 0x1ba637488150d45) (w 0x19b44bdc9590d45 0x9bc18482ea92fb 0x1c96402872492ff 0x1fe2391c8030e45))) (q (q (w 0xdfc23649818dc2 0x26162c386749307 0x256a4a3c9470d41 0x1c7a4adc8f50be6) (w 0x261e3ff871f8f7e 0xb239fc90d0e7d 0x202c3ac49898bc2 0x2636207869e9317)) (q (w 0x17f4352498f8a36 0x264e2bd86749323 0x1eea40ac92b1029 0x8ec01e46e18dc2) (w 0x1c6e4c5871a9257 0x1a7c3dbc9570f6d 0x265e1cc8558932b 0x1d124ccc18d0ab5)))) (q (q (q (w 0x23fc3d047458646 0x23fe47f875a9337 0x19624c4c5df1311 0x1fec3a1499d8bbe) (w 0x267e300869e8e87 0xa0a4d0c0d705e1 0xd841d149a384c2 0x269e33185b8934b)) (q (w 0x1c1a4d4c2f905ad 0xd2a36ec0350dba 0x1f743bc470784a6 0xc8601a83210e06) (w 0x1d023bcc8150d3d 0x255c40347419016 0x15624d6c6831357 0x18442ac49af8a6a))) (q (q (w 0x1e2e3f3878a9363 0x24ea4d9c25d0699 0x1d043ac493b8c26 0x1d6626b89288e83) (w 0x45e08b812306a1 0xacc494c0110151 0x1a541878758936b 0xc4434b49b78d26)) (q (w 0x177c3ac802d1373 0x195a4ddc9b70bc2 0x15d442349bd8c26 0xe124dfc8c71112) (w 0x184c0cb49c1880a 0x341cf85590aba 0x271604a803c9387 0xa6a4d8c3a11361)))))) (q (q (q (q (q (w 0x6442ad49c78576 0xc444b249c98c26 0x272e0c681d492cb 0x14c04b49cd8576) (w 0x1a542728988939f 0x177c4b949d18d2e 0x25ce36089d112ca 0x274e1b183fb0709)) (q (w 0x1f7a4eac0470191 0xd430287050f6a 0x1ffc37284628c0b 0x1b4636889168fbf) (w 0x1fe248bc06508c5 0xadc33649019202 0x1bc6378802493af 0xa024ecc5850ab1))) (q (q (w 0x98414549db80c2 0x247648e803493bb 0x1d9a369c8050da5 0x1c624a3c289128e) (w 0x243a38cc763102e 0x19c23b1c45308aa 0x17e42a549df8572 0x278e21c864293c3)) (q (w 0x19924f2c4390c79 0x64c2ae49e78a7e 0x27ae0c9856093d3 0x23f633088fd0cdd) (w 0x1a7a4f6c3150d45 0x17b432949ef8be2 0x1b8637087f893e3 0x14fe004800b0a7d)))) (q (q (q (w 0x19ba3fcc5350b6d 0x1f7e24180650fbe 0x27ce04782bd0175 0x1943cfc79f08c5) (w 0x27de3fd87ca93eb 0x1fec3b349f99036 0x1faa4fdc81b0ecf 0x5ec330854b0dbe)) (q (w 0x11e421c85148dbf 0x27fe0bd854a93fb 0x19a2500c0650505 0x11ec3344a038dc2) (w 0x16ce2d982f0940b 0x125a503c53f0cc9 0x121428a4a09817e 0x15c45018a0b8872))) (q (q (w 0x25b43dc4a03890a 0x283e480866a941b 0x1a0c508c9ab0d3d 0x28564d586869427) (w 0x1a7a50bc62f0b6d 0x198c1754a198be6 0xbe43434a1b8b6e 0x1a2e4b7868a943b)) (q (w 0x1ef250fc5c30d05 0x1b8433847bd8f7e 0x28864fd828a8dc3 0x1edc28b4a238d46) (w 0x240648086688f6f 0x1f92380c7010069 0x122c33847e58fce 0x28964fc869e8fcf))))) (q (q (q (q (w 0x1a7a513c2790cc9 0x28a6334895992b2 0xd2a515c9230cc9 0x15406c4a2d858e) (w 0x28c62da82f0945f 0x1e223b5c77d0ed5 0x1b1c4c947898ff6 0x28d635a86789467)) (q (w 0x199238ec7fb0e39 0x1fec3d04a3784de 0x28e649782888f43 0x262251dc26304fd) (w 0xd8c1f14a3d8202 0x1bf640186fc947f 0x1952520c50d0079 0xcc401e4a438806))) (q (q (w 0x98c1308854948b 0x291e19d803c90ab 0x142c522c50d1489 0x25a2524c6b30d5a) (w 0x25a652486158c2a 0x292630b83370d59 0x29021d5c7870755 0x1fac3304a4b8a16)) (q (w 0x159c2e1863c8fd7 0x11da526c4390bde 0x138401643b7876e 0x138c01644df89be) (w 0x24c413f4a4f89ca 0x27a629c89e894a3 0x130c34380e90a2d 0x179a529c80d0f76)))) (q (q (q (w 0xa8a52ac029004e 0xc5c16b41938326 0x1f2c2a54a5784d2 0x63414d47cb8ff6) (w 0x178c01585e494b3 0xba407b891e8bc7 0x112432b45e585e2 0xf6c1b5491f8d96)) (q (w 0x3f607e813e94b7 0x4fa52ec353069a 0x5b252fc11501e6 0xe4423b4a618296) (w 0x299652f834a94c7 0xd2533c1ef05d1 0x1a7a3c9c43d0f26 0x163433e4a698bf2))) (q (q (w 0x5f4296854a94d7 0x29be291834a94db 0x4fa538c11b0079 0x20243424a738236) (w 0x12b434148099016 0x5540a982e894eb 0x29e60a6816c94ef 0x1dfa53dc3090d29)) (q (w 0x269c174477f900a 0x9436a8752934f 0x1b4c00342498492 0x1b560c3816c8da7) (w 0x1d4e4f789ab143d 0x10244d5c0ff0059 0x29f61a6834f0426 0x1a1253fc4ad112d))))))) (q (q (q (q (q (q (w 0x3440074a818b86 0x943da86f881a3 0x248c06882ea8df3 0x2a1607782809507) (w 0x2a1e03083010501 0xa22544c31f0d45 0x92115c22d0456 0x1a0c18082ff0982)) (q (w 0xc043434a8b8d0a 0xd2547c4c3151b 0x79c17446fd8dfa 0x7ee0fd827e9523) (w 0x2a4e2eb85d90059 0x182e306860b0079 0x92404c8090fed 0x1bcc54585cb0b92))) (q (q (w 0x17f401a86ff100a 0x3cc1a746f3951e 0x1f4e40587d28dff 0x27ba3adc7fb0eb5) (w 0x5c05e4a8b92ae 0x2026404866c952b 0x16da54bc3990779 0x2a661ee85350c36)) (q (w 0x2a6e328841d0cb1 0x1a5254ec13706a9 0x85c5304a9f8baa 0x1582550c1d703aa) (w 0x52c0cf4aa38742 0x2a961378a588297 0x59436788030e61 0xfec51f46cf800e)))) (q (q (q (w 0x28fe35e8a7a8e63 0x24f253cc20914f1 0x14e44e4493d8a72 0x64e13881929393) (w 0x26ea553c2cd14d5 0xadc3ef49bb8d82 0x15602a8a068fbf 0x1a49fc53d127d)) (q (w 0x1b6400346d78dae 0x1e36d80068db3 0x9236dc6f70049 0x1bec01246f58dea) (w 0x1bde3818034804b 0x12201ac7050069 0x1d3c10240498e12 0x10563c88414840b))) (q (q (w 0x116a37dc79908b5 0x1f0c299445b8f36 0x1c163e285328e07 0x1982299c7c10a65) (w 0x1fb433047098fd2 0x1e463f786608e9f 0x1ec2330c7f10cc1 0x1efc02447998f7e)) (q (w 0x10563df84148093 0x812390c77d0e41 0x205c3d542058efa 0x1c2640b87088efb) (w 0x1eb23b7c80b0edd 0x202c3f5479b9016 0x1d3e3fd874e8f57 0x1c323a3c8030e8d))))) (q (q (q (q (w 0x2014399470d900a 0x1d2640287488e67 0x1f5a3c6c8050f19 0x201429947ad900a) (w 0x1bb63f986ec8a67 0x1c52387c7f30e1d 0x1fcc39a47158fe6 0x1b5e3f986d68e6b)) (q (w 0x1b6237dc7f30df5 0x1f7436d46d98fba 0x1bde3ee86f68db7 0x1a377c7b50ddd) (w 0x1ed401a40078f6a 0x1cf63bd873c806b 0x25fa012c77b0049 0x15944ae477b8646))) (q (q (w 0x1ec629b89c28acb 0x1ed643984ad10e1 0x5a23dfc273001d 0x8342df41698412) (w 0x160433d47c18b6e 0x1ed63da86828f87 0xf5c24e838108d9 0x1f0401647c587be)) (q (w 0x11bc202849d09a6 0xb1441747d788e2 0x15cc33547dd90be 0x5360a681688fd3) (w 0x5a62db87c10bd5 0x5a23f5c02901b1 0x1a123f6c36306fa 0x24c14e47ef85f2)))) (q (q (q (w 0x11c4081846c8fe3 0x1fcc276846c8fe7 0x1ed63f787b48ff7 0x22aa401c2350079) (w 0x201650e88b5095a 0x202e45a8489105d 0x231240bc0d90949 0x15cc46448718b86)) (q (w 0x25fe29b855892bb 0x22424e1c37f077d 0x281e45e8837090e 0x2aa64438489104d) (w 0x2aa4242848b1059 0x14ec3324a07940e 0x2aae18b86a29553 0x3a438c871118d))) (q (q (w 0x362556c5390a6e 0x27bc4314aaf8242 0x2782558caab10ca 0x14e400749e18a52) (w 0x16fc3e081f09567 0x16e255ac03b0842 0x23a255bc1ef1526 0x2ae6433887d1556)) (q (w 0x6ea55dc1910ac1 0x20fa55ec2b90022 0x208a55fc845090a 0x2092560c2b1055e) (w 0x2b06560883d0572 0x10de21b84311239 0x14540968ac38256 0x22f447088370a2e)))))) (q (q (q (q (q (w 0x17960f785e4958b 0x2b1e007836908ed 0x2b2620d84250785 0x2b2e238836108ed) (w 0xa22566c1e10b75 0x2aac42f4acf84d2 0xad4155883c95a3 0x263c25d891c95a7)) (q (w 0x1e341e7498f8a2e 0x211a56bc90315ab 0x1c944814ad9856a 0x118c3d087ae95b7) (w 0x4bc06f80e7092e 0x145c4c686f70e5e 0x1ebe22884a90a2a 0x4ba56ec72b025d))) (q (q (w 0x1b6c3974adf8e5a 0x10143494ae1825e 0x2b8e49a836b080e 0x242a572c2710331) (w 0x2b9e34986970622 0x19e256dcadb018d 0x259434a4ae98596 0x2b9c27284e31216)) (q (w 0x2bae2c0867489cb 0x2472576c2c50cf1 0x230a577c31b0632 0x27bc2fc88c70af6) (w 0xafc2728677118a 0x19de555869f10be 0x112a578c2450c81 0x206434f4af38832)))) (q (q (q (w 0x14a42fc87ab15eb 0x2be618b828a95ef 0x2b3a33fc2cb0cfd 0xc5c153817b13f6) (w 0x26544fe49fb9556 0x1ef428a4afb8be6 0x223257fc7ff15fb 0x2412580c8d90872)) (q (w 0x30e22c84570186 0x9fa581c17b13c1 0xa72582c2f502c6 0xad43364b07811e) (w 0x10a4092850e9613 0x1452585c949132e 0x2c3e2558b0d8866 0xb5c17b82f50de2))) (q (q (w 0x30c36887010636 0x5e40ba838b0dae 0x98c2b789e10a92 0x115c22c85290bf2) (w 0xe2e4ac866a82eb 0x14bc588c4570f55 0x27bc4b988c69627 0xad433587f512ae)) (q (w 0x2c5e2bb8888962b 0x22400c4b19962a 0x14e4287800f1592 0x252458581250a6e) (w 0x2c542b1856d1186 0x121c0ba4b159632 0x98c4fd8af70fba 0x146c04d828282eb))))) (q (q (q (q (w 0x2b3c243828b0346 0x2ba442f882f062e 0x10e42f88641057e 0x5d44618993118e) (w 0x5d633c82a504c6 0x230c4fd82bf10bd 0x1ef40ba88890b02 0x1d9c4fb876f0fca)) (q (w 0x206440e881f0eb6 0x19dc33a86791036 0x5d658a88ab1192 0x5d42b186751191) (w 0x17c431e4175962a 0x5d446546778872 0x23120bac847119a 0x5d44658b1589ca))) (q (q (w 0x2c6622c86d682eb 0x245a0bac1751169 0x121c28a4b1b88fa 0xb2c4174b1d8872) (w 0x11442548b1b163f 0x206c3d086791136 0x2c8e4fe88349643 0x1b4258fcb1f0cf1)) (q (w 0x22aa592c45308aa 0x2c6a590c8c91642 0xacc4b0c06512c2 0x125c1698280964f) (w 0x1e743d2877d0dce 0x98c15980651636 0x2c7c594c4a908a2 0x662595c6a31136)))) (q (q (q (w 0xe7c1cd850f006e 0x2cac4644b2d88ee 0x58c3b14b2b9156 0xd6c1bb476382c2) (w 0x2c865908b2a965f 0x1eba595c4ab1235 0x1a8c18c831b1652 0x1ffc4ab87bd1156)) (q (w 0x226c23d866d0fea 0x2c12598c847056a 0x2cce15a8b0584c6 0x2cd625f84bb1235) (w 0x5d44238b311641 0x15620bac8b5119a 0x14b44824b218c0e 0x13442374b318a56))) (q (q (w 0x12940268aae966f 0x2cdc080802d126a 0x134434b86930432 0x2ce62108730926b) (w 0x1a5259dc2d11269 0x2cec44d4b3d9216 0x11ba59dc1751196 0x1d6c59fc28100b2)) (q (w 0x27bc4634b419036 0xad44644b43918a 0x2d1e0978518968b 0x3225a4c011075d) (w 0x1d240ee82d90082 0x38416b4b4b8e4a 0x46c1a84b4d8502 0x2d4639a8164969f)))))))) (q (q (q (q (q (q (q (w 0x98c17b80670501 0x114c297874e96a7 0x18f4122843696ab 0x26244638b578c7e) (w 0x2d6640e87e50b82 0x69c4a88acf10bd 0x1d9c5ac81a78ac6 0x2d6e40d875b16a6)) (q (w 0x2d642b1867f105d 0x135c5ad828300ca 0x2d4c13186970d2a 0x211c34f881b0eb6) (w 0x2d6e0328b1e8cff 0x19fc1798b5d8502 0x1a7c40d875b04c6 0x2d7e26b8b588cff))) (q (q (w 0x2d7c34b831116b1 0x26dc42f89510ac6 0x2d4c33f83170d3e 0x211c34f881b0eb6) (w 0x278457588c28cff 0x27f431f88890346 0x26ec48588c7118a 0x129c26b81a70b82)) (q (w 0x20743f289f70ece 0x1a7c40d881f0f7a 0x69e4a5885e8347 0xbcc16b810f0516) (w 0x1d9c4db81a30d2e 0x206c13188190ede 0xa0a0d1c31b0d3e 0x2c1433f81a316b6)))) (q (q (q (w 0x98c34f881b0eb6 0x135c4dc41a3908e 0x231c2f888c48c7f 0x26dc31f89bb1216) (w 0xacc58f41a38346 0x68e0d188470cff 0x14525acc47b0cd9 0x1bf459a8b5b931a)) (q (w 0x23225afc72b0e5a 0x1b9c4008b618cda 0x114c1b9846096c7 0x115402f879e86e7) (w 0x1bc459a83730dae 0x2d9637e87011206 0x2d9e23d89590cd9 0x2d925b4c47b12f9))) (q (q (w 0x11ec33687f712be 0x11941ad870296cb 0x1d8c37c8b6b8f56 0x267c2fe85150976) (w 0x4bc0328b65131a 0xc6c18c898f16be 0x1ef45a98b6716d2 0x1ffc4af898b12ae)) (q (w 0x11ec33687f70fea 0x98c0b081631192 0x9cc1c8800e96cb 0xa7423b8b6784e2) (w 0x2d7c097898e96db 0xc6c18c898f88f6 0x2c14141806516d2 0x262c4ab87bd16a6))))) (q (q (q (q (w 0x19b43fb87f50ffe 0x211c5b288c908f6 0x22425afc1a304c6 0x2d9623c808f16da) (w 0xf25b4c3a10079 0x68c5a24b6f8a02 0x23c4a441a396be 0x68e0d1884696bf)) (q (w 0x23323dfc2710f7d 0x242c4db41a38346 0x68c0ba4b718c7e 0xcac01e41759676) (w 0x7c259dc5010347 0x11543694b7382a6 0x2cd458d8b7588a6 0x5d60ba88ca96ef))) (q (q (w 0x2de645d85f11171 0x1b4a0bac1751169 0x1741b9c6f106e6 0x2dd43cf4b7b80c6) (w 0x1bf44818b3516f6 0x15f44cb4b7b88f6 0x2dfe21b851496fb 0x2d6c37e83731205)) (q (w 0x2e0615e8b6486e7 0x2d64433883706e6 0xa040b0805f00ca 0xbe451d8b53160a) (w 0xc5c18d831504c6 0x26043ad87a10632 0x1ef44038957101a 0xdce25e8a1d1022)))) (q (q (q (w 0x1cac18980dd025d 0xd3c1a986fd0422 0x1a7c28a8129081e 0x20dc5b2840f8a2e) (w 0xa9415a82b310ce 0x20444ab87bd06e6 0xb4425e8a1d100e 0xc5c18d83150d02)) (q (w 0x77416c43738632 0x1c8c3a3852f0192 0x1bc437a86d70e12 0xfdc0b0805f08be) (w 0x2ccc51d8b530502 0x262c3b78a1d0d0a 0xbe43fb87f512da 0x22da5b2c2b504c6))) (q (q (w 0x15b4416888716be 0x19b4335848308fe 0x217445e82b516ca 0xc5c18d848f06e6) (w 0xa9420743738632 0x255c3de866d13ae 0x203440388111302 0x213c25e847b143a)) (q (w 0x1a041688373108a 0xdce18c831b062a 0x1d6c13182f916b9 0x19fc25e8a1d101a) (w 0x5d41b988b5108e 0x115402f846286e7 0xa0402f80c8881f 0x59233fc26316a6)))))) (q (q (q (q (q (w 0x1ba44034b5d8282 0x12f45b2ca1d0dd3 0x7e44a787569707 0x1d340ee494f960a) (w 0x2e0c45a4b858df2 0xdce466817506e6 0x2e0e4c6812f0a35 0x1ca439186f70e56)) (q (w 0x2cca5c3c81b0f76 0x2e0c48147618ec2 0x2e0e40d87bb0e5a 0x246c0fc89d505b1) (w 0xc6c1318b871706 0x4a4eac7710632 0x6c60d981b1074e 0x7f40c0875d0dc6))) (q (q (w 0x144cf8163160a 0x1ce437d86f70db6 0x32439387290dda 0xc6418b831b008e) (w 0x4002845a874f 0x1b6c3a681dd000b 0xe9c16c81f90df2 0xc6c131869f0de6)) (q (w 0xbe43428a8f0632 0x206c3b88a1d0982 0xbe43428a8f13aa 0x2c121d3ca1d0982) (w 0x13045c1891b16c6 0xc6c18c8a8f143a 0x10439480c88df7 0x98c58282810db6)))) (q (q (q (w 0x2e1e2fa85d093ab 0x246c37c89030fb2 0x6c40a381809713 0x1bb439c86f7133e) (w 0x6c20a3c7270e52 0x1c0438186ed0a8e 0x6040d84727806a 0x1c0c38286ef0e7a)) (q (w 0x40018727133e 0x58c0fe81470192 0x1d5c37187091712 0x98c17c89d50eba) (w 0x1a7c18c83170636 0xb640fc8b88828f 0x1bec34f86f3028e 0xc6c2478263074e))) (q (q (w 0xbe43428a8f0632 0x206c3b88a1d0982 0x2c1448d8b82828f 0x6c633687f71316) (w 0x6c21d3c161121d 0x1a7a0d8c3190636 0xb643a681dd0de6 0x2c144ea81610df2)) (q (w 0xc6c13182f91476 0x28742608a8f0632 0x2d8c377c81b0ee2 0x122446446fb891e) (w 0x51e0a386fb0e0b 0x167434f8415103d 0x15b41c787030de6 0x1d3c481866b090a))))) (q (q (q (q (w 0x122403480030086 0x1c445b085131192 0x246c37c86db0f06 0x28ec582828102c2) (w 0x13040a3875b1302 0xbe450e8a8f0d0a 0x51e18c831b04c6 0x92c2bc81810371)) (q (w 0x168c16c438f8bf2 0x1a402180410e9e 0x1bdc48187111696 0x14645a58ade882b) (w 0x1a7c20a842d0bfa 0xc6418d826305f2 0x263428c442d8912 0x246c3968903025e))) (q (q (w 0x122418c831b085a 0x144e2fe81dc885b 0x1a7c16c89030e8e 0x13044ea891b0de2) (w 0x1db418c831b085a 0x20443de880712ae 0x5841318281160a 0xbe4406875b1476)) (q (w 0x14644c68792885b 0x8426180e7090a 0x2324335842d0ae6 0xc6418d848f16c2) (w 0x1ef440389571302 0x20343ad82811022 0x51e17c8263028e 0x6ca216c80d0ddd)))) (q (q (q (w 0x1c2429985430a8e 0x32402380010006 0x58c0fc81fd05b2 0xc6c131891b0de6) (w 0xbe43428a8f0632 0x240c3948a1d0982 0x150e18c831b0dee 0x151e37c87d90ba1)) (q (w 0x252c432899310c1 0x150c4cf85f50af3 0x1b8c34f8317091e 0x206c216875d0eae) (w 0x10b62478771101a 0x146a2cec59f03b9 0x2d6c4c684c115c2 0x1bee237889a8b47))) (q (q (w 0x1bcc5c34703894e 0x1643818a1c8e4f 0xbe4131875b0502 0x1f441c78b4a8e07) (w 0x10dc219873b0eaa 0x145401a8903013e 0xbe42608b5b0a2e 0xc6418b831b04c6)) (q (w 0x144c37e40358d3e 0x275437882d90e8e 0x255c3de869f006a 0x1c0c40388110eda) (w 0x1d0c33383190636 0x2a1c51d8161160a 0xbe4131875b0502 0xd6247842d163e))))))) (q (q (q (q (q (q (w 0x240c2bc85f91695 0x146434f898d086e 0x20443b689570f7a 0x11bc2538a1d100e) (w 0x2c7c54380a11136 0x2c14140816100b2 0xbe4216875b1476 0xc5c18d848f04c6)) (q (w 0xd60a380350632 0x3a04fc8030b71 0x9c4139846d06c2 0x286047829d08ee) (w 0xd21c7c1630509 0x10b60ba8373168a 0x1a2289c25b0cb1 0x1bdc20a87110002))) (q (q (w 0x246c2d18902882b 0x252c57488248af3 0xd421683170566 0x15e201ac37302ea) (w 0x1a1451d84c10402 0x255c3de8a1d151e 0x1fd43ff896d1316 0x10b617c866d0fee)) (q (w 0x10b455f808f16d9 0x1c9a216c823057a 0x1be434f89030fb2 0x28ec26082011236) (w 0x255c50e8a8f0d0a 0x1fdc3fa896d1316 0xbe421684890cda 0x20f418c831b062a)))) (q (q (q (w 0x13045864579862e 0xd601a88468b47 0x2a1a381c263129d 0x2d32393ca8f11fe) (w 0x2034403875b0eda 0x4421e473b951e 0x170c382851b014e 0x43c085806903ba)) (q (w 0x1d1c388802f0062 0x58402089d50f2a 0xb5448d86f10db6 0x1ef451d828105ae) (w 0x207c38e875b0ede 0x1c0c351881b1032 0xbe450e86850982 0xc6374848f04c6))) (q (q (w 0x1cea085c48913ad 0x1a8a381c26305f2 0xbe450e84a71682 0x226c374870584c6) (w 0xad433c88c88e3b 0x1bd238ec71d054a 0x504260873b96a2 0x28ec50e82d503ee)) (q (w 0x20643ad896d0ede 0xbe438186a31036 0x19e4427473d84c6 0x1040b282848f27) (w 0x2d7414247d18002 0xadc0fc87d100d2 0x1bd438787350f26 0xb5c16a84c103f2))))) (q (q (q (q (w 0x1dbc50e8a8f0d0a 0x206c40c875b12da 0x1c7439e82a50d46 0x98c0ba82f9006a) (w 0x1d040dd403586e6 0x7f60b18b0503fa 0xdce26486db0f65 0x3bc543871b0151)) (q (w 0xfdc0fe837301d6 0x98c17c8a1d0d0a 0xd601a88b48153 0x29a075c11113a9) (w 0x2332089c113021a 0x1140644035806a 0xd7c4824045821e 0x1bf4395410f8822))) (q (q (w 0x12b45b241fd825e 0x22245af88c28993 0x15b4387c82f10be 0x19ac24484850e37) (w 0x115c24a471d8cda 0x240c48d86d307ce 0x23221f3cb5b0a2a 0x287440689810e3a)) (q (w 0x1cf618b88ab095a 0x145c37e80e715b9 0xc5c0d3474196b6 0x1324455473d8e7a) (w 0x22d401a81750e7a 0x19b4244842c8e7b 0x50c087442d908a 0x114402f874f092a)))) (q (q (q (w 0x10b44a5884e821f 0xc64406883d1302 0x287418a831b062e 0x211442184ad0992) (w 0x10b601a81750e7a 0x20aa39ec4bd14fd 0x2cb400747b395da 0xa8414e827104e6)) (q (w 0x219c41b87d1811e 0xad41598035062a 0x69c21682a5054e 0x22c20d3c42d054e) (w 0x1ece264885b0f66 0x217445e8aed1059 0xad415981a70f66 0x10b401a8175054e))) (q (q (w 0xadc3e88822834f 0xc5c41e8793054a 0x211442184c9062a 0x5d421682a5034e) (w 0xf2424a4035806a 0xd601a88cc82eb 0x2be20d3c3f90895 0x104c1d643c984d2)) (q (w 0xc644814413931a 0x17dc578442d8636 0x1a140fc82d48f27 0x109401e47b385f6) (w 0x20e436088348fb3 0x1d8615a87609007 0xad4336893116a5 0x11ec5c08836929f)))))) (q (q (q (q (q (w 0x1ffc3de898e94ff 0x1d844a7898f9612 0x253e35183190636 0x65455fc50516dd) (w 0x234c56ec08f0542 0xaf436088e10be6 0xc544a788e7106e 0xc5453f869f0d46)) (q (w 0x2d7c44e4a7f8d46 0x228450185f31106 0x229445188290d82 0x29fe01a869f14fe) (w 0x21342f98add1091 0x1a7c18a82bd0d82 0x29fc42888230d46 0x5845bd4a7f806a))) (q (q (w 0x1fdc4af898b0506 0xacc13189d70ec2 0x14ca56fc06508fa 0xbdc4ed45338006) (w 0x1ef45ad49db84c6 0x11f44eb8adf0ffe 0x2ddc0b0828295db 0x2b143dd87a10eb6)) (q (w 0xacc23e80650132 0xb6400f80c8958b 0x11545ba876d03b2 0x58c5828b270eae) (w 0x10b43928ac505ea 0x239c36088e10bea 0xc6c34f826315da 0x115615986a30632)))) (q (q (q (w 0x262c3de89db16fd 0x1b043fb87ff1142 0x228c24489d70ec2 0xc6c1598455114a) (w 0x10da562c6a30632 0x2d4c140851505ea 0x1ffc426898b0f7a 0x275c03286c10fee)) (q (w 0x213c42082b708f6 0xc6c18c8ac510a2 0x98c01a8a7f0d46 0x2b144a74a7f891e) (w 0x2ae441e885908f6 0xd41688a7f1556 0x1d240ee4a7f891e 0x1d844c74ac59206))) (q (q (w 0x1a8c18c831b08f6 0x146a4c7c4bf1192 0x2a12576c12f086e 0x2b7444e4af185ee) (w 0xaf44508af98be6 0x229441488590d82 0xc5434f8aab131e 0x1d8c5b5498f8d46)) (q (w 0x2b7c37c899f0bfa 0x257c4c5828302c2 0x98c4eb87610fee 0x1a8c18c831b0d3e) (w 0x1d8e032847d0566 0x226c25f84bb1192 0x1dbc16c498f931e 0x28ec33f87f703ee))))) (q (q (q (q (w 0x19fe17a82630cda 0xc5441182bd15b9 0x2124555883d0d46 0x19fa56fc69f0be6) (w 0x2b7c15b89d71262 0x17d44818725166a 0x210423d86c1109a 0xc644c78851109e)) (q (w 0x29fc351869f0636 0x253a33fc035091e 0xfa41e7494f88f6 0x1e6c230849506b6) (w 0x1eec3dc87a10e9e 0x22421adc4510f5e 0x1e341ad847916be 0x17d42f9842d11a6))) (q (q (w 0x20dc36088e113de 0x253c47388b110ce 0xc6c34f8aab04c6 0x6c23d7c6a30632) (w 0xad423d8b091302 0x12a425f84bb1162 0xa023d7c6a30f5e 0x98c576874105ee)) (q (w 0x1a7c2fa86f70e5e 0x219e35183190636 0x228c5018b5f1105 0x1a7c2f9889d1052) (w 0x2caa4a7caab10b2 0x262c599894f095e 0x17d4335842d0fee 0xad436088a10ae6)))) (q (q (q (w 0x1ebc45288a3112e 0x1d8a3d7c6a30d3e 0x115445884bf0976 0x145222ac6a31652) (w 0x10b448d84370956 0x262c3de85f513b6 0x1d843fb87ff1142 0x225c24489d70d82)) (q (w 0xacc22a88a51146 0xc6418d869f0f5e 0xadc4fa44558d46 0x17d4216878d06b6) (w 0x11ec360884d13de 0x213c42084510952 0xc6422a88511086 0x19fc351869f0636))) (q (q (w 0xd6e45a8263006a 0x1a6a22ac26315e1 0x1b04447467f9216 0x1ebe36088648ec7) (w 0x2bb24a7c9650d35 0x219c37b84550e5e 0x11543a0828090cf 0xc6418d826305ee)) (q (w 0xc6c43342f78d46 0x1a7c2fa86a30632 0x3d4026807290cf 0x27d636088c6931f) (w 0x29fe46189af1189 0x145448d84ab1155 0xc6418d8437085a 0x2b7e0c7829a8957))))))))) (q (q (q (q (q (q (q (q (w 0x6ac576c0790149 0x16446182831292 0x2d24321888908de 0x246c28a83f307ee) (w 0xc6c131842d086e 0x13444c589db0632 0x15cc2fa85f30956 0x1f943b0869f0d46)) (q (w 0x1ef438f87fd0f16 0x1fdc4c589db0ffe 0x6ae15a848913ae 0xf4255c1950ac1) (w 0x9cc138800f073e 0x236446885350cca 0x2bc61ef800e8ec3 0x267c2fe86c10ec1))) (q (q (w 0x4420947618bda 0x6ac4fa4b0d8aee 0x103428287608357 0x145a3b0c7af0d3e) (w 0x1cbc097851b07de 0xbdc0d887610dee 0x1ffc4c0898b0f7a 0xc6c5558b090fee)) (q (w 0x6c635182b50632 0x1294332853d0e61 0x14040078aaf04e2 0x1d8c1bd807100da) (w 0x6c4242846d08de 0x2aac3d782d109a2 0x6c415e87d08363 0xc5455588030f5e)))) (q (q (q (w 0xd41ad81ab0d46 0xbde21b8b468363 0x219c2428aab0e1d 0x1ffc4c587bd1666) (w 0x15cc2f9866b0fee 0xd415a81ab0362 0x11da0d5c35b0d3e 0xe7c28781b1824a)) (q (w 0x9cc138800f156a 0x48425247618cca 0x232c0d588468ec7 0x12944c787d68357) (w 0x9cc138800f07be 0x1d8429a84d10cca 0x236c2f680990a6a 0x23842f988d313de))) (q (q (w 0x2ae434f80350d82 0xdec007476185a2 0xaf456e87d08f5f 0x17cc4698761106e) (w 0x239c55c86c111c2 0x1a8c34f83150356 0x6ae1ad803505a2 0xf21adc0c1092d)) (q (w 0x2123b0c61b0c3a 0x444da80a700b6 0x200e29e86648faf 0x236e007886784e2) (w 0x171621a85c50c79 0x27d20d5c1ab1169 0xd415a866b0ae6 0x211c0d5881b1302))))) (q (q (q (q (w 0x12bc1ad41ab9196 0x6ae0d588c886b7 0x19924fac47b1135 0xe7c0074ab984e6) (w 0x20344c0871c95bb 0x51c45584ad143a 0x1c7622e8aab0d46 0x1c0c22e81470061)) (q (w 0xc6455845d028e 0x28720a3c71d0355 0x12f45ac870392de 0x1c740a3889a8e3b) (w 0x15e435141478356 0xc20a3c1ab028e 0x20644b68a1d095a 0x1c7444d81ab028e))) (q (q (w 0x22d456c88470356 0xec41c040319192 0xbd41c7414786c2 0x2c1448d41ab84c6) (w 0xbda1c7c2b313b6 0x240c37b8b350e5e 0xd435e88ca85ef 0x17cc46145798062)) (q (w 0x2ca63e18b27918e 0x1b8c3c584130a85 0x2034377875d0eae 0x173c37845438ee2) (w 0x287434286fd0982 0xacc39382f9101a 0x1bbe18c831b04c6 0x2d2c2608afd0ee5)))) (q (q (q (w 0x1c9c2168437071e 0x98c14083190636 0x250c0b08b0505f2 0x1bbc3ad87718566) (w 0xdbc21983ae8ee7 0x16c21686d3071e 0x250c140841302c2 0x442a1875b0f12)) (q (w 0x19ec4478563090e 0xbe443282bf1652 0x2aac35182630566 0x121c444436f8d3e) (w 0xafc5948773075f 0xdbc2fa89ef0d46 0x123c555885f0d3e 0xc42bc80350d8e))) (q (q (w 0x10ce253846e86df 0x25b41408a1d00b2 0x150e40d88190eb6 0xbe413182b306de) (w 0x28442f436f8af2 0x1dce50e84a7105e 0x246a57ec4390e1d 0x130423780590356)) (q (w 0x10e42464b2b894e 0x2cac246c5190a2e 0x1bf43d3845d03fa 0xb640b081dc9657) (w 0x39c06f8285165b 0x123406fc01f04c6 0x1d243d38b2b0986 0x117417c842d0dfa)))))) (q (q (q (q (q (w 0x1db43de83190636 0x203440388110eb6 0x231c4f785f50ee6 0xc5434f86c70cce) (w 0x1e9e55587dd0d46 0xa943ee83170e09 0xc5418b87729657 0x2d062fb8b848ee7)) (q (w 0x5845a08afd0c81 0x129c2378059050a 0x1bd43c2838c95fb 0x190429584310872) (w 0x2bf42f9854d0a96 0xa140d781a50352 0xb54153846f00b2 0x2a3c13187730e0a))) (q (q (w 0x170c50e84c1094e 0x2cac17c86850b9e 0x25b43b787e5118e 0x206440e875b13ee) (w 0x15e41b787a71036 0x69601880350d8e 0x584447848707cd 0x2c1434f8b2900b6)) (q (w 0x1ef415f82811286 0x21943ad877d12ae 0xc6440688071022 0x132450e831b062e) (w 0x1c9c17c88af095a 0x20120d4c2630566 0xf9e40c836f92da 0x1452218c2bf15a2)))) (q (q (q (w 0x1dc42568a1d141a 0x1bbc3ad8b05086e 0xc6c13182b30e4e 0x17d459483af0632) (w 0x150c351869f13de 0x98c15981a90862 0x231a0d4c6c705f2 0xebe01a80310d8e)) (q (w 0xb2c18b84c91055 0x173c57744318fba 0x287454787b50982 0x1f4442d454385a2) (w 0x1bbe18a84ad1056 0x1d2424680df03f9 0x37e37b842d0f52 0x1d6c3b687bd0dde))) (q (q (w 0x150c40688071022 0x10c422e82f90cce 0x15e40d280350352 0xc6c4f78aab0062) (w 0x1a7c2fa86a30632 0x15e40d283e7075e 0x250c0758b2c834b 0x20643ad876f01d7)) (q (w 0x17d43a6869f1036 0x170c2e78aef0df2 0x130425e84ad1142 0xc6417c8a1d0d0a) (w 0x6a613182b30e4e 0x1d6c14080651135 0x98c15981a9101a 0x12f444d41a985f2))))) (q (q (q (q (w 0x17d445043af943a 0xf9e26084bd15de 0x105645085f50829 0x1052218c0671135) (w 0x231a20ac3190636 0x2d54369448d8bea 0x17c246842d1696 0xbe418c831b082a)) (q (w 0xa04218869f04c6 0x105617c82630eb6 0x1054256810f1135 0x250c1408b0502c2) (w 0x1df43b683190636 0x98c17c880d0eb6 0xebc40389570d3e 0xf9e26183e6821f))) (q (q (w 0xbde24682f7118d 0x105634f83190636 0x104c2318b750859 0x2cbc233441388f2) (w 0x1e843bf8b750e9e 0x10c4246842c8863 0x6bc0d681610826 0x10540108067050a)) (q (w 0x1e243d083e71136 0x98c17c880d0eb6 0x1ef440389570d3e 0x20a20d6c3af1022) (w 0x1cf442c88a115f2 0x6be18b8315097a 0x22844148af9112d 0xf9e18b831510b2)))) (q (q (q (w 0x20d44478b5f11a1 0x104e2fa860110ca 0x18ec0ec81810369 0x10f416c85f3048e) (w 0x1ce428c80c90026 0x7f439287970dda 0x104c21686dd0e02 0x1d041f3805f08f2)) (q (w 0x8c0b181ab035e 0xbe413181ad003e 0x1d0c18c83170636 0x1a7c3b6880d0eb6) (w 0x20443de880712ae 0x17d406f4013875e 0xc6418d88a113de 0x10b200fc69f0eb6))) (q (q (w 0xd7c2d0802315aa 0x1d3c24a82f7091a 0x199c00f845106b6 0x1df43b683190636) (w 0x98c40688110f7a 0x12b440389570d3e 0x1f741d7810f0026 0x4e18b82f90352)) (q (w 0x4a00fc8ff0501 0x25b41d740138d8e 0x69400986a31032 0x211c2bc8031006a) (w 0x98c0754013916a 0x8e37c874d05f2 0x2332018c1490b39 0x1ef428c40358026))))))) (q (q (q (q (q (q (w 0x11da075c12901bf 0x43e196832b0fb2 0xfec1c04149811e 0x68a0d2c3630303) (w 0x24c00741a3865a 0x6ae2e786848353 0x9c456f41ad85f6 0x6d601e800f035f)) (q (w 0x76626182fd0d0d 0x1bc426085cd0d05 0x19ea0ecc1ad03b2 0x1b0c46542f78af6) (w 0x238c15a87e886b7 0x1fa4464435f91ce 0xd6e1ad8034875f 0x122c4ed81310fad))) (q (q (w 0x27ca1f3c98b056a 0xf9c41c8413827a 0x17d437b87170e5e 0x1a7c18d831910d2) (w 0x7428886a31556 0x1fdc44988e311ce 0x1ffc38f87f512ae 0x14cc3d5435f86be)) (q (w 0x5840518b75010a 0x1c5439582830262 0x1c0437e80650906 0x17d458a889b085a) (w 0x27bc18d83190be6 0x276c3518aab0d3e 0x1ffc4c589570e3e 0x14443f487f70fea)))) (q (q (q (w 0xd446482b304c6 0x1a7c2f9870e8147 0x1fa43fa89571556 0x81220ac3a5056a) (w 0x58c12381db0b8e 0x105446441db85ea 0xd6c46388cb0146 0x6dc10f824a8147)) (q (w 0x136c34b41bb8376 0x17c0628048840b 0x137a024c45104c6 0x2b9c59e821f861e) (w 0x105626d846e848f 0x20cc395871507cd 0x2ac420986fd0e02 0x1ffc38f8511111a))) (q (q (w 0xc6c4f78aab0fee 0x1a7c2fa86a30632 0xad43f487f512ae 0x10d41ba83a887cf) (w 0x29fc23f8aef0712 0x15cc44d8b531112 0x165c2728b33056a 0x17b42f985f507ce)) (q (w 0x255c351869f13de 0x1ff43fa898b0f16 0x7415a87e90fee 0xd3a1d4c0351192) (w 0x1a821f3c13d057a 0x10c618c842d8bee 0xd446383a906bd 0xf2051c0a306b6))))) (q (q (q (q (w 0xd7e27d835b89ee 0x91e57384e1048d 0x217a051c0a3108d 0x2bac4a588c313f6) (w 0x1b2412343a98d92 0x12364f788c4886b 0x1b442788b131155 0x2b3c378807d02e6)) (q (w 0xacc4ed83170516 0x222458f885f0b8a 0x252c46285f103b6 0x10d41d486c904c6) (w 0x20843ad87670fca 0x123440d8819103a 0x232c1d489bf086a 0x28e0518035118e))) (q (q (w 0x51a0b9c4cb08dd 0x76e237847109b2 0x1e421d4c2a50cf1 0x28c42344358dca) (w 0x31406080688147 0x1b9c40083ae8183 0x201c3be8494818b 0x12dc25c8aee8a67)) (q (w 0x11542e68aee8a87 0x1fdc4b68a1d0d0a 0x17d458282f90fd2 0x26045a283ae8ae7) (w 0x1a7a1d7c6a31036 0x1fa43fa89570ae6 0xebc5a280c51192 0x6ca062c0a3118e)))) (q (q (q (w 0x18d45628161028a 0xb6434f85f50c72 0x1d5c371876d12ae 0x98c22a80e50eba) (w 0x252a0a2c3190636 0x12cc37d41b38d92 0x1dbc140802300b2 0x1a7c40d88190eb6)) (q (w 0x98c0a28aef0bea 0x287425381ad0632 0xbe434285c30b9a 0x12dc06181748047) (w 0x10448d8b4b0da6 0x1d240ee82d901c2 0x27bc0b085f51206 0x250c1408b050d3e))) (q (q (w 0x1d6c3b6877d12ae 0x98c011880d100e 0x8e18c831b05f2 0x8c061c6c90751) (w 0x4421d4023918e 0x1f242b186410372 0x8944ea84b30182 0xbc01985f7048a)) (q (w 0x1c443a6879503ba 0x144436d86f91236 0x250c0b080e50e86 0x1d6c13182f90502) (w 0xb5c2e685c30186 0x287434281ad05aa 0x20744b6876f0fca 0x8c351881b1032)))))) (q (q (q (q (q (w 0x8e17c8263118e 0x2ba2019c1b310b1 0x6cc42d40c18d92 0xd401180c48187) (w 0x50c0b240238146 0x5040fb81dc8147 0x275c4988280818b 0x211a0a1c48300ca)) (q (w 0x1afc10241458046 0x5d612d865482c3 0x21a441c86cb07cd 0x5144b988ca844b) (w 0x1fdc33542459136 0x15ce2288496875f 0x1a5c25384cd1156 0x1afc16987f70f36))) (q (q (w 0x11fc241871a85a7 0xc5c1698b090cd6 0x20ba169c8cb056a 0x1afc1f3c85f07ce) (w 0x98c1698143044a 0x89615a8317062a 0x137c169c4470a49 0x20bc1878965027a)) (q (w 0xad417981430d7e 0x112400e457984c6 0x4140808525017a 0xaf41a982110626) (w 0x20e4365859d827a 0xbcc0a1857910d2 0x98c16882b5044a 0x9144648317062a)))) (q (q (q (w 0xca112c145006a 0x114457b403382c2 0x26ec12380c310c6 0xc5c131894b10c2) (w 0xc5c01986c51326 0x137c4c486928067 0xcc188830f0d8a 0x51401a82251196)) (q (w 0x2a458685428067 0x1e2c4ab869f143a 0x1fdc3fe87f512da 0x11dc21289a48153) (w 0x5862bb866a8187 0xbe4112c263167d 0x19ac46442458566 0x170432785630a87))) (q (q (w 0x200434f86850bda 0x1d5c37389571026 0xacc36582f9048a 0xe6446142458892) (w 0x19ac2b1856d0786 0x15e615989811192 0x15e4253880d1439 0x226a122c449048a)) (q (w 0x89617c82b3044a 0x23242bcc1611111 0x171615986e71002 0x232425387030af1) (w 0x226c12285c5044a 0xcc04c82b30032 0xc541f38035028a 0x51401a86cb062e))))) (q (q (q (q (w 0xb43ec89c2844b 0x122c2bb80a88b8f 0x232444485790022 0x6412285c5160a) (w 0x2a628880990566 0x2322122c6070ab5 0xbe413182b30286 0x15e436583e68af3)) (q (w 0xc5c18a8145006a 0x226a112c2250066 0x51401a85790152 0x167441740a98066) (w 0xc5c18a885f0152 0xcc34082250d96 0xce0a2803505a2 0xf02054c5291231))) (q (q (w 0xb0c0e94225802e 0x8a414643e7831a 0x47404b45798516 0x171635a8ae88b3b) (w 0x12cc140875f08c5 0x1fc483460185f2 0xa2c144852b00fa 0x2c8231ac90d0e12)) (q (w 0x1f1425246398a6a 0x18ee0b984cb131e 0x1bb631e87e30cd5 0x82e175820b05e1) (w 0x1144377c4a91635 0x1c0e203802c8df7 0x1a5c349830b061a 0x1982382c93509a2)))) (q (q (q (w 0x161c1e247178ed6 0xa401385e88e37 0x1c9e21084a48bd3 0x19e2397c58d0cf5) (w 0x4841764739859a 0x181c5be4741824e 0x1d260f685b88e87 0x8ae18e822b0d41)) (q (w 0x1d5e0c4832b0541 0x29ca3aec2f91011 0x17d434f475f858e 0x50e15b81428edb) (w 0x97a3b8c31b0d45 0x14a436f47738466 0xc24174477f8bde 0x1e2638487f48f0b))) (q (q (w 0x292300c0650c01 0x11443004015802a 0x1e9e3b5828c8c03 0x1a0a1e6c3590799) (w 0x1b044d947a9898a 0x1dde36d87768f6b 0x125c18a80bf05d5 0x1fc14547c58d46)) (q (w 0xbfc0d5407f863e 0x1f462fe86fc8357 0x1a123ebc1970ac1 0x161c33e47d9803e) (w 0x1c6414647dd8d8e 0x160c33d47e9814a 0x58e0b183a69003 0x28721d3c1ed05e1)))))))) (q (q (q (q (q (q (q (w 0x10e43204813897a 0x20ae36289929043 0x216e22884b308c5 0x243a449c4b30d0d) (w 0x8ec0cc489786e2 0xaf4047874491c7 0x43608686a291cf 0x1b5a47fc4290b6d)) (q (w 0xf9a483c52b0a5a 0x110c32743e78b06 0x24662fc86a0921f 0xd3c1a5864d0d99) (w 0x24d604a82a29263 0x1ab24c9c57f1331 0x18743a449b38c32 0x162433e47498a6a))) (q (q (w 0x270e15d82a0937f 0x275615d83231549 0x1582123c6c3048d 0x294433549fb8a6a) (w 0x4fa506c2ab04c2 0x3ec1a84a5181fe 0x13a423583be94ff 0x3dc06c4aa58206)) (q (w 0x1e263c48668958b 0xbb2568c4070701 0x1ca56ac10501f2 0x1b2c2924adf8202) (w 0x97432c4ae78892 0x2be6092809695ef 0x189457ec3310d59 0x142c52086b1160b)))) (q (q (q (w 0x10bc074891c9613 0x3a62d185150a2e 0x15fc217c18b0ab5 0x114423f88fc962b) (w 0x1a4c18689889643 0x39456d430d8d2e 0x126e24d84950222 0x137c4c4830b0d29)) (q (w 0xd7a186c30d09c2 0x2b6e4bf84e18c26 0x13dc01e82511379 0x252401681250a3e) (w 0x2b6c20289c109ba 0x15f41cc8449152e 0x3c025846e9653 0x49427b803d1392))) (q (q (w 0xe6456d8b291292 0x8c43294b298afa 0x101c1af86130abe 0x2a5c56d8b29070a) (w 0x2a5e224857d0732 0x25fc559c0891565 0x2b6e1cc894916fa 0xb222bc4571631)) (q (w 0x1bc258cc409020a 0x1a0c34385cd05fa 0x886110842c85fb 0xa72594c1ef0b79) (w 0x602471c29f11c6 0x974328418191f6 0x10b618e842c9657 0x2b42596ca77032d))))) (q (q (q (q (w 0xd941c04b2f86ca 0x1f844b68a1e967b 0x12923f0ca4d097a 0xd941c24b3f81ae) (w 0x2d1606b82ee9683 0x1a825a3c5710cd1 0xaec52c4b4b8c06 0xf1c2e085b6969b)) (q (w 0xa825a9c4950d06 0x1182572c29d15ca 0x1a1a5aac4c506ea 0x17dc3204b5d898e) (w 0x2d8e2ea869296c3 0x7525b2c3670745 0x1f2a530c1d714c2 0xfc428e47cb82f6))) (q (q (w 0x12f43414b6b87ee 0x252c574809696db 0x2dde005807296eb 0x6de146873f036d) (w 0x1ab239fc2610519 0x61414d4b7b8652 0x2e060f785b896ff 0x1f3a5c1c6b50ce9)) (q (w 0x5540cb47a78f4e 0x1941548280970b 0x2e2617c87d8970f 0x36233bc5750ced) (w 0x240394b8b8016 0x2d861108b60971b 0x3a25c7c4ad0a29 0xc5c56740e9821a)))) (q (q (q (w 0x2e4e18486969723 0x10661e084190789 0x2d922cec0510b39 0x8d45b94b65883e) (w 0xc60fc803096e7 0x27ea3abc2bb0ead 0x14f45944b958c32 0x2aee29c8aba9653)) (q (w 0x2af258ac6131629 0x10a455a4abd8aee 0x1fb61b287ec956b 0x4a300c2630c01) (w 0x1a7401140138d3a 0xce0d080328047 0x139e273802909d5 0x13ae313803b0c51))) (q (q (w 0x512313c2730fe1 0x68401141458d3a 0x18a62b4877e8047 0x7523bfc23d0079) (w 0x5c0eb47f1802e 0x291e19e8a4683af 0x21c25cbc1231281 0x23125ccc5c10b6e)) (q (w 0x10041c24b9b8fc2 0x1ab25cec3c10786 0x2e8619d8b9f8c42 0xa6a5d1c1250efd) (w 0xfe42264ba58312 0x7a41744ba7882e 0xecc1da840a9753 0x226425988a88767)))))) (q (q (q (q (q (w 0x14406c43b58e7a 0x2eae01384ee8e7b 0x125411684110c09 0x255c3be86a30d3e) (w 0x2ebe212892a975b 0x34e04880d300ad 0x271a1d5c0110755 0x2a4c32a49c78312)) (q (w 0xa3a5d8c5210276 0x69a147c31704d2 0x64401e41a7882e 0x2ece048800e882f) (w 0x19625dac25b06a9 0x1b2c5954bb78b16 0x1fc62c587f09773 0x8fc5ddc1270079))) (q (q (w 0x2efe2598682977b 0x3a39ec11d0e79 0x24c1514bc184ea 0x25162c289449787) (w 0x2f1600683db03e5 0x107e20f836707c1 0x26fe16486c7137d 0x7c25b8c6bd16e1)) (q (w 0x16dc2dd853d046e 0x16dc11c81f0978f 0x133c25241f18b7a 0x136426e802c9793) (w 0x2f3611e81969797 0x156a5e7c04b012d 0x2e5e14f855d172e 0x2f46356850b148d)))) (q (q (q (w 0x2c1a5e9c6c51309 0x251400d4bd58582 0x8540b64bd7839a 0x134c267802c97b3) (w 0x79c067802c97b7 0x230a5eec2e905d6 0x11ba5efc8470ada 0xc8c14d4be180da)) (q (w 0xc3635f830c97c7 0x2f9618383050059 0xf25f3c6250d59 0x13fc01e41eb83d6) (w 0x2fa62e089e489ff 0x139226ec4dd1525 0x28944f04beb8d7a 0xb0c33d4a258bf2))) (q (q (w 0xc2c5484bed8b1a 0x2fbe36389849523 0x1c0a5f8c81b0d45 0x1c0e237846d0202) (w 0x192632686490435 0x28145f9c4f11169 0x2fde24189d697eb 0x1f425fcc18d053d)) (q (w 0x9644d547d18bfe 0x26ae164834d069e 0x9d412f85d503e5 0x3e456a82eb045e) (w 0x2fee2048213005a 0x45413b84cd01b5 0x83417682e914be 0xd3407f82cb005a))))) (q (q (q (q (w 0x102435e8bfb06a2 0x97e118825e822b 0xf22a9c55308ed 0x11ba311c6230c4a) (w 0x261c0524bfb9796 0x261e15c80110ce2 0x1bd25fec96d14e9 0x10a45de47358e6a)) (q (w 0x2ffe5cb8b4c977b 0x2524600c0931559 0x301619182ea9807 0x1582603c2bb17f1) (w 0xcb41514c09873e 0xcf449a4c0b812a 0x24d6604800e867b 0xcf45e18623155a))) (q (q (w 0x188e04582a0867b 0x23ca28fc51f08d9 0xa82606c5850726 0x1fcc0394c0f8312) (w 0x6c0e64c1188e2 0x23c15e82a09827 0x142c3128a40982b 0x6545e1462597a2)) (q (w 0x2aea5e1c273007a 0x654151833d08ea 0x198c1388934867b 0x142c5e18195067a) (w 0x1aa43538a410a1a 0x211a19ec50b0c4a 0x22402b4625962e 0x24d62be8ada8d53)))) (q (q (q (w 0x129256dc23b032d 0x4fa58bc7270e62 0x2f0e1a68351057a 0x305e12e857f03a9) (w 0x94c60cc32b06a5 0xb4e36582d29837 0xc4e014802b0625 0xf260ec4d308dd)) (q (w 0xc745984c1f8a0a 0xdca31ac6350e12 0x293442e43ef87de 0x215c432886310c2) (w 0x293625e88b490af 0x1992598c3090d35 0x14a44614c218a72 0x289446c4c23918a))) (q (q (w 0x230a612c8e511a2 0x1a84613c8c50bf2 0x30ae3fa89571853 0x226a616cad30cd5) (w 0x14a42a54a4d949a 0x2ec07d80748a53 0x98c4d440758172 0x237451288d49353)) (q (w 0x3d406c4c2f91d6 0x30c601a887481eb 0x1952619c6a31199 0x2440b4c358d96) (w 0xe144e981270052 0x8dc2dc4c37801a 0x30b443e4c39847e 0x27e45814c3b806a))))))) (q (q (q (q (q (q (w 0x230c462885f1232 0x16344668919908e 0x206c4c08bf493f3 0x232444d88cd0d46) (w 0xcdc61ec3150ac6 0x2aec4fc8127007a 0x2ef401e83370666 0xe0c59483b1024e)) (q (w 0x3418a856313a6 0x57219bcc370a02 0x3d42374abb83d2 0xdc19b8009162e) (w 0xcdc29e8c38866f 0x30de43888ca866f 0x140409383370079 0x30fe13a8c20866f))) (q (q (w 0x310609383250079 0xcde19b8c438a02 0x31161d883610705 0x22d2623c4010ca9) (w 0x10041c34c49940a 0x2c3f54c4b8772 0x22fa3f5c383070e 0x1a12452c8a5140a)) (q (w 0xd9433248bf90e2 0x3d2627c00f189b 0x16044fc40f5809a 0x158c281832b187a) (w 0x274c25287eb062a 0x2b1434d49f9806e 0x31463608654987b 0x27e64fc812716dd)))) (q (q (q (w 0x1a8c40d89810a85 0xb8c6274543919a 0xcdc2528c4f81ae 0x27e64fc8c5393a6) (w 0x3a054c17b0151 0x315e2528c5581ae 0x11ba3ebc5830fad 0x2c5c08f8c5981ea)) (q (w 0x100422549f993f2 0x6a423b4c5b8772 0x317e363894a98bb 0x3a630c2ab10bd) (w 0x319623b8c638096 0x231a633c2ab10d5 0x231442388b50cee 0x2c5a33bc7e51112))) (q (q (w 0x27e64fc8337189e 0x170e46f85c311c9 0x22e442e80a91089 0x2142422c8bb116e) (w 0x21fe43f88eb0046 0x21f44748023109d 0x23ac2e187ee909f 0x1f8446045c39102)) (q (w 0x229c44a88e511ae 0x228243ec8df11d6 0x1a1c25e889f1502 0x235458188509177) (w 0x11da460c8dd10d2 0x2cfa46ec46f0096 0x2f1a475c03d0842 0x2f1a627c23f159a))))) (q (q (q (q (w 0x2ad42148b410056 0x274c0938c4f007a 0x217c158882e978f 0x31a64c0866b0563) (w 0x31a4619c81b1865 0x3c1d888dc98d3 0x8fc62788fb0302 0x60619b89f9178e)) (q (w 0x49c01e8c590e4d 0x60419b89f9178e 0x8fc47d800e8303 0x16ec17284a491bb) (w 0x6025e3cbbd05cb 0x2f3c23b4c5398a6 0x6941d88be108de 0x8fc19988dd05ca))) (q (q (w 0x49c0c089f9066e 0x6945e342e598a6 0x23ac4fc83370f5e 0x314c093818105ca) (w 0x25b434188ca8303 0x255c61488cc85cb 0xc5419bc683100e 0x2f41958ac08f5f)) (q (w 0x150c43882a50b16 0x40c07f83371192 0x158c278856109de 0x8ec11f84a7062a) (w 0x1a0c37488cc866f 0xcde19b88ca8dd3 0x16044658c370f5d 0x2dbc25383370b0e)))) (q (q (q (w 0x2d046228503024e 0x60420283870776 0x141c5238a26866f 0x23223d7c00d0016) (w 0xc544668c2b17ea 0x226c11f823b0ac2 0x96c62848dd8ac6 0x49c46e8b6e93f3)) (q (w 0x1af457447af8f5e 0x199414a89cf11bb 0x1af44a5429588ee 0x49c14a87ae944f) (w 0x31144e08b41066e 0xb9214ac181080a 0x15406c42e5986e 0xcde02b800e81b3))) (q (q (w 0x15f449d8b3d0ac1 0x2f463447af828e 0xd041a286490392 0x2cec11f823702ea) (w 0x2f6c2358595007a 0x150c15288c918b6 0x49c280892b0f5e 0x60414a84cb080a)) (q (w 0x7262b183150a06 0x724324c58b1861 0x60414a84cb0a06 0x30dc37488ca8393) (w 0x129c18a81c90dd3 0x140c0c0829509a2 0x2c00682788393 0x1ebe59e83810cca)))))) (q (q (q (q (q (w 0x1ebc523c58d1861 0x1014280803d0656 0x60428182950996 0xf20e4c1c9024e) (w 0x49c24e8501189e 0x21d20c0c1c90302 0x51445341c9943a 0xd4440429590de)) (q (w 0x21be13a816a8f5f 0x602440c5351455 0x162c1c041819886 0x2d060f385bc9677) (w 0x2f1e4c08c610cd5 0x2f8646885f911b1 0x2f842f985f1119d 0x129401480d8919f))) (q (q (w 0x2f8626589c081b3 0x1952614ca5f06a1 0x13444e04c2b84ae 0x217c18b8874989f) (w 0x21ca629c54318a3 0x1a7a62cc86d090a 0x31a63fa8957184e 0x255c635cc510d45)) (q (w 0x11f44514c6d8fea 0x31be40588bd106e 0x1404638c3a308ed 0x2f2439e8c310afe) (w 0x6941c083830052 0xa439e847698e7 0x31d61c289d3094a 0x31a43354c779382)))) (q (q (q (w 0x6d263cc2a518d3 0x6d628085050c4e 0x6d463ccc791191 0x31b461d41b5919a) (w 0x15f42c581b5119a 0x140c0c0856318e6 0x184c12b8c34836b 0x31b612b803c9877)) (q (w 0xa8a0dac4f10369 0x3d22a8c6650aa2 0x2c5c59b80f58242 0x3c0c7803c966f) (w 0x78401e418f8536 0x31ee037800e98e7 0x31f6014838508de 0x1fe263fc04f001d))) (q (q (w 0x1fe60d285950c0e 0x244a640c0f50949 0x244e23b86650126 0x31cc63dcc7b0059) (w 0x30c2639c5b903d6 0x1efc4894c8389ea 0x6d43fc83b11227 0xb41288240990b)) (q (w 0x16d463e803d0336 0x32041ee8c730a7a 0x60463a837f08de 0x1fe42be8c850762) (w 0x6d60da860b036a 0x6d60da85031905 0xe0c2dacc8108dd 0x6d459d858b07f6))))) (q (q (w 0x14f40f285bc836b 0x14f40f585b88ff3 0x31d617c82d898e7 0x15a63ec13515cd) (w 0x2cec61840918122 0x140c0da840517c2 0x150c62888cc836b 0x23245698c529677)) (q (w 0x1cf45178551119a 0x274c01484a50ec6 0x16442b189c1070a 0x2c5c07a846e8aa3) (w 0x3d45f08c3081eb 0x6d40c085030aa2 0xaa3 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1801489334609272867),(3,222655534088210),(9,123156577640507),(10,5679728347962235014382404159848468),(15,1715904447135498260),(17,131949918642217),(18,224855228514332),(24,1342132618984276011),(25,9372062951975256809513),(26,139653010489403),(34,1270064574820999191),(36,15827716289542089785363),(42,128658296758419),(58,7822248233706993107080),(63,93696436745360302324047897),(72,801728155182334099),(79,71939794188743397875179678),(80,8117526763618786795673),(81,1315105519970877477),(84,108203030301612311140818985),(96,16711950489),(97,126457260581014),(98,1342130966160039973),(104,873801142920011931),(105,986386185600532627),(108,579425459737739603294431953054),(111,1932097572630560800),(116,4259921471596003675864050724844694550964699169),(117,1932132757338292304),(122,8634067138824910708922),(126,1008910231185637528),(133,206716306989081),(134,210015244001311),(135,12819292310),(137,84628054283738580041015304),(138,626472924255425520687281299624),(139,1153024870512320663),(161,544982288182951961),(162,131952670662715),(163,128106796474565),(164,12819292313),(165,1035927981531652261),(166,11476992165),(176,1693419985244192809),(177,2804202359321729925138),(180,76171182144862937689981130),(185,123709756711060),(186,9445818464107209818285),(192,1062977619862528191),(199,510089936098419493731738828946),(201,1040435979809480854),(209,13825990839),(210,13624737989),(211,123159329726664),(212,106664910143639),(213,208915598811181),(214,1711436585461309485),(215,855785096552505507),(216,1622175),(217,16711950519),(218,614091105974093059671572627642),(219,2109509264688748565458302802247688),(221,6166585413867124878205424291315720),(228,208919692550236),(235,70125113957525223174865049),(236,14316384837784073674811),(237,1049462422531268756),(245,1058459173606678686),(248,71335294344902343740719266),(253,11363464596172407447597),(254,2877899259225504448536),(258,1153060607929000124),(261,855786745484386458),(271,139103322218685),(272,1720444884227596335),(274,8560194582591139291289),(277,115463853326510728799469615),(290,8892389116999288766630),(291,16980467937),(292,2804125800877313556508),(303,1080961228892078247),(327,11437553315291882373142),(330,9372026969915737309268),(344,100065759666233),(361,1085491220020043936),(370,1878139599186640988),(379,136905372786872),(382,117279824591127131208507436),(390,139104395993275),(393,138552223965370),(400,2877975834164675854366),(411,7158138430403755819156),(412,140201558532283),(414,17114652855),(429,15100919966),(431,1843374),(439,1878124204546564155),(441,29017651170518961221894172),(453,572023680512360504),(455,14500527992406339297305),(467,8670825501388973662362),(468,17181909049),(469,844306542110895086072894922777),(471,228706539601976),(473,71334740848004541286244489),(474,1008926177526521949),(475,128106594746505),(484,11437553315291949621270),(486,12175256455500821782597),(492,8338914723447854104771),(499,9187518980837935972488),(503,29017651170518961557438492),(519,1531274456747122707),(521,123707340300424),(522,139103322153108),(523,1040444774828761246),(524,1044948926493917320),(527,119860459299015),(534,1720444884227645487),(535,8781695141208057569449),(536,1720444884227678255),(537,14295400541),(538,187473309876274),(539,34155733437280435375947804),(554,1387159816480686109),(555,218259165700130),(557,14757800629119163580434),(582,210022425419889),(589,7017939052736485233372188291481618),(597,8781690634857772146863),(612,4686035998008068784187),(622,8892398125847408255189),(623,139103322218668),(624,132507192058081),(626,140754468823253),(627,1135030266232520916),(629,1144046262788374758),(639,140202833723566),(649,9445818463007429755053),(655,141302345408708),(660,13208364211565901963302),(665,1715922041670615114),(671,128658297348243),(673,1144050651773780024),(675,4132561623149539852316),(680,5030621960134914581219459387048104),(681,131407143526550),(690,38387859393793702656196664),(697,1558296054712672282),(700,11437233557518980341782),(718,100065961246871),(721,12987070831177165807689),(729,72241988714110318246510746),(730,990912328840593594),(737,114857324944418279247003774),(738,17114800281),(739,527425328294566796359118323848),(753,138554573168874),(754,71939757254703061325463715),(756,138554371817629),(768,37782289566742077260627993),(770,33854018603831621241389086),(773,132507192090782),(778,17114734831),(785,7010591510957521100953),(786,109962438058089),(787,104465954168979),(788,34156102471260893316792361),(794,562167573737114662099661820993007060721682),(796,1085496718383702214),(797,8670983144970466689176),(799,140754468692125),(804,9372031485062787178682),(816,237501088940082),(827,1052321577575835254189777215596),(831,1139539913106489500),(837,1697925786243924028),(852,801725406336155795),(871,2435168398105980977170),(872,213859441066002),(873,216058464321554),(874,1040426083265339557),(875,218257487577106),(876,220456510832658),(877,220457182003228),(878,224855362748446),(879,272378244514564317867667767337),(880,1589837195895308344),(881,3481897),(882,3514709),(883,3547445),(884,9372081028507649146942),(886,36574175502958530512158776),(887,12544222869319834026009),(888,213310356422684),(889,940872817863847750216039383070),(890,217708402933788),(891,220457316237342),(892,222656205258780),(893,1531277205727518745),(894,213860246470686),(895,9445588753034933149851),(896,217708537167902),(897,1067474072261599404),(898,1153060607526346949),(899,7010609525906390458528),(900,227055728476210),(902,3219733),(903,56079925297176),(906,3252503),(907,170980635459634),(908,2547993),(909,9187564030580252770440),(910,4612231007314318417976),(911,3514649),(912,3547417),(913,3186971),(914,3219739),(915,120960977592474),(919,136902688047273),(920,128656686538949),(921,3219749),(922,161083554103324),(924,140754199847065),(925,2804103279580172009500),(927,1396146674501730326),(928,103366643761311),(929,1085496718316552393),(930,102816686727318),(931,3186987),(932,1062978720179380399),(935,231453774987314),(937,572025879736967260),(939,100617059377302),(940,139103053766828),(941,3449141),(942,4612231013361833697336),(943,1008908032699277468),(944,131407411994782),(945,120960977551519),(947,3449143),(949,3547447),(950,210015244656719),(951,3416379),(952,210015244214303),(953,1080995314088116392),(955,174277693636636),(956,22885163118),(957,139100771770522),(958,3383643),(959,131405465313438),(962,1139515171880190122),(963,2793801),(964,4464580494080934035506),(965,3481929),(966,3219787),(968,235302065684530),(969,111225861386504544165683241),(972,3514715),(973,3416411),(975,36573400640615597048528916),(976,3449173),(977,210564597612600),(979,13245014476742516326422),(980,1711436585125978189),(981,229254751731762),(982,3219821),(983,1144037463138041982),(984,8892375605648234561704),(985,114859537981652103437107245),(986,9335137973273452019881),(987,1724931989771583520),(990,3514721),(991,13020618931),(992,1071985919098699949),(993,136904701452472),(994,7748737179928536990979777603788882),(995,3383655),(996,16712007905),(997,127243501266566929411661865),(998,3481959),(1000,1751970081485447198),(1001,3416427),(1003,5050909321196418182810300444950690),(1004,4612172440176251256852),(1006,136905372541112),(1007,4464580490782197825561),(1008,37783101309059611555962953),(1009,3088753),(1010,3481969),(1011,13872496536163998695449),(1012,1784990711030321825157200134438920),(1013,7822320315492702863515),(1014,76171182144862936817508547),(1015,208915598770235),(1016,72845197051658138817970329),(1017,14295793821),(1020,1062978718233108643),(1021,9298167939327208292548),(1024,136904701313193),(1025,15772041379),(1026,1711491018333855803),(1028,4612231013361833705528),(1029,123155503849561),(1033,1711436584387780667),(1034,3137877),(1035,66499000662538279307149458),(1040,111225344864159682557190192),(1045,136905372786913),(1058,7261696920056801952941164018335840),(1063,9372063014105919062136),(1066,12483739699),(1067,7464521016093318657190533075542070),(1069,12544348970109601751060),(1075,15772082339),(1079,102816351060133),(1080,131957099831405),(1086,5152356033651507408396471364026494),(1087,9372081028504428544124),(1088,129208120000699),(1097,1711436583985127484),(1099,210472778962622732014591377426),(1106,113648325211711165122420840),(1117,114856808354504021608505404),(1119,1711499815500619836),(1120,7261726630617744612908877915062376),(1127,1080992568865448047),(1133,129205636882578),(1134,16980582553),(1137,69520023853916902279889046),(1139,12550856857),(1141,8117553783566612283539),(1142,112161730027669),(1143,136355549855849),(1144,1693419987928932440),(1145,8560329690579088072873),(1146,1693419987928932408),(1147,13289054361),(1148,6752269527285920612488),(1149,1071986469458452675),(1150,36573843407511011618914354),(1151,1062978719843999946),(1152,4612231013362907709528),(1153,215509513912350),(1154,2877989338365145890834),(1155,218259971137554),(1156,1720444884026351671),(1157,139104127639708),(1158,3383607),(1159,77380144857966264442429647),(1160,25692477869171840758489106),(1161,129205905408183),(1162,1062978719374139562),(1163,12544200349672429731865),(1164,70730646769477212795895870),(1165,216059135492124),(1166,2878034374362090684444),(1167,8892402627797768020144),(1168,106665178718370),(1169,13020651699),(1170,139101912670395),(1171,1139541013624758459),(1172,693273021061321334668216442900),(1173,113262516822174),(1174,93695551328666912121307177),(1175,2941239),(1176,5152356036069322127097291221696672),(1177,7010609527555657932954),(1178,1085498367583789209),(1179,1067474072664383642),(1180,131405465510046),(1181,132507192058014),(1182,1121523314097201315),(1183,1071985917487964323),(1184,131404995747998),(1185,1387177408666730532),(1186,1040455772226789542),(1187,38387453335714659312222246),(1188,15503794326),(1189,17181909175),(1190,140204713017564),(1191,139104060408012),(1192,140754200363191),(1193,3088713),(1194,1711436584387829820),(1195,3383679),(1196,25301082222),(1197,4686017992406457630776),(1198,136347026006057),(1199,3416405),(1200,240188176051530728291197812761),(1201,16980582584),(1202,16980213949),(1203,1148550412171329694),(1204,17114800369),(1205,9445818436615929143456),(1206,3416445),(1207,3121529),(1208,207266331197500),(1209,16980517077),(1210,140754200354985),(1211,169881123831858),(1212,9445818437715440771232),(1213,25301082174),(1214,572023679035621432),(1215,1071984270166769859),(1216,3449209),(1217,120960574922953),(1218,140754200436937),(1219,299612924825327749171475824660),(1220,139104396091548),(1221,3416373),(1222,210015244394575),(1223,10403119253),(1224,1720444883825188926),(1225,8892402627248079167657),(1226,23690469486),(1227,1071984270166999241),(1228,8781695141208057634985),(1229,3121493),(1230,77380587593332631719747760),(1231,210015244574799),(1232,8080529691030267969683),(1233,1387139475246972948),(1234,1035941177416278213),(1235,71939794188723605458084010),(1236,1414199006632304666),(1237,77380439929292655125037225),(1238,210564866211932),(1239,1071985919501590726),(1240,1085495069049110735),(1241,1153061708111863998),(1242,84628054328766330044620820),(1243,140754468831451),(1244,140754468700317),(1245,16980517083),(1246,77380144830941916288123055),(1247,16712081577),(1248,121510263562434),(1249,855784545857093782),(1250,113261980008599),(1251,855784546461147305),(1252,1085495069048692899),(1253,70126220762173494508462216),(1254,8560329682332281020552),(1255,819753549076562071),(1256,1153060609002741948),(1257,14228742341),(1258,127006143865001),(1259,206716306915353),(1260,8781690634857973596329),(1261,1387141124581466137),(1262,1396149973103861782),(1263,13872496536165005205529),(1264,13208440772759567261734),(1265,111225344855152483302449200),(1266,111225344864161882050404425),(1267,1053968769662468258),(1268,1044962120432017571),(1269,8781690634857772146851),(1270,25637150847),(1271,210015244656747),(1272,8892393620597372223599),(1273,100616052613256),(1274,116556353511513),(1275,3449191),(1276,9335137999664952508589),(1277,1071985919434211494),(1278,12987016787981905862729),(1279,108202919607636519910039593),(1280,11363577186163091603481),(1281,544997683829112905),(1282,1693419987324903509),(1283,1117015866313211993),(1284,1558330689396105298),(1285,12987052825575353450569),(1286,544992733543456804),(1287,4612231013362907709496),(1288,25569517678),(1289,572025879535648860),(1290,210564866080828),(1291,5152326321881675633144491138433198),(1292,210015244656743),(1293,589330793994077820207731531930),(1294,208915598639163),(1295,1711436585461702748),(1296,14130485214428430483478),(1297,4685752248689140056086),(1298,572015983528304678),(1299,16980582583),(1300,572023680512360536),(1301,15168192699),(1302,7010609521507941220505),(1303,837767947586076827),(1304,71032767638504118662086810),(1305,16712081639),(1306,17114800312),(1307,15168135351),(1308,13245041498890372005926),(1309,1387141674538827812),(1310,1139543212782231701),(1311,139104932954299),(1312,17114448046),(1313,77380144857966263704068272),(1314,17114448063),(1315,9372067513859806142650),(1316,1153061708514156719),(1317,2089134),(1318,123159530414173),(1319,139103053717676),(1320,1008927823371681944),(1321,1891580569482625053),(1322,131957302050973),(1323,11585127268431583174682),(1324,8523251547150365376681),(1325,8670987641972017627331),(1326,77379517452466385142923416),(1327,123156108107928),(1328,8560118009301235474568),(1329,13490479254),(1330,67706856507945140240998552),(1331,8670825501939333480611),(1332,210015244607591),(1333,1153058407294894249),(1334,13208364209916567019555),(1335,9482639868269090504880),(1336,13825851553),(1337,123156108116120),(1338,1711436585126076507),(1339,855787295844130979),(1340,1400997),(1341,140754468831419),(1342,9445800440359764328632),(1343,9445588753034396278933),(1344,1711436585461702716),(1345,7158192487895150117023),(1346,11363613217159536590877),(1347,11363757330148186365977),(1348,210015244181535),(1349,227057674887275),(1350,208915598639133),(1351,208915598680093),(1352,9335110951675620638893),(1353,132507057873052),(1354,7416419872882147139732),(1355,132506655137993),(1356,1062978720179642575),(1357,9445818463007429746864),(1358,9445579743636118282393),(1359,1153060609002922172),(1360,8744801627218759721096),(1361,1071983720075485350),(1362,4543806986609470246422481086881928),(1363,1153058407294771353),(1364,15772180658),(1365,210015244214327),(1366,15504007314),(1367,102265051635858),(1368,14094393464879741657147),(1369,1040456321512710295),(1370,1058470171139063970),(1371,72846562340430663319314588),(1372,15168102547),(1373,68311208692247067823997091),(1374,89464975092337560468619289),(1375,1794222),(1376,819747501359702073),(1377,279803768318201326599965736985),(1378,851282594758877330),(1379,124805442617490),(1380,127557242003592),(1381,117111075815572),(1382,8781713157803979694253),(1383,11437260581316170539046),(1384,130305551278274),(1385,100066833408057),(1386,995399983804268701),(1387,32039412254177979615526942),(1388,11275280441),(1389,860287595661549730),(1390,127006948999314),(1391,103914050592914),(1392,2804103275731411501080),(1393,9445872500703588040899),(1394,69520245219352135603650710),(1395,1085491220020011168),(1396,17181909145),(1397,140754200355017),(1398,84630378686081857726087176),(1399,38386272807148185243189276),(1400,1058466322579734674),(1401,1008921229187940551),(1402,27918327918),(1403,9445818463007429755049),(1404,100065759912082),(1405,38387564200849228763406409),(1406,140754603065519),(1407,1697910392007360592),(1408,8855491107651666583633),(1409,108203546810446375008264233),(1410,140754603008175),(1411,855785096552530073),(1412,17114833127),(1413,76775349875234927596486857),(1414,63477289743553074759159318750058323993),(1415,12986944727089064550473),(1416,1878054926790713394),(1417,1878059874593038386),(1418,1085494518957334697),(1419,1053963273782206618),(1420,130306960498860),(1421,12544222869869589839897),(1422,12987016787981905764377),(1423,17181909016),(1424,299612925194343719631436841010),(1425,871582328814331689434264182808),(1426,213860716535842),(1427,131956831412335),(1428,1062978718233223331),(1429,9445818464107210014889),(1430,57430913249739798144680103),(1431,130307363242181),(1432,139104060407995),(1433,1387175209643384873),(1434,1769967986112372780),(1435,76473192157764120210874554),(1436,15705137349),(1437,9372062984418836152376),(1438,124808261599429),(1439,990912328102273171),(1440,8707921672961711890605),(1441,210022828949631),(1442,8080520683831013228691),(1443,1693419987928809545),(1444,812120101089506725772176728089),(1445,1720444883556614191),(1446,1040435979809603753),(1447,1153025970829394079),(1448,1787953244006555682),(1449,7708172375834577498917506504155218),(1450,102763306749625409194270793),(1451,61146779990770796269605926965264760860),(1452,1693419986855043128),(1453,115465402853035462873514063),(1454,1711436583582269469),(1455,127007083389081),(1456,115465993148854618477428783),(1457,1153060609002922204),(1458,126457461932231),(1459,110514274754739),(1460,127006949097630),(1461,12986998773583127879712),(1462,1711436585126076501),(1463,14698266782),(1464,139104932946139),(1465,102266125508775),(1466,1153058404408942738),(1467,107212853936277),(1468,8855491120847215517792),(1469,140754603065531),(1470,1085498367583994057),(1471,7010591510958326489251),(1472,8781713157805590405283),(1473,17114800360),(1474,819753550150434983),(1475,11363577188362450518041),(1476,4612172439626495442964),(1477,878304192523108507),(1478,89620667891861),(1479,12987070831177367224400),(1480,11437553315291949621286),(1481,140754468700347),(1482,1148547113099509926),(1483,574474002033287802400930152614),(1484,8855509136350269907053),(1485,70726772642437623360168009),(1486,8560244123836442230920),(1487,1153061708111528111),(1488,1153061708111470767),(1489,131405465313431),(1490,7010591510958326538409),(1491,131956429430987),(1492,7010609527555859275939),(1493,9298167940976408625325),(1494,8376949636931952490051028109639710),(1495,109414226124958),(1496,77380144857965714216452257),(1497,106663500832919),(1498,9445818436615929176224),(1499,77380144848943669944123561),(1500,8892402629997261234345),(1501,13825990830),(1502,1958079),(1503,1711436585126027349),(1504,106665178718354),(1505,633893006970622645338836811932),(1506,7637866384454172639403),(1507,231459412451432),(1508,986405430141468826),(1509,123709890928812),(1510,1076460377775333538),(1511,819742003801809045),(1512,140754603065527),(1513,136905372737737),(1514,855784546461098137),(1515,571996609247848459131172454552),(1516,12684927138),(1517,121510733455532),(1518,71032472495102539003814066),(1519,126455112474729),(1520,1013431426891686082),(1521,842274297670418598),(1522,13691756731),(1523,1153061707843092655),(1524,111229919670204060412944457),(1525,139104932946133),(1526,136902688039081),(1527,16712081609),(1528,28186763326),(1529,1794144),(1530,1693473864535572565),(1531,206716306890777),(1532,8523224525002509721750),(1533,123709353722004),(1534,1878069771338784859),(1535,574474002033256276653447127206),(1536,127008828219543),(1537,127008828367031),(1538,846779546565230746),(1539,1040432131183288470),(1540,1071983720075387046),(1541,100617260679327),(1542,8523301092793580413097),(1543,7010591510958125162646),(1544,117111142940818),(1545,60453080175277038141472920),(1546,104465886920857),(1547,8892371076208338976904),(1548,9445561728687853133984),(1549,9445561728687785975968),(1550,120410818715796),(1551,14698528942),(1552,15503605923),(1553,15705358435),(1554,76775645036653097337552934),(1555,128658296529007),(1556,77379517452468584166154392),(1557,9445818464107209818287),(1558,1693453526724714600),(1559,76776087758510867172098086),(1560,139653010636968),(1561,28187803710),(1562,8892402629996791333040),(1563,138554573144173),(1564,1062978719843868847),(1565,8892393620048757522607),(1566,76473265944722269415891090),(1567,15503679651),(1568,13825990843),(1569,14698406075),(1570,128107333345477),(1571,77380144857966262630260912),(1572,1693476613314642005),(1573,128107333427397),(1574,13222043826),(1575,1139532216458059970),(1576,102266796236863),(1577,76775939968359107304161336),(1578,986394983572717723),(1579,8117553791814291906722),(1580,8265042167210055508026),(1581,1049461872507076805),(1582,108864671768738),(1583,16712081591),(1584,12214804537),(1585,106663500767381),(1586,108864671596693),(1587,1144014369366941753),(1588,8634112124237474758712),(1589,210019204644991),(1590,132504977023134),(1591,1117015867118518361),(1592,1035941177416237206),(1593,8781713157804248031390),(1594,11585118260681968533530),(1595,8080628776270659338426),(1596,9150639029328995672168),(1597,7859231816388424515733),(1598,1085491220020011167),(1599,106664641708181),(1600,990912328102264981)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2294722,get4 s2294722 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2294722 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2aba39ecc491191 0xa42c284a500aa 0x320e1c2838313a6 0xd4a642c2f910e9) (w 0x321e1528a7304a6 0x2bd2641c0f51905 0x1614172c8cf05ca 0x129c20288cd0702)) (q (w 0x6d42a885031906 0x23246308c528aa3 0x7ac0f84af5919a 0x274c01585bd0ec6) (w 0x14d454c89c1070a 0x15840f08b7283d7 0x141401e87610b72 0x2e520f8c5351532))) (q (q (w 0x26cc28486a7013e 0xec461885351532 0x6d40c085970b22 0x48401e409f8aa2) (w 0xe042db8bc90c3a 0x2a6429a81eb034a 0xdc31741218b0a 0x5760b3815c83d7)) (q (w 0x3c639823306a1 0x14f4632462f807a 0x1bc07d862e8d4f 0x2332037c02d0202) (w 0x1b407dcc870716 0x17b411e815d001e 0x1a9c01381e10b72 0x2b40b381cc82bb)))) (q (q (q (w 0x13c23b8c6500e6 0x7842dc823d02ba 0x1a9c0378027049a 0x3ea037c501007a) (w 0x17b433180570112 0x1fe456685bd001e 0x2f6c24e849f03c2 0x158c037846f09a6)) (q (w 0x31dc1bf83bb0302 0x15e280803d0762 0x1be43b8aab10c1 0x17cc4328aab10f5) (w 0x1b3402b406f80de 0x4842c785031192 0x15e0da8551013e 0x15a04fc1590cc9))) (q (q (w 0x242442f40578a0a 0x57646680fb90ea 0x8e42de455192ae 0x13c332462f8b6e) (w 0x13c402b404f801e 0xe0c2c28c3080af 0x15c62780f50a06 0xe144e980d88d4f)) (q (w 0x15c62786a7166e 0x1a9e558887481b3 0x7c206cc4f101b1 0x6d409085970762) (w 0xdfc4a740d981b2 0x3642c783b118ee 0x36602b8c4f036a 0x1d8c39883d7129d))))) (q (q (q (q (w 0x15c62780d90072 0xd441638a5e80af 0x40453f40d9869a 0x6d60e0834a8243) (w 0x7720e0c0f70dfd 0x7c616c82d7044e 0x1bfe16a81110191 0x23fa127c24f0435)) (q (w 0x1c4237473187ba 0x24c40e583508ff3 0x1be037869e8397 0x21ea028c051001d) (w 0x254c5a44861828a 0x21ee21283a290ef 0x24c614d80ad0545 0x253e2528763145d))) (q (q (w 0x254e44680a9107d 0x1ab4284850712cd 0x10142da45098d66 0x285a4b3c1a50702) (w 0x24624d9c62f0e62 0x246643a885f062e 0x21d24e9cc4518ed 0x28be4668a17828a)) (q (w 0x29fe28180570b1a 0x3202558c2c90cf1 0x2f8453f8acd834a 0x2b3253fc9d302e6) (w 0x5cc5f08a7f0b0e 0xa6a53fc05713a6 0x291c02b4acd832a 0x274c4b38a7f0a06)))) (q (q (q (w 0x259e55d803c80af 0xf24e9c62f0079 0x2ab45154a7f8e92 0x2cde0f782f09577) (w 0x9025b9c26110bd 0x233c50841bf837e 0x14e420b8966972b 0x10a42b0441784ea)) (q (w 0x35c55d4be1884a 0x232a55dc057162e 0xc7c2ff88b50de6 0x1fdc1c5896d10be) (w 0x1992622c66915a6 0x314e0078c4f84ee 0x31ce55d80570a6a 0x7bc01e80d505e1))) (q (q (w 0x2a643a48c7304ea 0x2a6602b81811576 0x15c55dcb3918ad 0x185c35b8c2a98e7) (w 0x31de467869e9857 0x201c641c957119a 0xba40f48b6e990f 0x321c45f82f31913)) (q (w 0x1d8c59882751196 0x2a6463985031672 0x63a54cc0570302 0x2604616838b054a) (w 0x17b4464869f1036 0x140401e82570482 0x9d4004866502ae 0x129416f88cd0ec6)))))) (q (q (q (q (q (w 0x14044b3418f9672 0xba453b814d02b6 0x9d40c08563031e 0x2ce43b18a9918e6) (w 0x2f1a0a6c50300ae 0xa941a9813f182a 0x191c34f838b1036 0xf40c182410bda)) (q (w 0x233446484f10a02 0x6042b182df04ba 0x1294067876318e6 0x53428180571672) (w 0x9d40c08c891532 0x15c59c876318e6 0x63e0c18240829b 0x16f2323c275166d))) (q (q (w 0xbaa54cc4a505be 0x2444754b379246 0x7b40168101001e 0x191c49082f103ce) (w 0xbaa048ca990946 0x299a475c4a31242 0x128c5184a6784ea 0x2f1e62b8a318cc6)) (q (w 0x191e59484a30c8d 0x5340c0805711d6 0x15c0a6864718ae 0xfec04848eb8302) (w 0x191c4758bc71532 0x2460a680570302 0x314a0a6c2e70b79 0x60402b86471462)))) (q (q (q (w 0x60402b864718ae 0x315c13a8c888c8f 0x15c0c08b390ec6 0x1cc23748eb8c8e) (w 0x161c1c186c715d2 0x2ce425280cf167e 0x1ce32380570122 0x20644b688bf1195)) (q (w 0x28c646688cf0d3e 0xbcc55d8c2100e6 0x191c59c84a505ba 0x2922039c05711d6) (w 0xb246094a498d66 0x2a662c985c504a6 0x2ca642f89ff108d 0x22fc40689f71186))) (q (q (w 0x9045e3c8cb0bda 0xb456f82111262 0x2a642c6837f08de 0x84661182f30ac6) (w 0x1ad44a58bc70d59 0x158c10883830b1a 0x55c6118a4905e6 0x141c01e866502a2)) (q (w 0x60455d8c2100e6 0x33c3b18b3f0122 0x2ce425282df05ba 0x28fc02b88eb0c8e) (w 0x63a039c09100ae 0x1cc44e9409184a6 0x311c01641518ec6 0x1952108c1df0472))))) (q (q (q (q (w 0x36216fc41b0852 0x604280803d04aa 0x293434345078b2a 0x2f941be88a50c8f) (w 0x206c40c898112da 0x95432a85ed0d3e 0x2324280803d18b6 0x1654466850705e6)) (q (w 0xd8c25287630ac6 0x5d2283c4f100e6 0x94410d47318852 0x5ac398803d03be) (w 0x162c0168be5001a 0x33c28383b906f2 0x1cc1b184a50ec6 0x9bc5c28be08773))) (q (q (w 0xf416f820705d2 0x944108821a840f 0x2f82103c365040e 0x846006803d032e) (w 0x1954283c2310ac1 0x100451b82110c26 0xd941b08207005a 0x1992103c00d02d6)) (q (w 0x604103821185ba 0x129406783650afe 0xee403983630ec6 0xee60ef8b6e840f) (w 0x6fe0ef81bf0435 0x28dc4648c6118d1 0x184e1b28563119a 0x86a398c47f110d)))) (q (q (q (w 0x340b5802d0772 0x22d423c8c448773 0x150c46288891136 0x232446684f115a6) (w 0xd941dc837d146e 0x15f432680cf0ac6 0x31321dcc6130afe 0xee41b184a505ba)) (q (w 0x5443b184a5040e 0x81e039836306ca 0xc14127c1df049d 0x36636680d88773) (w 0x93c0e38a6f0699 0x96406c84f3007a 0x93c43782e8838f 0x3620e3c1c703be))) (q (q (w 0xde42cb825309e2 0xf40c081c7005a 0xd9410880cf0a02 0xd8c2528763040e) (w 0x1a6a06cc50300e6 0x129406c83650422 0x158206cc07306c6 0x2cea0e3c2350472)) (q (w 0x81e1a582a50576 0x8462b1859504ba 0x1b2c2798c6d06a1 0x8442bf8c3086f3) (w 0x1d8c56283790c92 0x12940058aaf01e6 0x60403980d906c6 0xf412982068423))))))) (q (q (q (q (q (q (w 0x1b340e5420789e6 0x15820e5c563040e 0x1b341a8877304be 0xd840e5859109e2) (w 0x3cc0138ac506ca 0x604108800b155e 0xd8c25280d90ec6 0x22620e5c50300e6)) (q (w 0x30f2103c883090a 0x3640e584a50ec6 0x36603983630016 0x72e12e82bb0695) (w 0x222444d8481105d 0x97e3f584a48423 0x1a7c40c896d0c8d 0x1b1c5ba847686f3))) (q (q (w 0xd8c3b183610016 0xd422a1c0d900e6 0x93c016461384ae 0x8cc283424f97ca) (w 0x199416e886f0436 0x28c2283c1df0b26 0x93427581bf05e6 0xdf401685070b06)) (q (w 0x2dbc1b2836106f6 0xd940a880d90302 0x129406787630a86 0x231a0dfc07306c6) (w 0x17c4509424d8be2 0x231c46588c5149a 0x5440df8c37119a 0x1cc1b1854306ca)))) (q (q (q (w 0x2aba0dfc50309e2 0x13ae2528c81183a 0x13aa283c4290c59 0x1492275c3630016) (w 0x3ce3648aaf01e6 0x129212fc03704bd 0xd8c0058c4b01e6 0x291c12f40f389d6)) (q (w 0x36455f84eb01e6 0x140c0df807306c6 0x199416e8ac481b3 0x36434d84a50ec6) (w 0x1cc005836306ca 0x9d40f182f080e7 0x364490820a81b3 0xe1424f8bdb01b3))) (q (q (w 0x1cc0c08057080a 0x12743178abe81e7 0x6fe079836500e6 0x77c12fcbe505d9) (w 0x127c5ed8405157e 0x232216ec18100e6 0xe1661b88cb1202 0x30c40e682150395)) (q (w 0xa4414b801b14e6 0x2bd423b808f0cca 0x140c55f82510ac6 0xdec1b283610302) (w 0x132c5ed84d301e6 0x217a0e5c2dd00e6 0x31645038317011e 0x11dc46686e9070a))))) (q (q (q (q (w 0xb740e588c90a06 0x158c1bd84d10996 0x3cc1b08073094e 0x31e405e41cb837e) (w 0xbac23b826f012e 0xeec2be858b1862 0x140c2828387119a 0x2c24f81810ac6)) (q (w 0x40c0df80f306c2 0x13c4277810501fe 0x40e03984050396 0x255c5028b790d3d) (w 0x1a0c40688071302 0x30dc46488cb119a 0x13c408185031136 0x6fc03984a70ac6))) (q (q (w 0xc2c49941038396 0x29cc05884768523 0x1b044b28351069a 0x133426b8361080a) (w 0x1d640798abf04a2 0x9460c080730206 0x25941a8875f0699 0x1cf464187f4852f)) (q (w 0x17b425542dd9136 0x255c46686a70d3e 0xb7444d8c490fea 0xd941b085631192) (w 0xa4412884cd0396 0x40c3ac80f3157e 0x140c0c08073093e 0x21bc12740f3837e)))) (q (q (q (w 0x14145b786651862 0xe1c26984cb0a12 0x6042c38589167a 0x40e0798073080a) (w 0xd2a02bc0d900ad 0x26da06cc3510ce6 0xb9446641bf8d7a 0x71c12f8c308397)) (q (w 0x2afc31781cb0b06 0x129c0c08147167a 0x40c24f849d080a 0x1344079850309e2) (w 0xdec02b410380e6 0x127c0c08bdb0206 0x5ec612405780e6 0x40e42688d110ca))) (q (q (w 0x15c0398405070d 0x2b5411780d88397 0x8be27780ff020a 0x30c411782910eb1) (w 0x15c0e5858d007a 0x13c428185010a0a 0x1cc24f84050302 0x5ec42c405781e6)) (q (w 0x10e444140739082 0x19dc40740f39132 0x81c23d87308303 0x81e0158baa8397) (w 0x8be37e87510495 0x3a2127c20b17b5 0x2f6c343851703ea 0x1a8c34f822d094e)))))) (q (q (q (q (q (w 0x94617f868681d3 0x184a148c4cb08d9 0x26b435042dd864a 0xe1613b8b4485cb) (w 0xba21c3c26f1809 0x2f02266c305041a 0xf7c1778385870a 0x13ae5f284a50b62)) (q (w 0xb52277cbe5070d 0x3a284c2f904c6 0x13143784087810e 0x2c0431e4543898e) (w 0x22522d8c8d91172 0xad41c546138872 0x230c2b185f9108e 0x193618486988c93))) (q (q (w 0x146a324c6491189 0x240c21e8673821a 0x10f6012891b0f2e 0xd4233bc30116b9) (w 0x183412b83251762 0x180c1f8843c8d9b 0x1a7c4cf85150406 0x255c3de8b6d0d0e)) (q (w 0x1ffc4c08a5312da 0x281423d87f70fea 0x232c27888b5149a 0xe9431985631136) (w 0x10f646189bb0b2a 0x102a374c06d001d 0xf5c222837f099e 0x15c14847318bae)))) (q (q (q (w 0x9dc57885b68e7b 0x2f945ee8a670cc6 0x1a8c2f683150e62 0x33c27547518d3e) (w 0x1fd44ab875089d7 0xd415a88750cd6 0x19242ca85630e7a 0x21d239ec847087a)) (q (w 0x1fdc4b687ef09d6 0x232c5ed82b50cd6 0x17042ea85d91526 0x10f439888470e7a) (w 0x10f62ca85630c92 0x1792275c10d0a31 0xf22ecc53d04ea 0xbc428285e583da))) (q (q (w 0x192606b82770a02 0xd5221ec43d1191 0x86a398c2c7027a 0x1aa20b3c16703ca) (w 0x7b455f46a980da 0x3c29d83df0b7e 0x17b418a85d90c92 0x1fd44ab869f0d46)) (q (w 0x158c44d8bf50e7b 0x28742788a4c8ea3 0x21d45fa87f712da 0x158c3a888cb1136) (w 0x1d5c5b747519192 0x121439e86688ebf 0x162c44484f1116a 0x250a39ec563087a))))) (q (q (q (q (w 0x21d4050882f056e 0xbec34282010576 0x21d45558aef10be 0x168c07483150e7a) (w 0x1ef452986a3133e 0x26044b6898b12ae 0x19a43fb87f50ffe 0x232c27888b5090a)) (q (w 0x162c2b188c31112 0x2dfa074c751087a 0x3a446442fb84e2 0x19a42428bf281d3) (w 0x222434f881b1302 0x10f42c58563184e 0x3a074c8c901d2 0x3a221ec2fb0c4e))) (q (q (w 0x121433440e99376 0x14fe29f8c4e8b47 0x1cf65f2832506a1 0x28f407b8b1708e5) (w 0x27445b186931312 0x18345d840f789a2 0x8dc175475184ae 0x1dce0938b4e8ec7)) (q (w 0x1a4a3cbc27505dd 0x3a446647eb947a 0x216615589dc81d3 0x2562437ca790399) (w 0x229646388c30be6 0x27cc04781330ebd 0x19ac4058c61002e 0x16442b188a50cd2)))) (q (q (q (w 0x13c407488c90b1e 0x35c13b86a881d3 0x3a607488cc8b23 0x1aa611a8153033d) (w 0x1d6434682590699 0x113420e85b68ebf 0x249c34b48a5974e 0x1fd44ab8a6891d7)) (q (w 0x248631b85149203 0x269a498c089001d 0xf7c0a845e58bca 0x140c07441518a76) (w 0x24ce19d86ac81d3 0x2ea127c49f049d 0x1f0208cc1190246 0xdc315412387ba))) (q (q (w 0x2d443a547c18072 0x15262a488c28e97 0x17e644f85f9114d 0x25a4d6cc271199) (w 0x17bc46f49b78016 0x17cc46649bb919e 0x277620485ea93a7 0x7aa2a8c551100d)) (q (w 0x274c46341eb8072 0x28c611d819e93a7 0x209251ec05708d9 0x1182159c2a70566) (w 0x24c4714825886a 0x238e2b788468127 0x19ea523c2c91861 0x15a441f42cd859a)))))))) (q (q (q (q (q (q (q (w 0x159c426483f911e 0x179a2b7c83f0ade 0x1aec33a43ff87fe 0x7c602081f0907f) (w 0x14a62fd817f0a51 0x2c620ebc2c703ad 0xfa41e645fb8432 0xfa601d8bc4879b)) (q (w 0x2ada537c4d108d9 0x6545b44a998a7a 0x2ade15d8c1a955f 0x1c0a4f5c53913d5) (w 0x98c63a47038432 0x27e62f089f895a7 0x1fe24ddc5411375 0x98c5c444d389a6))) (q (q (w 0x259e13a896695bf 0x4523a8c5230ea1 0x15dc4c341158d22 0x1d7e2fd875e8d23) (w 0xca049c2730125 0x122c58640338d3a 0x1c0e2fd8702930f 0x2a24ddc6331375)) (q (w 0x45451f40a98ad2 0x1a462458690822b 0xbf2049c0090125 0x1a7461842fd835a) (w 0x1bce2ff86f295df 0x118a578c06708c5 0x267257ac067097e 0x154562499d888a)))) (q (q (q (w 0xcc45cf4055894a 0x2c364cd8682958b 0x29aa553caa71115 0x2c660a28a6b8592) (w 0x1ab259cc2c1181d 0x17b42ec4b3b847a 0x2cfe351869f062a 0x16fa5a2c20713b9)) (q (w 0x4b428b4b4f87be 0x9bc14d412d897e 0x82e10581f296a3 0x26ca2b3c5671041) (w 0x277449b482187be 0x2e6c44449378bd6 0x231c46188b51196 0x27761ee84a49367))) (q (q (w 0x1a1a039c0731449 0xc9c528401f803e 0x24ac14f4b5d86aa 0x24de10c893696c7) (w 0x222a0b7c21502dd 0x2e924a9c9fd12a6 0xb0c55f826f0666 0xf041b28b9c96db)) (q (w 0x26ce4d9889a96eb 0x40c46084bd12a5 0x21242ba888a92a7 0x1d22b7c56f11a2) (w 0xedc04782c50126 0x1d604782c50cf6 0xf0c1e084010899 0x11e42438828876f))))) (q (q (q (q (w 0x220c23e88268783 0x1e041bb43c18782 0x9d44014377804a 0x3c04b8a628803) (w 0x1e0604484768aeb 0x1d8c1774803801e 0x220e2c482cc8ec7 0x95612a818903a9)) (q (w 0x23c1628b63160d 0x1af408a8b9296c7 0x20cc5128830822b 0x1ef428a847d1076) (w 0x30bc45d84bd1022 0x2dd41df85630856 0x1b1c4d988b51136 0xbc41798a5f06a6))) (q (q (w 0xda4118823505d2 0x3c0cc8aa906ca 0x5c43138a3702ae 0xafc583801916a2) (w 0xc8c5b6811504de 0x1d7c12c8b5c86cb 0xc245c98ae90eb2 0x1d7e16486bd037e)) (q (w 0x232c25e8a131199 0x24542df85c10bda 0x1924007853b07be 0x22d401e832503da) (w 0x1d7c44d86498802 0x280245dc5050a02 0x22ec4d94a258552 0x1d7c164872f137e)))) (q (q (q (w 0x1d7c62181148ebf 0x140428286489177 0x227a324c8bb1136 0x215c4a9889d00e6) (w 0x1f943de88451182 0x206c40e881f13ee 0x1ce2b7887d18ee 0xbcc1bcc3791199)) (q (w 0x55c12082e90bda 0x1994192825703d2 0xbb20f4c275007a 0x8e41bc82f31852) (w 0x19921bcc3250bda 0x11da2b7c53f158e 0x15bc17384a516ca 0x1cf42048a428adf))) (q (q (w 0xde4120856f14a2 0x66c55f832504ae 0x25c28088cb03d2 0x1b1c57485050a7e) (w 0x1d7c45d864900e6 0x17e444e407386ca 0x7a61a387628337 0x2144434817b185d)) (q (w 0x2e54341437991aa 0x20344dd87ca8adf 0x1a0c46b885310d6 0x40c1bc84bd0ade) (w 0x15d413a8ba88207 0x19d433d83470596 0xf419281030ac6 0x22d46118c370a7e)))))) (q (q (q (q (q (w 0x1d7c1b28bef1136 0x140403986491176 0x9c2f540738a0a 0x2d144a783658052) (w 0x2aa429d83df1042 0xcac31381af001e 0xcac52e4379807a 0x2ba401e853f84ae)) (q (w 0x140415f83790d8e 0xde65b880730a0a 0x19941d1853d1005 0x14c63845759552) (w 0x154434340538016 0xbcc1a080910bda 0x255c03788cc8123 0x30e42e08683100e))) (q (q (w 0x232c25e80910696 0xe8c0e68477015e 0x340ac8155029e 0x15d4331805304f2) (w 0x291c45a889b15d2 0xf41bc8c3104a6 0x1cc282850116e2 0x145430988e480a7)) (q (w 0x20444ab87bd00de 0x232c25e81c9100e 0x14c1e088b51136 0x2dc445a837900e6) (w 0x2464df8c3080a7 0x30c2029c07300a6 0x1cc0298a470e5e 0xc3c1ff805480a7)))) (q (q (q (w 0xb2451740558d2e 0x1d642fd821306aa 0x18fc5748a7300aa 0x14144d986bd037e) (w 0x1cc048805300e6 0x158c48c87ae80ab 0x1af44a58a6b0cea 0x24602a807300a6)) (q (w 0x11342018029102d 0x3c1c883bf174e 0x24c1958019035e 0x158c02b810300ea) (w 0x178c523872f0cf6 0x226c01e88b5186e 0x1545f78c230122 0x1cc282850100a6))) (q (q (w 0x9845c340538a06 0x1ce130894680ab 0x1d644488e31185 0x1d8a048c2771341) (w 0x13c40294093870a 0x2be032882e80a7 0x40e2ad84270ab9 0x53e2ae877f0ab1)) (q (w 0x556462824d1199 0x6be2c1818b0ab9 0x25d20dfc6bd1725 0x93608a81cd8d7a) (w 0xb240c58253039d 0xde61ce83d884ef 0x156a1c2c23f0c59 0xe760a7892b1282))))) (q (q (q (q (w 0x1d6449281e305dd 0x24fa0f1c27509aa 0x1f0a1d1c3dd0c36 0x28dc0cb43bf8596) (w 0x8d411c855a87b3 0x8cc118855a87ff 0x248c10582f0884f 0x113656e814e8417)) (q (w 0x128c1ef89370125 0x1d2430e81ed0b7e 0x109421485588127 0x1544005844c8aa3) (w 0xffc04845758af6 0xe742ba800f007a 0x23122bac57b0aa2 0x24422645f99516))) (q (q (w 0x15441ce803d07fe 0x113c205444d80a6 0x7541d9838309e2 0x2f942f1816f0592) (w 0xbc4174849f0946 0x3413a84170322 0xffc213814f089a 0x14c2a8839d007a)) (q (w 0x128c1e9825e82df 0x2b7419281c706d6 0x6460058379007a 0xbcc0c0c1810c8d) (w 0x35c280803d0ec6 0x232c0c88923001e 0x16042c184f1119a 0x5bc2f18057186e)))) (q (q (q (w 0x5be0298c3f00a6 0x78c21287d70aa1 0xc9424f803d0a0e 0x5bc12681bf0646) (w 0x24c01e416f80a6 0xf645f041918aa2 0xf45b880930b06 0x5bc5b881910126)) (q (w 0xe8c01e419180a6 0x2dc402980930322 0x1a7a049c50502de 0x15d4049416f942a) (w 0x272401e419180a6 0x15ec2a8819103c7 0x82a049c0530126 0x14140494191806e))) (q (q (w 0x8e4048800e8127 0x8d4048420b8a0e 0x82c01e855f001e 0x24ac1c2855e8123) (w 0x7a433d40918122 0x3c5b480d70cea 0x14dc33185010122 0x14c04985350a72)) (q (w 0x23340c088ca8123 0x1d8c12682f3186e 0x2ab406b803d064a 0x2442c185810a02) (w 0x14c04985350cc6 0x2cc00c409189e2 0xe645ba84770cf6 0x35e36386748167))))))) (q (q (q (q (q (q (w 0x2460298a330121 0x24406a81270321 0x24c29b85390a6a 0x24e281809180a6) (w 0x29ba0c0c61d085d 0x2cbc02b41e98e0a 0x93630f83388417 0x1b6007806d08e1)) (q (w 0x9d623681a50b69 0x2c00682791551 0xce6331836a84f3 0x93a1bccadf10e9) (w 0x9c4610438384de 0xe8e0c5855e870b 0x86a1d9c1331459 0x6f612c834b037a))) (q (q (w 0x230a10dc5711111 0x15ac44443d38bde 0xffe21589f087b3 0x102e21c85ef0c79) (w 0xdaa20bc6b109c9 0xfb428a442f8726 0x5c12a43ed87e6 0x8d417442558582)) (q (w 0x113e4eb882e889b 0xd42251c4410079 0x3cc450457594a2 0xe8e2c283a281e7) (w 0x2322309c3d91185 0x187e463821b8436 0x231c31ec95d108d 0x14e40c381028c7f)))) (q (q (q (w 0x191e06482d88207 0x75a324cb730f55 0x54c0cb414b8296 0x6b42a182fc8e0b) (w 0xbf6154801e835b 0x1ea22a1c6171265 0x31841c547598b9a 0x1d8e28188cc8ebf)) (q (w 0x19ac2fcc5f90fe9 0x1f2e3b38bf08f53 0x7521dac3b51195 0x200e0c587d784a6) (w 0x13a240bc1371529 0x52c0ea48218812 0x75a0a5c2c7002e 0x9741638c170daa))) (q (q (w 0x4640de46d5802e 0x1b5410b8209042a 0x305c0eb803d0266 0x5c163880304ba) (w 0x5760aa815c8233 0x17440dec5310f55 0x14bc2e8420984ca 0x1a4c18584de842b)) (q (w 0x120441642178d2a 0x251236ac3c1110e 0x177426f4845831a 0x21ec23b45dd8d2e) (w 0x3044025800b10a3 0x1ae433a404b88e2 0x2c271838090a7 0x4945e7809708de))))) (q (q (q (q (w 0xb0c02580c3012f 0x19d433c87390b06 0x4944e7473994d6 0x21a60928bce90af) (w 0x11da435c925166d 0x1af439c4097812e 0x2c57c8aca8e73 0x11bc23884050702)) (q (w 0x269401c8bce90f7 0x109c4de487d8186 0x221e42d88ca884f 0x22aa450c02709d9) (w 0x230646688bb8a06 0xfd420782090da1 0x1eaa104c95f08c2 0x1f6c13d8209042a))) (q (q (w 0x3b41fa86f1004a 0x224c34184610406 0x964b6895f08a2 0x29aa076c9710cd5) (w 0x1a2c50242098d92 0x17cc4ac88f0842b 0x2df4046893a8d17 0x2f342ae46d19292)) (q (w 0x6c60d8814e8abb 0x1f6e23a8125029d 0x23404481e3001d 0x1b5c29687aa91ab) (w 0x11c4202846e91c7 0x24663b08b4e91e3 0xdae236849d06d5 0x2d224ec6c1153d)))) (q (q (q (w 0x177205ac0710272 0x162c48f4139924e 0x162c1e145dd84ba 0x11444b049258892) (w 0x4e410b49338952 0xabc0bd8b908273 0xfb61f68460842f 0x131626285c90d05)) (q (w 0x24de2e582ff0d09 0x1ad44a9cac51495 0x255c3be87c492bb 0xede56483b68f8b) (w 0x11b4237840711d9 0x2686203846c92c3 0x5124bcc2c712f1 0x1a8a4d2c57b0b06))) (q (q (w 0x2522116c69f045a 0x24bc10b49b3811a 0x5c49242179606 0x1b5c1e5849a924b) (w 0x2aaa136c26b04da 0x14d4122449b8f46 0x1b0c4b2834e848b 0x228c25988b0869f)) (q (w 0x6342bf82448f47 0x2f9419383509163 0x194c1fc85b6864f 0xfe630385350bae) (w 0x73e2bf825d039d 0x26ee40582b10cd9 0x2b742b081271255 0x272630f8668937b)))))) (q (q (q (q (q (w 0x20ca0a7c551029d 0x6c22a8c83b0be2 0x14dc1cf89f189ee 0xe4c1bd83bc93ef) (w 0x28562958b10877b 0x28b6256853314e9 0x225a3cbc1ef0f2d 0x11845aa806300ba)) (q (w 0x176228848110b6 0x18e5df899b10b5 0x26aa44bc2611449 0x28fc35e81150bb6) (w 0xb24cdc309037e 0x289617584cd01f2 0x1bec4fe8aa71061 0x206c40f87a10f7a))) (q (q (w 0x22b446b88d10d46 0x23742734a43916e 0x1bea523c82f0126 0xc541948c330f42) (w 0x28fc20483091356 0x291c04984e70d7a 0x2212523c8b51136 0x20743f285670e5e)) (q (w 0x22a445785f30d46 0x9745218a471166 0xca407f83550486 0x26ac4ba84e9062a) (w 0xc2451f86bd0812 0x139c253889b0592 0x188452544e78126 0x142c5f38a4089d3)))) (q (q (q (w 0x22164fe88888c43 0x22a6463881f0f7a 0x22244618afb118d 0x26ae4798bf8915f) (w 0xbaa1d3c333074d 0x186c5514a43931e 0x16e421185bc948f 0x9a438b8ace94a3)) (q (w 0x188e160862284d3 0x29645fc8c01172d 0xb3238bc18d0afe 0x13f427f4a5d8b06) (w 0x142c5d08a4089fb 0x1a5c410869489ff 0x290636186989043 0x29ce28b8ac30a29))) (q (q (w 0x30622acc55d0ab1 0xc3c5da455d84ae 0x17ec5124a9589be 0xd243274a258812) (w 0xdc29f43498ca6 0x2a7e35a8b7a8a7f 0x16041cc84290361 0x8f411886509547)) (q (w 0xbac0ac81f2954f 0x23320acc0f915aa 0xdc3184ac392d2 0x114444d40398072) (w 0x1fac20a4ac59156 0x14a20ac9d109b6 0x214c2bd86b901ee 0x2b3c49789e081ef))))) (q (q (q (q (w 0x91c43a88c5062e 0x1bec44d47eb861a 0x2c0c4628b1f09ca 0x1d943b4895f0f9a) (w 0x22d407b88ab0d72 0x211c0bd82a70fd6 0x158c2bd88c30b12 0x45443a40f790a6)) (q (w 0x3dc1448315062e 0x162442382a702f6 0x2b0c429857b1186 0x11c207bcb7310be) (w 0x11dc04b8125179e 0x22c1968ae4812f 0x1ae44a54289807a 0x292c28340f781ee))) (q (q (w 0x1ae60c389448a0f 0x20c445686ef116d 0x1bec22884348ddf 0x1da64d6869e886b) (w 0x13223f5cb1b105d 0x8ec0ce44c9862e 0x7a60f480928477 0x134407a84d1037d)) (q (w 0xe7c4bf40f594de 0x22b60488c3090a7 0x1af44ba84f11861 0x3d402985030122) (w 0x22de161880081eb 0x8cc00d82c903a9 0x40c0c3855b0c5a 0xe6428180530b06)))) (q (q (q (w 0x14c556800f127a 0x214c0d785068207 0x34556858315ba 0x25d2081c0530206) (w 0x34c01e41878d92 0x253c397801b1006 0x9c10383e300ee 0x24407a816d0056)) (q (w 0x2402985830a06 0x307a03bc2c90016 0x61c280807704ee 0x1de08180530b06) (w 0xf9c4e5820f02d9 0xb0c39783850036 0x26fc03b40918b06 0x34e551899680ef))) (q (q (w 0x1de03b8a5d00a5 0x157a081c2c91001 0x1bcc34f41879276 0x81e2608248835f) (w 0x19ea13bc0f51195 0x29a446843858592 0x233c44485b113ca 0x102c44a43e3986e)) (q (w 0xf8c46f88e511ae 0x203c40387e512ae 0x9dc23684a70d06 0x3d414888b5186e) (w 0x158c2c680570a06 0x1dc07a85e3070a 0xdfc47640778206 0x2f6c236846f162e))))))))) (q (q (q (q (q (q (q (q (w 0xa4603b859284ef 0xe72059c0b301a5 0x11d40c940d3824e 0x9cc4de43e395ba) (w 0x49c5b1894104e2 0xf8a138c8f70742 0x198c5b142738c4e 0xe84139812704e2)) (q (w 0x1e02138c2c511ee 0x178a139caad0a9e 0xdac0e380571232 0x30fc5158add16de) (w 0x9cc4b185050b22 0x2ab20e3c2cb0cf6 0x2b442db40898112 0x12b450942738fda))) (q (q (w 0x6960d28272858b 0x9ce32f847b08c5 0x252a1b5cab911b5 0x1b5444c43e38d6a) (w 0x2c8c41643c18782 0x5c47c43e7904e 0x2600480da8817 0x3a005c00b01b5)) (q (w 0x134007403f807e 0x1ae035800e809b 0x3d2007c0cd001d 0x30343df40cd96e2) (w 0xe9e13783a681b7 0x642096c47d0259 0x15b410b419181a2 0xa4614880e8842f)))) (q (q (q (w 0xca10ac4bd0429 0x199c4e445918cce 0x8ec59d819c8c4f 0x8ee0928760833b) (w 0x18b629b853918c5 0x197e133805f0505 0x964af802510b5 0xd4236ac10d0a2d)) (q (w 0x4ec21487731272 0x177432c89890de7 0x196612e84490b16 0x1e0619782bb0699) (w 0x200609e82bd06a5 0x27fa401c1a90185 0xdaa44ac92d0cba 0x40c00c436b8a6a))) (q (q (w 0x2bac1cc86c9076e 0x236e35d8aea876f 0x237e09e86cb12f1 0xaac1808a8501d9) (w 0x25bc33b48e584c2 0x43409848ed8cd2 0x246661584fc91f3 0x2e028811d0015)) (q (w 0x2e005811d0011 0x1adc307841b0c9d 0x211c156882e823b 0x24e662f885e855b) (w 0xae44648c37055a 0x2ba2156c847105e 0x211c15a88c90d8e 0x2472156c2ad186e))))) (q (q (q (q (w 0x231249ec8c50b96 0xe7c3df49418bfa 0x251604789ab17f2 0x23561cf83a111a9) (w 0x253e52e8c611191 0x11dc0468089029d 0x112c015816c8113 0x2cac32981cf0d96)) (q (w 0x170429c85530aaa 0x23541d0825d058e 0x21c42bf80890732 0x12b44b8866c82db) (w 0xbcc45a88ab090a 0xf41d984fb0a0a 0x9740b68b1501a6 0x2241cc88890742))) (q (q (w 0x34e41788710afe 0x20bc06982cd1191 0x5b6160894481a7 0x20bc0b6894f01a5) (w 0x5b613581bc81a7 0xe8404a81e30351 0x95c32841bd873e 0x13ec135c93b007a)) (q (w 0x6a2166c6cb09ee 0x21c2225c93b10a6 0x9aa166c5c1059a 0x154e365893b121e) (w 0x232443886c70cf1 0x96259802491ab 0x199c46482cb11a9 0x158c57b8bde91ab)))) (q (q (q (w 0x1d143908aec921f 0x4423188750f4a 0xab442380650c02 0x1f744448211137e) (w 0x23544178871057e 0x14c45584b3158a 0x11ba390c89b0d02 0x1e43d347a589b2)) (q (w 0x12c2b180c31606 0x2dcc0bd867517a6 0x217c46186c7118a 0x26fc42382ad0366) (w 0x13e446688d510e2 0x1c8639087a78d02 0x26fc22480190e35 0x216c233821106da))) (q (q (w 0x1c845b987090f3a 0x22ac56284b300ca 0x20bc3d3889b00a6 0xdb64388c2311aa) (w 0x21c41b6857b0599 0xab45ef80ec86db 0x2fbc43844678d02 0x1c6e4df88708e13)) (q (w 0x21c2390c5030069 0x235441740d781ae 0x1c6c15684790c02 0x35c2c388890d02) (w 0x2c4c0b1460190e2 0x1fa43b2806100b6 0x17240bd81b70e7e 0x217c03c88c51186)))))) (q (q (q (q (q (w 0x158c0258c5f0186 0x121c42380110af6 0x21c406b85871112 0x1a0438d82ad04c6) (w 0x1c8445540618132 0x18638d851100c2 0x18441785c50069 0x22aa030c71b0a22)) (q (w 0x18444d80530c02 0x18643880d70af6 0x35e3288a9b0c61 0x8b428b810d1279) (w 0x26044ab87bd14a6 0x121433487f50ffe 0x162c45a8889095a 0x17043298c350ac6))) (q (q (w 0x28a2243c87104ba 0x2542254517890a 0x15f41cc89e91292 0x11da225c88910e2) (w 0x9bc19a82a30aae 0x13ec45a806110ea 0xcd6438893b012a 0x28a22abc5051155)) (q (w 0x17b460388470aee 0x24ec04a860f119a 0xcd4464848510e2 0x23cc42346018896) (w 0xe7c28b85630aee 0x17b422586010f7e 0x183c46683351192 0x34c423433590e2)))) (q (q (q (w 0xcd427d88b481a7 0x24f219ac8711276 0x4ac1fb8517845a 0xbcc45a88cd01da) (w 0xd4c1a586cb0d6e 0x29c121812901ce 0x255c38f81b9014a 0x1ff43fa87ff0dc6)) (q (w 0x44206848b0cde 0xa4c14c803d1192 0x15ec42382ad02e2 0x264c2b084ab0ac6) (w 0x6a4417853710a6 0x11dc03c8095011e 0x27ac22588710d02 0x250449e412b866a))) (q (q (w 0xa66255835e8527 0x21d219ac48512f9 0x112c19a88c900c2 0x122c2b180d2866b) (w 0x2604336866b02c2 0x20ac46486a31036 0xa7c1528335116a 0x1efc225887108ea)) (q (w 0xccc0ca8315073e 0x2eec095833b119a 0x582069c12b0742 0xa74152819592f6) (w 0xa8c0c688470896 0xe7c3df80d3012a 0x21d219ac8c90256 0x13ec45a8061146e))))) (q (q (q (q (w 0xa8c2aa833500c3 0xe7c3df80d3012a 0x39c49e43358256 0x23240ca884681cf) (w 0x6f4152857b0afe 0xcd455782a30536 0xe7c3df844b10e2 0x39a19ac0d30256)) (q (w 0x29c08983f1131a 0x1e2c4ab871f075a 0x1a443fe87f50ffe 0x211c245801102c2) (w 0x15ec2bf882f1192 0x6f404782a50ac6 0xa8c14d821d00f2 0x112c4388aaf007a))) (q (q (w 0xe7c3df83a10712 0x29e19a80d30256 0x184019819110e9 0x211c2aa8193066a) (w 0x29c04a82a3031a 0x4ac1cf87bf01a6 0x18419e88cc80c3 0x29e2e488c480c3)) (q (w 0x20bc43c813d0e79 0x2aac1c589870bfa 0x255c3fe878b04ae 0x21c4365866b0fea) (w 0x2224423806110be 0x15fc15685630afa 0x170461d84470d02 0x239449e40d390e2)))) (q (q (q (w 0x18442f80a701a6 0x19ac3fb898b043a 0x21c42bf82ad0ac6 0x25041c540d38d02) (w 0x39c529893c81cf 0x29c06988b5090a 0x260410e857d1112 0x15fc15685630cd6)) (q (w 0x255c544868110e2 0x18442f866b0fea 0x1a042bf82ad0ac6 0x2bfc33540d390e2) (w 0x13e445a8485095a 0x140c61588ab0856 0x15fc15685630b82 0x21c42be88890d02))) (q (q (w 0x39c06988cc81cf 0x29c544851681a7 0x39c28588cc81cf 0x2604030885f14a6) (w 0x121420687f512ae 0xab42be88890cd6 0x1a042b188710afe 0x2312089c4f7116a)) (q (w 0x4ae18e86a10bfe 0xd74208859b15ad 0x3b40718499092e 0xe2c14981918972) (w 0x1fdc3cd80a7045a 0xab433587f512ae 0x22ac2b188710afe 0x44c01e81090d02))))))) (q (q (q (q (q (q (w 0x1434466419381a6 0x34c089803d0326 0x17f4472891c81a7 0x1a8c18f88c50b96) (w 0x1fdc4c580a70716 0x34c28188cd0256 0xab433587f512ae 0x217c2b188710afe)) (q (w 0x78a069c68100c2 0x214c62a85391362 0x100c25241139276 0x2f941a48445034e) (w 0x214c089892305d6 0x21c406985531276 0x194a089cc430b82 0x24ec12e83a30946))) (q (q (w 0xab43e58ace8257 0xe642af81710256 0x217c46683171276 0x140c08988750d02) (w 0x1842e0887101a6 0x211c15681948257 0x18442f8875062e 0x18463541938d02)) (q (w 0x26ea0cac503119a 0x206c4c0866d129e 0x22242428193032a 0x140c46681130256) (w 0x34c2a988b500c2 0x9aa089c5c110e2 0x222208ec6b7023a 0x1224242882f126a)))) (q (q (q (w 0xaac336412b90e2 0x2e3c3dd89810327 0x217c12b86530856 0x4ac08988ab00c2) (w 0x17040698553116a 0x121a0cac8711276 0x157c29c81970836 0x18405383a11362)) (q (w 0x47446681131156 0x21c449d85c101a6 0x44e0ca803d081a 0x1ef45298b5b01cd) (w 0x1fd43ff898112ae 0x18442f8193095a 0xdc55f40e78256 0x44c0738556823b))) (q (q (w 0x10ac57f866c81cf 0x2cac32784ad055a 0x233428186b71156 0x1704340812b01ce) (w 0x22d2073c0d310e2 0x39e06980e7059a 0x19b2069c0d30599 0x17b44ac806118c2)) (q (w 0x21c4073860f119a 0x20bc4d9888880c3 0x22d40308489090a 0x21c2030c11301a6) (w 0x18603088c91466 0x34e130897700a9 0x185c22485950ca1 0x9ec3c440e79856))))) (q (q (q (q (w 0x22ac449845110b6 0x1fdc4b6895f1846 0x11fc03086130cd2 0xab40c841139112) (w 0x44420885dd127a 0x8b42b984950bda 0x255c3be869f0d46 0x12cc05388710d02)) (q (w 0x25ac156412b88a2 0x224c33582f3054a 0x233409588070fea 0x22ac08984491232) (w 0x1b2c2e0868109e2 0x18c2089c13d10e2 0x2cac20e823f0d56 0x158c5ef890f12f2))) (q (q (w 0x1842e081130323 0x44e09e88710d96 0x206c4c082ab0cd5 0xc540d186a310be) (w 0x64412e897905be 0x21c403086cb027a 0x2d20c9c8cd0b82 0x95c016803d024a)) (q (w 0x165400e865104b6 0x1b2c22384490886 0x14940ba8bca816b 0xab41c585ed016a) (w 0x199c34088cd0326 0x4f40c881131136 0x170443880610d96 0xcc44bc80e6816b)))) (q (q (q (w 0x170405a84fd04ae 0x21c4365866700c2 0xc5c4bd40b5827a 0x222443a86130fce) (w 0x21c4223844917ca 0x2d441788cd00c2 0x44e03088c281cf 0x2eda0c8c4b91519)) (q (w 0x17b41c541938892 0x1b2c2e08651032b 0x24720dec8cd10e2 0xb401e80dd0212) (w 0x37610084470886 0x5e406e81950c9d 0x96c12b8abd0372 0x442ca81bd0486))) (q (q (w 0x199c05385c1074a 0x2d441788710d96 0x255c4cf86e3108e 0x1ff446681130fea) (w 0x2f7c34082ad0cd6 0x9740c940dd80c2 0x39c42f41798d96 0xd441a982a50576)) (q (w 0x1b2c2e08c350a42 0x1a7c2f680dd10e2 0x255c46686a3062a 0xf6433487f509f2) (w 0x2d4417848b0226 0x13e406e825d1112 0x171a06ec8711112 0x2f2c2928c7d0276)))))) (q (q (q (q (q (w 0x3a4455812b1136 0x30d4327817504ae 0x199c466869f0bda 0x1fd44ab80b50032) (w 0x1a040bc82ad0cd6 0x1b2c06e8449121e 0x24642e0887100c2 0x21c42e080dd0892)) (q (w 0x17046158a4a816b 0x3ac1a840dd90e2 0x119c33582f30ffe 0x19442b1858b055a) (w 0x291452582570c2e 0x170406e842b0836 0x12b443886b700c2 0x22d434085031156))) (q (q (w 0x29a446240dd816a 0x233408987f512ae 0x2b2453840e781ba 0x217c074c9f304aa) (w 0x162c41780170556 0x19ac33482ad0912 0x2d445a887101ce 0x5c07440e78d02)) (q (w 0x2d4438880b01d3 0x39c0308bdf0ac6 0x3ac074844e81d7 0x39c5ef856310e2) (w 0xdec11240eb80c2 0x1ba405c412b8722 0xbb4095805102eb 0x2f644a3831710ea)))) (q (q (q (w 0x24ac3bf818f02e2 0x29e45b981d51136 0xb1c5ac803b006e 0x31840a581d7002e) (w 0x22d4075885f1376 0x9742b188cd016a 0x39c4d6887117be 0x231448080dd00c2)) (q (w 0xde08980dd119a 0x1fd44ab8a690225 0x14646284850cd2 0x193c32a825d0b29) (w 0x22ac25685150856 0x21c42e085030d6e 0x1ffc3de866700c2 0x22d444484850cd2))) (q (q (w 0x44c01b83d9016a 0x222402888cc81bb 0xdc1ec80b5116a 0x185406e40378226) (w 0x232201bc871006e 0x1faa028c03706da 0x231446a8a69102a 0x12cc0898051116a)) (q (w 0x18402988ab08a2 0x14644d80371192 0x144466896910e1 0x2322028c0371192) (w 0x58a05ac0370e12 0x1eac50a8a8708b2 0x1cfc0db87651316 0x15c06188ab00f2))))) (q (q (q (q (w 0x2ba4417804b0022 0x217c0bd82610cea 0x252c42382ad00ea 0x308c05385c1137e) (w 0x21c4363811300c2 0x1a0401b88c900a2 0x292a01bc0b51112 0x21a406140519492)) (q (w 0x6a2030c46f08da 0x14d451b40a78a6e 0x176259805c816b 0x11c206ec4b90de9) (w 0x39e5e789b70702 0x13a075c47709f6 0x153c1cf804f971a 0x19d4060804b0fe6))) (q (q (w 0xa42a7804e8227 0x44c1b0814710fa 0x76c0d986750182 0x2f3c3d2404f8cea) (w 0x11dc27d81b301d6 0x13e36480c1009e 0x942075c92f1259 0x17d41c54113895a)) (q (w 0x1a400081f0831f 0x6563e8869e8327 0xd6a0dbc57713bd 0x6f604784fb0eae) (w 0x75e23b84fb136d 0x200a09cc6bb0271 0x5520f1c36b10ce 0x16041e941f18a06)))) (q (q (q (w 0x231210ec8c7118a 0x89646388c30bde 0x287c40887bd1639 0x22ac27c88b5095a) (w 0x17144174251918e 0x874444815504a2 0x7c60f888c51196 0x8940f88b0902a9)) (q (w 0x19d435a815483e3 0xb2c33d41f183e2 0x16f421183e0843b 0x1b2401a42258b72) (w 0x47e08f800884a3 0x11ba12ac135064d 0x494073426b8dd2 0x28cc02540e788ee))) (q (q (w 0x21d417c801e8527 0xa8e3c38b488537 0x892156c0ad0185 0x1a4a166c00d0a7a) (w 0x15c42d142df91d6 0x19a43f18642864f 0xcee4b68676866b 0x11c2139c27b04e5)) (q (w 0x139213dc37b16ee 0x15fc59543498d86 0x25b417c889286b7 0xed450e435d9136) (w 0xd761ae88aa86d7 0xa9416580af0501 0x19f21b6c2f904c6 0x262c1b689a50d92)))))))) (q (q (q (q (q (q (q (w 0xd7644d835d00a6 0xd7444d88131169 0xe14009435d92da 0x5fc0ee436d934a) (w 0x14243b3828f02fa 0x295c18b881b008a 0xbe4168885f01f6 0x2fb40f1846c808b)) (q (w 0x4c3918747008a 0x2a040d581d902a2 0x230c46388bf13a6 0x17041ae876f1156) (w 0x130c4aa84a70fde 0x25b417c869d0d0e 0x322022c8b506da 0x15c4a840fb805e))) (q (q (w 0xc5c02c885f08e6 0x151c10087b3050a 0xdc2cc88ab0d8e 0xd743b7898b04c6) (w 0x2a3c4aa80450c66 0x129c3f783f70b82 0x22d44b682f90d0e 0x20f41548822808b)) (q (w 0x504367417d8566 0x16c50a850903ee 0x208c4248843062e 0xa044a1876f107a) (w 0x262c17c826302fa 0x2fbc0ed80e680b7 0x1b140d98ae90f92 0x38402c816307ca)))) (q (q (q (w 0x2ba40be82810082 0x262c0d989bf0d8a 0x76650a88c282ff 0x76442f817f14ad) (w 0x1640b9805b1156 0x2ba40be89430502 0xbe413181b3137e 0x20ac362876f1316)) (q (w 0x51202dc04506ba 0x1b2402d86790592 0x16e4668045808a 0xdaa0b9c0450ec5) (w 0x5cc4b6868109f2 0x22cc44988a682ff 0x1144b682f902fe 0x1cd4051404582e6))) (q (q (w 0x13e4402417f8402 0x16e02d896d02e6 0x124c22b814115a5 0x13e4281836e83b3) (w 0x77602d88c883b7 0x3120f1c17f0f55 0x98c16b8ad3044e 0x7640f140c585f2)) (q (w 0x1fbc1fb876f04c6 0x25b417c86870972 0xa1415b819283b3 0x1d3401181d91476) (w 0x1b6c37c86f50e22 0x224c25c87a3114e 0x1dbc4c58263091e 0x1fbc1fb81ab1502))))) (q (q (q (q (w 0x16c0ed86330d0e 0xc20f1c96d05f2 0x3ee28489a901f6 0xc6418d80310c8d) (w 0x296448388d68063 0x22cc63381510f7e 0x3ec18a80310b86 0x64c22f805f0f56)) (q (w 0x1bd439487110e9a 0x3bc42386db0df2 0xa1415282b5056e 0x262c13182d11476) (w 0x17040d58a810ede 0x1a1c25387ef07ee 0xbe40ed86810c66 0x44407d415192da))) (q (q (w 0x117c02f87ab0192 0x1a1c3f7876f04c6 0x3ee4b6867705f2 0x40fbc1410dfd) (w 0x3ec14082b502ca 0x1c8c3a38737018a 0x98c33b81ad0df2 0x6ac540876f1316)) (q (w 0x1fbc17c868707ee 0x7da113c15112da 0x1eac0b280c5008e 0x5fc39487370e9a) (w 0x1dbc13186db0df2 0x1a1c1fb81ab1502 0x11e4b687ef05f2 0x2b4c06281410e95)))) (q (q (q (w 0x8c0fbc04701ca 0x1dbc0a88227114e 0x6ac17c8a810d0e 0x78c4b681db0c66) (w 0x1eac01882d6844f 0xa1422f805f01f6 0x262c1318023008e 0xbe434387ef0ede)) (q (w 0x1c8c33b88e903c6 0x18cc45181ad0e8e 0x25b402d822703b6 0x2a043b781f6808f) (w 0x25b417c86870356 0xdca07dc1dd02a2 0xad401a84550a22 0x262c0ee80fb0342))) (q (q (w 0x1a1c3f783f70356 0x11744b682f903b6 0x8c46640fb808e 0x1cdc13187ab0146) (w 0x1be43a680c50926 0x1a1c3f783f70972 0x76c3198a810356 0x3ec3b7896d05f2)) (q (w 0x31615b88c88147 0x1be4388874d0326 0x28c51d82850db6 0x11c22e80fb0972) (w 0x1a1c54081ab07ee 0x25b417c82630fde 0x11e02d876f1316 0x224c03440a3918e)))))) (q (q (q (q (q (w 0x1ca4388874d0062 0x14b429586d9000e 0x22c416c88c30082 0x31840fc87b3108e) (w 0x23244668547056a 0x11c0ed805b0ede 0x3bc1fb80a31476 0x262c17c82850d0e)) (q (w 0x25b43f780370b32 0x16c06282630f56 0x1e4c582f91476 0xb6418d84930191) (w 0x1b6c0fc87b3119a 0x98c38587110e46 0x1fbc1fb81db0ede 0xc64b682f90d0e))) (q (q (w 0x10c01880c500d1 0x28ec02d800708be 0xa144b6868701de 0x1e4c5826305f2) (w 0xac2018c6cb1001 0x211c155885d11be 0x167c28440c5856a 0x1dbc13187ab0066)) (q (w 0xce4b687ef00b6 0x37202dc49306e5 0xbe434383f703b2 0x1c4b687ef0402) (w 0xcc22f805a81bb 0x26a414084550a8e 0x262c1318591056a 0x1a1c1fb80470ede)))) (q (q (q (w 0x25b43f7820105f2 0x2a1c2a34033800e 0x11c4c58263056e 0x1a1c1fb80070402) (w 0x20bc4b687ef05f2 0x1fbc01b859903ba 0x2c941b9404792da 0x14244d481410926)) (q (w 0x1eac4238979062a 0x1b2c09e803302fe 0x11c3b782630a22 0xfdc10086f10146) (w 0x25b43f782f90d0e 0xfdc39d405b800e 0x1fbc10082f90d0e 0x322077c00712da))) (q (q (w 0x50416a82d90636 0x68406e80ef0002 0x1b6c394805b0026 0x1c100876f04c6) (w 0x1fbc17c868707ee 0xc445a400792da 0x211c18a825d018a 0x39422a803305ae)) (q (w 0x1a1c05180070986 0x262c4b682f904c6 0x1e0ee80470ede 0x2332009caaf0ab5) (w 0x6da003c1db000e 0xb2018c48b10ee 0x14d43a1403384b2 0x1c15a83ae808f))))) (q (q (q (q (w 0x158411d847680b7 0x1272051c535073e 0x70400540c592ca 0x3761cf81d68193) (w 0x26d2072c37b08d9 0x2f8a077c0650902 0x43c5ea40fb84de 0x3c016410f811e)) (q (w 0x5fe16387f082a3 0x5e432c85df12c9 0x5fe12e817e8327 0x1b20d6c4d905a5) (w 0xc2424e41b78a72 0x76620f81688383 0x23220edc58b1655 0xf5401641dd81ee))) (q (q (w 0x7bc0f380d10196 0x23dc5b3810e8197 0x43e2a18a4a81a3 0x78e3568c391495) (w 0x7de2c083bf076d 0x2262c283990111 0x29a0fcc3990785 0xaec42289ab13d2)) (q (w 0x2792053c3990b0a 0x4f457342278ae2 0x12a423d879e8477 0x2acc23b428588a2) (w 0xa3e36883990f62 0x2da158c00b08ed 0x2eca159c133011a 0x232a15ac5370a72)))) (q (q (q (w 0x225216ac8c701ee 0x2c7216bc7c7121a 0x1a0a16cc5f3132a 0x3c41b94319806e) (w 0xaec0d1870681e3 0x1214370403b8076 0x138c4b2431b9416 0x10ba1aec94d0d2a)) (q (w 0x1fe4485436b8a6e 0x138c237436d8d1a 0xac450436f967a 0xe863a0850e86e7) (w 0x39a054c0eb0151 0x30a075c405028e 0x49c5d740c3824a 0x15f430887da824b))) (q (q (w 0x29020a3cb7d1292 0xce449143ad92ca 0xebe2fa89028673 0x1d1419180c9070d) (w 0x95401e40c9857e 0x95661a8443088e 0xed634a8a551041 0xede1bf843f0789)) (q (w 0x74e0e9820f03a9 0x74c0c2808702e9 0xedc016841906f6 0x102a0bac0170582) (w 0x6243eb408b8116 0x5c1608175007a 0xe5c22083c282eb 0x1aa430685b8830b))))))) (q (q (q (w 0x21c14f4189833e 0xb1c40b40878582 0x13440f282cc833f 0x2ffa0e9c4e3149e) (w 0x53a0eac0db031a 0x25920a7c3990a0a 0x134c2da867f07ae 0x1c40cf41e589a2)) (q (w 0x105c1a48034833f 0x1ba41c88aa4841f 0x2e41bd8930853f 0x74c452829f08e2) (w 0x260c4b2429f89c6 0x24c405c42cd8cfe 0xa7c29d80b98dd2 0x67c48582cd03a6))) (q (w 0xd2410782c7002e 0x1b2107c2d103ca 0x14ec29e86e906de 0x78455a803c80db) (w 0x1e1844a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1801489334609272867),(3,27985420347),(4,981874339568910491),(5,119857237680279),(7,873801142919995547),(9,71939646596776409219653790),(10,5679728347962235014382404159848468),(15,4612100382582213328916),(17,131949918642217),(18,15385147569005946142805),(24,36573843326437971049390105),(25,112162065686684),(26,139653010489403),(27,15704498285),(28,1144045712696983711),(29,846777347005030560),(31,13020446739),(34,1878137948039258171),(35,132506923622601),(36,15827716289542089785363),(37,1035945025706950808),(38,106663500800149),(39,136904298897608),(40,140204444623035),(41,136904634491092),(42,1387155418501275673),(43,129758010237125),(45,563016480854597673),(46,841837009003611811611706408985),(48,8486493182935826874520),(49,4612172457220829257748),(53,873787398689071253),(54,9335110972018330763417),(55,14094393462680987287679),(57,4685968424769855873062),(58,126457260343401),(59,1121528264315855017),(63,93696436745360302324047897),(67,58639654561374146215035033),(68,127007083274393),(69,7416415369282519818393),(72,1121523313090568344),(73,136903896236219),(75,9335011877982114857112),(79,15168004259),(80,8117526763618786795673),(81,129208120008870),(83,127007083389097),(84,279806791444479166608707043369),(87,10201243669),(89,9187523510828728393896),(90,129208119943351),(92,7859186774893921509512),(96,16711950489),(97,126457260581023),(98,139104396075212),(100,9445854481905891106999),(101,8670884048183659585691),(102,16980582619),(104,110513200898201),(105,3615944689499402330137),(107,5192925804921273150664215358734510),(108,9187527991886756577440),(109,1040442027123564713),(110,1040455222068428952),(111,1932097572630560800),(114,120960574890179),(115,7859231819688704393368),(116,8892375589154754732185),(117,70428083412809414063079576),(118,4612231011163078885432),(119,10330559527380601536537),(120,29017651170518961222033452),(121,8855446078258770772049),(122,139104932937947),(123,16980582641),(125,102816686727334),(126,1008910231185637528),(129,16711999657),(133,206716306989081),(134,210015244001311),(135,140754603090103),(137,1711436584387829805),(138,1139547607674609832),(139,1153024870512320663),(140,72846340961476386118508697),(142,1794207),(143,981889733067243675),(144,1153025970023932053),(145,8781708649257691111597),(146,13356228775),(149,8560248627435868070041),(150,1585320400852852761),(156,1139547610694820027),(161,544982288182951961),(162,131952670662715),(163,132506655146185),(164,12819292313),(165,574473698879455158262861996185),(166,71335294344902343807885467),(167,1044962122311360713),(168,7527145383217088184475),(170,139654084771951),(172,579422738547701204470283468957),(174,14094456518576549871798),(176,1693419985244192809),(177,2804202359321729925138),(179,71335294173751263377039523),(180,76171182144862937689981130),(182,1878059873988960291),(183,572025879535517756),(185,1878137948509020219),(186,574468560944726295839132319897),(188,1085497267669508265),(190,100066833662009),(191,1085478022457639065),(192,8671014676765800259753),(194,8892375605649040023688),(195,8892375605648435757214),(196,596758434229916222437499134114),(199,4686017992406524878904),(200,208915598630941),(201,9445872508951267451049),(202,1752110270291730462),(205,9371999958215322099796),(206,9445881510100322287783),(207,959377232891191449),(209,13825990839),(210,623994324130717185556929380549),(211,123159329726664),(212,106664910143639),(213,208915598811181),(214,1085491219550281888),(215,115466435870718984777900062),(216,1044962122311254214),(217,16711950519),(218,70426939602078055414423712),(219,8523418196280369234073),(221,6166585413867124878205424291315720),(222,123707340431513),(223,139104932823227),(224,139104396075195),(227,75264487748617971451781273),(228,208919692550236),(229,1008922878186299481),(230,139104932913321),(231,8892371076208338976932),(233,9335115480016541622435),(234,70126220951334574999658665),(235,1013418780897231000),(236,623994324130717185557264957639),(237,9445818464107209760937),(238,16980516984),(240,39216992801526668134518200094147494046),(241,9445881514501993226466),(242,9335110967620284137625),(244,1153060609539662011),(245,1144046262788341919),(248,136905305702511),(251,136905305678025),(252,1044962121103253640),(253,11363464596172407447597),(254,2877899259225504448536),(258,1153060607929000124),(259,309514329703785822865705992220),(260,136904298799273),(261,1049463522445557957),(263,76473413586243699795501115),(264,116561655562329),(266,37783396461468940291973180),(267,38387859366772102945759273),(269,136352864542825),(270,16712007833),(271,139103322218685),(272,1720444884227596335),(274,71335294344911141041881258),(275,111225640025578960065405001),(277,115463853326510728799469615),(278,25636626479),(279,4132421980222996709406),(285,1085491220020011161),(290,1085496718383702182),(291,16980467937),(292,2804125800877313556508),(294,1148549312391143611),(295,8154447286008756527282),(296,1157564758922428475),(298,633898146676459634461542580398),(303,918838790138970266),(308,29621708125842119395303462),(309,990909029030314137),(310,540425889951711135055077918763455397388334),(312,136904701304985),(313,102763159216209064656085043),(314,990912328840577210),(315,1053962723623772332),(316,129205704016054),(317,959377234636013720),(322,4464548965035050205204),(324,69520835515162494309302425),(327,72846340961473636064362649),(328,8855491125801930940616),(329,9187564033328964731032),(330,9372026969915737309268),(331,633901772937265509854931656860),(332,8781690634859584209079),(333,6862751795954667896852),(337,844306542110926612919553957913),(342,8486403102146179571861),(344,119860056260763),(345,101165741318292),(346,127008828022935),(354,4686036005156035502171),(361,1085491220020043936),(362,16711123056),(363,1022571721747150181550805934121),(364,38387564200849228763308057),(366,9445818436616130519200),(367,1153060608600146107),(370,4686036005156035461182),(379,136905372786872),(381,855785096552456355),(382,37782326334112941834706964),(390,139104395993275),(393,138552223965370),(396,208922913775708),(397,36574175475930884628619320),(400,2877975834164675854366),(403,1693419987928883273),(410,36574175493949131160420400),(411,7158138430403755819156),(412,909835989534859443),(413,229256563695645),(414,17114652855),(420,139103993340117),(423,9335065923376129704096),(429,9445818464107210006697),(430,1153061709319864533),(431,1843374),(434,138554573168797),(437,1040442578087477443),(438,9482765994900334485657),(441,1135030266232520877),(443,2804229396314603225116),(444,837738257415864340),(449,8154447286008756527287),(450,16712007849),(451,103366643867802),(453,572023680512360504),(455,14500527992406339297305),(462,8560329705973794463902),(464,76775054668771955555393706),(465,8781690621113876734121),(467,1058448729051619482),(468,17181909049),(469,844306542110895086072894922777),(470,1139540463198109900),(471,14462819373070820950046),(473,7010609521507941212313),(474,633901773527696446896975020220),(476,1062952328142102692),(478,8560329698827103183043),(480,1008922878186553433),(484,11437553315291949621270),(486,1486237360290619461),(492,109959283810407),(497,17114800311),(499,871582331471126739795877470232),(500,932356736383549611),(502,871612549930657686858421125197),(503,29017651170518961557438492),(508,8892389116999288594608),(511,8892393620595224207441),(512,15772115107),(519,1531274456747122707),(521,123707340300424),(522,1153060609002840277),(523,140204713009365),(531,77380144830941917496344751),(534,1720444884227645487),(536,1720444884227678255),(537,14295400541),(538,3615998737644410781721),(539,34155733437280435375947804),(542,873802793664045225),(550,7010609527555859275943),(551,206718387560536),(557,14757800629119163580434),(582,210022425419889),(589,4686017978659609444407),(593,1085482422651699358),(610,1711436585058869325),(612,4686035998008068759607),(614,1067457577842262189),(617,120410818715801),(622,8892398125847408255189),(623,139103322218668),(624,132507192058081),(626,140754468823253),(627,9187487476534151176361),(628,17114718443),(629,115465402853035462873448479),(631,112162736890010),(639,140754603040951),(643,131957436268718),(649,9445818463007429755053),(655,141302345408708),(660,13208350699117684908079),(665,1715922041670615114),(671,77380144794887279068176536),(675,4132561623149539852316),(676,13208904645170453823558),(680,9371999915327724838936),(683,1302618),(684,70126220951332925597876386),(686,9445818434416838828192),(690,38387859393793702656196664),(691,111225344864159132801376304),(695,72544183289001988225597532),(697,1558296054712672282),(698,633893008114329787856862822552),(700,11437233557518980341782),(718,100065961246871),(721,1693419987324903497),(728,7464521016093097188125774514569320),(729,72241988714110318246510746),(738,17114800281),(748,1071985916682657955),(753,138554573168874),(754,589330793994095834606241013918),(756,138554371817629),(764,207273646350449),(765,15906611389),(770,33854018603831621241389086),(773,132507192090782),(777,126457259958377),(783,136355549610089),(784,140754603008190),(785,7010586999661312336025),(786,109962438058089),(787,1693485414709403736),(788,34156102471260893316792361),(790,127008827957397),(791,1062978719843958959),(794,562167573737114662099661820993007060721682),(796,1085496718383702214),(797,8670983144970466689176),(798,136350717059177),(799,136355549347945),(804,229260389007442),(806,1153060608667254971),(815,1387155418232684563),(816,237501088940082),(825,115465402853035462605013023),(827,208915598581789),(831,1139539913106489500),(837,572023680713678936),(851,14094393464880010543231),(852,126456052408487),(860,1040455772226789539),(870,77380144844449415293264047),(873,216058464321554),(874,115465402853035462873514015),(875,218257487577106),(878,224855362748446),(879,272378244514564317867667767337),(881,3481897),(882,3514709),(883,3547445),(884,959373384130699413),(886,36574175502958530512158776),(887,841868748213809641419325481042),(888,213310356422684),(889,9445809449757908009117),(890,217708402933788),(891,220457316237342),(892,222656205258780),(893,1531277205727518745),(894,213860246470686),(896,217708537167902),(897,15906545853),(898,819750801170038951),(902,3219733),(903,56079925297176),(906,3252503),(907,8892371076209278599337),(908,2547993),(910,4612231007314318417976),(911,3514649),(914,3219739),(915,120960977592474),(919,136902688047273),(920,9445746379021354344601),(921,3219749),(924,139104932765865),(930,102816686727318),(932,1062978720179380399),(935,231453774987314),(936,1085496717913481377),(937,572025879736967260),(939,100617059377302),(940,1711436585461522509),(941,3449141),(942,4612231013361833697336),(943,819724959290867816),(944,131407411994782),(948,1720514711337615487),(949,3547447),(950,210015244656719),(952,210015244214303),(953,140750106263711),(955,174277693636636),(956,22885163118),(957,139100771770522),(958,3383643),(960,9445881487010645278889),(962,1139515171880190122),(966,3219787),(968,235302065684530),(969,111225861386504544165683241),(971,1058449279075770522),(972,3514715),(973,3416411),(976,3449173),(980,8633648250176783843384),(981,229254751731762),(982,3219821),(983,1144037463138041982),(986,9335137973273452019881),(987,1724931989771583520),(990,3514721),(991,13020618931),(992,1080995317913796767),(993,136904701452472),(994,1022595298863129988764095176786),(996,16712007905),(998,3481959),(1001,3416427),(1004,4612172440176251256852),(1007,4464580490782197825561),(1008,37783101309059611555962953),(1009,3088753),(1010,3481969),(1013,12544470570598344073298),(1014,76171182144862936817508547),(1017,14295793821),(1021,9298167939327208292548),(1028,4612231013361833705528),(1029,123155503849561),(1042,29622077177831479294066738),(1045,136905372786913),(1055,139104932921569),(1058,1040455772226904233),(1063,9372063014105919062136),(1064,126457260556438),(1065,130857454854339),(1066,12483739699),(1067,100067571859607),(1068,1396182409099534358),(1069,12544348970109601751060),(1072,1080966176425631856),(1075,15772082339),(1077,9334971342286396809370),(1079,6789194546679119134856),(1085,959376684007751828),(1087,9372081028504428544124),(1088,129208120000699),(1089,136905372278937),(1090,12987408609945915719765),(1091,12544920927262277804052),(1097,1711436583985127484),(1099,1387155418165575705),(1108,14131286934329758548053),(1110,9372067508911668363432),(1111,72544035579941407848890453),(1112,1085496718316200105),(1115,136904701305001),(1117,2089050),(1119,1711499815500619836),(1120,1032282),(1127,1080992568865448047),(1133,1139547610426384585),(1134,16980582553),(1135,1085491218006483097),(1137,126045163873535462872596498),(1139,12550856857),(1142,4612231011162810654749),(1143,136355549855849),(1144,14295867540),(1146,1693419987928932408),(1147,13289054361),(1148,14094609578832211222556),(1149,1071986469458452675),(1150,36573843407511011618914354),(1151,1062978719843999946),(1153,215509513912350),(1154,2877989338365145890834),(1156,1720444884026351671),(1157,139104127639708),(1158,3383607),(1160,25692477869171840758489106),(1161,129205905408183),(1162,1062978719374139562),(1163,12544200349672429731865),(1165,216059135492124),(1166,2878034374362090684444),(1167,8892402627797768020144),(1168,106389641590207514264961112),(1169,13020651699),(1170,8892344063958369771673),(1171,1139541013624758459),(1172,693273021061321334668216442900),(1176,106663500783767),(1177,29319808815912930632826905),(1178,1085498367583789209),(1179,208915598762029),(1180,16712081462),(1181,132507192058014),(1183,1071985917487964323),(1187,38387453335714659312222246),(1188,15503794326),(1189,17181909175),(1193,17181958379),(1195,3383679),(1197,4686017992406457630776),(1198,17114800363),(1199,3416405),(1200,1067474072261460123),(1201,16980582584),(1202,16980213949),(1203,68311909709049317496742046),(1206,3416445),(1209,16980517077),(1210,140754200354985),(1212,9445818437714434064537),(1216,3449209),(1217,120960574922953),(1218,140754200436937),(1220,139104396091548),(1221,3416373),(1223,10403119253),(1224,1720444883825188926),(1228,8781695141208057634985),(1229,1139547610694533307),(1230,77380587593332631518388400),(1231,210015244574799),(1232,130306893586637),(1233,1387139475246972948),(1235,71939794188723605458084010),(1238,139653682085999),(1239,1071985919501590726),(1240,1085495069049110735),(1244,140754468700317),(1245,1693476617408675961),(1247,16712081577),(1248,121510263562434),(1249,855784545857093782),(1250,113261980008599),(1251,855784546461147305),(1253,70126220762173494508462216),(1254,8560329682332281020552),(1255,819753549076562071),(1257,139654083764327),(1258,127006143865001),(1259,206716306915353),(1260,8781690634857973596329),(1261,1387141124581466137),(1262,1058466873409659034),(1265,111225344855152483302449200),(1266,111225344864161882050404425),(1267,1053968769662468258),(1268,1044962120432017571),(1270,25637150847),(1271,210015244656747),(1272,1044962122311409862),(1274,116556353511513),(1275,127558852812995),(1276,1139543212849496237),(1277,1071985919434211494),(1278,12987016787981905862729),(1279,108202919607636519910039593),(1280,11363577186163091603481),(1281,544997683829112905),(1282,1693419987324903509),(1283,1117015866313211993),(1284,1558330689396105298),(1285,12987052825575353450569),(1286,544992733543456804),(1287,4612231013362907709496),(1288,25569517678),(1289,572025879535648860),(1290,1878057675569782834),(1291,131953878958207),(1292,210015244656743),(1293,589330793994077820207731531930),(1296,14130485214428430483478),(1297,4685752248689140056086),(1298,1067474620473893042),(1299,16980582583),(1300,572023680512360536),(1301,15168192699),(1302,4612172460519565443146),(1303,139654084378792),(1304,1035932929870848162),(1305,16712081639),(1306,17114800312),(1307,15168135351),(1308,13245041498890372005926),(1310,1062977619929817301),(1311,139104932954299),(1313,7010609527555859087509),(1315,1058472921193373862),(1317,2089134),(1318,123159530414173),(1319,139103053717676),(1320,1062978719843999914),(1322,131957302050973),(1325,8670987641972017627331),(1326,136904701190297),(1327,123156108107928),(1328,8560118009301235474568),(1329,13490479254),(1330,67706856507945140240998552),(1331,1058450378654703779),(1332,210015244607591),(1333,140754200109225),(1334,13208364209916567019555),(1337,7139687984254112208077938627936281),(1338,1711436585126076507),(1339,855787295844130979),(1340,1400997),(1341,140754468831419),(1342,9445800440359764328632),(1343,8707921675710759395486),(1345,7158192487895150117023),(1348,210015244181535),(1349,227057674887275),(1351,208915598680093),(1352,9335110951675620638893),(1353,132507057873052),(1354,77380587593328784301293728),(1355,132506655137993),(1356,8892402629444485013660),(1358,9445579743636118282393),(1359,140204444598459),(1360,8744801627218759721096),(1363,9445818463007429484711),(1364,15772180658),(1365,210015244214327),(1368,17181909161),(1371,1153022121666224288),(1373,70730278001244872233148578),(1374,89464975092337560468619289),(1375,1794222),(1376,819747501359702073),(1378,14631469139),(1381,117111075815572),(1382,8523251547150365376687),(1386,995399983804268701),(1387,32039412254177979615526942),(1388,11275280441),(1389,860287595661549730),(1392,2804103275731411501080),(1393,9445872500703588040899),(1395,1085491220020011168),(1396,17181909145),(1397,140754200355017),(1399,123157785935999),(1400,12544200349672429731869),(1401,1008921229187940551),(1402,12544222867670566584349),(1405,38387564200849228763406409),(1406,140754603065519),(1408,8855491107651666583633),(1409,108203546810446375008264233),(1410,140754603008175),(1411,855785096552530073),(1412,17114833127),(1413,76775349875234927596486857),(1414,187475122028636),(1415,12986944727089064550473),(1417,1878059874593038386),(1418,1085494518957334697),(1420,9445854494001390936123),(1421,12544222869869589839897),(1422,12987016787981905764377),(1424,299612925194343719631436841010),(1427,131956831412335),(1428,108205576227017358930927714),(1430,57430913249739798144680103),(1432,139104060407995),(1433,1387175209643384873),(1434,1769967986112372780),(1436,7010587002960048496790),(1439,1720504262822486143),(1440,8707921672961711890605),(1441,210022828949631),(1443,1693419987928809545),(1445,1720444883556614191),(1446,1040435979809603753),(1447,8781708649257691013290),(1449,7708172375834577498917506504155218),(1450,102763306749625409194270793),(1451,61146779990770796269605926965264760860),(1452,1693419986855043128),(1453,115465402853035462873514063),(1455,127007083389081),(1456,115465993148854618477428783),(1458,126457461932231),(1460,127006949097630),(1461,12986998773583127879712),(1463,14698266782),(1465,1490995),(1467,107212853936277),(1469,140754603065531),(1472,8781713157805590405283),(1473,17114800360),(1477,878304192523108507),(1478,89620667891861),(1479,12987070831177367224400),(1480,11437553315291949621286),(1481,140754468700347),(1484,8855509136350269907053),(1489,131405465313431),(1494,8376949636931952490051028109639710),(1497,106663500832919),(1500,8892402629997261234345),(1502,1958079),(1503,1711436585126027349),(1505,633893006970622645338836811932),(1508,986405430141468826),(1509,123709890928812),(1511,819742003801809045),(1512,140754603065527),(1513,136905372737737),(1515,571996609247848459131172454552),(1516,12684927138),(1517,121510733455532),(1519,126455112474729),(1522,13691756731),(1524,111229919670204060412944457),(1525,139104932946133),(1526,136902688039081),(1527,16712081609),(1531,206716306890777),(1532,8523224525002509721750),(1533,123709353722004),(1534,1878069771338784859),(1537,127008828367031),(1540,1071983720075387046),(1541,100617260679327),(1546,104465886920857),(1553,15705358435),(1555,128658296529007),(1558,1693453526724714600),(1560,139653010636968),(1562,8892402629996791333040),(1563,138554573144173),(1567,15503679651),(1568,13825990843),(1569,14698406075),(1576,102266796236863),(1578,986394983572717723),(1579,8117553791814291906722),(1582,108864671768738),(1583,16712081591),(1584,12214804537),(1586,108864671596693),(1589,210019204644991),(1590,132504977023134),(1591,1117015867118518361),(1595,1720507014756221055),(1597,7859231816388424515733),(1598,1085491220020011167),(1599,106664641708181),(1602,12483272765)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2294722 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7841b088f704f1 0x78616384710566 0x9e214fc39b14b5 0xa7c28783b3065a) (w 0x9640f0846b0dd2 0x293c27181d30d1e 0x79420b834909ca 0x27c2de41e180da)) (q (w 0x25941be83fb0dd2 0x78434d846d08de 0x2cc4618809f80da 0x13941b684170692) (w 0x796107887483c3 0xdec29d829f0741 0xd141a180b6841f 0x248c374893105d2))) (q (q (w 0x13440e981e7041e 0x7945988309149e 0x13941b684170692 0x8941ed83a0816f) (w 0x21ca0e9c1e71682 0xd4427886d1406 0x27c3d78861094e 0x138c268868f03a6)) (q (w 0x2dc03681e1149e 0x105c1a48beb06da 0x25cc30f406d89ca 0x105c466409f97d6) (w 0x25cc0368a06816f 0x1b20e9c34917d6 0x1a2c46141e192e6 0x74e05b81d303cb)))) (q (q (q (w 0xd1c2c78a61109d 0x1704121869b061e 0x20743f289e50c82 0x17cc16c869f094e) (w 0x224446988370872 0x74c00d88bd11c2 0x27c05b897303c2 0xd24272841717d6)) (q (w 0x231a107c973118e 0x2cc20e9c97303a6 0x207425387e517d2 0x20dc2f9869f05b2) (w 0x22f4470889111a6 0x78405b820f03a6 0x2fac04f834912e6 0x2de02f8910813f))) (q (q (w 0x19e433a82c90b25 0x786075806083a7 0x1192107c2350e09 0x2dba112c4810756) (w 0x1c0c1b2813f0076 0xe1402580570186 0x55c22681988187 0xa4c0758674827f)) (q (w 0x5dc4a341578d8e 0x38424b41998bee 0x206c3d084b508c6 0x217a11ac8190f36) (w 0xa944618b730152 0x211c46d86bb0cf2 0x1ca054c83f0b1a 0x2a4425886302f6))))) (q (q (q (q (w 0x91c46181f1119a 0x163435d8679054a 0x3dc46d84f9107e 0x5ec1308a3880e7) (w 0x236442688651606 0x230c2b188cd00e6 0x1aec33c82a5048e 0x236c27c883f0b1a)) (q (w 0x454628407381ee 0x13e44668073062a 0x289c039c83f0b1a 0x288435240a99196) (w 0x13e4466847700f2 0xa2c38c80a48487 0x1d6c0b18896814b 0xdd4352881b046a))) (q (q (w 0xe2403e822506e2 0x441218065014a 0xc5c44d8211158a 0x222442f804f108e) (w 0x215415282c9105e 0x20fc0d985630cf2 0x91c06681f11156 0x233435d80f710ea)) (q (w 0x232c05480c109f2 0xc945b48242814b 0x164c08a84fb062a 0x3dc09c81f1107e) (w 0x1aec1d486bb1562 0x32209cc85f16e6 0x4e4064c1e90612 0x232c05486bb014a)))) (q (q (q (w 0x1d142148ba2814b 0x2a654f82bf01f6 0xe1209cc22d14e5 0x2fbc0fb41e98b1a) (w 0x1ee409c88c6844b 0x257c100830112ae 0x24cc031801f0f3a 0x5f423e80651636)) (q (w 0x98422884bd105e 0x10dc06f406390be 0x207c18e831f15c2 0x251c2e785cd0602) (w 0x5ec509816f0d3e 0x211c15388c30be6 0x9840318099118e 0x14c45584bd10be))) (q (q (w 0x8945f788cd08ba 0x151a031c8b503d2 0x31aa06fc88913fa 0x4e622e88cd0126) (w 0x21d409c80451031 0xc62022c45d0126 0x231a09cc1f11422 0x22a20b7c7bd110a)) (q (w 0x5bc408417d897a 0x2a3c48e416f897a 0x17d43ac885f1512 0x12f434386830406) (w 0x1a7c116816f118e 0x16ea0b7c8cd02fa 0x2a9c0d3819702a6 0x26fc30382450c9e)))))) (q (q (q (q (q (w 0x15ec34183190b82 0x24fc61841538d8e 0x175c5798427032e 0x181c31c82450b6e) (w 0x1b1c2bd8535137e 0x1c04136874e82fb 0x8b45d684110b42 0x2a2455582c50d46)) (q (w 0xf1c0be803710be 0x201c4ab877d092a 0x5bc3198153101a 0x114403184bd0a82) (w 0x22d446680451156 0x2044101868682a7 0x125451687990ba2 0xdc43c687ad079e))) (q (q (w 0x2d544cf84611206 0x18cc44488c308f2 0x1664544822d08a2 0x12f4466869f184e) (w 0xbcc50d416f916a 0x1a7c0b78b2682fb 0x17040be416f919a 0xc6434383c7017e)) (q (w 0x203424a84970d06 0x5bc3ce87a10efa 0x2aac18a85ed10ea 0x114425e86a30d3e) (w 0x37a05fc8b5119a 0xfac2cc80e30406 0xc643438495092e 0x25b43cd87bd0d06)))) (q (q (q (w 0x12f405f8819103e 0x54c42f88b508a2 0x11603180451156 0x18e02080e1018d) (w 0x2fe45586fb07cd 0x22ba063cafb1185 0x233445a84bd04e2 0x2bec37740df808a)) (q (w 0x231c4fe87bb0f42 0x14c4558451097a 0x38645a88cd08ba 0x209c2f987790df5) (w 0x22ac070888b111e 0x1cbc06f809100a6 0x22d4466845d0586 0x1df45044091808a))) (q (q (w 0x2bbc37d879d070e 0x14c4558451105e 0x117434382f3008a 0x37e45a88cd097a) (w 0xc6429a8a370391 0x38602288b5097a 0x37c071c8e71861 0x37e048804501c2)) (q (w 0x11440718a190ddd 0x117402988ab118e 0x1e840488045119a 0x37c4038957101a) (w 0x7dc45680be81c3 0x1e843de80e104e2 0x24406f880d1022 0x11445a84bd08ba))))) (q (q (q (q (w 0x24462f80448123 0x292a048c3e3008b 0x2fe02286b5160a 0xda06fc6b50c41) (w 0x21d417c868912ba 0x12f43a7880d00a2 0x140c4558451116a 0xf1c29940e1808a)) (q (w 0x32142e085bf0d12 0x2dec0f186ad046e 0x149c61186091496 0x38e35985031156) (w 0x38c070805110a9 0x22ac22888b5097a 0x2fc04880450a06 0x2fe05f88c280a3))) (q (q (w 0x18a4070c95d1189 0x217c5b98847118e 0x11428188ab08a2 0x29ac05f80510122) (w 0x231c3f080e08123 0x22d405f80911112 0x11435a8051008a 0x14608f82ee808b)) (q (w 0x149c515839103ad 0x15a43648ae90dbe 0x24c45584510be6 0x13e4466826108ba) (w 0x231c42388c3008a 0x24602281b310be 0x117404885810165 0x1145e980450412)))) (q (q (q (w 0x2441048a2e8123 0x1145e9804509f2 0x11441580528123 0xfc415140b388ba) (w 0x211c2a3805d07ea 0x14b4444882f0422 0x20ac03a88c30cee 0x166404889bf0c66)) (q (w 0x80c22e84b30632 0x2cc4558bbf1126 0xfd4412405d808a 0x11745b982110a8e) (w 0x17418c85990cee 0x18cc5df88930406 0x2cc45584b308a2 0x84448b405d8122))) (q (q (w 0x17440687a1105e 0x12cc228809108ba 0x4e202ec0b31156 0x1f242c980dd1102) (w 0x21d404988ab0966 0x117427c88cd028a 0x2ac402e80450122 0x1b2457480450d92)) (q (w 0x6cc022405d808a 0x17644d804580ba 0x1d63e6881d18ed 0x112457389f909bd) (w 0x1fd44ab86d48123 0x2a72059c7ff0f7a 0x9842bc40bf858e 0x27a44fb8c5c81bb))))))) (q (q (q (q (q (q (w 0xdda070c3990afa 0x1af457540038006 0x47e0ab806081c7 0xc820a9c4ad1405) (w 0x1ffc3de80b316b6 0x11bc1bf8c7a82af 0x181c329416f88da 0x9fc100868482fb)) (q (w 0x4cc045419785fe 0x104a045c19f02ea 0x4ec0194175803a 0x1b0c4b2834f069a) (w 0xf441f481508067 0x7b40f380cb007a 0x4ee130822a8197 0x177c4c489650de5))) (q (q (w 0x5ba0a8c6450d96 0x122c49440e581ca 0x10a40f5850e82df 0x292c30b8afc833f) (w 0xc745a541a78d6e 0x1f603e86348393 0x75e17f85cf0429 0x152c2a6852b0719)) (q (w 0x2543b08c0883c7 0x68c5a689c30f7e 0x25629a818d148e 0x158442981c30369) (w 0x255c0d741b5873e 0x6be3fb87f512da 0x293a0e1c2670dad 0x7ae34d89a703ce)))) (q (q (q (w 0xba2101c53d1701 0x6260c48a310cc6 0xba210aca4f01c9 0x1af4064405180a2) (w 0x17602e88ca8193 0x14ec2d7800f05dd 0x8de064805c846b 0x22d446684ad0271)) (q (w 0xafc17b80b50273 0x6a2121c1b31156 0x6a61378aa90802 0x12b40d480370add) (w 0x6cc45588cd116a 0x24e415f87450486 0x32446541a9850e 0xa42054c0a90352))) (q (q (w 0x2a433d85890b06 0xe0a064cbed0586 0x2a408e8b6f0666 0x19ec105846d046e) (w 0x9bc05482370cca 0x3ec5f2813e8353 0x1f0c13b802b0646 0x9bc11b86650352)) (q (w 0xae15f80c90152 0x219c62a83a716dd 0x2a408e802b1552 0x198c091402b84de) (w 0x2f940f38bbd05de 0x31044ee84cf17b6 0x3262128c648153 0x1fec05e83bb0701))))) (q (q (q (q (w 0xb2c060867b026e 0x9841548a22817b 0x23c401680bd105e 0x79c064833700f2) (w 0x310418a892305de 0xca446680a917d6 0x16fa054c02b10be 0x14ec1ed82e1177a)) (q (w 0x19e205ecc411552 0x2f40548341067e 0x2f616288b48153 0x13b2054c4010151) (w 0x310423788f109ee 0x3154007804d17d6 0x2a417184011552 0x2a4c3f684708153))) (q (q (w 0x2f9417489a71246 0x2a42378ad517d6 0x10241fe85ba8193 0x32623780c901f7) (w 0x11da091cbe5134d 0xbb4331800b03b2 0x8644858a9305d2 0x2b5407d802d0246)) (q (w 0xd8c236400b8152 0x2c33189230b7e 0x2aa402682f08017 0x2a42ec80c90016) (w 0x2aa462a82f08017 0x198c5a789228193 0x2a42ec800b0192 0x315c1738aa88017)))) (q (q (q (w 0x2f6c01e84210e4e 0x3260f681e7023a 0x3c02688f10059 0x2a42ec8aa903ce) (w 0x98417e40fb8016 0x23c402c86e9105e 0xbcc554802b10be 0xbac082802d094e)) (q (w 0x79c52788cb01f6 0x3ee05485d90016 0x3ec13580e500c1 0xac55486650a6a) (w 0x2a42ec800b03ce 0x484325867481cb 0x1fb447d802d0d8e 0x16da07dcbeb06fa))) (q (q (w 0x11b43fd840907fa 0x19d432580d88243 0xb4363846f01fe 0xdf43f688fb01f6) (w 0x268206ccbeb0242 0xd7c06c40fb8812 0x394331892305b6 0x2c0f381ed0192)) (q (w 0x2582005c0a90bb2 0xd2a064c02715aa 0x263c23b80ad0156 0x2ae236846f06c2) (w 0x2b6027849f06e5 0xe4405640d986f6 0x84c05580d90672 0xbb4064802d1216)))))) (q (q (q (q (q (w 0x16ac38186651456 0x2a42d480fb0b5a 0xd9c15840ab8016 0x198c4918b41122a) (w 0xc140f382e905da 0x532056c0a90156 0x134554853b07aa 0x7416580ba809b)) (q (w 0x13a408d819f1106 0xe441cf803d011a 0x18bc5e48b771796 0xf542368339053e) (w 0x2c554853b06fa 0x2b401688f1009a 0x28aa064c4010156 0x32406cc9230b66))) (q (q (w 0x2b401688f1009a 0x2ac200800b0152 0x234214850e809b 0x134c0388bfb1496) (w 0xd84073862f08ee 0xa429d837b06c6 0x362014c7f3004e 0x2ac0268029001e)) (q (w 0x2c054802b0802 0xa633182348017 0xf6c2df82e11335 0x1004493890b0052) (w 0x49c4cd404d9246 0x2c049804d0a1e 0x83c56d82ec809b 0x1af45bd804c811b)))) (q (q (q (w 0x2c04983a0809b 0xbb412684290b5a 0x3e4493804d0b5a 0x199448586bd05be) (w 0x1004493890b0052 0x2c02e404d947e 0x2c44d404d809a 0x2e02680a5008a)) (q (w 0xed2026c32901bd 0x24c00586bd0612 0x11446580f7014a 0x89402740939136) (w 0x2da404b40a98126 0x45446e8127064a 0x38c04981030056 0x2b609c88ca8157))) (q (q (w 0x13400580a90156 0x2f6c55d846c809b 0x2afc23b83b9073e 0xac0e3887b179e) (w 0x2c07a85e3023a 0x40c0498c3f02d6 0x13602688ab03ee 0x132054ca3d0439)) (q (w 0x139c0df404d9466 0x2ae02288cb014a 0x32622880d3105d 0x13a055c0ab1135) (w 0x2f446640d38412 0x1dc45582c9146a 0x34c005803703e2 0x26fc05587391196))))) (q (q (q (q (w 0x2ae00580ac80ef 0xba44c788f117c9 0x8e42e2832905e2 0x298a056ca9f1496) (w 0x14340568923139e 0xac35a85c503a6 0xd8402540ad809a 0x248c4e784770722)) (q (w 0x93a05ec04d0056 0x13401580611886 0xba2069c11d017a 0x2afc18281df1882) (w 0x2f406982770a02 0x2d5a069c11d0016 0x203c3ec87e50602 0x1a0c0fa8059063e))) (q (q (w 0xa9c238826105ca 0x158c02b84a717b6 0x231c10e80a9108e 0x217c05588ab01a6) (w 0x178c46581f100ee 0xac466800b186e 0x27fa02bc0ad116a 0x211c4618c2300ea)) (q (w 0x13e43e488cd0ac6 0x134015885f00ae 0x226c00581f100ee 0x279a02bc8cb008a) (w 0x83405e827b00a2 0x293c0938a5503a6 0x45451f80a5076a 0x237418486bd037e)))) (q (q (q (w 0x2c02b868101ea 0x47a005c077009a 0x2614026802b15d2 0x3dc02e402b8016) (w 0x2c363802a809b 0xb244b1400b8126 0x11b415680608057 0x3ac025405188de)) (q (w 0x11ac025405180a2 0x30c202bc06110f6 0x2c13a40618016 0x1de42b847680eb) (w 0x2e34049cc7f13cd 0xe441d887f308e2 0x1dac146807908ee 0x158c4ff817b0f9e))) (q (q (w 0x230c61181f10cea 0x2bac51a82a512ba 0x171400588550d6a 0x211c1f1885f17de) (w 0x21d203cc6b514d6 0x21d2054c00b1632 0x2a4055c00b04a2 0x1e40f48bef119a)) (q (w 0x289c02e40799112 0xac03980348153 0x2a4005887500ba 0x32444d402b80f2) (w 0x22ac02e83b505e6 0x308c35a84f90a06 0x2e0c2c3895d0b02 0x172039c0790056)))))))) (q (q (q (q (q (q (q (w 0x1ce03c807311ba 0xac03983e310bd 0x31c16a402b9112 0x12a446680450056) (w 0x171405740739156 0x21543c886e508c6 0x1144005894b1846 0x12a402288cb0d7a)) (q (w 0x1cc01584791156 0x29445a807312ba 0x6cc0284073808a 0xe9433c8ae90cea) (w 0x226a028c6c90056 0x15a028c05100e6 0x22d202bc02b074a 0x784025405180a2))) (q (q (w 0x1ad42e283e30cea 0x232a025c02b074a 0x217c02b88dd0992 0x2334455800b10ea) (w 0xb1202bc0510096 0x67c2f983691732 0x23dc463885116ca 0x22ac01583a5011e)) (q (w 0x289c4658c5f0a22 0xb644634079919a 0x232c256802b105e 0x1e446688ab00a2) (w 0x15c5138c5f0096 0x188c287407980a2 0x109400e81c50346 0x4a404788f70176)))) (q (q (q (w 0x1ee458e85191062 0x1e446880070872 0x317c33d88cb095a 0x12c02b82bf144e) (w 0xac1d2800b10ea 0x226c02885111156 0xe1450b401d80e6 0x7428188cd0016)) (q (w 0x7401583a50522 0xe94060863a8097 0x14600e80530056 0x1bc061808f0ead) (w 0x74c05581731032 0x232c01583a510ea 0x23340298abf019a 0x14400e800b0a06))) (q (q (w 0xe9403a404b8096 0x14600e80530056 0x21d402884cb0069 0x12c02989bf0016) (w 0xd200ec01d0a06 0x13c00588750206 0x12e01583a5003a 0xa9402c800b06f1)) (q (w 0xf8c51a887b006e 0xe9402585c512ba 0x2c2401a404b8056 0x13c02588cb0e72) (w 0xac1d2800b10ea 0x136026804b803a 0x12c02e8b090039 0x13c0058294809f))))) (q (q (q (q (w 0x13402588cb008a 0xf2404d829a80a3 0x20a442f851d0552 0x297445b8a4d0782) (w 0x13c466801d00a2 0x13401583a501e6 0x1ee43b282631132 0x232c0258045000e)) (q (w 0x182015c00b10ea 0xac00e804f039a 0x1eec3d087ea8057 0xa52027c4a913fa) (w 0x134364801d12ea 0x294025804509f2 0x16da005c00b0056 0xa1200ec5b90196))) (q (q (w 0x2c464402b80ca 0x22d453a88ca808b 0x1360388aca8097 0x6a028c7491495) (w 0x23ba029c1d1058e 0x2c2cb40578016 0x17600582ce80b3 0x18f2030c00b140d)) (q (w 0x2c10d40718016 0x1d60058c6e80e7 0x18fa03cc00b0c3d 0x23c59c400b8016) (w 0x2a63318716814b 0x168a055c57f1332 0x2ef460440ad8ad6 0x2fe415086630f7e)))) (q (q (q (w 0x2aa057c08f031a 0x202c02240ab9276 0x2f663080448177 0x260a060c5390d71) (w 0x7bc06540c389c6 0x2be16080ae818f 0x64a064c5350301 0x8f428340cb8d86)) (q (w 0x34e2fd8a7c819b 0x271a06cc57d0309 0x161408c40df8656 0x3963618a9481c7) (w 0xc2073c58b01d1 0x15c418d40318aee 0x21e3df808681d3 0x112075c2b902dd))) (q (q (w 0x1afc20a40f39376 0x3de082815881eb 0xa3a07cc2bd0511 0x53c58540ff8112) (w 0x41618e81988207 0x4ea08ac5370369 0x114402741198556 0x341cf8558809f)) (q (w 0xf5c455400d8a6e 0x4761ef88aa8237 0x22aa08fc5011155 0x132c455412187ba) (w 0x4ee27888aa8273 0x22aa09fc4f31155 0x1354455414d89ea 0x56626888aa829f)))))) (q (q (q (q (q (w 0x22aa06ac0d51155 0x128445540cf819e 0x5be26b88aa82d7 0x22aa0b9c4cf1155) (w 0x1294455418198aa 0x64e24783e0830b 0x143a004c48f0011 0x123c2764199891e)) (q (w 0x6a6358835c833f 0x720d9c537036d 0x9c07b401d8406 0x3fe5af80fe81ef) (w 0x3fa0c3c18b030d 0x1c41c418b8afa 0x2d4a0dac2b710ea 0x12cc228896d0f36))) (q (q (w 0x43e357810e836f 0xd6a0dfc1a31785 0x53c4b241c58d82 0xf20e3c6950d26) (w 0x193208fc557023e 0x1b040e341cd8d82 0x5bc0a7802c83a3 0x97402981ce83a7)) (q (w 0x2f440668c1480a7 0xa72066c6b1065e 0x1fd20e7cacd138a 0x33c0c241d99516) (w 0x94c198829683bf 0x7863588a4b0186 0x8f40a5861101c5 0x38e0bf858b04ba)))) (q (q (q (w 0x16da0f4c10d03f9 0xc4405f41ef8242 0xc9c3f18226817f 0x96410c873083e3) (w 0x1ac08e818483eb 0x5bc0678797020e 0x3ec4b2406b826e 0x5c2c58aa0820f)) (q (w 0x262436080be826f 0x26c41ce40bf84ba 0x14520d9c57f0366 0x76a0fbc69f07fe) (w 0x186c0f740e381c6 0xebc34f41ef8a6a 0xeba104c42d1512 0x2f94541420b8bee))) (q (q (w 0x47408d8c41007a 0x14d410185b70242 0x1d241af42038e92 0x12ec3bb83028433) (w 0x5ac12f421b897e 0x5ae0f38b411882 0xbba10ec6a910dd 0x896331853b0302)) (q (w 0x8961128a5102d5 0x89e2bf84e11771 0x8d608e853b0b6d 0x4ce099812712f1) (w 0x33c11a8a990301 0x12cc5868886846b 0x474620886a846f 0x176c06781df0842))))) (q (q (q (q (w 0xdaa0efc69b0cfe 0x524050423986f6 0x11bc080869a8143 0x15220a4c02d149e) (w 0x8f633587fd0f9a 0x6b20a4c5e70291 0x260407941ad827a 0x91601382148487)) (q (w 0x852126c67f0f2e 0x934080830b171a 0x182a080c46f131e 0x61411ac23501aa) (w 0x1214444411b8236 0xc542f681ea849b 0x8e20f5c6a30d3e 0x9940e14239823a))) (q (q (w 0x93e0a6803c8387 0x9461cc83a306bd 0x75629a858503a9 0x27c2132c399135d) (w 0xa62133c3990a6a 0x27ea135c5350732 0x18741af426d8732 0x12c405b426b84d6)) (q (w 0x114425a8af0816f 0x1fd44ab8b4284e3 0x9de057882e84eb 0x15ca040c0810df9) (w 0x257c3cd846300c6 0x15b41c5406388a2 0x66e420819b113a 0x2b5a13cc4bb07d9)))) (q (q (q (w 0x1254116899f06b2 0x2eb43de827908c2 0x2cc4af879b12ae 0x11443fb87f50ffe) (w 0x192213fc4a904f3 0x2854471428988a2 0x240c04180dc8517 0xc0a041c6d30e26)) (q (w 0x17c32f828103fe 0x17e4336405f8d02 0x37646688c7017a 0x231c46281d90cd1) (w 0x2c05380788503 0x231c0f280dd0502 0x1a4a06ec247119a 0x136c3618205020e))) (q (q (w 0x20bc0448888820f 0x226c241847f040b 0x285a06ec0dd020e 0x2f43d441079726) (w 0x91c06e800b118e 0x8f61c4823c81bb 0x37402b88cf0ebd 0x11d457140dd848e)) (q (w 0x1d5c21e80330cc6 0x1b0c1af832b01be 0x1b0c08340338576 0x1a5206fc0dd0066) (w 0x285c191826f144a 0xcc36180df043e 0x290a06ec8cd01ba 0x4a408a846f1246))))))) (q (q (q (q (q (q (w 0x146c2f688cf062a 0x22e458085b10d46 0x37459885c113de 0xe2a06fc30900f2) (w 0x2c7441941078be2 0x129c08388b9111a 0x1ff43f2807901be 0x1ffc3de87f512ae)) (q (w 0x231c35380dd0cda 0x2f433687f512ae 0x28ac1cf809681bf 0x25e06f809f0a6a) (w 0x217c05e849b10e9 0x7aa04bc09701bf 0x139418481010d1a 0x248c1c989d88203))) (q (q (w 0x255c0808096820f 0x45605e866d0fea 0x25242ce89ed05d5 0x9c13d892318ee) (w 0x255c18480c30292 0x45405e866d0fea 0x14d408140c3812e 0x25c03781158b0a)) (q (w 0x2f433687f512ae 0x255c35380dd0186 0x30c05e866d0fea 0x1da04bc0dd0176) (w 0x14d44408665073e 0x30e37d88b480ef 0x20d4416804f104d 0x189c3fb895f0186)))) (q (q (q (w 0x77a027c89b00ea 0x59c11240c38612 0x242c01681e704b2 0x30c184816f029e) (w 0x52403a80de8293 0x13e06e8097009e 0x37403a82750c4d 0x992027c097009e)) (q (w 0x1c9410540df8b0a 0x2cc13c80630d3e 0x255c3fb88b50952 0x1d405e866d0fea) (w 0xb4444d814902cf 0x5be2cc809701ba 0x1bc34f85ed01bd 0x19b43fa8957009e))) (q (q (w 0x25c06e8075017a 0x86c539404f82de 0x50c500812d03fe 0x218c41982610456) (w 0x231c05e868113de 0x13c168889b116a 0x255c48687ff0f7a 0x19b43fb898b0fea)) (q (w 0x37404b8075017a 0x1fd44ab804f02ba 0x25c03a80bd0cda 0x34515404f81ba) (w 0x255c0808059013e 0x13c0058c2d0fea 0x2cfc0f5890b0052 0xa60ac80c2801b))))) (q (q (q (q (w 0x30b43fa89570019 0x36184804f0016 0x166416881671135 0x2212037c0dd001a) (w 0x25e45a80c3094e 0x2cb41188a650119 0x23413688c2811b 0x1a8c34585ed062a)) (q (w 0x1fd44ab8b3f0716 0x174560800b0cd2 0x230c2f98b28811b 0x226c04680968187) (w 0x1bc3ff87bd0612 0x3400580750cd2 0x3646380dd009e 0x1be22884a90f89))) (q (q (w 0x231405d81d90ce1 0x13c560800b01ba 0x18a006c8c7001a 0x12a454482090e4a) (w 0x13c06e8c3080c7 0x18c3fb400d801a 0x13e23d87f512ae 0xb2031c30900d5)) (q (w 0x2cc40f7814f02d6 0x19b2035c90b0a6a 0x1b444d847b009e 0x3740a488b505a2) (w 0x23642f800d017a 0xb44036804f1135 0x17a027c0dd116a 0x2bd404186fd0eea)))) (q (q (q (w 0x14ac18e831f133e 0x17cc16b8a6d0cb6 0x226c46180c308f6 0x13c014806300d6) (w 0x262c3e68957121a 0x1fdc3fe87f512be 0x3404c8c2d16e6 0x2c06e88b505a2)) (q (w 0x217c0468847055e 0x15c2b882048053 0x13e0aa80990716 0x2f4027800b0715) (w 0x231c0148155001a 0x2240e5849a8053 0xd44ad88c300da 0xc5c06e800d017a))) (q (q (w 0x13e42f802910ea 0xc9c335820500ad 0x260445a80bd006a 0x21d4027815d1036) (w 0xa4006809901ba 0xdec007400d918e 0x2d433f8473013e 0xc245338a91149e)) (q (w 0x3e137877b0646 0x10f417d824504f5 0x25400640298576 0x9c13d8912809f) (w 0x219c0d18215072a 0x34027809f0052 0x1dec4c7800e804f 0x374013803510ea)))))) (q (q (q (q (q (w 0x1fd44ab848d001a 0x37405d882f13ae 0x242c29d88fe801f 0x3540678181007a) (w 0x299c3c281ed018e 0xc24191877b04de 0x2141ba8014804f 0x247459a800108d2)) (q (w 0x1bac38a82f502ca 0x1c040a18a010e66 0x98c3b689030dfa 0x8c218877113b6) (w 0x262c4af82b700ca 0x1c7c3fa89570fee 0x1232000cbf70ffe 0x255c0008875004e))) (q (q (w 0x19415b87f5050a 0x22d4417889b17ee 0xa1c06e800f00ea 0x239c0064001801a) (w 0x2bc0f2400f8002 0xd4036889b08f6 0x37445a800f10ea 0x22d2007c00d0002)) (q (w 0x344444401581ba 0x15c5148023890a 0x239c43a8035015e 0x4007801502aa) (w 0x1e12000c00d01ba 0x4463400d8646 0x842e985a68003 0x1e3c1818141079a)))) (q (q (q (w 0x1b743ba87d50dae 0x196c22986fd0e02 0x2c6c2078b5b08d2 0x19437d86810436) (w 0x4466400f83fe 0x215417981fa8003 0x88c5c986970492 0x2c3c19a84a7095e)) (q (w 0x262c21c8a0b03e2 0x19b43ff87bd0fee 0x2c240004015817a 0x1ac400a88ba8043) (w 0x15c0d485c11112 0x78200ac24d0002 0x5420b81a914aa 0x401081a1116a))) (q (q (w 0x254a00ac00109f2 0xa2444d40278d62 0x9c61188bb0053 0x2f402b866b0fee) (w 0x5401080278002 0x1ac427f4015918e 0x2adc07e8780809f 0x1f0431580a504a6)) (q (w 0x1ab42148b09009e 0x5427c86b1065e 0x105c01340158002 0x11da02fc0210002) (w 0x17b402e80b1047a 0xcc412080d306a2 0x292c34b8213041a 0x67407d89650bce))))) (q (q (q (q (w 0x5456c800b0d62 0x9c0d4805f1846 0x1f7a013c0010042 0x22d444d882f0952) (w 0x4027802680bb 0x2e345bb8092809f 0x25942fd840708e6 0x8cc0d48a55037e)) (q (w 0x1f0406684290c56 0x17e358832f0d5a 0x226c02ec45100b9 0x22ec066805f0016) (w 0x40108027002a 0x600084f9009e 0x33c12f4015808a 0x9e0af80528043))) (q (q (w 0xaec057801b1395 0x225c0b88026809f 0x14e05f8226804f 0x198413486e7004d) (w 0x2c541af40278afe 0x32c22880270a4e 0x21d409d8317002a 0x217c4178b73061a)) (q (w 0x13c05e8b09119a 0x32c029825d0afe 0x5407a889b002a 0x26240e989b8804f) (w 0x20ba029c1c70bc2 0xae05e88b50056 0xac029c6c100a5 0xae12e857f009e)))) (q (q (q (w 0x2fc0e281331275 0x11400a86c10056 0x128a013c89b004e 0x1dcc49d86570746) (w 0x9c1cc899d12ca 0x542bf825d0d82 0xd4a013c01512e6 0x1fda015c135065a)) (q (w 0x4ec05e866f0052 0x1143098c230422 0x9c00a80cb048e 0xb4c1d640298066) (w 0x4f405f82c701ca 0xcc4b980288067 0x184c02e4029802a 0x540ee80291136))) (q (q (w 0x17540e38033804e 0x3a027c0150d82 0x15403f85291212 0x20bc5b98c27112e) (w 0x22d4461885f118a 0x257c01480150c66 0x1ff43e687d31316 0x1ef43fa890d12ae)) (q (w 0x2f433787f70ffe 0x47a007c0270c26 0x15636082bb0a7e 0x11402a800f1135) (w 0x1d400a804f0066 0x540d388cd0052 0x1b044ce80c4801f 0x10d2019c25d0b16))))))))) (q (q (q (q (q (q (q (q (w 0x308c45a882f16e6 0x12a43db86a2809f 0x1ed40948315116a 0x1b0402782bb06aa) (w 0x9c014801504ba 0x259401480751136 0x9742c586c1133a 0x13e00a800f0066)) (q (w 0x1a6401c823f0ae9 0x26744b281db01ae 0xe612e858b0d82 0x259402781d30d2d) (w 0x9742c586c1133a 0x3c01980390bc2 0x540d380270052 0x3e00a81a7119a))) (q (q (w 0x72c45a827f0cd1 0x2fc0e840398c26 0x18cc01c889a809f 0x13c01981dd0b32) (w 0x540138029001e 0xce00a81a7119a 0x28a201cc0d101c5 0xcc0e58c270c26)) (q (w 0x2fc01c8045004e 0xa400a86c1001e 0x25cc00a81a7119a 0x43c618800f802a) (w 0x540e08027802a 0x2334037819a8053 0x2f7c33787f5116a 0x3dc0e6864b1362)))) (q (q (q (w 0x29dc60589670012 0xd4412d81f302b6 0x29e403a8ad905ba 0x239c029897314be) (w 0xc8c3bd826f001a 0x43c01480270612 0x54360800f008a 0x1041e589048013)) (q (w 0x15cc24a80b302da 0x12a4228828502ae 0x8b435187f70f36 0x1fd44ab869f0bfa) (w 0x3605e889b0cda 0x18cc006827f113d 0x3605e866d0002 0x342ea8a7b10e9))) (q (q (w 0x1b04004800f006a 0x233445a8001034e 0x22d44fa8001034e 0x2f7c61188fc8013) (w 0x240298000801b 0x2da004c00112e6 0x2c4c23284611666 0x11444af898b02da)) (q (w 0x260048044804f 0x3ba000c9730001 0x124001807b0262 0xa0c1c781630e5a) (w 0x2c4c38f84651666 0x1fdc3ff895f1316 0x1f7c33784b50962 0x98c032848308a2))))) (q (q (q (q (w 0xc54b86248007 0x11442418263001a 0x2b64288889b10ea 0x20bc004830d001e) (w 0x360078847118a 0xaf4072823b02e9 0x3409e800f10be 0x544289400d8012)) (q (w 0x11242be809109be 0xa609e86c30476 0x158c312844903f1 0x3c00c882f0006) (w 0x1b5a001c0090a22 0x1bd437881770102 0xdd44c88b910792 0x255c48682711666))) (q (q (w 0x1fd44af898b004e 0x14bc18b866f0fee 0x222423f8b210a62 0x230c00180290c4a) (w 0xe004800f042e 0x226c001830d10e9 0x2f400488c516e6 0x3c423800d050e)) (q (w 0xc0d388cc8007 0x24123804500a6 0x60228001002a 0xe12e857f1399) (w 0x2aa004c0011195 0x1b2c12e82bb0056 0x19411b813a801b 0x4465882f006e)))) (q (q (q (w 0x21d400388ca801f 0x19bc3fb80b50002 0x3c4588ad90c4a 0x384108889b01c2) (w 0x2a240ca86f0801f 0xc044b68957098a 0x20243fb87f505fe 0x217c01b84830cda)) (q (w 0x232c46288cd105e 0x56000800f017a 0x1fdc4af885b0275 0x20bc032866d004f) (w 0x5402382111196 0x226c000800f017a 0x2b62007c4f9008a 0x1fda006c0bd001a))) (q (q (w 0x9409d4015804a 0x18cc004866d0fee 0x62c444400d801a 0x36007800d08fe) (w 0x3e2bf80c906bd 0x36022800d1135 0xd7a00ac0150cd1 0x9622485250ea2)) (q (w 0x24940bf812511bd 0x5409d402995b2 0x44658633002b 0x224c17982dc8057) (w 0x1b2c09e813b06be 0x1fdc4b6800710ea 0x120c41780290cd6 0xa600088cb0056)))))) (q (q (q (q (q (w 0x20bc2278065004d 0x8ea013c0011196 0x24941e283911382 0x1124013802b802e) (w 0x340148bdf0ac6 0x120c015882e804f 0xa42b18bdf004e 0x8d2013c00d0892)) (q (w 0x52014c0cf1526 0x9c309888908fe 0x400686331196 0x19c00f400d9136) (w 0x4da00ac301098e 0xd7a00fc25d058e 0x9e365813d0aba 0x80a006c00d0089))) (q (q (w 0x72442f402b8c0e 0x1941c388c303fa 0x2d6c2348235008e 0xfd45b58b8f0166) (w 0x17042a383f1119a 0xbcc17f8599034e 0x1ef434383190d06 0x257c4b6833b12ae)) (q (w 0x21d43fb87f50ffe 0x22d438e8b5908f6 0x3431988cb149a 0x2112019c89b0002) (w 0x39c41740398152 0xcc05e8ad9056e 0x7f408c885e8067 0x11a411a8065070e)))) (q (q (q (w 0x2dac0598b5b04f2 0x17042a388cd06ea 0x16640d382f305fe 0x1ef418c86870d06) (w 0x25b419d8957121a 0x1fd43ff887512be 0x2224336871d0fee 0x18cc4658a4d116a)) (q (w 0x400680330396 0x2ac19686228083 0xe001801b031a 0x6e00388e710e9) (w 0x20bc46180ad0fee 0x222456c82b70006 0xa9405e88cb116a 0x400680330082))) (q (q (w 0xaec01c400d9136 0xe15d80028067 0x1a82006c00d0089 0x6d441a85511032) (w 0x2d3404383151076 0x6340ea85390a6e 0xadc4ea884501b6 0x415280bd15b2)) (q (w 0x9ac61b8bbe8073 0x19b43fb896d0276 0x1c3a020c0011196 0x150414380410906) (w 0x82c34f4041874a 0x6ac3ac8a891236 0x1fdc3fa896d12ae 0x2a024c0011196))))) (q (q (q (q (w 0x1243358bf7040a 0x10442f8b73002a 0xe446588c7119a 0x56000800d074a) (w 0x239c42380ef105d 0x82442f403993aa 0x21d43ff871f0072 0x246c39688f9000e)) (q (w 0x1fdc4b681ab0eb2 0x231c5a387f512ae 0x1e4444847f11da 0x3446688cb002a) (w 0x20ba00ac0010a22 0x2f456c82b701a2 0x1064e9869e8073 0x1fd446688c312ae))) (q (q (w 0x5402b80390cd6 0x11fc3454039801a 0x222446388cd1186 0x13e400680150072) (w 0xe605a885e802b 0xe200ac0151135 0x1db4059891d085a 0x25b418c87f512ae)) (q (w 0xe600088cb0fee 0x23344608619036d 0x1d6418c85350072 0x21d44b6833b0356) (w 0x231c5ac871d0fee 0x232c52688b508f6 0xadc13b40398002 0x5401c80bd15b2)))) (q (q (q (w 0x78a01cc89b001a 0x247411482210ace 0x233405985650eda 0x255c3fe87cd0fca) (w 0x246c49087830fea 0x232c3fb896d0d06 0x446387ff0f7a 0x13e228828a8093)) (q (w 0xadc029c8e7105d 0x13c45d8049017a 0x1d6443a82730dea 0x25b4003840f0d0e) (w 0x75c47687f712be 0x231c461847b140a 0x544658a4d116a 0x4006803900ae))) (q (q (w 0x247a006c0451136 0x6449d80d918da 0x562be823b18fa 0x24ea001c0330005) (w 0x2f2a00cc9491766 0x15f400a84490a26 0x1b341af40338d96 0x83c05140398d96)) (q (w 0xf941c3840d0326 0x151c17981110c0a 0x1a8c0768499045a 0x22d4256838b0226) (w 0x1e6c2cc854106be 0x743a487f512ae 0x19ac3fb896d0322 0x21d42db83c70b72))))))) (q (q (q (q (q (q (w 0x231c303884700b6 0x232c01b85350b82 0x11c31240498002 0x231c46580370092) (w 0xb741af40498002 0x6ea027c6cb027a 0x20bc00880eb04fa 0x1d5439688f9009e)) (q (w 0xbfc44486f91236 0x22d4342801505e6 0x25b437189570e3e 0x129c25684b70972) (w 0x1ff43fa87ff10ea 0x19ac02d8a0f0fee 0x442388c71196 0x24ec08b89488023))) (q (q (w 0x2f2c2fd825b123e 0xce36580150066 0x260433689350175 0x29d4162880d0bda) (w 0x158c3128033116a 0x446388cb0022 0x4600688cd0092 0xef4060801904a1)) (q (w 0x2ee200cc57f0892 0x15fc2e080370c0e 0x12b42e081f68067 0x255c3fb896d14ea) (w 0x1263ff87bd0fea 0x181c1fc8af3135d 0x13e2e0803702fa 0xc6402ac62d0865)))) (q (q (q (w 0x17602381471292 0x11040cf85e90ca5 0x11c449d8199080a 0x252415a862d08de) (w 0x11e00080470206 0x12dc48e85fd0d3d 0x1a0c49b81191512 0x25b44ab890d0322)) (q (w 0x446587f70fea 0xe0409381b280bf 0x122c41781ad11be 0x2224462805f0cda) (w 0xcc4fb8019001e 0x217c2bf88cb001a 0x19b2007c0010006 0x11c44484850092))) (q (q (w 0x3412e800f116a 0x231c2bf88cd1196 0x1d82007c0010022 0x82008c203029a) (w 0x175c549832503da 0xda00cc02b023e 0x93a008c5c10022 0x20bc09e813f05ba)) (q (w 0x3c41f783f30062 0x1a1417982ff0602 0x21d44b68011141e 0x18940b0805b0fee) (w 0x4e436580151112 0x211c465845d0a22 0xac01b40118002 0x14c42f40158b82))))) (q (q (q (q (w 0x860868a8901d6 0x446581af0cd5 0x9f455e80528057 0x2a24010824b10be) (w 0x64462802b005e 0x1be43aa805d1112 0x255c38f868505fe 0x1304261896d0dc6)) (q (w 0x1fdc3fe87f50ffe 0x5445a866b141e 0x5600088cb118e 0x62c4068c030485) (w 0x54312805d028e 0x211c008803510ea 0x3400788cb118e 0x61c08f40118002))) (q (q (w 0x51c1cc8949056a 0x6bc46240158afe 0x21d44ab8a890032 0x1214336875d0fea) (w 0x22d400a8889009e 0x974001885f0276 0x4446588c70afe 0x29fa007c001001e)) (q (w 0x3c466401183de 0x741e884ee801f 0x1d8401e885f1732 0x1e4c37e81091512) (w 0x1bc448d87950876 0x18cc2e085cd0e92 0x9ac42f40158a6a 0x10ec376820b1512)))) (q (q (q (w 0x283c25b891b0f2a 0xe9428885f9002a 0x255c3fe87e5031e 0x25b40d581910fea) (w 0x211c43a866b0fee 0x18cc03881450012 0x10cc3a94015801e 0xe644fb80c118ca)) (q (w 0x16141338585118a 0x340078009002a 0x13ec3b08012802b 0x7d401640138a6a) (w 0xd9403b80fb0a3e 0x3429a81a50432 0x283a00cc001012a 0x1bf2010c5cd096e))) (q (q (w 0x217c5b981051512 0x1bc427b81b10026 0x63c42385f90a6a 0x6ac0c887f512ae) (w 0x8433587f712da 0x5402c80790012 0x1a7a009c00f0c66 0x17e431980190bda)) (q (w 0x24003801310ea 0x19ac3fb87f512ae 0x3c319801500f2 0x82c31b84ea8027) (w 0x246c256838b17fa 0x255c3fb8021116a 0x19ac3ff87bd0fea 0x1fdc4b681910356)))))) (q (q (q (q (q (w 0x231200ac0710cd6 0x3a43a98889022a 0x2400a88b5095a 0x1bb2009c00f0026) (w 0xc6418083ef02aa 0x3422e8c37117e 0x1fdc4b681ab0c66 0x5600080710cd6)) (q (w 0x17ac0908c410999 0x1a1407883e502d2 0x1d8400885c1141e 0x51443a814d1246) (w 0x1fdc4b681ab0c66 0x14d428880710cd6 0x7b45c540198002 0xf42db85bf06ca))) (q (q (w 0x4fc0c2814d0ec2 0x5429a8019023a 0x18cc22e85110272 0x240068013001e) (w 0x121433940158002 0x1c43d440198872 0x4240084021801e 0x13042e08011923a)) (q (w 0xbac17980ed0d0a 0x1a8c59f83150302 0x25b411c8923045a 0x19ac3fa89570fee) (w 0x1734008402b916a 0x6448e40118b82 0x1e4c00886830982 0x1db401588890872)))) (q (q (q (w 0x211c45a8875151e 0x1ef40d580150042 0x1ffc4b687e512ae 0x19ac3fb87fd0fea) (w 0x18cc0068071028a 0x560048013001e 0x1d4a00cc0130275 0x16144a4810300aa)) (q (w 0x23140aa81f11112 0x43198c37116a 0x283c10389e28043 0x222421c8b610022) (w 0x2a3c43a876d0056 0x1c3f289570356 0x1fdc3fe87f512da 0x1ca008c8b50cd6))) (q (q (w 0x14d400885630206 0x540d080190042 0x3c00680130012 0x4627c800f919a) (w 0x81444480ff0015 0x19b408580bb090a 0x283c40685631302 0x22d425680370632)) (q (w 0x3c45d88cb0022 0x14443a400b8002 0x211c507805b0b82 0x4445a84ad00e2) (w 0x69c46388bb1196 0x4e000800f0016 0xbac0a981071111 0x170443a8329003a))))) (q (q (q (q (w 0x3b450782f305f2 0x232c00888b5095a 0x231c30c85351176 0x4c007800b034e) (w 0x37c03c40118002 0x69c30c80130022 0x5e2005c00f0016 0x3e365802509ba)) (q (w 0x4654983070071 0x95422381ed0245 0xc5442c4013986a 0x16fc0f6811e802b) (w 0x2cfc2f6803f023a 0x60c05c40198716 0x175c08d401d8296 0x274097402182e6))) (q (q (w 0x6e428c8515051a 0x122428a402582f6 0x5944d1804300d2 0x130434183f1004a) (w 0x1b8c4c5891d045e 0x2a3c3ff87bd0ffa 0x240c399870d12da 0x1bdc00286fd0e56)) (q (w 0x267c0e4890d1512 0x1fdc3d587f512ae 0x9600088cb0cd6 0xbfc34282011419) (w 0x117442f8b73004a 0x25b400588c3001a 0x4465866b0fee 0x8401484ee804b)))) (q (q (q (w 0x23344d6838a8057 0x240c00c86d2805b 0x2a24293852b0a5a 0xac42f80250392) (w 0x21d40068633005a 0x255c4cf87f7000e 0x2c461866b0fea 0x6600088cd1196)) (q (w 0x2e3c28c848903d1 0x29a4301854707e2 0xe2c2568a750226 0x1ef4547899f0032) (w 0x1fd43ff896d12ae 0x2c461866b0fee 0x446588cd0c66 0x26c00a82ea8033))) (q (q (w 0x12241ab8b6b1246 0x268c021806908b6 0x1426081650d06 0x1bdc48e870d0e66) (w 0x267c0e48a891206 0x1ffc4ab890d0f7a 0x44658a8f0fea 0x7c10e8188800b)) (q (w 0x97400b82c702fe 0x3cc0cb8004802b 0x217c5b987ab002a 0xa40158be50f2e) (w 0x262c00388750042 0x230c006845d12da 0x445a88cb0016 0x22c095801c800b)))))))) (q (q (q (q (q (w 0x97400b82c702fe 0x1fd44ab8768802b 0x1f41464017919a 0x19742a2885f00fe) (w 0x5c002802b0cb6 0x21d4486882f0ada 0x255c4cf87f7000e 0x5405d866d0fea)) (q (w 0x642b18bdf07b2 0x2c46188b5001a 0x12400088cd1196 0x97400a80bb0cda) (w 0x642b18bdf07b2 0x233400588c3001a 0x1600088b51196 0x1b2c00940158276))) (q (q (w 0x4c12b835e8027 0xe2c35185ed062a 0x4433587f512ae 0x19ac3fb800710ea) (w 0x400288cb119a 0x2f7c00783d88023 0x2c461800d0022 0x70c3d54005800a)) (q (w 0x12dc37a83cb0922 0x64418c89370b4a 0x3e01b896d0fa6 0x2314007881914d1) (w 0x230c00289ad1846 0x5446588cd0016 0x12a002c1a70002 0x104466400f8002)))) (q (q (q (w 0x231c47a87f512ae 0x4600588c3000a 0x142c274850d0bc9 0xdc076832905e6) (w 0x22d400784ad0b82 0x1fdc4b6800710ea 0x4445d88c311ea 0x14463800b00ae)) (q (w 0x4427c80011196 0x3e0008838800b 0x21fa008c0010625 0x40cf40138002) (w 0x5600280448003 0x5e05e875715b1 0x412e80110765 0x5c08f80f9007a))) (q (q (w 0x68c58387bf009a 0x239c05088f7084a 0x5405e82a5011e 0x4615b882e8003) (w 0x340008017802a 0x6f456c4001808a 0x9c008400d817a 0x5400080bd054a)) (q (w 0xc56c4001808a 0x11400a8001017a 0x1fdc00d80088003 0x22d402b80230cd2) (w 0x2f400240038002 0x2b6400240038006 0xe00b80030013 0xc15b800d105d))))) (q (q (q (w 0x1c3fb4003800a 0x21d403080790cd2 0x2f44ea80af014e 0x240008003000a) (w 0x2605e800a800f 0x405788e70025 0xc19e80070006 0x3c15b800a8003)) (q (w 0x2400380030002 0x148c1a640018006 0x94c5eb8bd90076 0x73c01e82fb0cc6) (w 0x63427b84fb0346 0x2b640018001037a 0x11400282a5017a 0x0))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z536 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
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
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h50 h58 h59 h61 h64 h90 h96 h105 h107 h108 h111 h114 h122 h123 h125
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u32 := (R u96 Z1587 96)
  have u43 := (R u107 Z2170 107)
  have u47 := (R u111 Z2382 111)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3925 u50 50) u114 114)
  have u66 := (R (R Z3926 u50 50) u114 114)
  have u3 := (R (R Z3965 u50 50) u114 114)
  have u67 := (R (R Z3966 u50 50) u114 114)
  have u8 := (R (R Z4001 u50 50) u114 114)
  have u72 := (R (R Z4002 u50 50) u114 114)
  have u26 := (R (R (R Z4056 u50 50) u90 90) u114 114)
  have good : Claims4 f s2294722 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3864,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u6 Z1076 6),(R u70 Z1944 70),Z2823⟩,⟨⟨Z486,Z4089,Z486,Z486⟩,(R (R u26 Z1292 26) u58 58),Z2238,Z3158⟩,⟨(R u70 Z676 70),(R u26 Z1500 26),(R u111 (R u107 Z2419 107) 111),Z3385⟩,⟨(R Z924 u3 3),(R (R Z1742 u66 66) u114 114),Z2681,Z3641⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3886,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u7 Z1118 7),(R u111 (R u71 Z1999 71) 111),Z2847⟩,⟨⟨Z540,Z4119,Z540,Z540⟩,(R Z1373 u123 123),Z2311,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨(R u111 (R u71 Z727 71) 111),(R Z1555 u32 32),(R u111 Z2470 111),Z3439⟩,⟨Z951,(R u107 Z1789 107),Z2712,Z3710⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4037,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1158,Z2043,(R Z2884 u64 64)⟩,⟨⟨Z590,Z4146,Z590,Z590⟩,Z1409,Z2343,(R u96 Z3305 96)⟩,⟨(R u1 Z798 1),(R u96 Z1617 96),Z2594,Z3509⟩,⟨Z984,(R Z1849 u108 108),Z2753,Z3767⟩⟩,⟨⟨⟨(R u26 Z433 26),Z4071,(R u26 Z433 26),(R u26 Z433 26)⟩,(R u57 (R u26 Z1220 26) 57),(R Z2138 u58 58),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u6 Z638 6),Z4162,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1465,Z2371,Z3333⟩,⟨(R u26 Z847 26),(R u65 Z1670 65),(R Z2646 u123 123),Z3570⟩,⟨Z1034,(R Z1900 u69 69),Z2794,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3874,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1089 70),(R u70 Z1951 70),Z2834⟩,⟨⟨(R u107 Z504 107),(R (R Z4106 u50 50) u114 114),(R u107 Z504 107),(R u107 Z504 107)⟩,(R Z1344 u59 59),Z2242,(R (R Z3183 u58 58) u61 61)⟩,⟨Z686,(R u96 Z1511 96),(R u111 Z2424 111),Z3408⟩,⟨Z929,Z1746,Z2691,Z3654⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4021,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1127 7),(R u111 (R u71 Z2004 71) 111),Z2854⟩,⟨⟨Z553,Z4132,Z553,Z553⟩,(R u26 Z1378 26),Z2330,(R u111 Z3247 111)⟩,⟨Z739,(R u96 Z1564 96),(R u57 Z2499 57),Z3446⟩,⟨Z962,Z1820,Z2727,Z3729⟩⟩,⟨⟨⟨Z391,Z4042,Z391,Z391⟩,(R (R Z1184 u8 8) u32 32),Z2054,Z2896⟩,⟨⟨(R Z602 u5 5),(R (R Z4150 u50 50) u114 114),(R Z602 u5 5),(R Z602 u5 5)⟩,(R u96 Z1419 96),Z2351,(R u96 Z3309 96)⟩,⟨(R u1 Z811 1),(R u96 Z1628 96),(R Z2615 u59 59),Z3519⟩,⟨Z993,Z1857,Z2761,Z3786⟩⟩,⟨⟨⟨(R Z443 u2 2),Z4075,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u57 Z1229 57),(R Z2143 u58 58),(R (R (R Z3073 u58 58) u59 59) u64 64)⟩,⟨⟨(R u6 Z647 6),Z4166,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1476 u125 125),Z2377,Z3341⟩,⟨(R (R Z892 u66 66) u90 90),(R u65 Z1682 65),Z2654,Z3577⟩,⟨Z1041,(R u6 Z1912 6),(R Z2804 u114 114),Z3833⟩⟩⟩,⟨⟨⟨⟨Z161,Z3878,Z161,Z161⟩,(R u70 Z1097 70),(R u7 Z1974 7),Z2838⟩,⟨⟨(R u107 Z513 107),Z4110,(R u107 Z513 107),(R u107 Z513 107)⟩,Z1351,Z2281,Z3204⟩,⟨(R u7 Z700 7),(R u96 Z1523 96),Z2435,Z3417⟩,⟨Z937,(R u107 Z1774 107),(R Z2695 u114 114),Z3686⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4026,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u71 Z1142 71),Z2019,Z2858⟩,⟨⟨Z559,Z4137,Z559,Z559⟩,Z1385,Z2334,(R u96 Z3294 96)⟩,⟨(R (R Z763 u8 8) u32 32),(R u96 Z1569 96),(R u57 Z2506 57),Z3488⟩,⟨Z972,Z1828,Z2736,Z3739⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4046,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1193,(R u57 Z2070 57),Z2907⟩,⟨⟨Z618,Z4154,Z618,Z618⟩,Z1428,Z2361,Z3318⟩,⟨(R u65 Z828 65),(R u96 Z1637 96),Z2624,Z3545⟩,⟨Z1000,Z1881,(R Z2776 u50 50),Z3799⟩⟩,⟨⟨⟨Z460,Z4081,Z460,Z460⟩,(R u121 Z1257 121),(R (R (R Z2167 u105 105) u108 108) u122 122),(R (R Z3078 u58 58) u64 64)⟩,⟨(R u6 Z653 6),(R Z1480 u125 125),(R u111 (R u107 Z2409 107) 111),Z3372⟩,⟨Z898,Z1695,Z2664,Z3593⟩,⟨(R Z1051 u69 69),(R u6 Z1921 6),Z2808,Z3841⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3882,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u70 Z1103 70),(R u71 Z1991 71),Z2843⟩,⟨⟨Z527,Z4115,Z527,Z527⟩,Z1365,(R (R Z2300 u47 47) u61 61),(R Z3208 u125 125)⟩,⟨(R u71 Z720 71),Z1549,(R (R Z2459 u47 47) u64 64),Z3432⟩,⟨(R Z947 u67 67),(R u107 Z1780 107),Z2700,Z3701⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4030,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1152 71),Z2028,Z2863⟩,⟨⟨(R Z577 u108 108),Z4142,(R Z577 u108 108),(R Z577 u108 108)⟩,Z1395,Z2339,Z3301⟩,⟨Z778,Z1576,(R u121 Z2529 121),Z3501⟩,⟨Z976,Z1837,(R Z2748 u125 125),Z3759⟩⟩,⟨⟨⟨Z421,Z4066,Z421,Z421⟩,(R u96 Z1200 96),(R u57 Z2083 57),Z2911⟩,⟨⟨(R Z627 u69 69),Z4158,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1453 u61 61),Z2366,Z3323⟩,⟨(R u65 Z835 65),(R u1 Z1647 1),(R Z2641 u123 123),Z3564⟩,⟨Z1009,Z1889,Z2783,Z3816⟩⟩,⟨⟨⟨Z474,Z4085,Z474,Z474⟩,(R Z1263 u90 90),Z2234,(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨(R u70 Z668 70),(R u26 Z1488 26),(R u111 (R u107 Z2414 107) 111),Z3378⟩,⟨Z905,Z1720,(R Z2668 u50 50),Z3610⟩,⟨(R u6 Z1067 6),(R u70 Z1935 70),Z2817,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3866,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u6 Z1077 6),(R u70 Z1946 70),Z2824⟩,⟨⟨(R (R Z496 u3 3) u43 43),Z4102,(R (R Z496 u3 3) u43 43),(R (R Z496 u3 3) u43 43)⟩,(R (R u26 Z1293 26) u58 58),Z2239,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨(R u70 Z677 70),(R Z1505 u32 32),(R u111 (R u107 Z2420 107) 111),Z3386⟩,⟨Z925,(R (R Z1743 u66 66) u114 114),Z2682,Z3644⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4015,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u7 Z1120 7),(R u71 Z2000 71),Z2849⟩,⟨⟨Z550,Z4120,Z550,Z550⟩,(R Z1374 u123 123),(R u111 Z2317 111),(R (R (R (R Z3234 u47 47) u59 59) u61 61) u64 64)⟩,⟨(R u71 Z729 71),(R u96 Z1561 96),(R u111 Z2471 111),Z3441⟩,⟨Z952,(R Z1795 u67 67),Z2713,Z3713⟩⟩,⟨⟨⟨(R u1 Z377 1),Z4039,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1163,Z2045,(R Z2885 u64 64)⟩,⟨⟨Z596,(R (R Z4147 u50 50) u114 114),Z596,Z596⟩,Z1410,Z2345,(R u96 Z3306 96)⟩,⟨(R u1 Z802 1),(R u96 Z1620 96),Z2595,Z3510⟩,⟨Z986,(R Z1850 u108 108),Z2755,Z3773⟩⟩,⟨⟨⟨Z434,Z4072,Z434,Z434⟩,(R u57 (R u26 Z1223 26) 57),(R Z2140 u58 58),(R u121 Z2943 121)⟩,⟨⟨(R u6 Z641 6),Z4163,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1466,Z2372,Z3335⟩,⟨(R u26 Z856 26),(R u65 Z1673 65),Z2647,Z3572⟩,⟨Z1035,(R Z1901 u69 69),(R Z2800 u114 114),Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3875,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1091 70),Z1952,Z2835⟩,⟨⟨Z506,Z4107,Z506,Z506⟩,(R Z1345 u59 59),Z2243,(R (R Z3184 u58 58) u64 64)⟩,⟨(R u7 Z688 7),Z1516,(R u111 (R u107 Z2425 107) 111),Z3412⟩,⟨Z931,Z1752,Z2692,Z3656⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4023,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1129 7),Z2011,Z2855⟩,⟨⟨Z554,(R (R Z4133 u50 50) u114 114),Z554,Z554⟩,(R u26 Z1379 26),Z2331,(R u111 Z3257 111)⟩,⟨Z746,(R u96 Z1565 96),(R u57 Z2502 57),Z3469⟩,⟨Z963,Z1823,Z2729,Z3733⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4043,(R u65 Z396 65),(R u65 Z396 65)⟩,(R (R Z1187 u8 8) u32 32),(R Z2059 u72 72),Z2898⟩,⟨⟨Z609,(R (R Z4151 u50 50) u114 114),Z609,Z609⟩,(R u96 Z1420 96),Z2356,(R u96 Z3310 96)⟩,⟨(R u65 Z821 65),(R u96 Z1634 96),(R Z2616 u59 59),Z3521⟩,⟨Z995,Z1869,Z2762,Z3787⟩⟩,⟨⟨⟨Z448,Z4076,Z448,Z448⟩,(R u57 Z1231 57),Z2161,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨(R u6 Z648 6),Z4167,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1477 u125 125),Z2378,Z3351⟩,⟨(R (R (R Z895 u66 66) u90 90) u114 114),(R Z1687 u105 105),Z2655,Z3579⟩,⟨Z1043,(R u6 Z1915 6),(R Z2805 u114 114),Z3835⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3879,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u70 Z1099 70),(R u7 Z1977 7),Z2839⟩,⟨⟨(R u107 Z516 107),Z4111,(R u107 Z516 107),(R u107 Z516 107)⟩,Z1356,Z2283,(R (R Z3205 u122 122) u125 125)⟩,⟨(R u7 Z703 7),(R Z1532 u90 90),Z2446,Z3424⟩,⟨Z939,Z1775,(R Z2696 u114 114),Z3689⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4027,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u71 Z1146 71),Z2022,Z2859⟩,⟨⟨Z561,Z4139,Z561,Z561⟩,(R u26 Z1389 26),Z2335,Z3295⟩,⟨(R u96 Z771 96),Z1571,(R Z2511 u50 50),Z3489⟩,⟨Z973,Z1829,Z2739,Z3746⟩⟩,⟨⟨⟨(R u65 Z408 65),Z4047,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u96 Z1194 96),(R u57 Z2072 57),Z2908⟩,⟨⟨Z619,Z4155,Z619,Z619⟩,Z1431,Z2362,Z3319⟩,⟨(R u65 Z830 65),(R u96 Z1638 96),Z2632,Z3546⟩,⟨Z1001,Z1883,(R Z2779 u50 50),Z3803⟩⟩,⟨⟨⟨(R (R Z468 u66 66) u90 90),Z4082,(R (R Z468 u66 66) u90 90),(R (R Z468 u66 66) u90 90)⟩,(R u121 Z1258 121),(R (R Z2168 u105 105) u122 122),Z3096⟩,⟨(R u70 Z661 70),Z1481,(R u111 Z2410 111),Z3373⟩,⟨Z900,Z1698,Z2665,Z3595⟩,⟨(R Z1053 u69 69),(R u6 Z1923 6),Z2811,Z3854⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3883,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,Z1105,(R u111 (R u71 Z1993 71) 111),Z2844⟩,⟨⟨Z528,(R (R Z4116 u50 50) u114 114),Z528,Z528⟩,(R Z1370 u123 123),(R (R Z2302 u47 47) u61 61),(R (R Z3209 u122 122) u125 125)⟩,⟨(R u111 (R u71 Z721 71) 111),Z1550,(R (R Z2460 u47 47) u64 64),Z3433⟩,⟨(R Z948 u67 67),(R u107 Z1783 107),Z2703,Z3703⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4031,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1153 71),(R Z2033 u8 8),Z2865⟩,⟨⟨(R Z578 u108 108),Z4143,(R Z578 u108 108),(R Z578 u108 108)⟩,(R u96 Z1406 96),Z2340,Z3302⟩,⟨(R u96 Z781 96),Z1578,(R u121 Z2531 121),Z3505⟩,⟨Z977,Z1841,(R Z2750 u125 125),Z3760⟩⟩,⟨⟨⟨(R u26 Z424 26),Z4068,(R u26 Z424 26),(R u26 Z424 26)⟩,(R u96 Z1204 96),(R Z2086 u43 43),(R u57 Z2926 57)⟩,⟨⟨(R Z628 u69 69),Z4159,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1459,Z2367,Z3325⟩,⟨(R u65 Z837 65),(R u1 Z1650 1),(R Z2642 u123 123),Z3566⟩,⟨Z1013,Z1890,Z2787,Z3817⟩⟩,⟨⟨⟨Z475,Z4086,Z475,Z475⟩,(R u26 Z1275 26),Z2235,(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨(R u70 Z670 70),Z1490,(R u111 (R u107 Z2415 107) 111),Z3380⟩,⟨Z907,Z1721,Z2678,Z3613⟩,⟨(R u6 Z1069 6),(R u70 Z1938 70),Z2819,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3868,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1079,(R u70 Z1949 70),Z2829⟩,⟨⟨(R (R Z500 u3 3) u43 43),Z4104,(R (R Z500 u3 3) u43 43),(R (R Z500 u3 3) u43 43)⟩,(R (R u26 Z1294 26) u58 58),Z2240,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨(R u70 Z679 70),(R u96 Z1509 96),(R u111 (R u107 Z2421 107) 111),Z3388⟩,⟨Z926,(R (R Z1744 u66 66) u114 114),Z2683,Z3645⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4017,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u7 Z1122 7),(R u111 (R u71 Z2002 71) 111),Z2850⟩,⟨⟨Z551,Z4121,Z551,Z551⟩,Z1375,(R (R Z2327 u105 105) u125 125),(R (R (R Z3237 u47 47) u59 59) u61 61)⟩,⟨(R u111 (R u71 Z730 71) 111),(R u96 Z1562 96),(R Z2487 u108 108),Z3443⟩,⟨Z953,Z1799,(R Z2721 u61 61),Z3715⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4040,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1170,Z2049,Z2889⟩,⟨⟨Z599,(R (R Z4148 u50 50) u114 114),Z599,Z599⟩,Z1411,Z2346,Z3307⟩,⟨(R u1 Z804 1),(R u96 Z1623 96),Z2598,Z3512⟩,⟨Z987,(R Z1851 u108 108),Z2756,Z3774⟩⟩,⟨⟨⟨(R u26 Z437 26),Z4073,(R u26 Z437 26),(R u26 Z437 26)⟩,(R u57 (R u26 Z1225 26) 57),(R Z2141 u58 58),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u6 Z642 6),Z4164,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1468,Z2374,Z3337⟩,⟨(R (R Z868 u2 2) u50 50),(R u65 Z1676 65),Z2652,Z3574⟩,⟨Z1037,Z1905,(R Z2801 u114 114),Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3876,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1093 70),Z1958,Z2836⟩,⟨⟨(R u107 Z507 107),Z4108,(R u107 Z507 107),(R u107 Z507 107)⟩,(R Z1346 u59 59),(R Z2247 u43 43),Z3198⟩,⟨(R u7 Z694 7),Z1517,(R u111 (R u107 Z2427 107) 111),Z3413⟩,⟨Z933,(R (R Z1768 u3 3) u43 43),Z2693,Z3663⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4024,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u7 Z1130 7),Z2013,Z2856⟩,⟨⟨Z556,Z4134,Z556,Z556⟩,Z1383,Z2332,(R (R Z3259 u123 123) u125 125)⟩,⟨Z752,(R u96 Z1566 96),(R u57 Z2503 57),Z3470⟩,⟨Z965,Z1824,Z2730,Z3735⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4044,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1190,(R Z2061 u72 72),Z2903⟩,⟨⟨Z612,(R (R Z4152 u50 50) u114 114),Z612,Z612⟩,Z1421,Z2358,Z3311⟩,⟨(R u65 Z824 65),(R u96 Z1635 96),(R Z2619 u59 59),Z3524⟩,⟨Z998,(R Z1874 u5 5),Z2767,Z3789⟩⟩,⟨⟨⟨Z451,Z4078,Z451,Z451⟩,(R u57 Z1232 57),(R (R (R Z2164 u105 105) u108 108) u122 122),(R (R (R Z3075 u58 58) u59 59) u64 64)⟩,⟨(R u6 Z650 6),(R Z1478 u125 125),Z2379,Z3353⟩,⟨(R (R (R Z896 u66 66) u90 90) u114 114),Z1693,Z2656,Z3589⟩,⟨Z1045,(R u6 Z1918 6),Z2806,Z3837⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3880,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,(R u70 Z1100 70),(R Z1979 u47 47),Z2840⟩,⟨⟨(R u107 Z519 107),Z4112,(R u107 Z519 107),(R u107 Z519 107)⟩,Z1360,(R (R Z2297 u47 47) u61 61),(R (R Z3206 u122 122) u125 125)⟩,⟨(R u71 Z714 71),Z1534,(R (R Z2456 u47 47) u64 64),Z3425⟩,⟨Z942,(R u107 Z1777 107),(R Z2697 u114 114),Z3690⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4028,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u71 Z1148 71),Z2023,Z2860⟩,⟨⟨(R Z575 u108 108),(R (R Z4140 u50 50) u114 114),(R Z575 u108 108),(R Z575 u108 108)⟩,(R u26 Z1390 26),Z2336,(R u96 Z3297 96)⟩,⟨(R u96 Z775 96),Z1572,(R u121 Z2525 121),Z3491⟩,⟨Z974,Z1832,Z2745,Z3756⟩⟩,⟨⟨⟨(R u65 Z411 65),Z4063,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1196,(R u57 Z2074 57),Z2909⟩,⟨⟨Z622,Z4156,Z622,Z622⟩,(R Z1450 u61 61),Z2363,Z3320⟩,⟨(R u65 Z832 65),(R u96 Z1639 96),Z2636,Z3550⟩,⟨Z1002,Z1884,Z2781,Z3810⟩⟩,⟨⟨⟨(R (R Z472 u66 66) u90 90),(R (R Z4083 u50 50) u114 114),(R (R Z472 u66 66) u90 90),(R (R Z472 u66 66) u90 90)⟩,(R u121 Z1260 121),(R u111 (R u107 Z2214 107) 111),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨(R u70 Z664 70),(R u26 Z1486 26),(R u111 Z2412 111),Z3375⟩,⟨Z902,Z1704,Z2666,Z3598⟩,⟨Z1057,(R u6 Z1924 6),Z2814,Z3858⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3884,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,Z1110,(R u71 Z1994 71),Z2845⟩,⟨⟨Z536,Z4117,Z536,Z536⟩,(R Z1371 u123 123),(R u111 Z2304 111),Z3211⟩,⟨(R u71 Z723 71),Z1552,(R Z2461 u64 64),Z3434⟩,⟨(R Z949 u67 67),Z1784,Z2706,Z3707⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4033,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u71 Z1155 71),(R Z2034 u8 8),(R Z2880 u64 64)⟩,⟨⟨(R Z579 u108 108),Z4144,(R Z579 u108 108),(R Z579 u108 108)⟩,(R u96 Z1407 96),Z2341,(R u96 Z3303 96)⟩,⟨(R u96 Z784 96),Z1579,(R u121 Z2532 121),Z3506⟩,⟨Z979,(R Z1846 u108 108),(R Z2751 u125 125),Z3762⟩⟩,⟨⟨⟨Z425,Z4069,Z425,Z425⟩,(R u96 Z1207 96),Z2117,(R u57 Z2927 57)⟩,⟨⟨Z633,Z4160,Z633,Z633⟩,Z1460,Z2368,Z3328⟩,⟨Z840,(R u1 Z1658 1),(R Z2644 u123 123),Z3568⟩,⟨(R Z1027 u5 5),Z1892,Z2788,Z3823⟩⟩,⟨⟨⟨Z477,Z4087,Z477,Z477⟩,(R u26 Z1286 26),Z2236,(R (R Z3103 u108 108) u123 123)⟩,⟨(R u70 Z673 70),Z1491,(R u111 Z2416 111),Z3382⟩,⟨Z913,Z1724,Z2679,Z3620⟩,⟨(R u6 Z1073 6),(R u70 Z1940 70),Z2820,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3873,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u70 Z1086 70),(R u70 Z1950 70),Z2833⟩,⟨⟨Z503,Z4105,Z503,Z503⟩,Z1322,Z2241,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨Z682,(R u96 Z1510 96),(R u111 Z2422 111),Z3390⟩,⟨Z928,(R (R Z1745 u66 66) u114 114),Z2690,Z3653⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4020,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1124 7),(R u71 Z2003 71),Z2853⟩,⟨⟨Z552,Z4122,Z552,Z552⟩,(R u26 Z1377 26),Z2329,(R u111 Z3245 111)⟩,⟨(R u111 (R u71 Z732 71) 111),(R u96 Z1563 96),Z2488,Z3445⟩,⟨Z955,Z1819,(R Z2725 u61 61),Z3725⟩⟩,⟨⟨⟨(R u1 Z386 1),(R (R Z4041 u50 50) u114 114),(R u1 Z386 1),(R u1 Z386 1)⟩,Z1176,Z2051,Z2890⟩,⟨⟨(R Z601 u5 5),(R (R Z4149 u50 50) u114 114),(R Z601 u5 5),(R Z601 u5 5)⟩,(R u96 Z1418 96),Z2348,(R u96 Z3308 96)⟩,⟨(R u1 Z808 1),(R u96 Z1626 96),Z2607,Z3517⟩,⟨Z992,Z1852,Z2757,Z3784⟩⟩,⟨⟨⟨(R u26 Z440 26),Z4074,(R u26 Z440 26),(R u26 Z440 26)⟩,(R u57 (R u26 Z1226 26) 57),(R Z2142 u58 58),Z3052⟩,⟨⟨(R u6 Z644 6),Z4165,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1471,Z2376,Z3339⟩,⟨Z872,(R u65 Z1679 65),Z2653,Z3575⟩,⟨Z1039,(R u6 Z1909 6),(R Z2802 u114 114),Z3830⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3877,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u70 Z1095 70),(R u7 Z1968 7),Z2837⟩,⟨⟨(R u107 Z510 107),Z4109,(R u107 Z510 107),(R u107 Z510 107)⟩,(R Z1348 u59 59),Z2276,Z3200⟩,⟨(R u7 Z697 7),(R u96 Z1522 96),(R u111 Z2432 111),Z3415⟩,⟨Z935,(R (R Z1770 u3 3) u43 43),(R Z2694 u114 114),Z3670⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R Z4025 u50 50) u114 114),(R u7 Z295 7),(R u7 Z295 7)⟩,(R u71 Z1139 71),Z2016,Z2857⟩,⟨⟨Z558,Z4136,Z558,Z558⟩,Z1384,Z2333,Z3292⟩,⟨(R (R Z760 u8 8) u32 32),(R u96 Z1567 96),(R u57 Z2505 57),Z3472⟩,⟨Z966,Z1825,Z2733,Z3737⟩⟩,⟨⟨⟨(R u65 Z402 65),Z4045,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u96 Z1191 96),(R Z2062 u72 72),Z2906⟩,⟨⟨Z616,Z4153,Z616,Z616⟩,(R Z1425 u90 90),Z2360,Z3317⟩,⟨(R u65 Z826 65),(R u96 Z1636 96),Z2623,Z3534⟩,⟨Z999,(R Z1875 u5 5),Z2768,Z3792⟩⟩,⟨⟨⟨Z454,Z4079,Z454,Z454⟩,(R u121 Z1255 121),(R (R (R Z2166 u105 105) u108 108) u122 122),(R (R Z3076 u58 58) u59 59)⟩,⟨(R u6 Z651 6),(R Z1479 u125 125),Z2381,Z3357⟩,⟨(R (R (R Z897 u66 66) u90 90) u114 114),Z1694,Z2657,Z3591⟩,⟨Z1048,(R u6 Z1920 6),Z2807,Z3840⟩⟩⟩,⟨⟨⟨⟨Z187,Z3881,Z187,Z187⟩,(R u70 Z1102 70),(R u71 Z1988 71),Z2841⟩,⟨⟨(R Z521 u67 67),Z4114,(R Z521 u67 67),(R Z521 u67 67)⟩,Z1362,(R (R Z2299 u47 47) u61 61),(R (R Z3207 u122 122) u125 125)⟩,⟨(R u71 Z717 71),Z1547,(R (R Z2458 u47 47) u64 64),Z3427⟩,⟨(R Z945 u67 67),Z1778,(R Z2699 u114 114),Z3696⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4029,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1150 71),Z2025,Z2862⟩,⟨⟨(R Z576 u108 108),Z4141,(R Z576 u108 108),(R Z576 u108 108)⟩,(R u26 Z1391 26),Z2337,(R u96 Z3299 96)⟩,⟨(R u96 Z777 96),Z1575,(R u121 Z2528 121),Z3495⟩,⟨Z975,Z1835,(R Z2747 u125 125),Z3758⟩⟩,⟨⟨⟨(R Z417 u105 105),Z4065,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u96 Z1198 96),(R u57 Z2081 57),Z2910⟩,⟨⟨Z625,Z4157,Z625,Z625⟩,(R Z1451 u61 61),Z2365,Z3321⟩,⟨(R u65 Z834 65),Z1640,Z2639,Z3563⟩,⟨Z1003,Z1886,Z2782,Z3811⟩⟩,⟨⟨⟨(R (R Z473 u66 66) u90 90),Z4084,(R (R Z473 u66 66) u90 90),(R (R Z473 u66 66) u90 90)⟩,(R u121 Z1261 121),(R (R (R u107 (R Z2220 u105 105) 107) u108 108) u123 123),(R (R Z3100 u122 122) u123 123)⟩,⟨(R u70 Z667 70),(R u26 Z1487 26),(R u111 (R u107 Z2413 107) 111),Z3376⟩,⟨Z903,(R (R Z1716 u2 2) u50 50),Z2667,Z3602⟩,⟨(R u6 Z1063 6),(R u6 Z1925 6),Z2815,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3885,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u7 Z1116 7),(R u71 Z1997 71),Z2846⟩,⟨⟨Z538,Z4118,Z538,Z538⟩,(R Z1372 u123 123),(R u111 Z2306 111),(R (R (R (R Z3232 u47 47) u59 59) u61 61) u64 64)⟩,⟨(R u71 Z726 71),Z1553,(R u111 Z2464 111),Z3437⟩,⟨(R Z950 u67 67),(R u107 Z1786 107),Z2707,Z3708⟩⟩,⟨⟨⟨Z368,Z4036,Z368,Z368⟩,(R u71 Z1156 71),Z2038,(R Z2881 u64 64)⟩,⟨⟨Z580,Z4145,Z580,Z580⟩,(R u96 Z1408 96),Z2342,Z3304⟩,⟨(R Z787 u72 72),(R u96 Z1614 96),(R Z2537 u114 114),Z3508⟩,⟨Z981,(R Z1847 u108 108),(R Z2752 u125 125),Z3763⟩⟩,⟨⟨⟨(R u26 Z431 26),(R (R Z4070 u50 50) u114 114),(R u26 Z431 26),(R u26 Z431 26)⟩,(R Z1212 u72 72),Z2124,(R u57 Z2928 57)⟩,⟨⟨(R u6 Z635 6),Z4161,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1462,Z2369,Z3331⟩,⟨Z845,(R u1 Z1659 1),(R Z2645 u123 123),Z3569⟩,⟨Z1032,Z1895,Z2793,Z3824⟩⟩,⟨⟨⟨Z480,Z4088,Z480,Z480⟩,(R (R u26 Z1291 26) u58 58),Z2237,(R (R Z3104 u108 108) u122 122)⟩,⟨(R u70 Z674 70),(R u26 Z1499 26),(R u111 Z2418 111),Z3384⟩,⟨Z916,Z1730,Z2680,Z3633⟩,⟨(R u6 Z1074 6),(R u70 Z1941 70),Z2821,Z3863⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
