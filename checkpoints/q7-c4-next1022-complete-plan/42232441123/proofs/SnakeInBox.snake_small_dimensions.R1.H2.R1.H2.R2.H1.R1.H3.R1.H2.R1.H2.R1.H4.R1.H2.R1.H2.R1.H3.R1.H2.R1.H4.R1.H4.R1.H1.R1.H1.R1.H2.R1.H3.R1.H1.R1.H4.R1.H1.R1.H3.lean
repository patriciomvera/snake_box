import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s2457613 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 14630469656) (lf 155653) (lf 155653)) (lf 837765199746654370) (lf 15906480325) (lf 206716306915384)) (node (node (lf 1695903) (lf 126458199326806) (lf 1695903) (lf 1695903)) (lf 12550840499) (lf 9003002018649834406036) (lf 3178801)) (node (lf 84628054252200188107194376) (lf 855787295844221098) (lf 14832853149) (lf 3285391)) (node (lf 10805829789) (lf 97926090784102505085681668) (lf 1071983720075411622) (lf 1089662))) (node (node (node (lf 73733) (lf 11275305000) (lf 73733) (lf 73733)) (lf 11611234469) (lf 16040714443) (lf 3252619)) (node (node (lf 3422773267) (lf 15704506474) (lf 3422773267) (lf 3422773267)) (lf 103916265447573) (lf 999917878962176150) (lf 3359035)) (node (lf 120409073901723) (lf 8389107741) (lf 14967038159) (lf 3187075)) (node (lf 3557105701) (lf 127008023060679) (lf 1071986469458690250) (lf 14228185172))) (node (node (node (lf 1630343) (lf 117659958689846) (lf 1630343) (lf 1630343)) (lf 4228243495) (lf 6107619411) (lf 3162383)) (node (lf 83417800140907063963435012) (lf 101717107859607) (lf 14564384981) (lf 3244363)) (node (lf 12684861595) (lf 69823216705583) (lf 876643) (lf 1105925)) (node (lf 100617059377319) (lf 936859236700815496) (lf 69826438324327) (lf 11274616849))) (node (node (node (lf 1679517) (lf 116561655005256) (lf 1679517) (lf 1679517)) (lf 11879702701) (lf 51132995625029) (lf 3244315)) (node (lf 84023517546408279781031942) (lf 3825639449) (lf 999920078253867162) (lf 3342685)) (node (lf 6375858207) (lf 5033730115) (lf 892997) (lf 13422862408)) (node (lf 828755251310133384) (lf 129207314768067) (lf 1941681) (lf 15436226662)))) (node (node (node (node (lf 9518817198302440767492) (lf 1015832) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3288703019) (lf 6376005711) (lf 208915598639164)) (node (node (lf 139273) (lf 14362329174) (lf 139273) (lf 139273)) (lf 12282388643) (lf 1761367) (lf 3162419)) (node (lf 50031738707987) (lf 1548349) (lf 14832803997) (lf 3391859)) (node (lf 2885984291) (lf 918844288368394372) (lf 8121016393) (lf 196615))) (node (node (node (lf 1122437) (lf 109963242962996) (lf 1122437) (lf 1122437)) (lf 12685025453) (lf 8781650092566125297862) (lf 3449251)) (node (lf 14161191059) (lf 9002857885867424759956) (lf 1777753) (lf 3350935)) (node (lf 1286173) (lf 103916399665309) (lf 1004422578034032798) (lf 3416479)) (node (lf 99517145063587) (lf 127008023109831) (lf 1071985919098699946) (lf 14630838362))) (node (node (node (lf 900799099506311300) (lf 12214796342) (lf 900799099506311300) (lf 900799099506311300)) (lf 12819243183) (lf 14430150867) (lf 3293455)) (node (lf 117110136283283) (lf 855785096552530070) (lf 119311374647496) (lf 3391829)) (node (lf 14832345237) (lf 105015911309487) (lf 6913024067) (lf 1089553)) (node (lf 127005875298467) (lf 1663051) (lf 69826438291503) (lf 12214255633))) (node (node (node (lf 385041) (lf 128656283091016) (lf 385041) (lf 385041)) (lf 1466419) (lf 51132995510293) (lf 3522847)) (node (lf 118209782210711) (lf 8120639529) (lf 1810525) (lf 3342687)) (node (lf 12819112095) (lf 13624713411) (lf 1603340847549022244) (lf 14362386518)) (node (lf 58827831877675) (lf 1053962173398212802) (lf 811059) (lf 1187960)))) (node (node (node (node (lf 1204359) (lf 102265856147496) (lf 1204359) (lf 1204359)) (lf 3288703013) (lf 7449731147) (lf 210015244632158)) (node (node (lf 1319057) (lf 14630748250) (lf 1319057) (lf 1319057)) (lf 1482805) (lf 52232641372183) (lf 3473717)) (node (lf 87421711769747) (lf 8389107771) (lf 69825364451359) (lf 3252619)) (node (lf 11476967587) (lf 56630687899719) (lf 598057) (lf 12080021511))) (node (node (node (lf 1105927) (lf 126455917625396) (lf 1105927) (lf 1105927)) (lf 8707709976289488486564) (lf 14027432137) (lf 3383707)) (node (lf 1220629) (lf 1499191) (lf 66526426882121) (lf 3506497)) (node (lf 2214830101) (lf 4228341815) (lf 1826977) (lf 3359103)) (node (lf 810742502000967812) (lf 1646665) (lf 68726792478797) (lf 15704580202))) (node (node (node (lf 630789) (lf 116560715481146) (lf 630789) (lf 630789)) (lf 12819226791) (lf 14698602707) (lf 3162391)) (node (lf 1237015) (lf 1515577) (lf 51133398278171) (lf 3359063)) (node (lf 2214846491) (lf 105015844126878) (lf 15504007331) (lf 11274616837)) (node (lf 3288670247) (lf 12175328513094859710530) (lf 16040943791) (lf 13422362641))) (node (node (node (lf 9961593105864873607174) (lf 117661971955796) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3557187603) (lf 12544200348022960848916) (lf 3227941)) (node (lf 48929945346069) (lf 12416630964) (lf 68725718605901) (lf 3424613)) (node (lf 12819095703) (lf 15235342531) (lf 61029808365639) (lf 15436128358)) (node (lf 10994736874783114616866) (lf 7315529805) (lf 2007251) (lf 1187966)))) (node (node (node (node (lf 1597587) (lf 119858042454056) (lf 1597587) (lf 1597587)) (lf 7315234853) (lf 100949364644900102929465414) (lf 3187075)) (node (node (lf 1812111379) (lf 15436054630) (lf 1812111379) (lf 1812111379)) (lf 11363446580124630417428) (lf 12617996333166656798742) (lf 3408183)) (node (lf 120407060603027) (lf 4094074925) (lf 12913288357382577569822) (lf 3449251)) (node (lf 1351717) (lf 118210990497987) (lf 59930565173291) (lf 12483354682))) (node (node (node (lf 581639) (lf 12080627764) (lf 581639) (lf 581639)) (lf 7449485359) (lf 5839167571) (lf 3244301)) (node (lf 29139004497941) (lf 11437260579666835849238) (lf 48933972287513) (lf 3342661)) (node (lf 6241624093) (lf 8523341879) (lf 1777825) (lf 3473791)) (node (lf 88859811084653856798556166) (lf 114912455614601) (lf 15906726093) (lf 1032199))) (node (node (node (lf 9887797121271134814212) (lf 128655343566906) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 1450033) (lf 14698569875) (lf 3424537)) (node (lf 47832447000599) (lf 3825655833) (lf 12765570287955625000986) (lf 3178841)) (node (lf 4228112411) (lf 1441185969646010416) (lf 811045) (lf 12214255621)) (node (lf 101716168335497) (lf 129207314784459) (lf 131407411994799) (lf 14362001425))) (node (node (node (lf 1302663) (lf 14228062292) (lf 1302663) (lf 1302663)) (lf 3959840803) (lf 121510330671253) (lf 3162411)) (node (lf 84626873552489231146975240) (lf 11584834534455804051498) (lf 12839352759550854397980) (lf 3359083)) (node (lf 1318945) (lf 5704818755) (lf 130857387704486) (lf 1089656)) (node (lf 102816082649251) (lf 14832738507) (lf 1728691) (lf 12482723864))))) (node (node (node (node (node (lf 286727) (lf 15435874328) (lf 286727) (lf 286727)) (lf 1053937981860438178) (lf 15906611405) (lf 68726792364093)) (node (node (lf 1695919) (lf 128657222615126) (lf 1695919) (lf 1695919)) (lf 12148170915) (lf 9002984002601856041108) (lf 3211569)) (node (lf 1269787) (lf 855787295844221082) (lf 121510733455565) (lf 3309935)) (node (lf 88521290514576) (lf 117111478853827) (lf 991335) (lf 1187847))) (node (node (node (lf 172037) (lf 11275321384) (lf 172037) (lf 172037)) (lf 12684992683) (lf 14966972615) (lf 3326211)) (node (node (lf 5570256915) (lf 1015928) (lf 5570256915) (lf 5570256915)) (lf 101716973625493) (lf 972895731106496662) (lf 3391803)) (node (lf 120409073868947) (lf 68723570810925) (lf 14967038111) (lf 3219847)) (node (lf 3557138469) (lf 118211393151171) (lf 1071986469458690218) (lf 14362001415))) (node (node (node (lf 1122313) (lf 119858981978166) (lf 1122313) (lf 1122313)) (lf 7449468967) (lf 5839151171) (lf 3211535)) (node (lf 83418980732527781374738436) (lf 105015642841239) (lf 119311441764553) (lf 3408207)) (node (lf 14832345243) (lf 69823216705567) (lf 811075) (lf 1089543)) (node (lf 127005338443943) (lf 972888033719779464) (lf 69826438324303) (lf 11275477032))) (node (node (node (lf 1679533) (lf 117661166649416) (lf 1679533) (lf 1679533)) (lf 11879702697) (lf 51132995624981) (lf 3277083)) (node (lf 100615985488019) (lf 8120639541) (lf 999920078253801626) (lf 3162463)) (node (lf 86441664369572614550798358) (lf 5033746499) (lf 892965) (lf 14227767301)) (node (lf 828759099802173576) (lf 981897982156300482) (lf 1712305) (lf 15704342545)))) (node (node (node (node (lf 1204357) (lf 1032216) (lf 1204357) (lf 1204357)) (lf 3020251173) (lf 7449747535) (lf 1711436585126035516)) (node (node (lf 270353) (lf 126458467762266) (lf 270353) (lf 270353)) (lf 12282388627) (lf 52232775721043) (lf 3375413)) (node (lf 10404224882845128286226) (lf 4094124085) (lf 1826911) (lf 3424627)) (node (lf 2886000675) (lf 954875284410613892) (lf 8121016361) (lf 1105944))) (node (node (node (lf 1220741) (lf 116560312827956) (lf 1220741) (lf 1220741)) (lf 12684992677) (lf 1513254010252525584) (lf 3482023)) (node (lf 10403111059) (lf 9002839869819446395028) (lf 48934106603593) (lf 3375425)) (node (lf 2214830107) (lf 103916332482716) (lf 1827037) (lf 3441021)) (node (lf 99517413499043) (lf 7896134315035445444742) (lf 1941613) (lf 15435874311))) (node (node (node (lf 237585) (lf 12214829110) (lf 237585) (lf 237585)) (lf 11745452199) (lf 14698586323) (lf 3326223)) (node (lf 117110136348821) (lf 828762948696850582) (lf 1794139) (lf 3424597)) (node (lf 14832607389) (lf 105015911309471) (lf 7181459491) (lf 1187973)) (node (lf 127005875364007) (lf 58829979623499) (lf 13503516619794991923246) (lf 12215001142))) (node (node (node (lf 647185) (lf 13422755912) (lf 647185) (lf 647185)) (lf 3691421747) (lf 12544200349672429731908) (lf 3178785)) (node (lf 819742003734659206) (lf 8120639513) (lf 51133398294605) (lf 3514795)) (node (lf 10671579287) (lf 15235326147) (lf 1892455) (lf 14630469637)) (node (lf 58827831894059) (lf 1679437) (lf 679987) (lf 1015825)))) (node (node (node (node (lf 1335431) (lf 109962437656616) (lf 1335431) (lf 1335431)) (lf 4094042157) (lf 6375989319) (lf 210015244632126)) (node (node (lf 1450129) (lf 14630764634) (lf 1450129) (lf 1450129)) (lf 33538661834773) (lf 12617996333166656897094) (lf 3506485)) (node (lf 102815008792731) (lf 33539064504349) (lf 69825364418639) (lf 3375481)) (node (lf 15235063971) (lf 56630687883331) (lf 8120770601) (lf 12080701492))) (node (node (node (lf 73735) (lf 128654940913716) (lf 73735) (lf 73735)) (lf 1433647) (lf 1712333) (lf 3227913)) (node (lf 29138736029715) (lf 11437260579666835947558) (lf 48934106505241) (lf 3522881)) (node (lf 6241394717) (lf 8523341883) (lf 1810649) (lf 3383707)) (node (lf 1368103) (lf 99135164195684672269221896) (lf 68726792478765) (lf 983047))) (node (node (node (lf 368669) (lf 117660227125306) (lf 368669) (lf 368669)) (lf 16040452263) (lf 14430134467) (lf 3227927)) (node (lf 47830433718291) (lf 3825655861) (lf 52232909905947) (lf 3408215)) (node (lf 2214846487) (lf 105015575691422) (lf 15772442819) (lf 11275378728)) (node (lf 3288670245) (lf 129206509478091) (lf 16040911055) (lf 13422960712))) (node (node (node (lf 1302673) (lf 119860995244116) (lf 1302673) (lf 1302673)) (lf 3959873587) (lf 12544200349672429617172) (lf 3309861)) (node (lf 48930482233367) (lf 12416630952) (lf 68725718605853) (lf 3457381)) (node (lf 14966579351) (lf 15235375299) (lf 13208364209366475784230) (lf 15704342533)) (node (lf 102815948431523) (lf 7315497029) (lf 2007219) (lf 11274616856)))) (node (node (node (node (lf 1597603) (lf 126455112319016) (lf 1597603) (lf 1597603)) (lf 7315365933) (lf 14027448519) (lf 3195139)) (node (node (lf 3422724115) (lf 15436071014) (lf 3422724115) (lf 3422724115)) (lf 11363464594523139899412) (lf 12617996332616565440534) (lf 3424567)) (node (lf 120409073885339) (lf 4094074909) (lf 14967070935) (lf 3473785)) (node (lf 2751766563) (lf 127007083520195) (lf 13355938164705535475786) (lf 13422362631))) (node (node (node (lf 1122439) (lf 102266795671606) (lf 1122439) (lf 1122439)) (lf 3154468903) (lf 6107603027) (lf 3260685)) (node (lf 46731190542357) (lf 105015777091763) (lf 66526426865689) (lf 3342663)) (node (lf 85837127663781805736280084) (lf 8523341871) (lf 999920078052524192) (lf 3506559)) (node (lf 96218610196643) (lf 119310502125705) (lf 15906726061) (lf 1106046))) (node (node (node (lf 1417361) (lf 12483231802) (lf 1417361) (lf 1417361)) (lf 3288719401) (lf 1744981) (lf 3490073)) (node (lf 47832446984211) (lf 8120639543) (lf 12765561280206010400794) (lf 3359067)) (node (lf 6375596059) (lf 1441185969646010400) (lf 7315677253) (lf 12214902838)) (node (lf 6789194545579406164104) (lf 120410416439491) (lf 1958125) (lf 14362484822))) (node (node (node (lf 1433735) (lf 14228095060) (lf 1433735) (lf 1433735)) (lf 3959840787) (lf 134704470204565) (lf 3195179)) (node (lf 84628054252200188107210772) (lf 11584834534455804051482) (lf 12839492372788972978204) (lf 3391851)) (node (lf 2214846489) (lf 46734412161093) (lf 1071983720075411622) (lf 1015813)) (node (lf 129204361715875) (lf 15906480331) (lf 134155586912434) (lf 13422362648))))) (node (node (node (node (node (lf 286739) (lf 15704342552) (lf 286739) (lf 286739)) (lf 1053944579064430763) (lf 8707854109071898132676) (lf 208915598770268)) (node (node (lf 927837191354318982) (lf 14362280022) (lf 927837191354318982) (lf 927837191354318982)) (lf 12148170899) (lf 9003002017000365523092) (lf 3260721)) (node (lf 50031738724379) (lf 846779546229620890) (lf 121510733455517) (lf 3482023)) (node (lf 1335331) (lf 117111747289283) (lf 843849) (lf 1105937))) (node (node (node (lf 303109) (lf 100067638165556) (lf 303109) (lf 303109)) (lf 15906218155) (lf 16040714439) (lf 3350935)) (node (node (lf 10134659219) (lf 1032312) (lf 10134659219) (lf 10134659219)) (lf 6936804533563976614036) (lf 999917878962077846) (lf 3440955)) (node (lf 837756402579759250) (lf 68723570810909) (lf 122610245099727) (lf 3375485)) (node (lf 88253503491431971867082756) (lf 127007486173379) (lf 1071986469458493610) (lf 14362402902))) (node (node (node (lf 79791760605864921497911300) (lf 126456051843126) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 7449600047) (lf 6107586627) (lf 3244303)) (node (lf 99516339626131) (lf 105015642742935) (lf 14564384969) (lf 3178833)) (node (lf 12684894365) (lf 69823216672815) (lf 811043) (lf 139269)) (node (lf 127005875314855) (lf 972891882211819656) (lf 69826438324271) (lf 12080021521))) (node (node (node (lf 918828892453732484) (lf 119860189937736) (lf 918828892453732484) (lf 918828892453732484)) (lf 11879686313) (lf 51133264076821) (lf 3522845)) (node (lf 118208171532435) (lf 66524279119897) (lf 990912328639266970) (lf 3277151)) (node (lf 10805829787) (lf 97322144410151951708749891) (lf 565285) (lf 14228168788)) (node (lf 828759099802157192) (lf 1053955576194228418) (lf 130857723101360) (lf 15704662122)))) (node (node (node (node (lf 1335429) (lf 98967321215016) (lf 1335429) (lf 1335429)) (lf 4094009387) (lf 5302214727) (lf 1711436585126035516)) (node (node (lf 401425) (lf 128657491050586) (lf 401425) (lf 401425)) (lf 12550824099) (lf 52232775720983) (lf 3391797)) (node (lf 10404368998033204142098) (lf 4094124077) (lf 69825364451415) (lf 3506547)) (node (lf 3422904355) (lf 1630279) (lf 991305) (lf 11274616839))) (node (node (node (lf 1351813) (lf 117659824472116) (lf 1351813) (lf 1351813)) (lf 15906218149) (lf 14027448521) (lf 3514795)) (node (lf 14161207443) (lf 9002857884217955877012) (lf 66526426882133) (lf 3408193)) (node (lf 1946378261) (lf 103915929829532) (lf 1827033) (lf 3473789)) (node (lf 99517413531813) (lf 8486430125394151096454) (lf 8389501035) (lf 15436144742))) (node (node (node (lf 368657) (lf 12214845494) (lf 368657) (lf 368657)) (lf 12819226795) (lf 14295916739) (lf 3227925)) (node (lf 810733704834072708) (lf 855785096552431766) (lf 52233044189259) (lf 3490133)) (node (lf 8117414157133615939732) (lf 105015844192430) (lf 15772475619) (lf 196613)) (node (lf 1384489) (lf 58829979607107) (lf 16040943847) (lf 12482723857))) (node (node (node (lf 385055) (lf 13422788680) (lf 385055) (lf 385055)) (lf 3959857203) (lf 12544200349672429731860) (lf 3211553)) (node (lf 963857191810515078) (lf 66524279021593) (lf 68725718605909) (lf 3375461)) (node (lf 12819095707) (lf 13624729795) (lf 7449927751) (lf 14630821978)) (node (lf 58827831861283) (lf 5167996997) (lf 203416228479026) (lf 1187964)))) (node (node (node (node (lf 1597575) (lf 116559507521576) (lf 1597575) (lf 1597575)) (lf 7315267629) (lf 7449731143) (lf 210015244501054)) (node (node (lf 1712273) (lf 128658296356966) (lf 1712273) (lf 1712273)) (lf 11363464596172608782372) (lf 12617996333166656897046) (lf 3522869)) (node (lf 120407194837147) (lf 68723570860085) (lf 69825364418591) (lf 3408249)) (node (lf 11476983971) (lf 56630687948871) (lf 1621361843396739112) (lf 12214255623))) (node (node (node (lf 188423) (lf 12080578612) (lf 188423) (lf 188423)) (lf 3288719403) (lf 1712329) (lf 3178765)) (node (lf 46730922074131) (lf 11437260579666835947542) (lf 66526426882073) (lf 3547567)) (node (lf 4093878293) (lf 4228309039) (lf 14832836769) (lf 3408255)) (node (lf 56628540137507) (lf 114912455614661) (lf 8389501005) (lf 1106040))) (node (node (node (lf 630813) (lf 119859250413626) (lf 630813) (lf 630813)) (lf 16040583343) (lf 14430134419) (lf 3277079)) (node (lf 30238650343447) (lf 31339772813337) (lf 50033349713947) (lf 3424599)) (node (lf 4228128799) (lf 4228358177) (lf 15772442787) (lf 12080021509)) (node (lf 92919941079177) (lf 120410282221763) (lf 16040911023) (lf 14227767313))) (node (node (node (lf 1433745) (lf 126458065109076) (lf 1433745) (lf 1433745)) (lf 3691405347) (lf 121510330785989) (lf 3162407)) (node (lf 48930482233365) (lf 12416614568) (lf 68725718556749) (lf 3408231)) (node (lf 14966841503) (lf 8338874188302428700867) (lf 131407143526599) (lf 15704563818)) (node (lf 129204227498147) (lf 7315628109) (lf 1859795) (lf 12080021528)))) (node (node (node (node (lf 873787397950718084) (lf 128654135607336) (lf 873787397950718084) (lf 873787397950718084)) (lf 90673421238059478307651620) (lf 13893198023) (lf 3219847)) (node (node (lf 5570207763) (lf 15704457322) (lf 5570207763) (lf 5570207763)) (lf 11363464596172608667668) (lf 122609976533143) (lf 3506487)) (node (lf 102815008776339) (lf 8389107765) (lf 14967070927) (lf 3506553)) (node (lf 3557072931) (lf 118211393167559) (lf 13355938164705535475754) (lf 13422878792))) (node (node (node (lf 1237127) (lf 109963377180726) (lf 1237127) (lf 1237127)) (lf 4228243499) (lf 5704933443) (lf 3293453)) (node (lf 46732801155093) (lf 105015777091751) (lf 66526426767385) (lf 3457353)) (node (lf 10805813403) (lf 8523341855) (lf 1859683) (lf 3539327)) (node (lf 100616656707747) (lf 972891882211819716) (lf 130307833036972) (lf 196625))) (node (node (node (lf 1679505) (lf 12483264570) (lf 1679505) (lf 1679505)) (lf 3288703017) (lf 51133264076883) (lf 3162395)) (node (lf 47832447049751) (lf 66524279136297) (lf 12765570287405265141786) (lf 3391835)) (node (lf 4228112407) (lf 1441185969377509408) (lf 7315677221) (lf 12483338298)) (node (lf 828759099802173604) (lf 129206509461699) (lf 1958065) (lf 14630920282))) (node (node (node (lf 1695879) (lf 14228111444) (lf 1695879) (lf 1695879)) (lf 92484965266054652776169490) (lf 9003002018649834406084) (lf 3309867)) (node (lf 84628054252196339615170568) (lf 11584834534455803985946) (lf 14832853205) (lf 3457387)) (node (lf 2214830105) (lf 5704851525) (lf 127008761233574) (lf 1089660)) (node (lf 129205167055019) (lf 14027432133) (lf 16443416757) (lf 14227767320))))) (node (node (node (node (node (lf 548883) (lf 983064) (lf 548883) (lf 548883)) (lf 1417261) (lf 1695823) (lf 208915598770236)) (node (node (lf 1187857) (lf 14362312790) (lf 1187857) (lf 1187857)) (lf 12550856883) (lf 9003002018649834291348) (lf 3309873)) (node (lf 50031738740763) (lf 855786745484361882) (lf 14832804045) (lf 3359091)) (node (lf 2617548835) (lf 117111747322053) (lf 843817) (lf 1187975))) (node (node (node (lf 565253) (lf 102266661453876) (lf 565253) (lf 565253)) (lf 11879686309) (lf 16040845519) (lf 3416479)) (node (node (lf 10403094675) (lf 1032316) (lf 10403094675) (lf 10403094675)) (lf 9002857885867424759972) (lf 999917328870719638) (lf 3522875)) (node (lf 981871590655615122) (lf 103916399665325) (lf 122610245099679) (lf 3391869)) (node (lf 95119098552483) (lf 127008023044291) (lf 1062978719843958954) (lf 14630469639))) (node (node (node (lf 756683911430455428) (lf 128655075131446) (lf 756683911430455428) (lf 756683911430455428)) (lf 11879702695) (lf 6107586579) (lf 3260687)) (node (lf 117108525670547) (lf 855785096552530086) (lf 14564368585) (lf 3375445)) (node (lf 12684861589) (lf 69823216672799) (lf 7181492323) (lf 1187845)) (node (lf 127005338427555) (lf 972891882211803272) (lf 69826438291535) (lf 12080783412))) (node (node (node (lf 253969) (lf 126457259802696) (lf 253969) (lf 253969)) (lf 797232803100295312) (lf 48933972254741) (lf 3490079)) (node (lf 118209782145171) (lf 3825541145) (lf 999919527894007962) (lf 3318163)) (node (lf 10805829783) (lf 13356277955) (lf 7315431461) (lf 14362001413)) (node (lf 1400875) (lf 1053962173398221003) (lf 811091) (lf 983057)))) (node (node (node (node (lf 1597573) (lf 100066832859176) (lf 1597573) (lf 1597573)) (lf 7315234859) (lf 6375989323) (lf 69826438225983)) (node (node (lf 1187977) (lf 14630715482) (lf 1187977) (lf 1187977)) (lf 12550824083) (lf 52232641470487) (lf 3424565)) (node (lf 10404369013426366930962) (lf 4094124061) (lf 69825364451407) (lf 3539315)) (node (lf 6644129827) (lf 47833655337027) (lf 991273) (lf 11275395112))) (node (node (node (lf 1613957) (lf 119858847760436) (lf 1613957) (lf 1613957)) (lf 15906349229) (lf 1712335) (lf 3547567)) (node (lf 7748434236364146507923) (lf 9002857885867424645268) (lf 48934106603545) (lf 3440961)) (node (lf 6241361947) (lf 1564735) (lf 1827025) (lf 3539325)) (node (lf 774711505958748292) (lf 8486466157489704943750) (lf 7315742765) (lf 15704342535))) (node (node (node (lf 630801) (lf 109963645616186) (lf 630801) (lf 630801)) (lf 16040452267) (lf 14295916691) (lf 3277077)) (node (lf 954848892909928580) (lf 855784546461073558) (lf 51133398278219) (lf 3539285)) (node (lf 1302559) (lf 105015844192414) (lf 15504007363) (lf 1089560)) (node (lf 26940786663433) (lf 12175256455500821782594) (lf 16040943823) (lf 12483436602))) (node (node (node (lf 647199) (lf 13422805064) (lf 647199) (lf 647199)) (lf 3557187619) (lf 12544182333624451366932) (lf 3277089)) (node (lf 18143619768341) (lf 101717107974313) (lf 51133398294557) (lf 3391845)) (node (lf 14966579355) (lf 14161600707) (lf 7449927719) (lf 15435874309)) (node (lf 10994520702001000833058) (lf 6241755211) (lf 2007267) (lf 1032209)))) (node (node (node (node (lf 1335443) (lf 117659019165736) (lf 1335443) (lf 1335443)) (lf 4094009381) (lf 7449862223) (lf 3162371)) (node (node (lf 1204243) (lf 15436021862) (lf 1204243) (lf 1204243)) (lf 11363464596172608782356) (lf 12617969311018801217558) (lf 3359031)) (node (lf 102814874558611) (lf 68723570860077) (lf 12913148743045081579550) (lf 3424633)) (node (lf 8338730055520019054755) (lf 98531217785703672605851654) (lf 1925227) (lf 12214919222))) (node (node (node (lf 319495) (lf 12080611380) (lf 319495) (lf 319495)) (lf 4228259887) (lf 1728595) (lf 3195149)) (node (lf 46732801122323) (lf 11437233557518980268054) (lf 66526426865737) (lf 3391811)) (node (lf 6241361941) (lf 4228309023) (lf 1810641) (lf 3441023)) (node (lf 56628540203047) (lf 110514274869385) (lf 8389500973) (lf 1106044))) (node (node (node (lf 630829) (lf 126456320278586) (lf 630829) (lf 630829)) (lf 8781505959783715651750) (lf 14698569923) (lf 3408153)) (node (lf 47830836387863) (lf 66524279136309) (lf 12765570287955625001034) (lf 3490135)) (node (lf 6375612447) (lf 4094042145) (lf 893027) (lf 12080685108)) (node (lf 97318121824393) (lf 129206375243971) (lf 131407411994831) (lf 14228267092))) (node (node (node (lf 1695889) (lf 128657088397396) (lf 1695889) (lf 1695889)) (lf 3691405331) (lf 117112149942421) (lf 3309863)) (node (lf 48932092846101) (lf 1531963) (lf 68725718556701) (lf 3178857)) (node (lf 8191210140627843104918) (lf 1613893) (lf 130857387704518) (lf 983045)) (node (lf 129205167038635) (lf 13758980293) (lf 1859763) (lf 12214255640)))) (node (node (node (node (lf 1089541) (lf 11275272232) (lf 1089541) (lf 1089541)) (lf 11879686315) (lf 14966972619) (lf 3227907)) (node (node (lf 3422740499) (lf 15704490090) (lf 3422740499) (lf 3422740499)) (lf 103916265447589) (lf 999917878962176198) (lf 3522871)) (node (lf 120407194820755) (lf 8389107757) (lf 14967070879) (lf 3539321)) (node (lf 3020234789) (lf 127007486189767) (lf 13355929156955920744490) (lf 14227767303))) (node (node (node (lf 1368199) (lf 116560447045686) (lf 1368199) (lf 1368199)) (lf 7449468971) (lf 5704933395) (lf 3326221)) (node (lf 46732801187861) (lf 105015777091735) (lf 12691760790363645214744) (lf 3195211)) (node (lf 10537361557) (lf 69823216705591) (lf 843875) (lf 57349)) (node (lf 127004935774371) (lf 7969930299079227113608) (lf 1957999) (lf 1187864))) (node (node (node (lf 1417373) (lf 12483280954) (lf 1417373) (lf 1417373)) (lf 11215841098488869093392) (lf 48933972369429) (lf 3195163)) (node (lf 84022336846697872777953286) (lf 66524279136281) (lf 999920078253867210) (lf 3277149)) (node (lf 6375596055) (lf 1441184869865881632) (lf 6644342821) (lf 13422362629)) (node (lf 792726454291169416) (lf 129207314800843) (lf 1941713) (lf 15435874321))) (node (node (node (lf 1433759) (lf 119861129461846) (lf 1433759) (lf 1433759)) (lf 12282405043) (lf 8117540287063797563540) (lf 3457325)) (node (lf 84628054252200188107210760) (lf 11584825526706189451290) (lf 14832853197) (lf 3162479)) (node (lf 10625473221738958618640) (lf 5704884293) (lf 130857387475110) (lf 1032197)) (node (lf 129205167022243) (lf 14832738501) (lf 16443408564) (lf 14362001432))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x15f2454c2e9101d 0x22b61d088ab838a 0x72457c1bf0af9 0x1caa458c45308aa) (w 0x22d630288b38c52 0x190a45bc64300e1 0x24038861b0e46 0x22ee1d0849e9173)) (q (w 0x22aa45ec31d0c0d 0x1ccc34b48ab8bee 0x18d2460c713117f 0x230e02c86170e42) (w 0x185c00448c58012 0x16430e86368c2f 0x192321c6430c6f 0x168c2d4822f07f6))) (q (q (w 0x240d188c287f7 0x231e2a685fa9187 0x2326313868d052d 0x1bca465c0d90569) (w 0x48c27046f38c56 0x233e22785fa919b 0x72468c7290e29 0x2121b9c3730aa2)) (q (w 0x1ccc37c48d384aa 0x22f42cd86f98e4a 0x166a46ac5410b5a 0x16a246bc5410b5a) (w 0x109446948d983fe 0xd6c07782b491a7 0x1a2c355869b052e 0x1cc439b86310c52)))) (q (q (q (w 0x150c00448db84d6 0xa5230ec61d0c36 0x1a3246ec26d062a 0x130c25148d191a2) (w 0x10ec23748df8892 0x238e1d0857c91c3 0x1b54472c7190e6d 0x23a61d088de91cf)) (q (w 0x72350c6310d41 0x1cc2475c28b0512 0x23be38988ed8e66 0x1ca436448f18c26) (w 0x1b34375869291e7 0x1b3631686cc91eb 0x23de13f82ef0595 0x180247cc6150efd))) (q (q (w 0x1c5430048fb91de 0x23fe36488fd8c4e 0x1a52480c5830edd 0x172403846958c5e) (w 0x241627e84e09207 0xa6447ec8fd0d19 0x128428588f8920f 0x11bc3b184490982)) (q (w 0x18c431387310d92 0x9c01187130e2a 0x184c20b890291f3 0x1c4c31887310c2a) (w 0x240e3a2873f0c02 0x1d42484c58f0ea1 0x142c250458b8b16 0x112430a84c11217))))) (q (q (q (q (w 0x22c429184a0921b 0x9c01188e09163 0x243e394872691c3 0x160c3bb49118e2a) (w 0xe161c2847c9227 0x11ba48ac3110c11 0x9c01189178872 0xb2417789089233)) (q (w 0x1054308490984fe 0x1c8c32f491b8926 0x247614083028cbf 0x247e30a84170c25) (w 0x1aba490c17506a5 0x1972491c7170e32 0x18a438b465d8e42 0x237c1d089008c53))) (q (q (w 0x1a5c39986aa91bf 0x249e1c3847c924b 0x12f43b188df0ebd 0x17042b948df8976) (w 0x24ae1d084a49253 0x196a472c8e50c25 0x1ca4377492d8dd6 0x24be28d84a08ddf)) (q (w 0x11bc47084370ed6 0x24ce394868c9263 0x212205c40b0c21 0x71447b493584a2) (w 0x23dc0e28900926f 0xbb417287510eaa 0x24e61d085769203 0x15e249dc4b50eed)))) (q (q (q (w 0x22cc365493d838a 0x2506459868e927f 0x22c404249438c12 0x1bb647686ec9163) (w 0x7c0e581c91161 0x1842458c7470e82 0x34446f49458b8e 0x237e49d87770ece)) (q (w 0x24c601380231261 0xbea497c451125d 0x24343b1493b862a 0x1d9c3bf83391262) (w 0x1b2438986310e62 0xb7c30087150c4e 0x189432549478eee 0x192e374862580e2))) (q (q (w 0xacc20b85170486 0x1cfc19c86130c2a 0x23842f5877f0e8a 0x251c260876308de) (w 0x189c34b87310d92 0x180438987150c62 0xb7c3b380270046 0x35446f80d10eee)) (q (w 0x1b8e39086e2928f 0xcbc16482ef0b15 0x22c22c5c27f1206 0xcbc25082cf0a42) (w 0x22c6224890d0982 0xecc21584090815 0x10dc3af84a7071a 0x24c423784c50a5a)))))) (q (q (q (q (q (w 0x162c3b788b10ec6 0x186431086c50c8a 0x54c07086510ca6 0x1b2435e865b0202) (w 0x189c315862d0e62 0x1c5438d871d0c62 0x439f86010e26 0x1d1401380230042)) (q (w 0x1d9c46f80d100a2 0x1d544a3875904fe 0x63bf877705d6 0x94011826b120d) (w 0xd542f588f880a3 0x196c14e82990202 0x1c74313862d0d1a 0x8c01086010e2a))) (q (q (w 0x1d9c00082e5004a 0x606888df0eee 0x163424084c70ebd 0x17ec26f83730192) (w 0x14343b5844b09fa 0x242419786150a16 0x9fc2fe89130ede 0x3443a0801f0eaa)) (q (w 0x18c439880d90eb2 0x1b2448c87630e26 0x430087150c4e 0x1dea070c8df0eee) (w 0x1a34070829d063a 0x8c30087150c4e 0x1dfc3bb88df004a 0x406c87591202)))) (q (q (q (w 0x1b42000c0d10eee 0x1c6436a40e18e66 0xd5647384928203 0x15a21b9c3390c29) (w 0x23b439243b38dda 0x124a205c6050813 0x15da215c6310da2 0x23cc38a458b8a9a)) (q (w 0x18ae2d687728c43 0x1292316c5d30aed 0x1802329c521073a 0x12b448c465b85b6) (w 0x1af61cf85768d1b 0x18b2362c3ff0715 0x71c2bc462d8752 0xe2a376c5d50d93))) (q (q (w 0x1c0a38dc36907ee 0x1c42e586490dce 0x1d1605e82968e7f 0x1812458c31d0c11) (w 0xe4424948df8b5a 0x185e30c86168723 0x131430cc58d0fa5 0x10e405e846c91f3)) (q (w 0x78c0e287ca9203 0x22d645a87169207 0x11ba483c2e50c01 0x18d402c49098aca) (w 0x9b418582948c6b 0x160c3f0490d85c6 0x245e05e89169227 0x1c248cc38d092d))))) (q (q (q (q (w 0x1c8c30d46438c86 0x5f405c80fa8c37 0xacc472869a81f7 0x24c62d6860691cb) (w 0x2312460c8c10569 0xad24a3c43d087e 0x18024a4c0d90662 0x22cc378494b85a2)) (q (w 0x18be31786b29167 0x1802359c8fd0539 0xe341e048fd85d6 0x253e0e4857c929b) (w 0x240a4a8c1c90b01 0x24c04782d105be 0x254e21c846c9207 0x17924aac43908d5))) (q (q (w 0x36424a49578b7e 0x256e070871292b3 0xa724aec3c70fa5 0x240c489495f8342) (w 0x1efa4b0c2ed0f86 0x1bac34e496385d6 0x12ec47e469d8dae 0x18c439883728daf)) (q (w 0x1cc647f846c8c63 0xa6234dc7190d35 0x23c1e248fd817a 0x9ac14a48ff812a) (w 0x23c2c6895c92cb 0x1024308495d812a 0x25a6204860892cf 0x18124b5c58f0f85)))) (q (q (q (w 0x1252313c6270e4e 0xc54304496d81a2 0x25c6220895892df 0x244a37cc6f90b39) (w 0x112445d49738742 0xbb448187c292eb 0x1916322807085db 0x184a34ec69d0569)) (q (w 0x112424f47c38666 0x1886310846a9207 0x1f924bbc1bf0af1 0x16ac2d685e50b9a) (w 0x1efa3f2c0950126 0x1b542498979896a 0x1f94302872b0e32 0x1fc43ed850d0882))) (q (q (w 0x1f841e2838d0742 0x13a42c685830fa6 0x14cc3ee87ed011e 0x23aa36ac7e9012a) (w 0x1a7a3a5c74b0f0e 0xb5c460469f8d6a 0x324154478784d6 0x1cac34d82b49183)) (q (w 0x1c9c3f2860491d7 0x244c27487150e52 0x13f43eb49138fda 0x1b5636a87bf0976) (w 0x1b5636a89130c01 0x1b52489c4c312e9 0x196236ac7e912c6 0x1c6437846598e32))))))) (q (q (q (q (q (q (w 0x258e14385fa8de3 0x15da365c7190d95 0x9b414a49758b9a 0x191c380865492f7) (w 0x1bfa32ac07101be 0xda41f246ff8e42 0x1906390864092fb 0x120a4bfc171094d)) (q (w 0x24d24c0c02b005e 0x1c242f64935807e 0x260e18888588e13 0xaac1538147019d) (w 0x261e1a588d2930b 0x18524a7c551129d 0x262e1a389898a2a 0xd361a7807f0699))) (q (q (w 0xbea1a7c1c9059d 0xb1a4c6c273067e 0x5041fd498f838a 0x21d24c8c3070602) (w 0x1cdc30849938b06 0x1ff238bc7170e32 0x18424cac871096a 0x1c9c30349978b82)) (q (w 0xe6c2bb47278e52 0x266e06c87fc9333 0x124a30dc61b0011 0x18f24cec50d0882) (w 0xa5a31ec0590dce 0xc9414b499f826e 0x90c15940b98172 0xc9430449a1848a)))) (q (q (q (w 0x26961e985a09347 0x192320c64100e1 0xc0a4d3c5b90b76 0x1c9c38a49a982de) (w 0x26b62c688609357 0x1a3a37dc7290df5 0x26be14a868f8e32 0x26c639586290c01)) (q (w 0xef24d5c9ab0c01 0x1bf24d9c3a1098a 0xb5446546fd8e0a 0x15342eb85a0936b) (w 0x18c19649b787be 0x246648c857e9373 0xae415a81b30bd6 0x1c4c39986970da2))) (q (q (w 0x1a5e25a80d90c02 0x25f2368c02f0e35 0xb40d7471b87ee 0x6c601681b0835f) (w 0xe2a1c4c02f0711 0xf4076438b805e 0x3ae01e80ea81db 0x122469c04111a5)) (q (w 0xec02340498076 0x60e0488182808f 0x33a133c09304cd 0xac06640cf8056) (w 0xeb602083ac819b 0xeba1d5c0410755 0xbc36243af8082 0x30601180c08d8b))))) (q (q (q (q (w 0xe02022c0210089 0xe41cb4381804e 0x6e601b81b8872f 0x69206fc03501bd) (w 0x8c06141a5804a 0x5fe045817e8187 0x14212fc08d04bd 0x1544376405185ae)) (q (w 0xd3e144834e8ddb 0x24a24bec041130d 0xb8407d49298a8e 0x236e16a88da81f7) (w 0x236234bc2df0d2d 0x187c00448d98aaa 0x2631180088c3f 0x162311c63b00b1))) (q (q (w 0x18fc02c46398c72 0x18ee323807080b3 0x4ea038c64900e1 0x199c0b1413b8cca) (w 0x58e33481628c7f 0x9f210ec67f0439 0x1adc1b2427d8d12 0x1066361841886cb)) (q (w 0x17b2323c7070bd9 0x1c342f646498e16 0x17b638785ec8ccb 0x18fa10ec7050439) (w 0x1ad4353463f8dd6 0x4ee35a813a8ccf 0x1b6a0b1c6b502c5 0x1ccc32346698e66)))) (q (q (q (w 0x19fe39486a28c8f 0xd92344c7290db9 0x1ca438443658e52 0x192638c86488d47) (w 0x19d2328c7210ca1 0x1c8433c46758e42 0x9f6390827c8cf3 0x1afa33dc7230cf5)) (q (w 0x1c4431946a78e46 0x1936388864c8c67 0x187a338c7110ce1 0x1c04342461f8e22) (w 0x188e38086228d0b 0x1c231dc7010c75 0x1aa400440718dce 0x16635480588013))) (q (q (w 0x7201ec03d0039 0x1d0400e407d80fa 0xc6018801c8d53 0x7201dc03b0039) (w 0x10400e403f807e 0x1e603c801c8083 0x7203dc07b0039 0x1ea400e46b58f0a)) (q (w 0x1afe3cc801c8d6f 0x72361c78f0039 0x1e2c00e46db8f5a 0x1b9e3c9801c8dbb) (w 0x72375c79d0039 0x1eec00e47018f62 0x1c1e3da801c8e0b 0x72384c7b70039)))))) (q (q (q (q (q (w 0x1e8400e470b8f2e 0x763d2801c8e1b 0x212008c0110109 0x5404240138026) (w 0x2240198044802b 0x1260148048808b 0x1aa2023c029008d 0x1d0c0184085803e)) (q (w 0xee014803a8063 0x1ada354c7490d69 0x1d7435f46b58eda 0x1afe3a986c28d6f) (w 0x1b72361c7710db5 0x1d5c37346db8e9e 0x1b9e3b086ea8dbb 0x1c12375c7750e01))) (q (q (w 0x1de438347018f02 0x1c1e3be87088e0b 0x1c32384c75b0e15 0x1da400e470b8eca) (w 0x168411285a8803b 0xaa411581ae8e1b 0xfc2c0470f8556 0x39c16447118082)) (q (w 0x1c8614288ce8e33 0x1c8e241814908f9 0x1ca640080d91085 0x17ea399c54f0aed) (w 0x17ea3a0c44d0aa6 0x18523aec5550506 0xdcc41d476d867e 0x1df618889308eeb)))) (q (q (q (w 0x18523c2c5ad1141 0x1dd63ba878b8666 0x1e3e020803d0945 0x168a3c9c9a70b41) (w 0x65a3cbc1ff134e 0x208a3ccc24f04a6 0x16b4423479d8b1e 0xb7c16e87f28f43)) (q (w 0x36424c42dd9152 0x1ea62c188808f4b 0xd623d6c1ff1321 0x128a3d8c3310622) (w 0xaca1b8c78f06e2 0xb8c406478f84e6 0x197c45b47b585d2 0x1eee2c788108f6f))) (q (q (w 0x2062411c79d1149 0x163c40b48a98b1e 0x261e2c7880c919f 0x1aea4ddc37f08d5) (w 0xe420683970012 0x103635187348013 0x16bc10e476d8eda 0x16be3db810a843b)) (q (w 0x206a3dbc58f111d 0x4c35a481b8b1e 0x1f763ee80150022 0x872084c1091189) (w 0x67c186825d03d2 0xd0c1a08642843b 0xd0621283aa861b 0x170435187350c21))))) (q (q (q (q (w 0xcfc15a43438a8e 0x26f6317873c8a8f 0x22e2215c42b0e25 0x41e2238445020e) (w 0x190a4dfc4450d45 0x187a4e0c7df0f56 0x10fc30b4447888e 0x107c38d443d887a)) (q (w 0x27162c788149387 0x271e410858f1145 0xfa4e4c7030b95 0x19224e5c0150022) (w 0x1a1412f49cd8872 0x1a1604c810d0cc6 0x168a4e7c4390929 0x22720fac55503ea))) (q (q (w 0xea44e549d18a82 0x163440949d38392 0xa2414587009027 0x275e198884c93ab) (w 0x242a4ecc4391111 0x1cd415a861501a2 0x654100490b8d32 0x18762a2861c93b7)) (q (w 0x25124eec5411065 0x246a1aac51306aa 0x163c3d9491b8a26 0x27862c787e693bf) (w 0x8c010800101f9 0x16662cc81f093c7 0x181a4f2c5c1112d 0x1443ac48b39166)))) (q (q (q (w 0x279e009870480a3 0x1b7a4f4c0130d7d 0x1a9227cc4f90c46 0x4c36e46df8d1e) (w 0x1f1e3e38011002a 0x4324f5c5b70c0d 0xbf617c82fd04f6 0xbe22a3c2730a8d)) (q (w 0xc5e18b8607041e 0x267a4f6c3f50c6d 0xbea189c26d0626 0x29c066499f8616) (w 0x72c2c049ef827e 0x19be31d866e93e3 0x1cca4f9c1cb0af1 0x15542fd49f5874e))) (q (q (w 0x27e619f88ca93ef 0xf924fdc64d0185 0x10e424949fd883a 0x2806487890a93ff) (w 0xa5a501c4430925 0x25044b74a059282 0x281e347829692df 0x5fa0c7c18f0b31)) (q (w 0x130c23e45998cde 0xe3c501466f8892 0x282621d846a9407 0xe22319c6330c71) (w 0x11f41b4c36907ee 0x283626288ba9417 0x11aa507c0bd08dd 0x18dc1bd84eb89d6)))))))) (q (q (q (q (q (q (q (w 0x22dc37285170876 0x17c424f437b8c76 0x28462a086468dcb 0x272a509c4490901) (w 0xeaa50ac5230a42 0x145a50bc36d083a 0x13f4240464b8c96 0xb843a24a198896)) (q (w 0x286e333872e8e8b 0x28760ad823f116d 0x125a50fc0bd01f9 0x82c0f84a218202) (w 0x12b44e74a238312 0x241c4688296944b 0x1362468c4bb017a 0x143c3084a278876))) (q (q (w 0x12f425988849453 0xac01784869457 0x28be2e68578945b 0xf2518c50f1289) (w 0x19ba519c013002a 0x9c414b466f870e 0xe3c24b4a358166 0x90415b438f8886)) (q (w 0x58445b4443856a 0x5ac0754a378826 0xe431b8a369473 0x151413786a29477) (w 0x27ae19189ea947b 0x230a4bac54d12e9 0x9bc32448c3833a 0xfe40324a3f8a8a)))) (q (q (q (w 0x17c427084e70296 0x290e2f482949483 0xad422183370c81 0x9ac47588bc948b) (w 0x62c0f748eb8672 0x88c183418b8476 0x232434c423b8606 0x240625789009193)) (q (w 0xf12523c0d91015 0x12bc5074a49886a 0xe5445c4a0f8872 0x17c2de4a4b8726) (w 0x1304509405f80c2 0x16dc18f860c9427 0x293e3238724949b 0x29461bf83791189))) (q (q (w 0x294e384827f0ead 0x185a52ac50d06e5 0x1d3a52bc5430a8a 0x10d41e34a598976) (w 0x29762c6876094b7 0x11aa52fc6010e09 0x298647986a30ab6 0x1afa531c5cd1271)) (q (w 0x11a414c46bf8b1e 0x243c530860488d3 0x299625b876094c3 0x12a424183c70eca) (w 0x17cc017802b0052 0x3400587050bf2 0xce41594a67801e 0x29ae079874e94d3))))) (q (q (q (q (w 0x29b630089111161 0x29be1a289a10c25 0x1c1417182db14a5 0x294e007800d0016) (w 0x299c3b2843514c9 0xac30084a90906 0x1c142fc85f3005e 0x294c007800d0016)) (q (w 0xccc14386b694cb 0x2c1b986150e12 0x23b43c0800f001a 0x2872533ca650e26) (w 0xd6c09984f50c6e 0xc5c48f82fb05f2 0xccc18887c3122a 0xc5e3a48743003e))) (q (q (w 0x54c12182190c85 0x4cc27a8613123e 0xad4159829506b6 0xc7445888bd0672) (w 0xa0414386dd0eb6 0x1d0c00f83170d6e 0x3400582690e92 0x243c5298781001e)) (q (w 0x23b438a867f1266 0x1c7c3178713117e 0x12120a9ca6714ca 0x54c38589810a66) (w 0xac007800d0016 0x1c1c2fc85f3005e 0x54e007800d0016 0x1d4a18bc3151355)))) (q (q (q (w 0x4d44a9453383be 0x4c44a946dd8272 0x1b7636e835b0266 0x25624a9c6470e25) (w 0xf3a34ec0d90d3a 0x16b44d5436186c2 0x28b42f8847e879f 0x26062248980943b)) (q (w 0xa62529c4ad0c01 0x1b3434a846f0aca 0x125a2f6c6650bda 0x1852332c60112b6) (w 0xd1e1a382b502be 0x181a532c5c30c81 0x24b43584a05940a 0x299e39588b08d63))) (q (q (w 0x22c2538c2970d1e 0x130422487071402 0xb4c3c0850d003a 0x3c006800b04d6) (w 0xc743834a018eb6 0x2c3ad837311b6 0x28043c0800f001a 0x280619c878091b7)) (q (w 0x1d6a46dc75b11b6 0x61c4624a739402 0x2e415b838f0b6a 0x18345268295146a) (w 0x243c49988bf01c2 0x1da438a871301b2 0x131c26089070ec2 0x1c1c23f831d0952)))))) (q (q (q (q (q (w 0x236c35a844b09fa 0x1d0c017802b003e 0x1d6c13582d30e92 0x3c006800b0e0a) (w 0x183618e88d08173 0x1c1405c87650e0e 0x3c3ad82d304d6 0x192a05cc00b001a)) (q (w 0x187a462c615123e 0x112423f48d186f2 0x236e017802b0982 0xac23f84c714b9) (w 0x186a53ac4e9005e 0x131c51b8761071e 0x10dc516849712b2 0xadc0c38a750be2))) (q (q (w 0x28d414a82b50886 0x1c4c49988bf01c2 0x1d0c00f89070e2a 0x1da406c831d0e92) (w 0x1c1c306870b11b6 0x34169826b0e0a 0x2e4274800b001e 0x236c3b484b50eb6)) (q (w 0x13a4383860d0e16 0x3400587050172 0x1d6c13582d3001e 0xbc0158a1c8173) (w 0xbc0148a5a830f 0xd6a1c7c6e7056f 0x14ca306c6011246 0x6cc014802d03a2)))) (q (q (q (w 0x2e43a741d184b2 0x14ce18e83588173 0x1c1230dc25506a5 0x12dc30048db8b06) (w 0x28760e8835c9247 0xd62516c1fd060d 0x70c2bf41d183a2 0x296e0ce8294946f)) (q (w 0xa54108c21106b1 0x13b42364a758632 0x24bc35a4a778876 0x29e600e8a77125f) (w 0xb4156830903a1 0x2e43ab81530056 0x29e20e8c75b0566 0x1c5406c80ef11e6))) (q (q (w 0x2c53586010db6 0x3be068800f001a 0x10ec2768a5914c1 0xacc0778a1c94b3) (w 0x3c383875b056a 0x17f43b2800b001a 0x1de405c875703a2 0x746276860881df)) (q (w 0x1b5c00e89810e15 0x3400580d91303 0x28763a7875b001e 0x12b452c892f0039) (w 0x17f430087070eca 0x1ab43148705143a 0xad406880ef0d5e 0x1d6c007800d0016))))) (q (q (q (q (w 0xe3a077c0b90eae 0x17f43008765096e 0xad6007800d0016 0x180436d84b51301) (w 0xad4007800d0016 0x1de415ac0b90eae 0x3bc34f871f071f 0x1d6c16d877881df)) (q (w 0x1d6c50080ef125f 0x26061bc846a81df 0x1b6c500c0d90571 0x55c10a8642943b) (w 0x18541ad83590472 0x18bc3038613123e 0x1c4c38f890f11da 0x1d0c00f82b50e2a))) (q (q (w 0x1e0419c892f0e92 0x61c3b284f509ee 0x3c3ad870709d2 0x1de40c3c00b001a) (w 0xac01682ad0612 0x296605c875702a6 0x18243958629071d 0x3c383892f14b2)) (q (w 0xab4184800b001a 0x1d5c0a9802b005a 0xde41b2438f8172 0x137c30f838d0792) (w 0x1ad431c8435077e 0x13a427684f50dce 0x7c00586050b1a 0xbc014800f001a)))) (q (q (q (w 0xd9648787490e86 0x11ac23884bb0181 0x18e4326861f06f2 0xc7c1b286030b6a) (w 0x1d243a1801f0642 0x9d413b85eb0bd2 0x3c05c875b0e0e 0x7e479800b001a)) (q (w 0x142c00f81870c11 0x1c4c48788ed0c2a 0x1c143b282b50e2a 0x24bc1c785f10bfa) (w 0x2e43ab80ef0e0e 0xce4005800d001e 0x1c1200fc75b0f02 0x2c006800f0b1a))) (q (q (w 0x3644a6866481df 0x10d43b486db0872 0x24bc0178029098a 0x1d6c382801f0952) (w 0x1d94005800d001e 0xac01682ad0bfa 0x297405c875702a6 0x3400783090e0a)) (q (w 0xb40ef402b8016 0x10fc351402f8052 0x131400f40b984ee 0x61e35f870482a7) (w 0xad6007800d0016 0xad401781b31439 0x3bc37381530ed2 0x18bc015835904b2))))))) (q (q (q (q (q (q (w 0x1804389871f117e 0x1d6c00f84a9125e 0x34005870514e6 0x243c356401f801e) (w 0x5540ab86148057 0x3be21c8496805f 0x163c3a981c503c1 0xa401685830ee2)) (q (w 0x1de41688029803e 0xa60148704805b 0x190a0a9c50d0c29 0x158c45e4155867a) (w 0x1b2c34a872b053a 0x55e05e846f0d9e 0xa215ac50d0929 0xa6006800b001e))) (q (q (w 0xad21b2c5c10c25 0x144c4a242b58882 0x5f405d813a871f 0x3fc0e7835c8277) (w 0x3400588da839f 0x68c14e43bf801e 0x24f417a43198632 0x16b437585cd0a9a)) (q (w 0x7c007800d0016 0x2c3148a5e8c07 0xb6016800f001a 0x180c016872b1179) (w 0xa441df87710052 0xefe0b58126805b 0x1c1a301c16b01d9 0x2c007800d005a)))) (q (q (q (w 0x1d5c1778186805b 0x3c006800b005a 0x2372005c01f0052 0x12f43a7400d92de) (w 0x2c25482b70ec2 0x9bc14c400b8ef2 0x104c24a400f833a 0x17342bd401f892e)) (q (w 0xde446140298a9a 0x50c093402d86fe 0x6761108200830f 0xe2215bc50d0c21) (w 0x2c1fd457b8802 0x196005806487f7 0x269a326c00b1309 0x2c4c846bf8016))) (q (q (w 0xdc600583708db7 0x102388c00b0e21 0x2c01f40418016 0x1f6005807c807f) (w 0x1e201ec00b0079 0x2c3c940798016 0x1ee005807a8e87 0x1e5a3a4c00b0f59)) (q (w 0x2c4e5474f8016 0x1d5e00589d28ea7 0x28523adc00b1465 0x2c52047618016) (w 0xaac054864c8017 0xb2c0b880ec8153 0xaca3b2c5f9058e 0x290a159c26b05a6))))) (q (q (q (q (w 0x9d430f47698aba 0x72402047718172 0x1de62bc85770736 0xa9615785f30549) (w 0x247c0178239116d 0x5438442af8c26 0x1e063e580130022 0x16ba3c9c1c30af1)) (q (w 0x137426b8159025e 0x42c13c86a28b5f 0x22dc331861f0c3a 0x4b4122863b0c8a) (w 0x185420881590132 0x187634484d7144e 0x127c2be85d50ec1 0x6c229836b0e66))) (q (q (w 0x1b1429589128c77 0x131421a89b30c76 0x12023cbc7cb0742 0x24e438485ef014a) (w 0x14843c085d50dda 0x1124474891302e6 0x10d44d9863b0f2e 0x1eb63e583a1098a)) (q (w 0x91e2bf82470bc9 0x148421448c38baa 0x59c25244298ba6 0x10a43c085230a76) (w 0xe2c36884011186 0x26cc3cb863b0f5a 0x10d43e583a1098a 0x10a609e81268803)))) (q (q (q (w 0x192223c445088d 0xf02201c4030296 0x1574351463b808e 0xa3414787088da3) (w 0x1eb611780648f2f 0x230e193832900c9 0x1eb246dc281054e 0x1eb615582a7028e)) (q (w 0x20ea46ec1ff0b4d 0xbb43df492f8622 0x244285853a85db 0x7144b54945812a) (w 0x1e943e5874b059e 0x34430a832f0f7e 0x1c4c47680e10932 0xe341b382ed0c02))) (q (q (w 0x25404783c5078e 0x160c36a89450fc2 0x25d2176c9790c32 0x10340a94619871a) (w 0x1a64465440d8882 0xdac2bd474b8d46 0x25161b583888f4b 0xd6a1b5c36b0715)) (q (w 0x15342de494d8056 0x1f8202dc05b00ba 0x160c2f283c50aea 0x1fa404a8093011e) (w 0xf04263836a92d7 0x1f8402d85e50aea 0x1742c685830fa6 0x1fa404a8093011e)))))) (q (q (q (q (q (w 0x1741b5895c811f 0x24e047845b0fd2 0x160c3f0805b12d5 0x24c3eb847d128a) (w 0x1fa42fa85ef00ba 0xd6202dc6d5011e 0x294326405d842a 0xbb43ed408f8556)) (q (w 0x254048853b0a36 0xdae1f084de8127 0xd621e0c3391195 0xc44303464d863e) (w 0x24447c853a92bb 0x23e636a87db012a 0x11ac30883790c39 0x1c5438988f311da))) (q (q (w 0x10ec300896b8e62 0x146c3f887dd09da 0x1d1c03b88f90a16 0x1e0c043807500e6) (w 0x258425d87db0fda 0x25aa3edc7e90f7e 0x21c3a386d705d6 0x1efc25787e90f06)) (q (w 0x1fc43ed850d0872 0xbc19e816291f3 0x184a0b1c0d70a2a 0xe3c45b833b0b92) (w 0x1f821c7c783010e 0x43c0b1838f0fca 0x86c31186370cc6 0x1824302891507e6)))) (q (q (q (w 0x23cc48788ed08d6 0x1c4c38f80b50176 0xbac36b87310e2a 0x21c3a387e90fe2) (w 0x10e43df84af0fda 0x22da05ac8f90fb6 0x1e0c043833b067a 0x384476891a821f)) (q (w 0x12523f2c7f102c7 0xa7247cc0d70a2a 0x16dc4d5491b817a 0x21c3a38637063e) (w 0x1fb405a84f509ee 0x25863ed87bf095e 0xc4422c88cd0f9d 0x8e42df83590ef2))) (q (q (w 0xe3c45b86130fc2 0x14b42648961021e 0x21c3f882ed11f2 0x122422d805b0f06) (w 0x13b43ee84e90872 0x1cc03a8077016a 0x18bc38980e111da 0x1efc25786010e3e)) (q (w 0x10e43f287db0fda 0x1efc25786010e26 0x1ba428c405b8fb6 0xcd419c83370c4a) (w 0x1d63c1808706b2 0x21c19c82af06b5 0xcdc306410f8f06 0x1ba4087851902f6))))) (q (q (q (q (w 0x1d410a80590c6e 0x1c4c47680870e8e 0x26ac300871f0c5e 0x36400f89590fda) (w 0x1d6300871301c2 0xae40bd81cf0371 0x19dc31b8a3b116e 0x18d452282750c7a)) (q (w 0x43e04387830e8e 0x146415c82430c25 0xe4c087806d066a 0x1ba452285e90ee2) (w 0xc7c02c86350c72 0x256424b801f00ea 0x18bc02d87cb01b2 0x23b445f80e1125a))) (q (q (w 0x1c54389871d0e3e 0x1e0c04387470c02 0x1f6c21c87bf095e 0x2d427a84ed09ee) (w 0x16e3df82eb0fda 0xc7413588c90781 0x1fa203ac2d9017a 0x16ac2d0405b80b6)) (q (w 0x21e26b86050792 0x182205ac2db0571 0x73e190810f89ee 0xbb630a815d0929) (w 0xcd6220850d0721 0xcde18e826b052d 0xd6a1c7c58d0fd1 0x131c47f43918266)))) (q (q (q (w 0x16c3eb838f0fa6 0x1fc4049852912e6 0x25429d807700e6 0x1f4c26386d50122) (w 0x1fa402d87d7071e 0x1ce1b683ac80b7 0xd7a03bc21304bd 0x26d2048c2150436)) (q (w 0x1a2c14a409384d6 0x84e06a80fe812b 0xd6c1af823704bd 0xe3e0de82c6846f) (w 0x6ba1d6c1ff0b45 0xc5430341af8322 0x132618a8a04892b 0xc7428cc2d312c9))) (q (q (w 0x1d1e00987528dab 0x1c423a9c05b1269 0x16c00880150026 0x180e05586028e23) (w 0x1b0a388c6bd0e21 0x16c0098011002a 0x1dc60558a388d87 0x1ca0cec1910339)) (q (w 0x92c4ed4073883a 0x63e107818e8ef3 0x1c82107c55511b9 0x17543c947218bfa) (w 0xdc62fa83708f07 0x2702004c3630011 0xb4c47547bf8ede 0x1f3e01c8a4a8f97))))))))) (q (q (q (q (q (q (q (q (w 0x1c62016c0250059 0xb641e047198516 0x1d1e02d87468783 0x1d1a3e9c0e90941) (w 0x5c4469425384a6 0xf141fe838a8faf 0x44383438b8786 0xf0e02d8013002a)) (q (w 0x20221fec39d0dc9 0x51c19640938126 0x17bc0fe86da828f 0xb1a196c05b0be6) (w 0x443ad46e58382 0x293c302470780b6 0xf961fc83e48eb7 0x25743edc4090f15))) (q (q (w 0x1f964b388de8fc3 0x25723f4c8ed0f85 0x42a3f6c7c30812 0x18c439247f18142) (w 0x99e10f82668c63 0x1382318c6310c09 0x24fc30248c98a02 0x232608a88c8919b)) (q (w 0x20a246ec0e500f1 0x160c41848eb8b1a 0x24d617587f491ff 0x184a4acc39d093d) (w 0x17c448249618b7e 0x25962768604920b 0x14ea4b3c41d0aed 0x64076496b8bbe)))) (q (q (q (w 0x20c4b9c3ab12df 0x2324032497980fe 0x80a464c05b07b2 0xf8a1eec01b07ba) (w 0x1924c2c41d06da 0x264602d85070a12 0x3aa4d3c1751351 0x1f5c2bc49a9814a)) (q (w 0x1f5e02d82cb0afa 0x26d602d801513d1 0x257231dc05b0c75 0x8b4152402b8056) (w 0x52c19542a5845e 0x16c461414b8456 0x54c25a88fa8457 0x16c00a89e69187))) (q (q (w 0x270611682ac91f7 0x15fa4e5c2e11469 0x294a4e9c5d3073e 0x61a4a9c43912a6) (w 0x61e182830102da 0x1921fdc05b07f5 0x16c469406580b6 0x12602d804891a7)) (q (w 0x1afa023c05b008d 0x16c36d46bf80b6 0x25f602d897c8db7 0x4200ac05b0029) (w 0x16c009401180b6 0x1d0e02d87428027 0x1d3a3a4c05b0e91 0x16c3ab474f80b6))))) (q (q (q (q (w 0x1d8602d87608eaf 0x236a005c05b0015 0x16c3d648db80b6 0x16e02d84028f5b) (w 0x2832201c5831035 0x85c108481b8bea 0x17610d805c8423 0x85e309891f0e7d)) (q (w 0x205a39fc2df0ffd 0x743b281bd05d2 0xb44224844f089a 0x1d9439f88408ecb) (w 0x264429d473f8892 0x5cc0b384350ecb 0x65c3cc81f30e0e 0x1e6625485f90bea))) (q (q (w 0xc041838141077d 0xd3c30087990322 0xeac39f844b0bf2 0x17d40e48579084a) (w 0x742c18881129e 0x25f4224844f089a 0x17d40e4894f0af2 0x2204227844d003a)) (q (w 0x233a1dfc4490b06 0xc2428c882d0352 0x14660cc8191060a 0x1e662ce85ad110d) (w 0x7fc44184490a82 0x1bec28c819703ce 0x184c39b87350d1e 0x16fc469816d1112)))) (q (q (q (w 0x17e42fa85790afa 0x2204227844d003a 0x11241df88410b06 0x6fc4674519865e) (w 0x2204227844d003a 0x2524edc4490b06 0x20b4184826b0c8e 0x6640c881a90602)) (q (w 0x24c42d686f8812b 0xc2444381918a82 0x1d9237cc4490b7e 0x44c0b280650862) (w 0x7cc37c8303134e 0x150404a819703ce 0x1e0c2e680131106 0x10941d5858f102e))) (q (q (w 0x276c2bc857d0a32 0xefc42086010952 0x10dc2fa85831102 0x113c226801d0bf2) (w 0x1e6204ac73f0892 0x7fc441854103ce 0x1124227844d003a 0x17042bc8880877f)) (q (w 0x1bec2fa83bf0b7e 0x220c0ca80950e2a 0x113c226801d03fe 0xbcc15341958892) (w 0x11240ca8888877f 0x168c2e687a8832b 0x24c430388830b56 0x1be62c688628a33)))))) (q (q (q (q (q (w 0x17d42d1896b098e 0x83431a473f8892 0x13c426686410b3e 0x15042d688df0b8a) (w 0x142c288873f1106 0x247c30a81290b7e 0xcbc09384290c26 0x61c182830102da)) (q (w 0x17d444385190612 0x1e8c3b3844f0bf2 0x1c5437d890f0fb2 0x65404a871311da) (w 0x1124444844b10fe 0x61e17587fe812b 0x214a0cac1fb0025 0x173444180950efa))) (q (q (w 0x22042fa89db0af2 0x7ee22488870b06 0x7ec106c7e90e49 0x276c44085790b7e) (w 0x25442985f50b06 0xaba04ac4491112 0x13c4279805d0c6e 0x24544ae835b06b2)) (q (w 0x15f20fdc3110666 0x1fda1a0c5790682 0x1de2214c2eb05b6 0x13362fa85a90e1a) (w 0x854157813313d9 0x14cc1ad88bd1162 0xc74357872b0e6e 0x46c1ec80648267)))) (q (q (q (w 0x241a10ac4e109be 0x71416545198976 0x1d962e28a648e7f 0x1df62e882630bc9) (w 0xeaa3ccc51f1191 0x72c388441b8836 0x153c01e47e98af2 0x24c443448c98aa2)) (q (w 0xbbc372496b90da 0x11c1e249a784fe 0x72c3ab84a693b7 0x44009801c8eaf) (w 0x44020401d802a 0x263a4f3c3a70752 0x18e24f4c27f05de 0x175438349ed8ce2))) (q (q (w 0x114c3804a158ba6 0x9540094a1d88aa 0x1c02519c42702ea 0x95451ac011002a) (w 0x232251cc175084e 0x160251dc8e901ce 0x28cc51c4581874e 0x28e618e835a9467)) (q (w 0x290625d84b70ff5 0x22aa295c52b08f9 0x14b429548ab8736 0x120c39180cc8a57) (w 0x25662618958819b 0x125450dca1b05f5 0x163c4094a45862a 0x292e1d0857e9027))))) (q (q (q (q (w 0xaaa084c1050211 0x28d252cc5ef0bee 0x115c1b54a358026 0x1941ec874286d7) (w 0x297e2a885fa94bb 0xa9a4f2c9e51139 0x9b449d4a658bfa 0x49609f81249277)) (q (w 0xcaa0fcc1f9032d 0x492535c06100c6 0xe8c0204125814e 0x1284481870701ce) (w 0xaaa539c4c10747 0x9b44cf4a7984fe 0x278e4f1874c933f 0x29ee25884ad10c1))) (q (q (w 0xab2522c26d1489 0xa2c0574a7d8456 0x29fe0b8816d00f2 0x2a0625d84ad0ffd) (w 0x2a0e42980d90ff1 0x221a53cc2ef14f1 0x192542c87b0872 0x5c43834a878a02)) (q (w 0x29f61408a7c9513 0x221c41b80931095 0x182446f89828127 0x2a2e0d0883691bf) (w 0x1fea546c33310b9 0x492547c7ff0962 0x7d403c4a9182de 0x7d608a811f00ca)))) (q (q (q (w 0x15540cac1950b45 0x2a5618a82fe9527 0xab241dc3391075 0x160c44c42238446) (w 0x47e08f80789133 0x202254bc1a7032d 0x221c43d8837122e 0x2a662c186c2922f)) (q (w 0x1c3a54dc1bb032d 0x29401e4a9d85e6 0x2a861398848953f 0x7c24f6c9ed0349) (w 0x7c617f82fb047a 0x201a17fca811329 0xbfc4428879095e 0xf7c28e84de85ff))) (q (q (w 0x2a061718838932b 0x215a4ecc9d910f9 0x275c42f4aa38666 0x2a96055803c93af) (w 0x2a9e3a387070599 0x218a554c333109d 0x2a3e5478a2b096a 0x2aae188831d104d)) (q (w 0x2452106c20d1229 0x20409247db8fb6 0x2ab60e582c6824b 0x20720fcc1f90025) (w 0x2112557c89d0b1e 0x2a2c4104ab18672 0x2ace0f981969517 0x15440fc81c70025))))))) (q (q (q (q (q (q (w 0xce442341c7851a 0x2ad61b9884683f3 0x212212bc1c104ad 0x150444f4ab78672) (w 0x18442e08ab49573 0x12ac25787fa8b83 0x2ad613f85fa895f 0x20d255dc33313ad)) (q (w 0x9341014abd863a 0xcb255fc91d060a 0x13fc543432d8ba2 0x1e5e1438796950f) (w 0x4400e84b10dcd 0x23ea560c013002a 0x2c18148fb8022 0x2e2f9823b0be6))) (q (q (w 0x4a205c40b0c25 0x2292561c34b0692 0x5f43214ab7956e 0xc5413682f8958b) (w 0x1ce637e8738958f 0x1fce17482eb0fe5 0x29043fe84bd10c1 0x59409e818290c3)) (q (w 0x2906207836082cb 0x6ba0aac1cf02a9 0xc9408741af8442 0x97612e864c821f) (w 0x243c19083910c11 0xe4638f862f0e2a 0x181a326c1f700c9 0x2b2e2db8ac9863e)))) (q (q (q (w 0xc0c180811b0c99 0x2b3600889b48c9b 0x2b3e045808d06b9 0x1936140822b0c99) (w 0x2b461a5834911f5 0x1d220aac33b02a9 0x8c23a4c555051a 0xc9c13281f7035a)) (q (w 0x4c2e88a928463 0x2b564f5863495a7 0xc9c0d68281054d 0x16ec11842a78bfa) (w 0x11ac05f89468463 0x16d4302494788e6 0xe3e144838e95af 0x2b6618582e306b1))) (q (q (w 0x191a56dc439107d 0x9341814add84da 0x2b7e1468304849b 0x65a559c28d1565) (w 0x7fc0cb4ae18aaa 0x16437084fa95c7 0x442c789b489f7 0x221c48088368dc3)) (q (w 0x243441949b590f6 0x27364e6888495cb 0xc444ae83311435 0x64075433184e6) (w 0x89c11482ac9437 0x2ba654f870e95cf 0x33a4dac9b51011 0x242a053c0a7027e))))) (q (q (q (q (w 0x1a641e040cf85a6 0x4ca09fc2730d46 0xb8405e8a07940e 0x4fe21c813e95d7) (w 0x252613982d91291 0x2bae188826d15d5 0x2bb616982d90fe9 0x21c2575c33315d5)) (q (w 0x2640f8499b9336 0x2bc62c1889a95df 0x15c6308857112a5 0x2bce045808d06bd) (w 0xd8202dc22f00b5 0x20c1ee422f87da 0xf761f68a4086c3 0x1d3a1f6c2f71575))) (q (q (w 0x11244ac474f8aaa 0x25462a8895092b3 0x1322520c26d1529 0x112453944c984da) (w 0xe8e22483a294e7 0xd5254ac281157d 0x17f41df4355872a 0xabe04682ae872b)) (q (w 0xefe21d80230c39 0x4400a80130dcd 0x1b9e3a2880a8c3b 0x14fc3a2c2730ed9) (w 0xcbc2df87488edb 0x80a55dc6150c22 0x9dc30f42038476 0x9dc13a88d0957f)))) (q (q (q (w 0x2346365864908d6 0x1b9614383490dc9 0xf9627383e509c1 0x17062e08ab10c29) (w 0x78a4fbc28d13ed 0x3a43834af584c6 0x2be62d6883295ef 0x78a126c24d0609)) (q (w 0x2a9a57dc2630382 0xb5447e4aa786a2 0x10401e84a685ab 0x1ebc3f1864295fb) (w 0xbc1ad46438ee6 0x1ebe30182ce8ee7 0x210210aca870429 0x8b40d847e395b6))) (q (q (w 0x7e62d681f8950f 0x2b6e30a84090c0d 0x16921d7c3af0779 0x16143614aff8d7e) (w 0x15e4212857c9603 0x259e2108966884b 0x94e2be82530aed 0x92e125824f0af1)) (q (w 0x2c0e01f80410af9 0x1ce62cd87390c25 0x94c3a988d30af1 0x115c22c8b02960b) (w 0x2c1e0f983049607 0x1086210841d12a1 0x168a4a8c0611371 0x25524dcc1f70b76)))))) (q (q (q (q (q (w 0x109c2bb44af895e 0x80c18344278846 0x2c2619c884a8407 0x4a4b4c9690c21) (w 0xa3c10146ed8dda 0x94a585c07f00f2 0x1e4a586c96706da 0x1e942d445d98bb2)) (q (w 0x1e4e1b485a506d2 0x1c9e18887270d31 0x29f419382210609 0x16b445142218502) (w 0x25743dd47a5913a 0x2c3e49888588f77 0x21a2588c4290c01 0x8b42f24b138b1a))) (q (q (w 0x219a0f2c26503ca 0x21aa116c5830b1a 0x6b40ef48678b0a 0x45435f81f4962b) (w 0xdac26f84e107b2 0x6760ce822283eb 0xf92111c5ef0d91 0x7721b5c41d06da)) (q (w 0x16c4e046c985e2 0x95e131825680b7 0x9840dd81a703b9 0x9861b584e68377) (w 0x1ef21b5c1bd059d 0xe342bf44e781fe 0x2c5e2c6884e9383 0x21e443b83cf10f5)))) (q (q (q (w 0x29b61718a6c879f 0x176258cc95d10a1 0xd432a45d98a9a 0x1f1c47b8acc9637) (w 0x2c761be886a959b 0x190430b80db003d 0xd407787a2803f 0x9ac4a940ef8072)) (q (w 0x17bc2a8870e963f 0xb6616c88068e1f 0x110a590c4370d45 0x18d430f801f01b6) (w 0xb5c58f401f8c72 0x3aa221c54101b7 0xdb41d540eb802e 0x2c8e18889aa963f))) (q (q (w 0x1baa592c17f06b9 0x1bae00a80110026 0x16660a8812b0b31 0x2b3638387471599) (w 0x20d258ecb1d10f1 0x4ca593c85b0992 0xce41e08b298d36 0xb42374b2b85c2)) (q (w 0x11342278700965b 0x1b16362853a8e03 0x2cbe21d843910fd 0xe5a4adc95b1449) (w 0x273c2498655000e 0x1e31286bb0872 0xd641ad825b1589 0xe5e18e8a0684b7))))) (q (q (q (q (w 0x18d22a5c54b0d45 0x2c1a312c6170636 0x20ec3094655851a 0x51c18146bb8f86) (w 0xfb43c741478476 0x281e19c8842939f 0x266e41f899b0571 0x11bc1bec37d10d9)) (q (w 0x1ca443f4ac594ee 0x22442d6888c960f 0x1e163c288a69663 0x1e3e3c78a830571) (w 0x21723d0c7a11095 0xfb441d4a83961e 0x24bc42543ed93ae 0x24be1b988409077))) (q (q (w 0x16824ebc28314bd 0x297e4ba85cd130a 0x2982587c1c90af1 0x295c3514a618136) (w 0x193c53080c10526 0x4d41f986350c46 0x744302846b0436 0x30648788f30876)) (q (w 0x65a09ac0950901 0x79c0588a7f0aa2 0x9b40cc82f9052e 0x24cc197890d0616) (w 0xa4e15e82bb0cfe 0x1842015c02b0f61 0x5cc25142bb877e 0x94a15ec42704a6)))) (q (q (q (w 0x24aa1dfc49d02e6 0x256c529449d898a 0x256e2df857e9257 0xba41718acd0e11) (w 0x4c00886010cb6 0x292456042e9802a 0x5400880410076 0xdc42be4a618026)) (q (w 0x5402084a914c2 0x443a380130e0e 0x4c00a80110e0a 0xec52443719602) (w 0x4c00a80110082 0xdc61b8861d0952 0xce4169826b072d 0x1c161358b2a872f))) (q (q (w 0x10401d84c51491 0xee00980150022 0x23ec1b888f105d1 0x1c243cb82ce85d3) (w 0x23ec1b8894a94c3 0x1e5c39f8a989297 0x44384894b154e 0x23ec38380150026)) (q (w 0x87e10f81de8e13 0xb6c47d83710c01 0x15fa384c8fb0e12 0x44020874712c2) (w 0x1c4c4768013002a 0x298435b47978e12 0x252e19783330672 0x4c00887070e8e)))))))) (q (q (q (q (q (q (q (w 0x1e5c3614961802a 0x1c4c476896106ca 0x4cc3e349618e12 0x1d1c16682d105de) (w 0x1aa404280310e0e 0x18a400a80130022 0xdea530c3c30e12 0x25940e885110436)) (q (w 0x1304228870b0fba 0xec2528afd0c3a 0x2140188707003a 0x5400880410d52) (w 0x243c47983710026 0x1854285891f0e2a 0xf0c384871311da 0x9d43e78496803b))) (q (q (w 0x232c06c85eb04ee 0x297201dc0e1117e 0x85432685f500c2 0x8c400e81530d6a) (w 0x142c2df89610dd6 0x172438988ed0c2a 0xe4417487970d86 0x1e0416d81330f8e)) (q (w 0x21401883c314c2 0x5400980110d52 0x7647d87090c52 0xbec325803b0b31) (w 0xc440fd834706b6 0xb6c00e86b704e6 0x2140188a610f02 0x5400980110d52)))) (q (q (q (w 0x1c5433f890f06e2 0x185438f862f117e 0x1c2438988ed123e 0xba43cb86c30b92) (w 0x4ca00ec8fb0786 0x2b341a9403b85c6 0xf0c01d81cd003a 0x1aa447d87090c52)) (q (w 0x4c0088031010a 0x1c1c3a3894b002a 0x28d400a80130022 0x4e2638a488023) (w 0x1b8200ac0d50571 0x1812008c8fb0022 0x15f200ec4f50b62 0x20b2018c34106de))) (q (q (w 0x12d43004085881a 0x213415b884081ab 0x1844122861483f7 0x54c47382b4842b) (w 0x91621d875a8437 0xad642982731081 0x2292174c4b512e1 0x1d0a1b7c8a312d2)) (q (w 0x153451743718a9a 0x11fc2f8848686f7 0x27a417787d68787 0x11fe0e285f30bde) (w 0x7142f788d30af9 0x180407a835a890f 0x1a3c314862f052e 0xc2c39b873d1012))))) (q (q (q (q (w 0x2174171861304da 0xcbc243834b114e 0x11fc41b88a30b7e 0x229c4788906890f) (w 0x2242252c8a3096a 0x2a3438b800b0a1a 0x12d445384a5120e 0x3a40b58173110e)) (q (w 0x11fc41b88a30b7e 0x121c40481c5059e 0x121c1678a150be6 0x42005c5f3038a) (w 0xdea23fc5d50ba6 0x1de41bd4487838a 0x17563cc8984894b 0x17ce2a689851606))) (q (q (w 0x273a30ec58d10dd 0x25d2326c7b1124a 0x13a430245f38be6 0x1ad62a68a5e8d53) (w 0x98c00889b700c2 0x1b0e0d9837a8d6f 0x121c426885f0c9a 0x7fc2f946e184b2)) (q (w 0x1adc37085a30b42 0x229c2e6854d00c2 0x994243884d05b6 0x1ade53b887c8be7) (w 0x22242208a470cc9 0x2c435b46e1871a 0x39425080af0982 0x23cc3708a1d0ec2)))) (q (q (q (w 0x39601f86010e2a 0x14ec1e387610755 0xa3c2bb80e50952 0xfdc1eb803f023a) (w 0x19342d0885f07f2 0x229c0d981bf03ae 0x964243884d05b6 0x2974449806504c6)) (q (w 0x9942e6854d0be6 0x17342a685790102 0x441e98370807f 0x17342f98065007e) (w 0x128201fc26304ca 0x441d58167143a 0xfdc1eb8967078e 0x15dc0df81d70b42))) (q (q (w 0x98c2e6854d06f6 0x36430c866481cb 0x22244498441096a 0x44405862d136e) (w 0x14e407280650302 0x994131803f0a62 0xb6c2a685e30bc2 0x217a01fc487109a)) (q (w 0x202c18184b51646 0x3964538145027a 0x21f209ec4b51015 0x20e4276814d0196) (w 0x26ac45e86050612 0x1c5448788a71126 0x2c0c0fa41458c02 0x14bc21780110d6a)))))) (q (q (q (q (q (w 0x17342a685e50a6e 0x75e08a84e4829b 0x14ec3b0813d1111 0x80408981450952) (w 0x6040df854d0b52 0x1c9c4e7413d83ae 0x4f62ea813c8303 0x45c14780e50289)) (q (w 0x21bc44480410962 0xd4c4f38995074a 0x15dc09e80110e22 0x16ec35f85df0b9a) (w 0x5342d5818110be 0xfc2a68783037e 0x229c16d837b0366 0x294a020c487109a))) (q (q (w 0x222443e84ed116a 0x2c0c50e87011126 0x24e443740e5914e 0x18a4529858d1112) (w 0x2644354887d0e56 0x16ac2dd80e50082 0x1e0c1bd81bf029a 0xb6c45385cd0a9a)) (q (w 0x229401f8487109a 0x16e421985e48083 0x1734452803f0082 0x10630e88a4807f) (w 0x1ee03e807b0021 0x23b40a98729092d 0x1e403d407d81c2 0x1ee0ba897e80f3)))) (q (q (q (w 0x39622c845700f1 0x21aa09ec1bf032d 0x218440388790972 0x53617f83a1028b) (w 0x2a62f885f90151 0x29620c0c42704a5 0x15fc02381d903aa 0x29423f81810716)) (q (w 0x127c25181730032 0x12a40a682ff028a 0x6446481808033 0x12a4251849f02e6) (w 0x11a00cc2ff029a 0x17d41c5857d037e 0x6422a845300f2 0x12a417f814d028a))) (q (q (w 0x32c28484808033 0x59c29d414d8bfa 0x201c259886a8303 0x127a0eaca8f110a) (w 0x153c1d381d7857a 0x2294106885a83b3 0xe0c1de41f59146 0x2a5a106c39b0403)) (q (w 0x26fa0d3c1a7043e 0x7fc56f421f8a92 0xaf613582d484a7 0xd4a063c0c700f1) (w 0xb56182830102da 0xdc6040808306a1 0x246a1c5c3491459 0x114c03c43a5863a))))) (q (q (q (q (w 0x243c45e43ab88aa 0xa0418243bd8e6a 0x5a40b382ce87f3 0x9c418d8a5082d3) (w 0xc6414c800f053a 0x173c2e880108533 0x6c2a883408637 0x15f41cd80408683)) (q (w 0x26aa217c1c50a9e 0xbac22ac8a70f0a 0x202c1548309096a 0x232407380a51112) (w 0x27a43eb88a50bde 0x71424382ef126e 0x179222bc42f13aa 0x2bec0ee83b9150e))) (q (q (w 0x15fc4e9801104c6 0x6c40f04459838a 0x116420d804903ca 0x23242a8857f01ce) (w 0x1cfc0b887d7142a 0x22ea0f2c1c5131e 0x10ec444887d0986 0xa5c3458add0882)) (q (w 0xf94136830b1126 0x5b40ba80b110be 0x229a1f2ca7f0696 0x10d42f285ab062e) (w 0xd24444885f096a 0x11fc0088a4b04c6 0x154402089d307ca 0x22842a081c50bea)))) (q (q (q (w 0x202c1688839090e 0x275422b81e5114a 0x2c841494041885e 0x1c02149c26d05a2) (w 0x79c0cc887d032e 0x1a2c17c890d0dce 0x10dc32486470d4a 0x29fa18bc30b04da)) (q (w 0x79c0cc80b1032e 0x1a2c17c890d052e 0xcbc32486470d4a 0x166a1f2c30b04da) (w 0x135420c810907e2 0x41e083844509a6 0x41c130c2611125 0xbe40f681e903d6))) (q (q (w 0x1a2c37e86a105f6 0x1fbc3dc877f0d22 0x41e1c688a10a82 0x1cbc06689310015) (w 0x199c02483bb076e 0x79c10282f9034e 0x21f453f80af032e 0xa5c37381990162)) (q (w 0xc5c1f28107121a 0x217c136830b0526 0x16fc4be8a3302da 0x15e42128783160a) (w 0xcbc15f80410afa 0x121c4508541038a 0x79445282d11072 0x2e21789d508ae))))))) (q (q (q (q (q (q (w 0x982020c4551149 0x12d433284370882 0x3a40b581731112 0x15f42bc838d08fe) (w 0x275416780d1114a 0x120c4ec8664819b 0x6c40ef83bb076e 0x80c11d826312f2)) (q (w 0x15442fa85ef01a2 0x222425a80ab014a 0x15fc1c688a501ce 0x33446480e3142a) (w 0x115c0f282d11016 0x275400582cf090e 0x102052c1c5085e 0x12d4052885f0616))) (q (q (w 0x33446480e71112 0x2294405800b059e 0x115c41c81e505a2 0x121c0e2842f13aa) (w 0x108c0b980108017 0x29614780788083 0x1e2055c0c500f1 0x1e2a062c283050a)) (q (w 0x189414e40cd8a1a 0x2072083c00f0632 0x38c01e416b8b5a 0x222c2c28864807b) (w 0x2be057807881c7 0x2c320d3c1531059 0x6fc47141b18a9e 0x153c2a8807883cb)))) (q (q (q (w 0x7ae21683c483d3 0x20920f6c3391071 0x81657687f705c2 0x7a2130c47f0afd) (w 0x2c120f4c5f71182 0xc744d7428382ea 0x250c14a42858266 0x1b403785ca851f)) (q (w 0xc5e2468ada80df 0x194a159cb290565 0x175c38843bb898a 0xa3405243c58022) (w 0x10e43108a52814b 0x12b40b143e5895a 0x10ac52943f18872 0x26aa20cc439095a))) (q (q (w 0x1e220dc7b51556 0xe3c03c41198232 0x1d0403c44258e32 0x7b4412442b8e42) (w 0x10b658488a683db 0x49a076c01701d9 0x25c03c4017802e 0x2b60568078812f)) (q (w 0x1e2093c28b00f1 0x48c03c428b889e 0x39e07380788247 0x1e208ec11d00f1) (w 0x45c03c41118222 0x1e60648078822f 0xa2a064c289024d 0x22ac0644127889a))))) (q (q (q (q (w 0xe2e143838a8517 0x2c2a0ecc45303b1 0xb841d2442f823a 0x111613989f8874b) (w 0x1062226c0c515d1 0xb4c15944198ae2 0x96e173825a8567 0x44601e8111015d)) (q (w 0x2a7a0ebc4c503ad 0x6e2227c54f0aa2 0x160c42b44538cee 0x23cc0608a7688ab) (w 0x115e19d86128183 0x184a22cc33d1311 0x7431a81550eca 0xfcc30244b3839e))) (q (q (w 0x1c5448784f507ca 0x2ec39843e594a6 0x8e432040bb89ee 0xa2c16743f3882e) (w 0x34424d44b9838a 0x14c63ae807889ab 0x244a076c17101d9 0x12d44d545378a16)) (q (w 0x11a62af84688a73 0xe842f885ef03ad 0x144419e861483af 0x157e47781528a93) (w 0xb1a2b8c3390075 0xffc1c445798fae 0x13041d4849e8713 0x1746256865a87ff)))) (q (q (q (w 0x21a22eac5ad1009 0x16b443b45df8b5a 0x178e2d688828bc3 0x190a176c51505d9) (w 0x17922f9c5ad0b6e 0x22bc1d5461988fe 0x189625186218bea 0x39a2a5c2750a95)) (q (w 0x302321c47f13ea 0x16b444a40c189da 0x194e2c685de8c9b 0x2bec51b83b90bc9) (w 0x5c4008847f0492 0x274c145898f0e7e 0x10d42f243b9838a 0x274c008847f04c6))) (q (q (w 0xa4c5414667838a 0xb3c38a834b121e 0x153c2f1803d01aa 0x24f4525853d0aa2) (w 0x1754168828b038a 0xbbc57c831d0f4a 0xa4e2d586670772 0x12e42f980d101f5)) (q (w 0x1844197833b0a26 0xfd4476892d0c26 0x35453687130e3a 0x2be42ea82d1096a) (w 0x53c1dc87a505de 0x1e142df85ab0cce 0x17d403d40fb8526 0x3a445683a1059e)))))) (q (q (q (q (q (w 0xa2c33380fb0bc6 0x128a03dc5ab038a 0xe844a783ab098a 0x3ec074864281f7) (w 0x286207dc3a1129e 0x163c0b54293920a 0x11fc3a9857e82d7 0x1ec0b587a48a7b)) (q (w 0x16343d2407b8bbe 0x7142bf407b80f6 0x1484291801082d7 0x199e25e85d48c87) (w 0x18d433a85930371 0x6e450685de8373 0x2cc405a827508a2 0x14440af83470bc6))) (q (q (w 0x18ac2da85f308b2 0x7e448f82db0ad6 0x1c4c45f83730a16 0x57e03d87a10cb6) (w 0x3642f1849d0ca5 0x2d41ae80d102fe 0x57c03682430472 0x1c4c38f88bf0c5e)) (q (w 0x7e430982db0cb6 0x1ec3d083730a16 0x16d431586370cda 0x6e640d893882bf) (w 0x6e42f184b50ba9 0xdcc28586670bbe 0x7e430985bf0f42 0x18bc02e462b80f6)))) (q (q (q (w 0x18ac32d815f0e3e 0x1ec0fc87a105b6 0x19c03485f282bf 0x7e42da891f02be) (w 0x97c1ae415f80f6 0x11fc0b386c48be7 0x10d40dc849d1226 0x11fc123801082cf)) (q (w 0xe844d981670a46 0x244a0b3c43503b2 0x178c2f081670a42 0x17540b3c0d50dae) (w 0x196c254858d0bbe 0x16ac0af87370c52 0x57e03d87a105b6 0x196c25485ab02cd))) (q (q (w 0x57c1c8858d0bbe 0x1ec0fc87a105b6 0x57e3d287850baa 0x13cc4d141678c9a) (w 0x59e2c1816683f3 0x1dca123c94d0c11 0x148c3e945d5867a 0x178629089588bbf)) (q (w 0x17ca100c3990401 0x59c3d245e3805e 0x17ce2a780e682cf 0x179212ac2551511) (w 0x2bba125c24b04ce 0x51a002c0c3000a 0x1d94514414793de 0x2ba133c5490c82))))) (q (q (q (q (w 0xed41e140ab8156 0x344197821a876b 0x19361c6899c8c57 0x194e2a7855100f1) (w 0x196e22c88e711f1 0x1c3a1c4c3890905 0x17dc2a8854f00f2 0x35c06988b88ccf)) (q (w 0x20c03f852881a7 0x19de1a480108ceb 0x25a2352c3010696 0x11c2354c4ed0a1a) (w 0x2592078c2b901e2 0x5cc07544098812 0x1efa075c91311d2 0x16343e846b58b06))) (q (q (w 0x1b1626886a28d6f 0x243c24a85631219 0x59a370c7e71266 0x1b408646e78b2e) (w 0xa0e21382828dd7 0x134422381891481 0x1ecc3bb88b8884f 0x243c37384948e03)) (q (w 0x1c1e5118ac68dcf 0x19fc13684270da1 0x243c18a8609092a 0x24ec375818e884f) (w 0x1a8c0868159158e 0x19fc1368463016e 0x43c18a8609092a 0x140f884ed121e)))) (q (q (q (w 0x18f4331864f0cfa 0x9b44f58a3d0c46 0xfd401186e10cfe 0xc543048137092a) (w 0x24cc18a829b121e 0x243c24a81670b2e 0x295c56a400584da 0x1417280b30f66)) (q (w 0x8c4bd86e10d46 0x182409b849507ea 0x9b418a829b121e 0x27ac31140059266) (w 0x12541fa86e10c9e 0x2ce48783150c12 0x27405982e10185 0x8c4bd800508c6))) (q (q (w 0xa6c4878609026e 0x16499826d062a 0x1b8427984270c71 0xc5430483f5004a) (w 0x1448784950432 0xc37381f0813b 0x118c27c809d09a2 0x19f433f8933052e)) (q (w 0x157435182190c7a 0xc54304849507ea 0x1b840028025121e 0x564383400384da) (w 0x7c4051810d00da 0x198c33f826d1262 0x9431e867d0c46 0xc5430483f50dc2)))))))))) (q (q (q (q (w 0x1448784950432 0x4bc2ae86a309a2 0xccc563893b0312 0x1824002867f04da) (w 0x164878495062a 0x182418982e51015 0x2294499890f062a 0xddc1e1409d800a)) (q (w 0x27454080028147 0xe00288a50522 0x160328991124d 0x181419085b50c79) (w 0x13c431e409d8c12 0xc1204ec09d09e6 0x153453140b383ee 0x56617280d4816f))) (q (q (w 0x2bca0c4c38308f9 0xbac3de418f863a 0xaac0a582a88433 0x196407c80b1026a) (w 0x23dc0688acf0d5e 0x1b944d381c1065e 0x2542ef85e10022 0x1f543e887d90bfa)) (q (w 0x1ef425d84bd096a 0x864044808b0952 0x9fc4f087c105de 0x2b3c35880fe826b) (w 0x70419788f701a2 0x2240458011134e 0x4d410c89e10f82 0x127c0d483aa826b)))) (q (q (q (w 0x274c09a408f811e 0x7144f4893702e2 0x1ad43de89e10f82 0x19c027804b009a) (w 0x4d635b806b00d2 0x1faa0a5c0d109cd 0xc2c57986ad0dc2 0xa6e09a87c50432)) (q (w 0x63e3e2818f0fd5 0x13a450981d70d69 0x3e405887eb1162 0x1abc3568659121e) (w 0xd2416780d1031e 0x70414d87cd050e 0x11242f085df0022 0x12ec25e87d50fa2))) (w 0x22c025804d0f7a 0x1ac0348067009e 0x8644f087c10112 0x3e625481350f8a))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1677910021),(1,229256563482677),(2,73752444949314405024497820),(3,255924100824383227276415687547757750397237235858669574),(4,30830375736082308503060484),(5,127005875314814),(6,4612100382032457539620),(7,1387139475112747028),(8,13825851550),(9,117111478861960),(10,93694038668630719277031449),(11,981874339568910491),(12,127007821570137),(14,1711436585058869325),(15,140706207402770414577313733230421839910680591713272024777334243332),(20,129208120033446),(21,4612172439626495483952),(22,210470662604424519479910858758),(23,210015244001311),(24,8523413693231504359590),(29,8518926508087076318922984367636484),(30,873798943896756375),(31,129208119795838),(32,122608902586519),(34,145140367032329),(35,1376393),(36,1638537),(40,819721658540924933),(44,15089778950057228369924),(45,73753219748578353382531220),(46,1441211808303480877),(47,15906717853),(50,13691617436),(55,1648378493627318303),(56,14942214005766452543494),(57,126457461932231),(58,38388006850642804201660441),(59,1369127825113989160),(60,959373385405841557),(61,1053969318679650413),(62,8377174963176078972715021942439998),(66,529892743161939813487335604274),(67,63145348102836858871132214381618356306),(71,332152480573251824441754401580525882253463),(72,1441211807900737568),(73,11437945196087818027070),(74,117112149319766),(75,13020446739),(78,122417759324477207351525380),(81,990910679572709445),(82,13020651699),(83,14228349077),(84,954879131828789412),(85,519993456080634109460114260118),(86,116011497177239),(87,63475763668198435427893396),(89,8670816494189718904986),(90,11437526295343385591830),(91,129208120172745),(92,1878054926387961875),(93,309521583074398219282258567193),(96,8458074317238877317863678712791044),(97,10182981046451145187346),(98,13020602547),(99,959373384130732181),(100,13020618931),(102,1720444882751512635),(103,8438017250203577189429330336718898),(105,14456936645532034035208933836733857796),(106,1693419986183716889),(109,4464553466435654311989),(111,10256632915856673923090),(112,3383639),(113,126458468565082),(114,14698569890),(115,968380584794800279),(117,8523364153085176234147),(118,117660563300503),(119,1540348726211158023),(120,3791548649173115194211616394778143969532755993),(124,968374533319499793),(125,127008023060663),(128,3449175),(131,419240505051333842832675678643351265001476),(132,15121510078609214046209153087049875460),(135,1711436583582212125),(136,519993456154421085755086708884),(139,873801142919995547),(140,986394981894955163),(142,873801142920011931),(143,986394981894971547),(145,986394983572717723),(146,113811936993429),(147,14295916706),(153,8518926508084899576100688876322820),(154,100617461637137),(157,130869614557032126341136409),(158,69823804812800355059663011),(159,38387010726462824154325017),(162,14228717657),(163,855786745618645141),(165,84630378686081858195824648),(166,972894631594729629),(169,1720444882751512638),(170,517250301749771223843806740208948506312708),(171,2535519103596072269038510754144281),(172,1693419986183692313),(175,128658363621485),(177,15237582610421116452943),(178,1319067),(179,15704498285),(180,824256599485063327),(181,1071983718196240553),(191,1297054836638056472),(192,8191345279406278172823),(193,10805821596),(195,117655865049145),(196,73752592536779443454681283),(197,1342104577746755623),(200,563010433741979690),(202,71939794188743397875146910),(206,604170960900400745493048942740),(210,10773132750418941878306),(211,115460311790378391894999092),(215,11476992165),(216,127007217705118),(220,1071983719807115465),(221,828758550314819747),(227,8523323606392395554974),(231,208915598581789),(232,1711436583985127484),(234,14362935385),(236,127008090284227),(242,8523413693780588830883),(244,73752998414688659489358005),(245,972891332456005768),(246,100067638239284),(248,6369414459848786694579663816376346),(250,102262635348060),(252,1711436583984865309),(253,14094276342697295568950),(256,7969961830874359603395),(257,70729171052474814881349786),(258,12215287865),(262,8523368656685273522371),(263,1062978718233223331),(264,1441185969377484837),(265,693273020434127527614594883592),(266,210015244501039),(267,7748194937405214223364851924860934),(268,8120639505),(269,4685882870672667426838),(270,1914088669464338473),(271,1878057675569782834),(272,73752002110347100885827732),(273,1103512766093058211),(277,112162871140533),(278,15436677241),(279,1486237360290619461),(280,1058448728917385385),(283,96725281459813916304801824),(285,855786745484386458),(290,37782916801080430097506354),(291,4612100383681993441312),(293,71939794170728999499948200),(294,846779546229661850),(297,1058449279075770522),(298,131405465510039),(299,8781505963632006348969),(301,3568225412492302653364547103683238041672007684),(302,11806479191216153272361),(303,1369121227842879528),(304,127006881923230),(307,963232807665753980870924042246),(318,117570176023058208151322642),(321,127008761438399),(322,21104029887807487729592760971162599428),(325,1040442027123564713),(327,37782326334113491792052260),(329,8191340775806986305684),(332,51177002013388223837156702477665484804),(338,1067454278904684692),(339,7859155249697805148329),(343,118488824206697214043758598),(345,2576175523413963073496557998358532),(346,963872587053187123),(347,1720444884026613847),(349,567654461237022866989639338716439488102406),(350,11363577185613537116185),(362,6936818044912614621354),(364,8053530679),(366,100066833408057),(372,103367622112505030739681305),(374,115465033918149040544563231),(382,6369374840931900075437192479227932),(383,14363033689),(390,21103076649220553042591711637287256068),(395,314474552895247135107103293463),(396,1387139475112828948),(397,16040943774),(406,1103511114074251439),(408,563009331009085466),(410,103367843513966311968006217),(411,11363757330148522106900),(416,1040449175089889443),(417,4685954936513512489010),(419,115463853326510728799469599),(422,12819316918),(423,1040435979809480854),(426,4685936913868196036687),(432,932356736383549611),(434,1720444883825385534),(436,13624737989),(437,7010587004609316020374),(439,540492434732974140),(440,13893099706),(441,210015244501047),(445,15772475558),(446,109959484973125),(448,11953868503918762827842),(450,73752592536779443454714051),(452,604181540292752104437975629972),(453,1058448729051619482),(455,855785096552456355),(456,1697925783156621341),(458,64382236690005368275009700),(459,314474550939730096870578503684),(465,549710667370027351063374610590),(466,11363757346091306352665),(469,14430134434),(470,8781713157805590405283),(471,569517707961677441962400579778),(473,1724938037488025636),(474,66498890031626080220668052),(476,8707903644818099069097),(477,118211393167510),(478,210564866211893),(479,8523413698179575169175),(480,11437553330685045260313),(481,990910679573102740),(482,8671010170415716090014),(487,8634031038001221959736),(494,1486240109874995269),(498,4612231001816760426552),(502,12483739711),(504,15237582628563058335823),(505,117572131562575955409108998),(508,846779546430947482),(509,8781708649255677542556),(510,9039904513996642443465),(511,8523395679382884991183),(512,1040449724912943158),(513,15436415097),(516,1724947384008138837),(517,4686036005156035461182),(518,4685914397519326462002),(524,7748194941938723084545590504652850),(525,56221692196620257058455640),(528,1040445327000658083),(530,7932973754488771240105),(532,12214804537),(533,73753145984137649068589218),(534,12214829119),(535,8633950029289935356063),(542,14351949740946371952644),(545,4464593998832300646453),(546,93696436884974090198638617),(547,14647124667723489001476),(550,73751633161954827477205143),(551,127008827957397),(553,14905428604010761609250),(554,126456320434234),(555,210015244632111),(556,210015244443679),(564,762600988545306953025147281458),(575,16040911006),(579,129208119910569),(590,1040453574143320214),(594,1058472918508732587),(599,12544686740631343243332),(601,4259959583221098845728643419258503898102546436),(604,8523301090044801261718),(612,4612172439626495467540),(614,8781708641010212880551),(618,12618253041643951898694),(629,102762052371028396944760900),(636,230284051237417362433687814148),(637,307037240588836579333829165060),(652,1693419986049474585),(661,1099000918920806596),(664,73753145925589205517770901),(665,11806479191216153337904),(667,1040449725718405215),(668,37783396461459591959871513),(670,1040444776909365406),(675,11437553315291949621270),(676,210015244476447),(677,1878059873988960291),(687,1697926884614660158),(696,8518926508087076287397786976043012),(700,8523413676736950714534),(701,130305551278274),(704,8781690634858913095846),(709,130857656180934),(716,23575750731573682906464262),(727,3858156880637391879129872562009310750438457350),(736,14094366441082954178654),(744,1693419986183954487),(746,14094753694017871347743),(748,129208119845033),(751,972895731106373791),(752,118211795869897),(753,63477127922508831033624913874600132639),(758,242662847204281874212022796308),(761,8523418197379008184471),(769,14362566807),(774,4464508416693807546400),(779,14351864145614343290884),(780,1062976519612530846),(781,131404458803358),(782,13422805113),(783,14647012050793696116740),(784,1040449725584162985),(785,14794631044877875544068),(786,8523368657784113799318),(787,229256563884124),(788,3449209),(789,7047336349525877653591),(790,127008761372879),(791,3547457),(792,4686036004055584309303),(793,9777116656828877504516),(794,14315015698961427202052),(795,14499483139698522718212),(796,14610163604140780027908),(797,936859236700815528),(798,14942204997467551956996),(799,129660762420795607546544150),(800,14351918195407746891782),(801,14967038126),(802,14610172612439680614406),(803,227055728476210),(804,231453774987314),(805,235235811468354868127023104006),(806,12618469232568276025431),(808,3186967),(809,1040456322788008085),(810,846779545894019226),(813,4685869359323693703193),(814,3186971),(815,3219739),(818,36573253062157757671997462),(819,8523418196279563821224),(820,3383643),(823,9003002018100078551241),(824,3252517),(826,122610177982639),(827,927846539149631646),(828,3186987),(829,3219755),(831,3416379),(834,1825538196356770724629394328084501),(836,3416411),(838,1531290399598616581),(839,3449141),(842,3547445),(843,71939609207815877536702489),(845,3449143),(846,1906764406487333368679663697018905),(847,3547447),(848,3383611),(849,229254751731762),(850,7600905337914900496554),(851,3219787),(852,38388006954228896313811004),(857,36573252940546272940818452),(858,569488990955352643348222689308),(859,13422764049),(861,1720477324451766382),(862,1071983720075485385),(863,15906726044),(865,15772475431),(866,15385025961370646364187),(868,6715425587531569479844),(869,3449173),(870,3514709),(874,1387177408398270500),(875,206716306890777),(877,71939757254703061325463722),(878,841895944026646574139248672797),(879,2580789),(881,3187039),(882,842274297670394025),(886,127007418769566),(887,3416421),(888,3449189),(889,3481957),(892,117661166936150),(893,3416427),(894,3481963),(895,3187055),(896,297129185917151153250927525904),(898,2576175530969749446080843514691588),(902,1071985919098699949),(904,8781690634857973399710),(909,128656686538949),(913,9002984002601856041117),(915,170982447611963),(921,130857387475139),(924,38387453542908282603651134),(927,8523224525002509721750),(928,1099007515990450354),(930,4685914399168258334775),(932,1071985916682657955),(933,242662544862056434120058617881),(935,1071985916481134748),(939,571995401465880107155968999574),(942,1099007515789009059),(946,117572721930475793989894150),(948,11363685296194319745077),(950,4685936917166395187255),(952,12215083159),(954,1720477324451766366),(956,102266125508775),(958,1062978718635778217),(961,127008761045161),(962,15704506477),(963,13909390001220465631254),(965,210015244501051),(967,93699647064300928037740582),(969,1071985917353828522),(974,11275321465),(978,15704457325),(980,126458199482454),(982,73753219672018809186042020),(983,7896062248094149165211),(987,14630469673),(989,14020363257917316472940),(993,210015244632123),(997,4686036004052966744086),(999,2089303612203088261587729672962052),(1003,69823804871354847736512678),(1005,572025878461775931),(1006,981897980142665818),(1008,572025879401316411),(1009,963886880704323638),(1010,4686036005155968368732),(1012,8781690634857973473438),(1014,572025879535648827),(1016,10404224894390134603803),(1017,11275280441),(1033,13423149177),(1041,1376382),(1053,102266795696182),(1075,13422755943),(1100,15436054649),(1108,119858042708058),(1112,208915598639157),(1113,196271215050812),(1115,14462598659850004201478),(1118,208915598770229),(1119,3383607),(1121,38387859294705713016143897),(1122,7748194932568920649095976520384518),(1123,1099007517198532786),(1126,187475122028636),(1127,117659019452502),(1128,69958675637457903765516631982135623684),(1130,563010433742094389),(1131,1630371791967707210),(1132,1071985917487964323),(1133,9002929945110931480740),(1134,968380583385489559),(1135,1711496513744511068),(1136,1531273906991308805),(1137,1040455773166575782),(1138,38387453335714659312222246),(1140,1040449725718405270),(1141,109963243364404),(1142,3383679),(1145,3416405),(1146,2793781),(1148,103367843446410118131081241),(1150,93090424309049696622772249),(1151,126455917781044),(1152,12544200349122673680409),(1153,999917878962200774),(1155,1693419986250801177),(1156,12544182333624451112980),(1157,8438017250203577189429330403844146),(1158,1387175209643450404),(1159,3416445),(1160,3121529),(1161,1040453574143418569),(1162,208915598639163),(1163,102766590828569112909381700),(1164,846822926480610586443203100694),(1166,855787295844245658),(1167,210015244378174),(1168,122608365781166),(1169,1693419986049638456),(1172,13208440772759499882534),(1173,4464535452037144838166),(1174,3514649),(1175,14094276342698436444246),(1176,208915598762044),(1177,3416373),(1178,98964167139380),(1179,1040432131384615062),(1180,1071983720075550921),(1182,1071983720075288745),(1183,3121493),(1184,3121461),(1186,124808261599429),(1187,3791251922284464986053451287997968896386711556),(1188,1396163717200535577),(1191,127006882062499),(1192,13758865588),(1193,4464553466435654320178),(1194,12544200349672563974212),(1195,129756332163183),(1197,127006881923183),(1198,208915598770235),(1199,11363464596172608708628),(1201,1099002567986733239),(1202,1711436585126027349),(1203,127008761307339),(1204,4686036005155095937084),(1205,1711496514683600956),(1206,12618253041644019048530),(1207,117660831694999),(1209,7896134315035445149847),(1210,15772475590),(1211,1071983720075174051),(1212,963880284776161431),(1216,12544200349672429731907),(1217,1053944575775555645),(1219,98967321780276),(1221,1720444882482815007),(1222,11585127268431583174682),(1224,14832804012),(1225,126458065264724),(1227,1720444883825385566),(1228,1071983720075436227),(1229,767587509710524341666984689702),(1230,12618144953603694714950),(1231,1414164371814653978),(1232,11437481256048577101871),(1234,8781713157805590569165),(1236,100066162565269),(1237,4612231013361833705528),(1238,116561655308372),(1240,209465085984824),(1242,12544749857003065540700),(1244,1071985919098577069),(1245,12544200349672429731917),(1246,3137857),(1248,130857387212871),(1249,128657827389637),(1250,116559507824724),(1251,1376380),(1252,14905469169396917846062),(1253,1387141674135920659),(1254,15533122346360974778418),(1256,15704457315),(1257,127007486189734),(1259,1099005316765753507),(1260,117661972283475),(1261,972891882211819688),(1262,128654940856372),(1263,335879),(1264,335889),(1265,153937533927429),(1266,1053968765165699183),(1267,8523364145386782736542),(1268,1040435979809628329),(1269,208915598319661),(1270,1541591888941272553707278082113540),(1272,8781690634857772146863),(1273,1071983720075288751),(1274,130857387614403),(1275,1099007515789058211),(1277,14647093112288856678418),(1278,1053954476615459010),(1279,12617996333166656921670),(1280,93694961032856553415557145),(1281,12617996333166656823363),(1282,37782916629923850497703956),(1283,981884782848458815),(1284,12544200351321898524740),(1285,73752592536779443454697672),(1286,1040453574143393993),(1287,12544177830023884349465),(1288,227056332455986),(1289,1098999269787607188),(1291,117661368910023),(1293,107214598815895),(1295,693273021504043199033845661704),(1296,15532554874664910372886),(1298,12618117933655130808342),(1299,12765570287955625025562),(1301,117653717458969),(1304,1720444883556851791),(1307,1071983718196175017),(1308,11806479191216153337888),(1309,8523418197381021769911),(1310,229253677752355),(1311,231452701007907),(1313,11363640238757300838436),(1314,4612172441275964235802),(1317,1071983719337238694),(1318,208915598639149),(1319,209463542431794),(1320,1724175665335251888982071854546948),(1321,1693419986183954488),(1322,1720444882751512631),(1325,11363464596172608782371),(1330,7859159753297432559780),(1331,230905831194677),(1332,11437553313642615029798),(1333,13758865594),(1335,115463853326510728799469615),(1336,37782326334113491792052244),(1337,67103316047930951925514398),(1338,96725429042773705840017453),(1339,12544348970109601751060),(1340,9002835366219215044756),(1341,954873080286224471),(1342,9002929945110730014868),(1346,117661972267091),(1347,130304208838818),(1349,98967321804837),(1350,102263105224767),(1352,122608030015637),(1353,8781713157804248031390),(1354,70729097265500169176367258),(1357,68310876637340193592213667),(1358,73751190426584610298413204),(1359,106663500767381),(1360,100063611674675),(1361,1035930177400258623),(1362,106663500800151),(1364,900822188578897983),(1365,102266662002749),(1366,8523251547150365376687),(1367,15704850538),(1368,1035927978377003071),(1369,8338770589565932830883),(1370,1099002567986700469),(1371,12214796351),(1372,15704490083),(1373,14094370921041806483550),(1374,98964436090941),(1375,119988322814695694584037380),(1377,927846539149631651),(1378,102766073774748913977933844),(1380,208915598770221),(1381,25502392365),(1383,175926021652497),(1384,927846539149631608),(1385,1062978718501462174),(1387,208915598639181),(1388,11806461176817845182512),(1389,4686036004055584063548),(1390,1860040527677186101),(1392,8670771448846790983843),(1393,71032730672951778725888163),(1394,93095921997267403016724516),(1395,9002826357371229806740),(1397,2576175530365434110226118603751428),(1400,15436071033),(1401,175925887434769),(1402,828758550046359688),(1403,968387181864665239),(1405,828762948495548552),(1407,1071985917487825052),(1411,981902378725490711),(1415,1071983720075288739),(1416,206720400826456),(1417,128656283213930),(1418,6678514083336373452936),(1419,109963646017594),(1420,14020480361403232649300),(1421,193134968324319696343904960528),(1422,116561655300165),(1423,963883583579685063),(1426,792368670089304122345428058136),(1427,56221692002962723429613588),(1430,462798642244637798881258491452544629473286),(1431,119861129420883),(1432,128657491075162)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2457613,get4 s2457613 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2457613 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3e43ec84b50f79 0x1f040e286b481f3 0x1ac025804f13c2 0x12e0338069009a) (w 0x224045814b059d 0xcbc3e682870096 0x18bc579835d0616 0x180438e871f125a)) (q (w 0x22c09a87c501f2 0x192025c219011a 0x1a5c3de404d822e 0x1f2452587d90672) (w 0x160c3ef87ef0096 0x2b3c4de8612809f 0x12c3e482190672 0x1adc3f7804f0b7e))) (q (q (w 0xc62fa8030809f 0x234045833906b9 0x19e02587c90432 0x142c246849d0fb1) (w 0xae4300837301a2 0x1aac34d862911da 0x86403383390d5e 0x13c0d9804b0f92)) (q (w 0x160c3ef858d0fa2 0x112025c7e70fde 0x8602580210c66 0xb52022c4f51375) (w 0x13e03f80810d4a 0x47408983d700c9 0x21c2033c1ff03ee 0x1a653d8863096e)))) (q (q (q (w 0x24dc3eb844f0551 0x9fc0e289e905de 0x1fe13a8abe80d7 0x1eca044c5830f65) (w 0x16343cd408b8b1a 0xe843108a0c811b 0x44e4ef878c81f3 0xcc01a84bb143d)) (q (w 0x11fc3f441358f66 0x1e8c25680ee8297 0xce405a40ef8f66 0x75e291847e831f) (w 0x63a10cc94f0be5 0x1c4c45f8037006a 0x1e2425d82eb0c02 0x63e3d987b90f3e))) (q (q (w 0x22c3cd847f1495 0x1e540e2893701d2 0x3bc09a8791031e 0x1c4c38e80e1125a) (w 0x1e2425d82eb0c02 0x1eac3cf89df0f1a 0x238a045c7b30112 0x22c47483a10432)) (q (w 0x3be04487ab038a 0x2243d5803d08fd 0x12d43148906826b 0xcbc30987890e6e) (w 0x4d449b84b90f22 0x253c2bf854f0b7e 0x1eac0e287b30afa 0x4d607787a30112))))) (q (q (q (q (w 0x2c40bc83b50a75 0x126407e80ff0a16 0x131c070892d09fa 0x230c389871d0f4e) (w 0xb443c484b5120e 0x12e439f8791065e 0xcc01a8039126e 0x1eac14587b30116)) (q (w 0x3fe07787a30112 0x142c3d380b10525 0x24b424c899d01fa 0x131c389871d01c2) (w 0xbac25a86030c02 0x22c01980350072 0x3fc3c487a30f66 0x1ea019c0ef026a))) (q (q (w 0xcc0464039890e 0xce3dc81130f66 0x12f43d180f90f35 0xdcc30080d50a16) (w 0x1a6c34f87370e3e 0xd43dc8339016a 0xb6c04487ab006e 0x1e243d980330f2a)) (q (w 0x2372019c9df0f1a 0x212201ac54f0aa2 0x229442d88970eda 0x1ee550885a806f) (w 0x22616580ed058d 0x1012045c58d10d9 0x12c31a408d870e 0x3be025863681db)))) (q (q (q (w 0x16207ec04b0c71 0x12c31e40598096 0x44e025862281ff 0x1c6019804b00e1) (w 0x4d602580330c81 0x63e019804b0c89 0x866019804b116d 0x187a145c0330c2d)) (q (w 0x12c27c42938066 0x12c019830c8537 0xc16019843c8557 0xb2186c04b0f9d) (w 0xaba016c0330096 0xcc22342af8066 0xcc02585ae8627 0xcc0258764876b))) (q (q (w 0x12c019813287af 0xcc02581088267 0x12c01982168213 0x12c0198946842f) (w 0xcc025815487eb 0x12c019864a82ab 0x10f602584fa884f 0x111e019804b15d5)) (q (w 0x2c6a231c03311a1 0x12c00f448d8096 0x12c4f6401f8066 0xcc0258598892b) (w 0x12c01987048933 0xcc025825a893b 0xcc025839684b7 0x12c0198b2c872f)))))) (q (q (q (q (q (w 0xcc0258a50896f 0xcc0258006897b 0x12c019803a800f 0xcc02582ba8077) (w 0x12c01982988577 0x12c01981068533 0xcc02584b2820f 0x12c01982848967)) (q (w 0xcc02582b2850b 0x12c01983f28567 0xcc025826687e7 0xcc02588c484cf) (w 0xcc02580d289a3 0xcc02580c081a7 0xcc02585708183 0x13e6025870089cf))) (q (q (w 0x1fa025c04b0139 0xe5c41640338066 0x3b203fc767110e 0xa2c076409d826a) (w 0x16cc2d880ec89f7 0x15c60ff8ae08abb 0xa6a2bec1670c09 0x2c5440945998272)) (q (w 0x16c6115824c8b5f 0x17ce40184b51101 0xb0606482c1015d 0x49c1a0c1bf0681) (w 0x15342eb85a88c2f 0x187e03c84808b53 0x222100c4c30401 0x174c1df40898512)))) (q (q (q (w 0xa2649c891311d2 0x20621dfc5831115 0x2444d546218f6e 0xfcc1ae4091863e) (w 0x2440aa80ed0c26 0x29340774091839e 0x5fc29d866d09d2 0xf94285809102f2)) (q (w 0x18bc21c84ad02c6 0x1c5448781cf0e3e 0x294c38988ed08b2 0x123404f84188123) (w 0x2445128215000e 0x23b4070816308b2 0x10e42568a530e26 0x78411381e2800f))) (q (q (w 0x27e1cf81ea8123 0x7862f785f50901 0x7ae27480b10145 0xcc439584d30c91) (w 0x19ec10c422792ba 0x12361eb80ec8833 0x862269c1bd0ae1 0xc0a2b8c549042a)) (q (w 0xde415d45f5823a 0x23cc39b895508da 0xff215dc6d30202 0x197c10c43fd8a42) (w 0x4b4085410d821a 0x192453346238132 0x9ac19c80ce8c67 0x18d64b38b1e819f))))) (q (q (q (q (w 0x4d231bc339107d 0xaca31cc5491462 0x9c408542b38672 0xc4c26c862314e2) (w 0xc742b8818f0cbe 0x19a430a833d042a 0x2c92189c8b10e4a 0x3bc30983f30cda)) (q (w 0x1c54487815501da 0x1c7c317871311da 0x19062c6888e8c7b 0x1dac43984f501dd) (w 0x13b43b180ee8c8b 0x231a322c64509e2 0x1044189464b84fe 0x136426b8969025a))) (q (q (w 0x3414e85eb04de 0x22c44a0831d051e 0x17f4062842a801b 0x49c2fe861e851f) (w 0xe1c06380648627 0x187e093847d0902 0x17920b9c1730301 0xb143eb41818b9a)) (q (w 0x19661468ae2858b 0x1c4c0b183e50139 0x13d456b409d8c02 0x18a436b88008cdb) (w 0x19b6447866d0e56 0x222a33dc583111d 0x163c2c18819090e 0x59c45e4697911e)))) (q (q (q (w 0x1ac6340825e8d3f 0x1ad630084b51001 0x1a1235bc58d10c9 0x74c098823502a2) (w 0x267c1ad8a7506b2 0x18bc486829705f2 0x1cd439e868f0cfe 0xc2c13682e30e6e)) (q (w 0x264096810c8263 0xbe44cf823f02b6 0x1ab4347867f052e 0x266185826d0d5e) (w 0x2002086c5fd0855 0x4b6447882f05ca 0x74e44782df1001 0xaa415286e50655))) (q (q (w 0x274c2f7844f0022 0x71402f8171058a 0x1a5c1dc89e9126e 0x222c0e9884304fe) (w 0x223c2c6858310ca 0x223c454812d05a2 0x49c1c2831280bf 0x164c447412d8bfa)) (q (w 0x284c29189a883a7 0x8d62fe891311d2 0x222a168c5b501dd 0xd8402642df8b12) (w 0x7dc033801107a6 0x9ac537404d83fa 0x174406a800680cf 0x21fc46b83ef0b32))))))) (q (q (q (q (q (q (w 0x148c446857d0c0e 0x222c23f85cd02be 0x17c2c18acb0b1a 0x18a448786fb1122) (w 0x1dac30887370e6a 0x14bc2df850b111e 0x222a003c8930a5a 0x163c2c1881902d6)) (q (w 0xd4c211815f911e 0xd860ba80070fba 0x16344458a4b10c9 0x14a41c2c88f0b06) (w 0x9440418175000e 0x704310408386c2 0x5d63218007070a 0x964128c52f0bc9))) (q (q (w 0xd8630383590b56 0x18142748235077d 0x94211ac873111e 0x8d41c2c2630b56) (w 0x200436b87b71032 0xc74417864110ca 0x18a4487862f06c2 0xdcc39b87350e7a)) (q (w 0x142c0ba8843140e 0x223c4498643000e 0x25720bac89100be 0x164c40c423582ce) (w 0x210c04180e313d2 0x180438988ed06e6 0x5d443f88650962 0x224c285888f00be)))) (q (q (q (w 0x74c01c881881c7 0x1c4c47683731086 0x38c41788bd0a16 0x12c43008715121e) (w 0x17c0ba887f10ca 0xb7c4498891111e 0xc4a01cc88f10ca 0x38e09385fd0312)) (q (w 0x2cbc25681cf0139 0x17c447887f0ed6 0xb7e03c82f483a7 0x5bc16f81270581) (w 0xd3c16782c90972 0x57c21180410022 0x74c43984c7041a 0x85442a8843050e))) (q (q (w 0x2b2c3c5837308b2 0x1c54389890f11da 0x10d433a887f0106 0x224401c867b1116) (w 0x142c00381751126 0x5d443f805f0d6a 0x18a435a4007911e 0x244c35a887e8073)) (q (w 0x10644782db000e 0x17ac0d989c100f9 0x2c1c25a83c1016a 0x22fc30985bf1002) (w 0x281c020871311da 0x1c489887f111e 0x10643988931086 0xc2441785fd00d5))))) (q (q (q (q (w 0x1caa03ec931117a 0x2234598807d0072 0x224402f8621090e 0x223c489887f0082) (w 0x223c1df8873000e 0x49c0c4861e800f 0x223c00386b68073 0x223c25d8800800f)) (q (w 0x19141574041800e 0x181c1ac860900ba 0x1b42f1405d86b6 0x3bc37186830a2e) (w 0x1dac3db866d01da 0x17418f891f06e6 0x18bc4498339039e 0x243c38988ed0e3e))) (q (q (w 0xb6c02086010e2a 0x1f6447800708b6 0x18f4041c2431401 0x12244c583e503a6) (w 0x247c02e831f00fa 0x1dac0e7861306e6 0x23b438a890f08b6 0x1c7c3178713117e)) (q (w 0xb6c00380410c02 0x22444498339111e 0x222c07d86b680bb 0x174421887f0cf6) (w 0x1a5c446407d911e 0x2b2c1f884590966 0x243c476807d1126 0x10430087150e26)))) (q (q (q (w 0x210c44780070ed6 0x1e448805f00ba 0x1060ae81611449 0x98202eca6f042d) (w 0x9c4149405f8752 0x3bc10482fc80fb 0xccc15783570cbe 0x39c3ab82ce82bb)) (q (w 0x231c2a8854f085e 0xeb20afc28712c6 0xf2c27d41618aaa 0x9414e416f879a) (w 0x28c42b841758046 0x74e4d280648313 0x39a104c287118d 0x1124143874113ee))) (q (q (w 0xb062aa86588527 0x16920f7c41903dd 0xb8c49a42db9416 0x7f41a4825685bf) (w 0x168c02685a084af 0xb8e05285f4809b 0x64645181911139 0x212217ec58310cd)) (q (w 0x225a16cc42905b2 0x151400f43578be6 0x160c401401f8a86 0xea631a857686c3) (w 0x1e42fe83890625 0xf4426d4313824e 0x136c0ad87f08713 0x6a454d43ad89ae)))))) (q (q (q (q (q (w 0x153c07382ce877f 0xf462fb85510396 0x1a166c1bd0599 0x1a343bb43d389c6) (w 0x7962a881e48833 0xff2028c0510eed 0x3ec20043fd898a 0x10a62e986bc8803)) (q (w 0xffa0f4c5ef03d1 0xa1c35243ff8892 0xb4e16983368857 0x185a19bc54f0b01) (w 0xa34269442f8892 0x12c63218a72851b 0x2272269c8cf1109 0x18c11044db95ca))) (q (q (w 0x9601284948443 0xf1224ac0270979 0x406943c58a9a 0x34e06481108003) (w 0x12088c2c30589 0x12ec05d4005898e 0xb0e2fe85308177 0x19a013c0270531)) (q (w 0x110415d406785ae 0x7e2f4801e8533 0x1a15dc44b000d 0x39400342c588a2) (w 0xb5e1ec800681cb 0x1a1ecc3e1000d 0xf7c00343e18a4a 0x112e27e800687bf)))) (q (q (q (w 0x1a228c4ff000d 0x146c00344bd8a02 0x13ee28e800689c7 0x1a27ec51f000d) (w 0xf5400344ff8a4e 0x486090800687ab 0x1a08dc11b000d 0x14140034115822a)) (q (w 0x140e28180068a03 0x1a1edc3db000d 0x48c00341198232 0x47e08f80068247) (w 0x1a270c4e1000d 0x139400344df89be 0xfa626583e8800f 0xf9a1f1c4cb07c5))) (q (q (w 0x132c00b43e78996 0xffe29083fe802f 0x132088c2bf0221 0x10ec562404d82c2) (w 0x11a62f48468857f 0xa621d6c5eb0759 0x179c00f42998a1a 0xe741fe808e803f)) (q (w 0x23e26286430022 0x98202fc1c500bd 0xa942de43fd8386 0xa9617784870772) (w 0xee62a881c90af1 0xaa41a48a6b0549 0x153c2278011089a 0x274c08881710bde))))) (q (q (q (q (w 0x9fc1dc82cb058e 0x10ec52781d08223 0x243c3448086854b 0x1372043c4ed0876) (w 0x2b416543b982de 0x161c40f40ad8112 0x113e2c28896889b 0x270c38d812509c1)) (q (w 0x137c5488006824b 0x13962c8881e8997 0x207c282c59110d5 0x13fc1f080108a37) (w 0x1bb419b80e687c3 0x7141b880e904aa 0x184a12ac9e9126e 0x2f4403433787ae))) (q (q (w 0x14761e484de89ff 0x7ba28fc123000d 0xdb44fe41ef847a 0xc0c2fc84e0847b) (w 0x1921b6c12109fa 0xdd2228c451097a 0x6c2a783a70756 0x148610a826686eb)) (q (w 0x1496008847f13e1 0xb22293c12309c1 0xa2a294caad15ee 0x13ec26f43938726) (w 0x137a297c3df0a5b 0xd0438680e508a2 0xf7c2d043418752 0x45608a84e08753)))) (q (q (q (w 0x16844dc82d700c9 0x15342eb83a887bf 0x14c62a889768753 0x150e1ec85530b41) (w 0x46c2a1874f0245 0x91627682448a8b 0xafa2a9c2d70b4d 0xf8a2bcc4ed119a)) (q (w 0x6c3a788d900c2 0x1860e480888037 0x16063c288bd114d 0x76c0b8824906a1) (w 0x9260de838f0596 0x112409381bd0111 0xd8617583608113 0x92613f81a90491))) (q (q (w 0xb0e3a082c30559 0xab415481a905e5 0x16260968064871f 0x1cca1edc3db0a59) (w 0x107c481452d88fe 0xdd61ba83a707ce 0x496265812508f9 0x13821f3c6530511)) (q (w 0x49a265c0071386 0x16a21c7c5f9071e 0x252444445938842 0x194c2fd45a990be) (w 0x202c2d4884c8b7b 0x1ffc0a9880a8b53 0x1fe4066880a8ba3 0x8e421340cd8ffe)))))))) (q (q (q (q (q (q (q (w 0x178e26584848baf 0x137a0d3c1ed034d 0x179e27182bb1416 0x169e1b489450b4d) (w 0x1a042c9dd0109 0x77a1b4c48506d2 0x132c23e45e98382 0x17d60df857e8be7)) (q (w 0x15162a281210635 0x129a2fcc2d7000e 0xd241a580e713ce 0x15444b1815f0a9e) (w 0xb84403415f92c6 0x187e03889c88c2f 0x149a03ec26f00f9 0x23e4403452781ca))) (q (q (w 0x13ec21083d28c43 0x137a210c3031586 0x3744954635858a 0xad41a340dd8a2a) (w 0xdfc27542b581ba 0xd2c17144eb8876 0x18f627e801085c7 0x1b72320c38b0021)) (q (w 0x1f424a818f0082 0x1061bc84ad04e2 0x3b421e850d0a41 0x93c30d830680fb) (w 0x28dc0528aa501ce 0x148c32181d90c4a 0xe8426280f903ca 0x28dc32180f8849f)))) (q (q (q (w 0xb1450643078742 0x157e2af8a52887b 0x221421c82ff0c41 0x1dc1ad461b90f2) (w 0x138c24f407786ba 0x13f4270435d858a 0xce40fd449f8242 0x59427046218c26)) (q (w 0x3e40eb83068c4b 0x156426d885883af 0x152402e44db8a82 0x1aca322c8ed117e) (w 0x12de05e89cb096e 0x85c309823915b1 0x196655188571062 0x1d9a32fcab70c25))) (q (q (w 0x1443aa44198832 0x23f405e890880a3 0xca336c93311e6 0xe2233ac5eb1302) (w 0x19d433086c10c46 0x13ac34486a304e6 0x11ac1bc846d11c2 0x2a521c4c43b11e6)) (q (w 0x13ae3b88a9f0442 0x256a26ec10b09b9 0x20b2311c38d0366 0x292330c82b0872) (w 0x13a427040a59332 0x16f622485bc8ceb 0xf1a33dc2e5143d 0x2f42f64685898e))))) (q (q (q (q (w 0x9c424a45ed8976 0x17b405dc0bb04de 0x1a5e1f884b28d1b 0x20b43308acb0cb6) (w 0x20cc41c882b0fea 0x23b438a890f106e 0x1c7449689e30e26 0x1a9617f82df0c02)) (q (w 0x2a2c48b80bd004d 0x1b72013c2ff1012 0xdfc020807d0676 0x1a8c05e8a3d0632) (w 0x2a144da891707e2 0x221c44f8ab91012 0x384476893311e6 0x278c38f862f0e26))) (q (q (w 0x180438a871d125a 0x243c34f82ff05be 0xbfc16f86010e2a 0x1f6005879c8083) (w 0xf3e43d831d079d 0xbfc352807d0082 0xb8c555404185be 0x96c1e281c90612)) (q (w 0x554119837b0736 0xfc41f2809d0aee 0x204c56581cf0cb6 0x1fd44168661101a) (w 0x1c4c41b88391056 0x1c7c3178715121e 0x180438e892d13c6 0x153424382ff05be)))) (q (q (q (w 0xcbc01d407d8b9a 0xf14064803d0592 0xdec4f9839b0392 0x204c2e6854d0aee) (w 0x1c7449689e30c52 0x24cc243802705ea 0xb7c300871511e6 0xc7425b403b85fe)) (q (w 0xec4ec880b013b 0x243c4798027021e 0xb7c30087151266 0x10403e848705fe) (w 0x9e0208487138a 0x283c18c84f70929 0x9c4365868f1202 0x22f4502872b04de))) (q (q (w 0xee05e82e1063a 0x39434986cd14ed 0x82440f816112be 0x16ac3d284870b9a) (w 0xb8405e885b0076 0x2294442831d088e 0x228c41a8879100e 0xbfc2ff80270eee)) (q (w 0x2a1413585ec804f 0xee4258ab91012 0xc1423784690d19 0x24cc47980bd001e) (w 0x1fda020c6010e2a 0x10440287ff0886 0x243c2be84f501da 0x180419183250e2a)))))) (q (q (q (q (q (w 0x59c10289ab00a2 0xee10282ff0076 0x21ec438849d107d 0x1f63b1887d0ffa) (w 0x2d201dc6a50076 0x22fc0f680290366 0x1994300838d0e26 0x20b4330882501b2)) (q (w 0xec10282ff0fea 0x1e1c588425b804e 0x212c40480d9085a 0x36a164c2ff110e) (w 0x1fdc1f280dd003e 0x1f8c04e401f8ffe 0x243c087893311e6 0x254a04ec6010e2a))) (q (q (w 0x9ac15e807f0ab2 0x27ac00f80bd013a 0x24cc45f80e1021e 0x180438a8713121e) (w 0x81417f82c900a2 0x1e7200fc25b004e 0x9c01d801f007e 0x7e013825b00fa)) (q (w 0x229444280751091 0x228c41a8879100e 0x23aa00fc027003e 0x3b2013c01f01f6) (w 0x742be89e30082 0xc94487892d1626 0x26ac38a871d0646 0xee0b382e5120e)))) (q (q (q (w 0xec03ac58d0ff5 0x204a01dc0fb0116 0x26b407d803b090e 0x7c07d8145004e) (w 0xee271843c804f 0x59c2c689651052 0x2dc475407d906e 0x180438a890f00fa)) (q (w 0x7c41587f50976 0x22a03ec027040a 0x10dc21d84e3141a 0x2ae4404826b0bda) (w 0x10403a407f9096 0x138c16280ed141a 0x243c2be896509ea 0x26ac38a8323064a))) (q (q (w 0x1fc0b380510c02 0x15041224041840a 0x1004402835d04d6 0x12a40a284bb0742) (w 0x7c03f81670082 0x10603e8027040a 0x11cc4f3811f0ce9 0x27d432183ab057e)) (q (w 0x176429888f312ea 0x164449188210e2a 0x20241be886d017a 0x11ca03fc0b70b9a) (w 0xc1401680ed09ea 0x23f42ac85ed087e 0x3c16285fb04d2 0x24cc53b89eb021e))))) (q (q (q (q (w 0x180438a88f3121e 0x153405e820500a2 0x248c31484e6805b 0x202c3a687f70ff6) (w 0x8142ff807f005a 0x2dc0a2807d004e 0x512016c01f0082 0x163c40a83cf03ae)) (q (w 0x10405b89ac8083 0x9c102807d005a 0xb140af4027803e 0x228c2bc8b2709c6) (w 0xb8407d8835017a 0x7c2ff80fb028a 0x9c4038879106a 0x1063768122805b))) (q (q (w 0xb403ec3971091 0x229445187770f4a 0x21e441a8807017a 0x121c272402d804e) (w 0xb403e80b710d6 0x21e440388a5017a 0x9c3bb88a3106a 0xb14250401f803e)) (q (w 0x394463402789c6 0xdec1cd81c90192 0xb62e6854d0aee 0x23fa03ec4e71081) (w 0x27ac05d407f803e 0x23cc487866d141e 0xb9406a84390e2a 0x22642c188031102)))) (q (q (q (w 0x10c2f4409d85fe 0x4433d819304c6 0xe641ce80d101ce 0xd7401385df12c6) (w 0x24b453b8857058a 0x1c5438e88f30006 0x200c25d80bd0a32 0x131444c84030b06)) (q (w 0x211405e83968087 0x160c401889b0ede 0x17fc04e80431132 0x7c116807f003e) (w 0x1fe312853a8087 0xb1427184c5086a 0x46c35f8544813b 0x36e25d88028177))) (q (q (w 0x10e00f80431325 0x1cac14e85670c15 0x57e36786cb0d2a 0x64e27484ed0139) (w 0x11b20ebc93f07e9 0x57e19284f702be 0xc9427b80bf14e1 0x2fc0af81d6840b)) (q (w 0x17ac02a810f09ee 0x55c40340bf84de 0x1ddc05f8495157a 0x9bc2f588791146) (w 0x2fe021883504e2 0x1cac34784ff0539 0x2fc19181a313d6 0x10c43c88351146))))))) (q (q (q (q (q (q (w 0x201c2488a1e817f 0x85430982410ae6 0x3bc01082190b92 0x1bd436382ed008a) (w 0x1a8c32386570da6 0x273421c83550e6e 0x225c29f8777110a 0x228c10288a50762)) (q (w 0x13fc0c98a70821f 0x20d4451810f157a 0x7c44b858710f2 0x182a087c0bf0086) (w 0x191c395856908c2 0x1a44345868f0de6 0x16dc19181a3052a 0x20d445180bf021e))) (q (q (w 0x10c44b853f10f2 0x10c41a8617003e 0x10c00f889710ce 0xe9447a8470817f) (w 0xbfc4038193017a 0x158c2f588791146 0x1b2c0c98470821f 0x2f455e86070e56)) (q (w 0x20d445182ff100e 0x20d42f5810f10f2 0x41a05ec043017e 0x159455e86071282) (w 0xde41bf84670ac2 0x228c3bb8271017a 0x2fc0218879106a 0x119422f8632817b)))) (q (q (q (w 0x1a2c22e8646820f 0x2af4083829714e2 0x21e405e88351146 0x2fc02188970a7e) (w 0x7c44b8867003e 0x22cc2b4401f8086 0x185c41a40bd9146 0x7e00f8043017f)) (q (w 0x12e2021c4350495 0x1c4c19780e112da 0x143425a80d51186 0x3ec41687f50882) (w 0x79c1f7859e820f 0x1bec2be842b0b32 0xc2418f8aab121e 0x12d406a89ab0e2a))) (q (q (w 0x116c07d882d0fea 0x7144e98755003e 0x121c0b389dd1066 0x20344148107106e) (w 0x41e41c858f0b1a 0x43e47488dd08fd 0x2dc41688c30fe9 0x20e441b816702af)) (q (w 0x1634414810703da 0x69c29b837282bf 0x29a20d3c8251072 0x166c0c583cd0066) (w 0x9d41dc418b8b3a 0x2140a8844104ee 0xc1c2888077105a 0x62c2df83d70b8a))))) (q (q (q (q (w 0x3b40e6883313ba 0x13cc3aa84f101fa 0x1a1c0ab8605106e 0x2b2c025895d0cfa) (w 0x243c34486fb0c5e 0x1cdc39a873d0d36 0x1634414815f034e 0x1d5441b801f03da)) (q (w 0x261c08388251072 0x19427e8114810b 0x6043be82650022 0xea415d844b086a) (w 0x15342e685a105ae 0x20dc00f85ab02ce 0x46c3a7823c822b 0x149c26f84e10bea))) (q (q (w 0x209c28585bf07d6 0x25741b986130536 0xe4448788ed1596 0x1d5441b87150e26) (w 0x1fd406a87150c4e 0x10d4263882d041a 0x20dc22d844b0076 0x163441481150576)) (q (w 0x20e400f808503da 0x2164c38107104a 0x168a083c4350d09 0x4562e680438086) (w 0x5460b3854d1026 0x115a0abc5ab138e 0x57e2a4826707ae 0x12fc220850d09b1)))) (q (q (q (w 0x8dc279817d0256 0x4ae34086d901da 0x1d2424d809701bd 0x172c1978811082a) (w 0x3543f08373042a 0x110428682b702a6 0x2abc2e680b7102e 0x15ac32886ff02be)) (q (w 0x28c2b440df8a92 0xc644c88a430162 0x1002051c2070346 0x56407a84d3072e) (w 0x8dc095805502fe 0x37c33586810146 0x23b4334862f0a92 0x1bc434781010c52))) (q (q (w 0x26ac39587250e5e 0x131c106831d117a 0x16344098751086a 0x116c0ab89c70b1e) (w 0x2c64118085003e 0x8340f2810f060d 0x221c06fc4c7086a 0x16344368809096a)) (q (w 0xe3426a410f8c02 0xa1c0e2816b059e 0x16fc1978a8d085a 0x110428682b702a6) (w 0x21b20abc0e111da 0x55c443858d01be 0x2c400f810f0e26 0xbb410a861e821f)))))) (q (q (q (q (q (w 0x110428682b702c6 0x13720abc0e111da 0x172c22080970822 0x1dd44978abb00de) (w 0x1f2037c611042a 0x1c0c331806f0a1a 0x16d424380ff0226 0x83445e856b02ce)) (q (w 0x7e44768435098e 0x139c41e406f93d6 0x8c169875880fb 0x59c2d6848700de) (w 0x121c4b54023917a 0x8c3af807d063a 0x24cc487801f0b1a 0x1282011c0030d12))) (q (q (w 0x14c44f3864311ba 0x7642e689750bb2 0x1124260869f00df 0x18a4487801f0046) (w 0x2c404287150e26 0x25441f14023821e 0x187c18185a1080e 0xcec052804d03f6)) (q (w 0x15ac19783ed0672 0x19c420404d8a9a 0x15240268153042e 0x1362b588ed117e) (w 0x3f413880f513f5 0xd7c0ba8295053a 0x1c94355868b03f2 0x17340c08259009a)))) (q (q (q (w 0x16dc2da8563090e 0x116c2d581670b5a 0xc74254801f041a 0x21401180b10c02) (w 0x7bc2994067821e 0x170c264800f04be 0x235c2cf80f50b8a 0x8dc02a83cb02fe)) (q (w 0x57c33586810256 0x19a439686fd0a82 0x1a3c0ba872f0c5e 0x23b42a4831d0e56) (w 0x2012007c8bd0e4a 0x4202ac883096a 0x2bc20381fd02e6 0x187c36d8127018e))) (q (q (w 0xcec0528749022e 0x15342b5832f07da 0x14cc11c8216812f 0x2644310856b012e) (w 0x173402685bb0d7e 0x15240078055090e 0x1a3c476862f0146 0x1cac392872f0de2)) (q (w 0x83418e8067117a 0x21400f845b086a 0x163408780b1039a 0x75401186010952) (w 0x28a026c0230c02 0x3c39586f10d1e 0x21a418e800f917a 0x112406f806f02ce))))) (q (q (q (q (w 0x21400f845b009a 0x163408780b1039a 0x8e01186010952 0x110444480df0c39) (w 0x9ac2c0872b0c92 0x2c450884d0a82 0x21400f8023007e 0x75430040238162)) (q (w 0xd41fe83e0809b 0xa2448983a111d2 0x1560238106806b 0x542033c54d0229) (w 0x122c3c540978b56 0x134c26d881115ba 0x1c9434788ed0b1e 0x106c55586070e56))) (q (q (w 0x11fc2a88b0e814b 0x2c626581210246 0x34c35f40a5814a 0x19c23d81c90e22) (w 0x1734016837b13e6 0x83402a80a50a9a 0x112c15d8435098e 0xce418b87ca805b)) (q (w 0xb418e880f1356 0x25c2c78813102e 0xb6042801f138e 0x149c27081210dd9) (w 0x204a04bc44b0576 0xb6011802d0076 0x112c15d80b100a9 0x11ec0698010814b)))) (q (q (q (w 0x10a44f981c90d7e 0x17341bd80670412 0x83402a80a50a9a 0x147a052c2bb086a) (w 0x5ac298854f142e 0x1b7c0ae40b1927a 0x97c029805714ea 0xd6c11c83f30d02)) (q (w 0x247c04c8ad90baa 0xc2c09887c30f16 0x1dec42e8a8d04da 0x17bc09185f280a7) (w 0x127c23f893d0a62 0x10d410682bb0896 0x10b40494057898e 0x15e24380568127))) (q (q (w 0x180438988bf0126 0xd44048887096a 0x24e0ec8096806b 0x14c00f80350115) (w 0x214011802d039a 0x14e4bc8202806b 0x25e27e81690a75 0x24f42f7812503c1)) (q (w 0x121c064809708fe 0x83422582bb038a 0x1fa04bc4c7086a 0x59a03fc44b0576) (w 0x2b6c00885ab0efa 0x1fc28584fd09f6 0x131c21a809707da 0x171407a8498812f))))))))) (q (q (q (q (q (q (q (q (w 0x29143e18a39123e 0x213c55488690992 0x1cbc476862f0b1a 0x59c30389ab0e4a) (w 0x31e260806e8133 0x942064c54d0681 0xe1400840ff84c6 0x142c27e84fb15b6)) (q (w 0x17341f680c70192 0x2aac04b8099090e 0x25e00f82bb010a 0x2a1c1db82230a55) (w 0x15c17886c903c6 0x70c1318a370bca 0x10d403f84fb0022 0x112c24f847f098e))) (q (q (w 0x179a02bc01f0576 0x2c449e84c10bde 0xaec225849f08fe 0x18a42c6807c8133) (w 0x24a028c60100a2 0x12a40ea84e307fe 0x15c04c801f00a2 0xd400f8085012e)) (q (w 0x1e74016c02d0046 0x202c5558538806b 0xd401f805702ce 0xb4453803b1112) (w 0x8e016861d0046 0x100a016c50d05d1 0xf8c57f40358046 0x1d044a88141004e)))) (q (q (q (w 0x7f419683010526 0xc6c008838b0692 0x130414385df0bc2 0x1f6011889880a3) (w 0x12d406a81570e25 0x9c42b1829d0186 0x1da449884410d46 0x44c3278933063a)) (q (w 0x27ac45e85b503f2 0x1b544224085921e 0x254116856300a2 0x7c22d80851102) (w 0x215c45e89330ede 0x243c49888950006 0x2160118831063a 0x17dc11d86771089))) (q (q (w 0xf7c032839709f6 0x4a409b831b09c2 0xa6c24f80bb0bf2 0x16d427480850576) (w 0x22c442b88950b56 0xc49889eb117a 0x1dbc00f845b121e 0x2160118831063a)) (q (w 0x116c0b3800f1129 0x172007c4a9063a 0x1444228ab104d6 0x112400785970cb2) (w 0xd40e6801f06ae 0x1cd42ea86010d32 0x16343568831063a 0x226c0428715045a))))) (q (q (q (q (w 0xd5a007c02300fa 0x8b4007844b013a 0x226c04287150c02 0x3e03e8023003e) (w 0x3a011c31b04ad 0x16e42fc400f8b06 0x16dc16840358a06 0x4d41a2861280a3)) (q (w 0xec4029405d87ae 0x14c42ca87af059e 0x15ac0e681c502d6 0x68c3584053850e) (w 0x17541f982390342 0x18542998613050a 0xc19986ad0e6a 0x107446c400384da))) (q (q (w 0x190c1d180111206 0x11242ef831b0046 0x14bc32040238982 0xaec225849f0176) (w 0x2164dc81d280fb 0x6240bc89bd046d 0x107c028853b0d06 0x17bc04285a10252)) (q (w 0x5842f282650072 0x16dc0e6831b0022 0x21621a85ab0efa 0x83c093811d015d) (w 0xf0c1c1838707c6 0x2041a58173028e 0x1f414385ab010a 0xed430a4081886a)))) (q (q (q (w 0x23b433483c904e2 0x171c2e485a50c92 0x7dc39587250b7e 0x2644304836f0b76) (w 0x216c45288a309d2 0xf443c182f4810b 0x177c56885290022 0xa1c22484c107fe)) (q (w 0x7c02b80988127 0x228c36182b280af 0xc5400140978eee 0x267204cc8a30eee) (w 0xc3411b849b01e6 0x18e405189cb0d02 0x40451f88ed0c5e 0xcec19e86f10d1e))) (q (q (w 0x2b6c39587250e5e 0x2144038081117a 0x1f444284410a1a 0x225c29f87770046) (w 0x207c263809910b6 0x228c55e8835114a 0x7bc1378a5a80fb 0x17543088365081e)) (q (w 0x1a3c476862f0146 0x1cac392872f0de2 0x27940c888bd11aa 0x2af403e87a5113a) (w 0x229441a88a30132 0x161443584c70b0e 0x1f600f800f112e 0x15bc2b183bd0c25)))))) (q (q (q (q (q (w 0x9ac55b82b3050a 0x228c3bb807d1092 0x3c44b88a5106a 0x16fc37b805280fb) (w 0x23b419786110a42 0x22f4286872515b6 0x15c3d2889d110a 0x216c00f84870126)) (q (w 0x228c41a8abd0006 0x33a029c00f0eee 0x243c24788850982 0x22f43e58adb086e) (w 0x4cc3d289d10c92 0x212455b826b012e 0x15e3bb88a3114a 0x49c02a847b01a5))) (q (q (w 0x1c444c880390d7e 0x27cc4dc80670392 0x8342a685cd06f6 0x3202ac435098e) (w 0x19a42b4895f03d6 0x1c94378868f11da 0x1e944e888bd0e56 0x131c052850d00aa)) (q (w 0x207c0d0859110d6 0x15c0498053110a 0x7c55e800310b6 0x229441a88a30eee) (w 0x192001c07d001e 0x1812006c5010a06 0x3e2ae80ed09e2 0x129c0748ad301cd)))) (q (q (q (w 0x14bc26f807307b2 0x14ea00fc2c509c6 0x13a400f405382ca 0x166c274851c80ab) (w 0x15e48786fb0c0a 0xeaa039c1c315e9 0x177c074834b06d6 0x1024308407d850e)) (q (w 0x2164d886088103 0x13141d080f913b5 0x2426b4093886a 0xc16f80be812f) (w 0x127c29780108007 0xbe01782128133 0x3b4084867903e1 0xa051c4f109e6))) (q (q (w 0x140c33740a58522 0x175a05fc0030bfa 0x27411640c3882e 0x6ec03c40cf8896) (w 0x6b4100801114f2 0x8b400284350bc2 0x5342fe85df05de 0x3e600184490982)) (q (w 0x1c4c48789310c89 0x155c36241098e2a 0x19fc48a895d05f6 0xd6a087c311121e) (w 0x1a64356854701e6 0x9cc0848601021e 0xc442c188451006 0x115406783ed15e2))))) (q (q (q (q (w 0x26442c440cf81f2 0x3ce00181ad0352 0x33e20180cf1131 0xe741cc8a9301cd) (w 0x177c1ae80270636 0x212073c2c5098a 0x8b440184bb0326 0x160c42b88750622)) (q (w 0x12f435f40cf819e 0x2262073c0e7013a 0x36c43a40cf819e 0x3e62cc860681b7) (w 0x42600184c701c5 0xa6a087c3330721 0x26ac08785b70b6a 0xd5c06a88c3010a))) (q (q (w 0x22043b7845b1006 0xabc1ac40858622 0x43c02888ed0c5e 0x18344d587130e3e) (w 0x21443a84ad14a6 0x215c55188810622 0x21606785830ede 0x2bc2067c27b0515)) (q (w 0x1d8a042c899010a 0x12d442940d58832 0xc3c09d410f8ff2 0xa22082c10509de) (w 0x2b9c0c041159476 0x1e406989910d7e 0x52c0e48109024e 0x17f413f854d06f6)))) (q (q (q (w 0xc21a84c7041a 0x714177811081a7 0xa0c1a741118006 0x1bb40b481730a76) (w 0x10d408485510392 0x45e00184c704fe 0x16c2fd85750bc9 0x264423a847915ce)) (q (w 0x41c009809f022e 0x10d42fe84c7008e 0x476001811104fe 0x138405781490d7d) (w 0x39427e811f00ce 0xe6c01e811104fe 0x7242a6814b12ea 0x271201ec00306f6))) (q (q (w 0x16ac02140af89da 0x173401e80af0c0a 0x10e08e81110a9a 0x214c22c8acb0d2d) (w 0x243c4ae88ed10a2 0x1c5447980d50e26 0x257442f40af8c02 0x59c4d58983015e)) (q (w 0x1c5448780fb0086 0x21408e80190c02 0x16c0c040438006 0x42403c899115ce) (w 0x3142fe85cd0a62 0xc21a84c7041a 0x9941128250824b 0x140df847f032e))))))) (q (q (q (q (q (q (w 0x42427e865301e6 0x112c03f8481029a 0x83406285fd0576 0x4a60018435098e) (w 0x243c300895d021d 0x43e39b87350c52 0x12d422082270d39 0x222445082730a82)) (q (w 0xfb435d81fb10be 0x14c4084412b82ce 0x194c09e80788263 0x9942f2822500b6) (w 0x16fc0988991035a 0x4a408785d10256 0xfb406f812502ce 0x83406285fd0086))) (q (q (w 0xc0428435098e 0x53435f80668257 0x4ce00184c70576 0xdec21483e30999) (w 0x8342dc86bf029a 0x17342a68435098e 0x4ce09980670006 0x1eb427e82290c31)) (q (w 0xbcc03f8387072a 0x42423e80050356 0x17f415d844b029a 0x10d4263820d018a) (w 0x23b4066407f8006 0x26ac30384b50e4a 0x25423b838f0612 0x4c33383a10bf6)))) (q (q (q (w 0x17f402382f3020e 0x10d4263820d018a 0x4ac099807f02ce 0x4e00180850086) (w 0x17342a684a50b45 0x21404ac18104ca 0x2bc2d440cd886a 0x1c4c45f80430076)) (q (w 0x21400980190c02 0x13b458c40af8006 0x260c48788df015e 0x6430089ab0e2a) (w 0x2140668167015f 0x21c2066c0030026 0x90c10b898b056a 0x1c4c41d88bf0f1e))) (q (q (w 0x43c30089ab0d76 0x165c05b803f0032 0x10c1f680850ad6 0xc06685ab0026) (w 0x21406685ab015e 0x2142057c0030026 0x243c23586090622 0x336300871511e6)) (q (w 0x43e48781670f75 0x19c00c86010e2a 0xc04280af0026 0x2dc361878e8257) (w 0x10c4d5883b07da 0x643008713117e 0x4ac2d580850026 0x180438a810f0006))))) (q (q (q (q (w 0x21400980af0032 0x6a405440138006 0xa021c00301ca 0x27d414740a98c96) (w 0x17342a685fd0eba 0x85a057c003058a 0x9cc19f8a6f068e 0x70c0ce8778821f)) (q (w 0x3142fa802900f2 0x16842d18543142e 0x2bc2fe85cd0a9a 0x1de401440af8006) (w 0x12142bd879306ce 0x1afc2dd80cb0a02 0x17342fe82bb015e 0x14d427040298006))) (q (q (w 0x237408f84a102ee 0x1e0c29889e707c2 0x1534162858b13ea 0x173406440af8b9a) (w 0x1dd428583408193 0x1a4300871311da 0xfc1a68029015e 0x17342a68013090e)) (q (w 0x1a60098813010a 0x21f4428810f107d 0x2102095c0850ad6 0x6541894137821e) (w 0x177c35f8525074e 0x153426083ff029a 0x4ee00184490b9a 0x4c4098449018d)))) (q (q (q (w 0x156c1c440c7810a 0x7444b280cd1076 0x4ac48f843b09da 0x1c4c48788ed117e) (w 0x1bc25486010e2a 0x14c400883ab029e 0xfc3c183ed0c5a 0x1a42a68597090e)) (q (w 0x204c06380850b9a 0x4dc429406f8026 0x15ac47688bf02a6 0x1c4c02640c7810a) (w 0x121c01f83ed018e 0x1362cb8013010a 0x13c407680cf0145 0x13440940a389e6))) (q (q (w 0x13603780690026 0x11f4189850706e9 0x17f422489d70982 0xc4458b40698006) (w 0x12a40ec831280df 0x11244eb806f1356 0x17f40b38013010a 0x26aa063c003009a)) (q (w 0x4c063806f03aa 0x181a063c04d02ce 0x1be0b3890f00de 0x1bc38a81450c01) (w 0x4e0268013018e 0xcda026cab50005 0x184a037c0ed0556 0x4444e340c78b8a)))))) (q (q (q (q (q (w 0x1fe094807e819b 0x43a067c085023a 0x33442582731422 0x294c38988ed117e) (w 0x21ec01d8887150a 0x2174042856b019e 0x2a72066c013114e 0x17f41f380df01d6)) (q (w 0x131c21a820d018a 0x49409940c58006 0x221c2068ab9019f 0x4744258273018a) (w 0x229c546885d010a 0x1d12075c0cd0026 0x100455c80930a16 0x10ec2af8887016e))) (q (q (w 0x21406680eb10f6 0x4c4538a8d10ba 0x2a2009c0130116 0x21600185fd0576) (w 0x22e001808f0775 0x12c2047c4fb0c79 0x9940ee81bd0382 0x5340798a650656)) (q (w 0x22413f84c10bbe 0x9940ee40938006 0x5340de81a9000a 0x2242fe84c701c6) (w 0xd8400940898006 0x33612a80028153 0x3ae05480130fe6 0xdc40b889730a79)))) (q (q (q (w 0xc08889e9126e 0x4c05487f3021f 0x2ac00140a981d6 0x2a416c80128157) (w 0x8ac2dc85528027 0x2a60ff82530aaa 0x3ae00181a90519 0x2a600180bb0151)) (q (w 0x4ae30089110af9 0x2c624f847f0161 0x16c2099c4e30c69 0x394003809905ae) (w 0x2ec0548451000f 0x26600182810462 0x17209bc4330a75 0x218c434898b07e2))) (q (q (w 0x1762c688ed107a 0x1a007c15f001d 0x59a003c0bb0152 0x1a033c5ab00ce) (w 0x12ca003c0030502 0x211c42083f108b2 0x37434b40a991da 0x203c40e88171596)) (q (w 0x37647682dd0b1e 0x21c2003c451000d 0x2b2209ec83f14aa 0x10e40b184b30b66) (w 0x23b44408875112a 0x5162fe80028283 0xa0a3c2ef0005 0x6b400141498352))))) (q (q (q (q (w 0x5660d5800282a3 0xa0aec2a30005 0xca40014165853e 0x5ae193800282d3) (w 0xa0b9c2810005 0xab400141758552 0x5e605281a482ef 0xa0bfc2a10005)) (q (w 0x32c001418184fe 0x62648e80028197 0x9f20c5c75d0005 0x236c0014193814a) (w 0x65e1158002832b 0xa0cec9e90005 0x29f400141a1926e 0x69615380028347))) (q (q (w 0xa0d3c2310005 0x16c00141a98442 0x6ae573800280b7 0xa012c0a50049) (w 0x6400140a587f2 0x5360a680028033 0xa0d6c1e90005 0x1ac001407980f2)) (q (w 0x6ee4eb800280d7 0xa0dec6530005 0x38c00141d38b5e 0x4b6096800281c7) (w 0xa086c10d0005 0xefc00141d78626 0x78e124800283c3 0xa0f4c2c30005)))) (q (q (q (w 0x13ac00141eb8b7a 0x5cc15d85fa8007 0x5141b441ed828a 0x5140d4800d0576) (w 0x26604c8012801b 0x169a0f7c9910111 0x4b4071806503ee 0x2940d781e8825b)) (q (w 0xaec01a80bb032e 0x179a01ac14502e6 0x6ec08640a5813a 0x7a62a681450892) (w 0x6ec2a781230019 0x5140b981ed03d6 0xe6c091400d8892 0x4844e98261038e))) (q (q (w 0x4c04c803483e3 0x42404f801a806b 0x17344dc8991098e 0xf6c008401b8a9a) (w 0x101204cc1230386 0x32c002806508ee 0xfa40bb8ab30bb6 0x14c42ee81de83ef)) (q (w 0x5340eb80f3037e 0x76621784c103b2 0x23b40af81571105 0x153c09185e282bf) (w 0x51402681bb037a 0x14c4293404d8576 0x4cc24f81b108fe 0x166a0d8c2c509c6)))))))) (q (q (q (q (q (q (w 0x59421541f9845e 0x72403085930582 0x7a42a6810d03fe 0xa030c01302e6) (w 0x23a405f854f032e 0x340dd81ed022a 0xe15d8013028a 0x258c0d68503032d)) (q (w 0xaec0a28147009a 0x93404784e0801b 0x5cc21040bf82e6 0x5140f58a12821b) (w 0xcbc0ce842c82cb 0x2ec0598006835b 0x1e003816b02e6 0x68a059c33b018d))) (q (q (w 0xf5426f40bb8196 0x6cc48c40c78a06 0x80403c41c98b7e 0x5141c384310906) (w 0x2aa0f5c4c30892 0x6241c1835302e2 0x1940a18723049a 0x5cc01c81eb032e)) (q (w 0x130c22481450026 0x514224802313ee 0x7ba011c013034e 0x8b400981a7028e) (w 0x173c1d740ab8806 0x65c0b483fb070e 0x15540ff81e105aa 0x264421a84c70212)))) (q (q (q (w 0x69c01180ab0e82 0x8b4201801302e6 0x6940f74023828a 0x50e00980ab828e) (w 0x13c3b88017004d 0x7cc0b581730caa 0x18c0d180790026 0x534100800501e6)) (q (w 0x11242618143086a 0x51411684030026 0x4c0558402802f 0x160c1ab4027845a) (w 0xaec02980be809f 0x21142e0802d0a16 0x13a42c188031136 0x243c47680e10afa))) (q (q (w 0x26ac38a87130612 0x10d4263804f1622 0x59c00b87a9004e 0xd8411680130046) (w 0x8e0458010802f 0x226400b858301b5 0x28242b08964804f 0x23cc009800709da)) (q (w 0xb63008715121e 0x1c7449689e30281 0x1ea421c80e105da 0x8b40b38965013a) (w 0x243c016857d09d2 0x2bc400b89930e2a 0xd84300871311da 0x5e2c180271132))))) (q (q (q (q (w 0x9340c4892109c1 0x4a400b402782e6 0x74c0df8098809f 0xa6c1f5806504ca) (w 0x9c4f181210236 0xc2409c831f125a 0x75458889ab0e3a 0x116c274804f0092)) (q (w 0xb640b380030576 0x4c00b8035001a 0x4ac09481d4809f 0xc00682d9009e) (w 0xe00b8013006a 0x192006c125002d 0x2acc2ed808d0176 0x5240df85d307d2))) (q (q (w 0x424098820d0aa2 0x4c00684c7086a 0x13e2748145002e 0x2c4438981570df1) (w 0x15ac2cb8061007e 0x26aa029c1d5002e 0xcbc184821b030e 0x6840ce806b01a2)) (q (w 0x59c0ea81450016 0x5c02481d900a6 0x1872005c003009e 0x24b44f180ed02be) (w 0x26ac389871d063e 0x59c00582d91622 0x1240ec81d500a6 0x15ac27984f1009e)))) (q (q (q (w 0x772005c003002e 0x4c40bf81bf0bba 0x141c07983c30072 0x65c0b58169070e) (w 0xe60a280170026 0x5240df85d303ed 0x5cc07181310aa2 0x10d410681450026)) (q (w 0x2aca027c039002e 0x5dc0de8079037e 0x13c284899101e6 0x12a421a820d0072) (w 0x44416c800d0256 0x51400b801302e6 0x14a006c00b0006 0x5c009817303d2))) (q (q (w 0x4ac0ec81d48073 0x12401c807505d6 0x5c001800b001a 0x2e00380128007) (w 0x9c090852d0245 0x4c16281e50742 0x114a006c0170222 0x266c48f807104ea)) (q (w 0x20fc05984590782 0x21f443b88710c6e 0xb6400b856b0ffa 0x13e22c83d68073) (w 0x4d2029c8050ffe 0x14c01785170106 0xce41b98613123e 0x278c45f88ed0152)))))) (q (q (q (q (w 0x9424a8568805f 0x27642a0854b0172 0x1ba401788a1109a 0xc7c02c80ed0042) (w 0x278c006803909ea 0x243c47688bf125a 0x13a418481390dde 0x26ac38a87130e3a)) (q (w 0x44416c8b110256 0xc00c81cd0762 0x360058167002e 0x2c40b8896f0159) (w 0x6840a3819d038a 0x4c00b81b102e6 0x1b5c02e87128043 0x3b4010861d00ea))) (q (q (w 0xc7c49681b113c6 0x1c7427484f509ee 0xbac36b812b1356 0x59c00689ad00ea) (w 0xc00c80130016 0xb409e400b802e 0x2c4438988ed05b2 0x26b2006c0170032)) (q (w 0xb6400680b7005a 0xc00c803f090e 0x21da006c00b002e 0x23b43b1887d001e) (w 0x13b4279831f121e 0x4ac4d587150e26 0x5c00c82d91622 0xbac095400f82ce)))) (q (q (q (w 0x4444d6807509da 0x64005800d001e 0xd2001c0170006 0x5c02380130036) (w 0xb2005c0031026 0x2c00c89c50fe6 0x15a2005c003002e 0x6643788aaf0a82)) (q (w 0x11e430281770e56 0xe1c08b819709d2 0x131c083809f06ee 0x11c00b801302e6) (w 0x51400581671026 0x564002400d8006 0x5d4065847700f2 0x8341c38197032a))) (w 0xbcc2638435020e 0x4c0b98145001a 0xc4098047002e 0x1b))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,26297014565956549695709207),(1,11342422137),(2,9002970490153102311580),(3,15772115034),(4,30830375736082308503060484),(5,15771607161),(6,14295212153),(8,13825851550),(9,1523833),(10,93694038668630719277031449),(11,1884281),(12,15503884377),(14,1711436585058869325),(15,584378731421095033251739131994),(17,532378297377572971383771963550),(18,2804103279580172009500),(19,66498668558095109118443610),(20,71032915257498202103160922),(21,4612172439626495483952),(24,1040449175828365478),(25,1787965339641208836),(27,8486340043500696617042),(29,127008023060570),(30,1058472919515455578),(32,69823067015104345826091098),(33,954879131828691034),(34,12544348968460132958285),(35,1376393),(36,1638537),(37,14943574136288721600516),(38,70730683834126889093881946),(39,14353287334230125011031),(40,1769983380348436484),(42,584378731421072507006123483226),(43,8458314513573406986869857877508186),(44,1842014031989407748),(45,9003078582589929660564),(47,8523364149785433284766),(50,13691617436),(51,1040442026116489325),(52,70730683811608891829551195),(55,63473212929692141958025328299755143172),(56,222656339492894),(57,1040432680737775752),(59,96725281468821115693760544),(61,102266796179507),(62,7969961816579030458527),(63,1040448625401315418),(64,38388006954238242632458325),(66,1058472920320761946),(67,1032513932521261816586825326677),(68,8117526769666100748457),(71,14966702170),(72,828757450534731912),(73,7933059320682668023977),(74,8707921675710893605033),(75,470967745382299402327263496606319045132292),(78,120960709107802),(79,1040450275071565960),(81,427415424190298551760394411288117201092612),(82,9003002018649968648282),(83,14228349077),(87,8671010164367663898714),(88,4685781376746101317969131613790298),(90,11437526295343385591830),(91,129208120172745),(92,1878054926387961875),(94,4427705020330682056740),(95,8117513251720594145370),(96,126035128790719469157810180),(97,4095605075811915669534),(98,1040449725718405302),(99,8191313750910150664282),(100,71032915298038296270413914),(102,1040449723906318505),(103,1058472920320909498),(105,1058472920320909495),(106,186931339755525),(110,562209613229803865749086274774232159920132),(111,1040449725718405289),(112,3383639),(113,990910679573143714),(114,14161297498),(115,1058464123422433370),(117,1058448729051570339),(118,1747438439814627332),(119,1769956437951479812),(120,3791548649173115194211616394778143969532755993),(121,972894628843135132),(124,7707625167041884735531529015754756),(125,127008023060663),(126,1783467236833591300),(127,1071986468652966057),(128,3449175),(130,15975290242131766255641),(132,120960574890146),(134,571994796006742537069367869530),(135,1040449174150504617),(136,127007083389097),(137,1805985234970443780),(138,1040449725718405303),(139,8523386671083648786615),(140,873787398689087578),(142,127007888842935),(143,873787398823305306),(144,102815008776282),(145,873801142919979098),(147,14295916706),(148,1040448625401208922),(149,8633639242976119685176),(150,4787230564779148380400236102959260),(153,120960709115994),(155,999920078052499616),(157,8671010164369207656631),(159,38387010726462824154325017),(162,2007253),(163,12416639145),(164,11342749859),(165,1040455772226904222),(166,118761551708317),(168,11611218085),(169,1720444882751512638),(170,7707630123939681408462028804554756),(174,12416491669),(176,1071986469458370723),(177,15237582610421116452943),(178,1040452474631790770),(179,15704498285),(183,264946674236677399775751061508),(185,1532083),(187,1098981675118133396),(188,1315075283132653602),(192,1499315),(193,10805821596),(196,104466222637210),(197,134156190892195),(199,217708537167902),(200,1053908290884829226),(201,14351828127814655426578),(202,1098990471815299236),(203,13691756731),(206,127006345191593),(208,127005875314838),(210,959369537316561065),(211,129205167038633),(212,1098981125026693268),(213,1098976177492959380),(214,127004935422015),(215,11476992165),(216,8523386672181885083738),(220,1071983719807115465),(221,134155922456739),(222,127008828465301),(227,8523323606392395554974),(228,846820806432856401830828367894),(231,208915598581789),(232,1711436583985127484),(234,14362935385),(235,972894630923747490),(236,8523364153085109018760),(241,6863017558368046047368),(246,124259109658714),(248,69822882516126866869543002),(250,102262635348060),(252,7343049350197278062511604193935429),(263,1062978718233223331),(264,1441185969377484837),(268,215509513912350),(269,4685882870672667426838),(270,1914088669464338473),(271,1878057675569782834),(282,208922913775675),(290,4612172461069321281586),(291,4612100383681993441312),(295,1040449724912984233),(297,1058449279075770522),(302,11806479191216153272361),(304,127006881923230),(325,1751936541212688388),(332,103670074919330373360607317),(333,28110846098317549125206020),(338,4612127421224354021426),(347,1720444884026613847),(349,14295916634),(352,1058448727910678691),(354,14430134362),(358,7010591510957722460310),(364,1491001),(365,40546281669304334273269151064554799274),(382,1638503),(383,14363033689),(408,563009331009085466),(410,103367843513966311968006217),(417,4685954936513512489010),(422,12819316918),(426,4685936913868196036687),(434,1720444883825385534),(438,8117423179728046776410),(441,210015244501047),(448,11953868503918762827842),(457,117571836378654073933676548),(470,856739739850376759401481920540),(473,1724938037488025636),(480,11437553330685045260313),(489,999920077112557658),(491,1751970081485447198),(492,129206240960602),(493,990907380635557978),(494,1486240109874995269),(517,4686036005156035461182),(518,4685914397519326462002),(530,7932973754488771240105),(531,3505286745255513014302),(533,927844889882189994),(546,93696436884974090198638617),(549,14832803930),(550,11275272295),(551,15436021833),(552,14832468058),(561,8539877397150623018251541990006788),(575,16040911006),(579,129208119910569),(582,314470321617926425320769159172),(586,3136257265096450080786),(591,990907379293085786),(599,12544686740631343243332),(616,115457101651563058035015710),(623,999920077649821786),(624,999920077649428570),(625,14967038042),(626,11275272265),(636,36270652577777240387076114),(640,121510330343514),(641,121510330736730),(642,13422755881),(653,13423149176),(659,8191345267310241005658),(663,1058466872805679194),(673,1071986469458436186),(677,1878059873988960291),(696,14463967798671241338958),(702,208922913775708),(762,1071983718196125859),(769,14362566807),(781,12618536833294346944543),(783,4095654622004349616158),(785,127001042673703),(789,7047336349525877653591),(791,3547457),(792,4686036004055584309303),(797,936859236700815528),(799,129660762420795607546544150),(801,14967038126),(804,231453774987314),(806,12618469232568276025431),(813,4685869359323693703193),(814,3186971),(815,1720475121737465966),(820,3383643),(824,3252517),(831,3416379),(836,3416411),(845,3449143),(848,3383611),(851,3219787),(852,38388006954228896313811004),(861,1720477324451766382),(863,15906726044),(869,3449173),(875,206716306890777),(878,841895944026646574139248672797),(882,842274297670394025),(888,3449189),(893,3416427),(894,3481963),(915,170982447611963),(924,38387453542908282603651134),(933,242662544862056434120058617881),(965,210015244501051),(978,15704457325),(1005,572025878461775931),(1008,572025879401316411),(1010,4686036005155968368732),(1014,572025879535648827),(1017,11275280441),(1033,13423149177),(1041,1376382),(1075,13422755943),(1119,3383607),(1121,38387859294705713016143897),(1126,187475122028636),(1131,1630371791967707210),(1138,38387453335714659312222246),(1142,3383679),(1145,3416405),(1153,999917878962200774),(1157,8438017250203577189429330403844146),(1159,3416445),(1162,208915598639163),(1172,13208440772759499882534),(1183,3121493),(1186,124808261599429),(1188,1396163717200535577),(1194,12544200349672563974212),(1195,129756332163183),(1198,208915598770235),(1202,1711436585126027349),(1222,11585127268431583174682),(1224,14832804012),(1227,1720444883825385566),(1230,12618144953603694714950),(1232,11437481256048577101871),(1237,4612231013361833705528),(1250,116559507824724),(1251,1376380),(1254,15533122346360974778418),(1256,15704457315),(1266,1053968765165699183),(1279,12617996333166656921670),(1280,93694961032856553415557145),(1281,12617996333166656823363),(1284,12544200351321898524740),(1291,117661368910023),(1293,107214598815895),(1296,15532554874664910372886),(1299,12765570287955625025562),(1301,117653717458969),(1322,1720444882751512631),(1346,117661972267091),(1371,12214796351),(1373,14094370921041806483550),(1381,25502392365),(1384,927846539149631608),(1389,4686036004055584063548),(1405,828762948495548552),(1422,116561655300165)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2457613 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x2fc0a5854f0245 0x5c00980e5093e 0x434090814a801f 0x5c009800f0aa2) (w 0x23cc48780d501ba 0x1c4c27484ed0076 0x180409583090e2a 0x644e287f31356)) (q (w 0x208c0058167001a 0xe0018813002e 0x38430981c90169 0x36438988ed117e) (w 0x644438a850dae 0x2024094803b10f6 0x44442581ad114e 0x5c4e3858d10da))) (q (q (w 0x93c443400b8006 0x1634436800b1186 0x5c00989c7035a 0xc453880905d6) (w 0x1dda005c8a30007 0x424433400d8006 0xaec0a288970316 0x27943f2400f8896)) (q (w 0xc00588a5113a 0x1e944f287ec8027 0x5e001800b114a 0x112c0a284c10149) (w 0x216c00780168037 0x51c049400f8006 0x19fc10f80a28043 0x1aec4728735036a)))) (q (q (q (w 0x9942f285bf03ea 0xc4421a8005040e 0x514452885b0666 0x34005807b1092) (w 0x5f412340058006 0xb640028866805b 0x11240a686bf0042 0x5c2cb88970982)) (q (w 0x16001800f10b6 0x28c43581d51405 0x51c080867f0112 0x1cdc39a85b709d2) (w 0x1f843ed803704f2 0x1104286840d02a6 0x14fc0078005110a 0x22941998311112e))) (q (q (w 0xc42d80170b2e 0x842002c00d0016 0x11ac238817901ee 0x19c40288379017a) (w 0x4140c7821909f2 0x172428886cb0c5e 0x1f6c395872f0b8e 0x74413d827903ea)) (q (w 0x14fc15284ed0876 0x229442d83330622 0x2c006800310f2 0x1f6c2d58054801f) (w 0x5c07388a50fc2 0x14403800f10b6 0xc0058897039a 0xf6408c86be8043))))) (q (q (q (q (w 0x138c099801f09c2 0x53c1a8401f81ce 0x150c21381c1084a 0x16fc2e385c903b6) (w 0x7d42dd815104ca 0x8400f84e908a2 0x1224073804903c6 0x10c42d8017114a)) (q (w 0x225c0e68807001e 0x7e0018147000a 0x27fc13d82790725 0x13dc08089cd01da) (w 0x1f6c39b85b70b6a 0x14fc452878b0fc2 0xc0068885112e 0xb3408f40218016))) (q (q (w 0xb2a017c14702da 0x180c01780110382 0x14bc26f84e107b2 0xd60a380430302) (w 0x7d42dd826512ad 0xd401bc4e908a2 0x4201ac003086a 0xf64301802f15f6)) (q (w 0x51c29784df09c2 0x245449f84ae805f 0x2c74024802f09d2 0xbfc010850b006a) (w 0x51c021801f110a 0x3c43c885b002e 0x225c0e68005100e 0x27200fc0030016)))) (q (q (q (w 0x219c0018435006e 0x7340028807001e 0xc42d8017112e 0x3c09f8884801f) (w 0x21e4403801f1092 0x225c29f88a5000a 0x225c226800310b6 0x15c39a40058006)) (q (w 0x1e944f2800f86ca 0x138c1628007113a 0x5e001800b112e 0x6cc40f8147058d) (w 0x109c20989290b0e 0x15c37a8735132e 0xcbc55b833d0676 0x5c44e87a513ca))) (q (q (w 0x229427182c5000e 0x140b988970a7e 0x5e00580030912 0x1941fb820f0259) (w 0x26440a6847d0d7e 0x7e0a284c10892 0x51c03e86e50045 0x1da010c4c502e6)) (q (w 0x198c07a810b00da 0x12540898a0908e2 0x12c0e78a270d0e 0x1a2405c862f04ea) (w 0x16d43658649121e 0x1cdc39a873d0b6e 0x13b421d83730c62 0xb2011c00b001a)))))) (q (q (q (q (q (w 0x1da016c00b0642 0x118c317847101ea 0x1cac39783790d96 0x14412289650066) (w 0x63c03882190d0e 0x34276802d0876 0x3c4231402f8016 0x1cdc07e86cb0d36)) (q (w 0x184c2db85b50ac2 0xbc2e481b70816 0x8c288850f005a 0x8442482d9156e) (w 0x21e421d84ed05fa 0x201c17b853f114a 0xc005800d039a 0x264432181368043))) (q (q (w 0x69437281950306 0x3cc0a2814700fa 0x8e2608449029a 0x5ba00fc1a7003d) (w 0x243c2a582771596 0x1cd427984cf0c92 0xd9420587390e6e 0x7c44e87a513ca)) (q (w 0x840118849156e 0x1444b853f114a 0xc005800d002e 0x5e0018897089a) (w 0xc0a3808910cd 0x243c56580f8803f 0x102c39c873507de 0x279400f8ab70cbe)))) (q (q (q (w 0x1c225889d0f4a 0x1444b853f114a 0xc005800d08b6 0x7e0018897089a) (w 0x8cc19d808f001d 0xf7405e400f8016 0x23b4105859b132e 0x1cb439281910dfa)) (q (w 0x227429f8acb063e 0x8600580030f4a 0x3427a84f701dd 0x7e44aa40238016) (w 0x1cac39686cb0dfa 0x1a9c01080230afa 0xd543d2889d0a7e 0xc00588790872))) (q (q (w 0x29c18481768043 0x52448783d30c0e 0x39439a84e90792 0xd9420587390be2) (w 0x8cc19d800f011e 0x196c1aa80210432 0x5cc29f880705fe 0x279444288790872)) (q (w 0x14003889d0f4a 0x225c4528017003e 0x225c22680030016 0x75432d400f8006) (w 0x1440b082190212 0x3440388850b56 0x38a00fc0030016 0x754184810304a6))))) (q (q (q (q (w 0x1cec56d863f0952 0xcf40bd80d70cb6 0x143422082190ae2 0xc0058807110a) (w 0x21ac0ea83348043 0x4044768abb0212 0x2214286872b0e4a 0x3bc010402d8006)) (q (w 0x110427984f1003e 0xc005800d110a 0x1824190801e8043 0x171c2e480210c0a) (w 0x2b2c44284410b7e 0x7e001800b005a 0xb6455b81b31401 0x3ac0a482c11092))) (q (q (w 0x1a6c2c2886b0212 0x201c00f82b70e6e 0x221445281a71322 0x7e001844d0006) (w 0xe042c381790ad1 0x19cc0c683cd0d72 0x12c2ce859b00b2 0x243c37d844f1596)) (q (w 0x13c439b87350de2 0x4c4cb834309e6 0x7c44e87a513ca 0x1444b853f08b6) (w 0x2294007850d0882 0x2c0068017110a 0x15b44ce40138006 0x13b444b82ff0532)))) (q (q (q (w 0x2294007801310f2 0xc0058017110a 0x28430d810a803f 0x27343448663144e) (w 0x1cd42da81130202 0x20418f83210e6e 0x14fc00f86a9056e 0x13b444b800505ee)) (q (w 0x2294007850d10f2 0xc0098017110a 0x43a002c00b001a 0x762007c005019a) (w 0x4e00280df0092 0x8d40a980cf0051 0x1a6434d890f0e6e 0x212400988851292))) (q (q (w 0x201c002800f0666 0xc005885b114a 0x1408e8504802f 0x7e0018017103e) (w 0x173427481e705b5 0x8d448a82f90b56 0x242c487867f12ba 0x1422484c1018a)) (q (w 0x21241998311028a 0xa6a010c0030016 0x26340a985b5025e 0x1cdc4ae8acb122a) (w 0x1a6434d890f0cfe 0x1ec01088851292 0xccc173801f1092 0x216c00b881f0622))))))) (q (q (q (q (q (q (w 0x34452880708b6 0x19200bc0030016 0x140c28081230352 0x6ec02681bd0a9e) (w 0x51415d808503da 0x17ec2838944803f 0x11240a2806902ca 0xe9c50d84a28043)) (q (w 0x142c06385268053 0xaec184819715b6 0xd9c242402d8016 0x1cc0ef826102ba) (w 0xf6c00882630386 0x1422582bb028a 0xb40918026805f 0xc55b82bb114a))) (q (q (w 0x285c21184de804f 0x9c0a485f5038e 0x11fc00387a5005e 0x1fc15d844b093e) (w 0x13940018005003e 0x6c03f886b0092 0xc00b8005003e 0x6ac02d89568037)) (q (w 0x13a44c884790fca 0xf1c44e850d022e 0x34c0238885013e 0x44408a8435098e) (w 0x5cc4528145000a 0xc005801b002e 0x5cc09d8020803f 0x7c002801b002e)))) (q (q (q (w 0x684315819c802f 0x5c44281d509ca 0x21ac00288a50036 0x240a00bc003003e) (w 0x75c1d380290a46 0x5c00284c1018a 0x9d404b401f824e 0xf0424d84e904ee)) (q (w 0x1a6c080868901c6 0x1cd425481d51456 0x36452a821b0e6e 0x7c442850d0882) (w 0x229440380050ad6 0x5c55b88490036 0x146a00fc003001a 0x5c00280c50026))) (q (q (w 0x235c44e40138006 0x242bf85bf0b9a 0x126c13b81b3071a 0x40437d83c10572) (w 0x1cdc39a8a2b0d36 0x110406c8a550436 0x61400988850a1a 0x212416c8ab7003e)) (q (w 0x15ac452801b002e 0x2c0018807000a 0x13c32f4009801a 0x63a009c003114a) (w 0x17142e1851508c6 0x15f420586310e56 0x274444e88790872 0x5e001800b001a))))) (q (q (q (q (w 0x173406480ff011d 0x8fc17c401b800a 0x1c94289861f0d42 0x25743f087ed02b6) (w 0xc4400d85ab0662 0x165c003885b00f6 0x221445280050ad6 0x6e001800b1092)) (q (w 0x334074805f15a1 0xc00281a1033a 0xec00fc86b09ca 0x2ba010c003000a) (w 0x9e0028007069a 0x1f843f6815b0185 0x2c45283310056 0x6cc00a40298006))) (q (q (w 0x77c34d88ed09a2 0x99439587250b8a 0x11442be840b02a2 0xa442d81b109d2) (w 0x2294013889d0f4a 0xec0248489100e 0xb6455b8849000a 0x1394001800b0042)) (q (w 0xc002803b10d6 0x24422880b0802b 0x3c0a380310092 0x3e0028111038a) (w 0x207c002803d0a09 0x860018015001e 0x18bc36e804500dd 0x170c365821d11da)))) (q (q (q (w 0x1cac39687250e5e 0x10e411a83330fda 0x343d2889d10f2 0x42013c0030016) (w 0xdb40d781f10396 0x13a4203842b0312 0x15f400e81550612 0x1e9444e8acb0c0e)) (q (w 0xb9c010802710b6 0x10e432d800f103e 0x54442880710f2 0x2445280050032) (w 0xc005800d065e 0x8640cf80228023 0x1b2c0b1856912aa 0x4439587250de2))) (q (q (w 0x221421c865b0676 0x24002801910f2 0x3c40f8807114a 0x844e887a5002a) (w 0x66c0c940238006 0x19242b4846f0136 0x184c39b86f10d96 0xa6001887907ae)) (q (w 0x2b2c0e7801d01d9 0x3b200ec00b001a 0x18bc36e804504ba 0x74395872f0d96) (w 0x227415880230052 0x8401389d10f4a 0x196c007881f05ce 0x221440388790872)))))) (q (q (q (q (q (w 0x22940028019002a 0xc005800d0012 0x40c6859c8047 0x58c24984970c1e) (w 0x1c9408086490dfa 0xcec008872b0e5a 0x10e400c8807114a 0x27443d2889d110a)) (q (w 0x2443c83790042 0x8c1bb863b071a 0x540078435000a 0xdb402040018006) (w 0x15f418484e90312 0x2b441cd87a50c0e 0x8c1bb863b073e 0x84013885b086a))) (q (q (w 0x196c007881f05ce 0x221440388790872 0x22940028019002a 0x46001800b0012) (w 0x1b74309825d0919 0x1cbc36588ed0c5e 0x4008872b0e4a 0x10e432d802306fe)) (q (w 0x1400c8879110a 0x207c17388a50012 0x22744038015001e 0xc005800d0042) (w 0x54007881f0a0a 0x1c04a40018006 0x142d587a500ce 0x3e001800b086a)))) (q (q (q (w 0x4600587270889 0x9424a83b30025 0x2c43c8acb003a 0x188c32f40218006) (w 0x40447682b9092e 0x229439587250d36 0x8e0018ab71092 0x1cdc39c83631441)) (q (w 0x7400983d70516 0x1d2c13b82750046 0x216c003889d13a2 0x10e432d800f0022) (w 0x24002801910f2 0x36416c8ab7114a 0x221440380011092 0x1e001800d002a))) (q (q (w 0xc435801b09c9 0x7340118020801f 0x2443c8439000a 0x9dc13a84e50006) (w 0x5c3a584f509ee 0x3c44e87a513a2 0xb6406c800710d6 0x10e40008849156e)) (q (w 0x201c00c8015110a 0x2443c8005114a 0x1412000c00b0006 0x1e94243881f00ce) (w 0x1e0058003000a 0x12007c0fb0009 0x2292008c0090032 0xddc21a863b0c9a))))) (q (q (q (q (w 0x1cac365810112aa 0x2443c84ed0c0a 0xc44280050222 0x400780110016) (w 0xc00f800f800e 0x12ac4668a088027 0x21ac58e8013110a 0x42768007001e)) (q (w 0x2c001800910f2 0xdcc0438734800f 0x3e001800b10f2 0xf241d682d91341) (w 0x187c076865d0b42 0x1cac3098915039e 0x1b2c47688bf0cd2 0x143c2888a090d8e))) (q (q (w 0x173405b800f163a 0x16b42db85b50a9a 0x13b42b585ab0f4a 0x212400488790002) (w 0x1c55b88a50022 0x2c001800d000a 0x1b2c58e8a08801f 0x142c39585bf0372)) (q (w 0x3c31886050816 0x21e400084ed000a 0x229400888490012 0x2c0018007156e) (w 0x1cd406c80c0800b 0x144428a550436 0x2443c88a5156e 0x4400388490002)))) (w 0x1800b001a 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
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
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z605 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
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
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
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
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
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
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h48 h50 h52 h58 h59 h61 h64 h76 h112 h114 h120 h123 h125 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u128 (R u120 (R u112 Z3298 112) 120) 128)
  have u126 := (R u128 (R u120 (R u112 Z3304 112) 120) 128)
  have u124 := (R u128 (R u120 (R u112 Z3307 112) 120) 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2457613 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4023 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1051 u69 69),(R u70 Z1950 70),(R (R (R Z3075 u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z312 71),Z4126,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u121 Z1249 121),Z2166,Z3545⟩,⟨Z553,(R Z1476 u125 125),(R u112 Z2359 112),Z3823⟩,⟨(R u112 Z769 112),Z1715,(R Z2646 u123 123),(R Z3938 u127 127)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z4046 u126 126),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u70 Z1089 70),(R u71 Z2000 71),Z3322⟩,⟨⟨(R u1 Z385 1),(R Z4161 u127 127),(R u1 Z385 1),(R u1 Z385 1)⟩,Z1307,(R Z2219 u123 123),Z3589⟩,⟨Z622,(R u32 Z1497 32),(R u112 Z2413 112),Z3866⟩,⟨(R u50 Z860 50),Z1780,(R Z2747 u125 125),Z3958⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4067,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1127 7),(R u57 Z2076 57),Z3382⟩,⟨Z442,Z1356,(R u112 Z2250 112),Z3665⟩,⟨(R u70 Z667 70),Z1549,(R u57 (R u50 Z2493 50) 57),Z3896⟩,⟨Z929,(R Z1848 u116 116),Z2817,Z3981⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4102,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u120 Z1193 120),Z2122,Z3445⟩,⟨Z500,(R u32 Z1387 32),(R Z2325 u125 125),Z3749⟩,⟨(R u7 Z706 7),(R u1 Z1647 1),(R u52 (R u50 Z2553 50) 52),Z3916⟩,⟨(R Z1001 u116 116),Z1895,(R u128 (R u120 Z2900 120) 128),Z4004⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z4030 u76 76) u126 126),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u6 Z1060 6),(R u7 Z1967 7),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R Z4131 u127 127),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u121 Z1257 121),Z2170,Z3553⟩,⟨Z599,Z1481,(R u112 Z2368 112),Z3835⟩,⟨(R u1 Z798 1),(R Z1742 u114 114),(R u52 Z2655 52),(R Z3943 u76 76)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4051,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u70 Z1097 70),Z2005,Z3333⟩,⟨(R u65 Z403 65),Z1318,Z2223,Z3613⟩,⟨Z633,Z1513,(R Z2434 u127 127),Z3875⟩,⟨Z873,Z1789,(R Z2752 u125 125),Z3962⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4074 u124 124),(R Z189 u76 76),(R Z189 u76 76)⟩,(R u71 Z1144 71),(R u121 Z2093 121),Z3388⟩,⟨Z457,(R Z1371 u123 123),(R (R Z2273 u76 76) u124 124),Z3708⟩,⟨(R u70 Z677 70),Z1571,(R u57 Z2502 57),Z3901⟩,⟨Z939,Z1852,Z2824,Z3985⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4108,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1216,Z2135,Z3467⟩,⟨Z519,(R u32 Z1393 32),Z2329,Z3757⟩,⟨(R u71 Z720 71),(R u65 Z1673 65),(R (R u50 Z2566 50) u58 58),Z3920⟩,⟨Z1013,(R Z1904 u69 69),(R u57 Z2927 57),(R Z4010 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4034,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u6 Z1069 6),(R u7 Z1974 7),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z4138 u126 126),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1269,Z2188,Z3568⟩,⟨Z607,(R u32 Z1485 32),Z2398,Z3854⟩,⟨(R u65 Z824 65),Z1754,(R u52 (R u50 Z2663 50) 52),Z3947⟩⟩,⟨⟨⟨Z88,Z4057,Z88,Z88⟩,Z1105,(R u120 Z2049 120),Z3341⟩,⟨Z421,Z1322,Z2231,Z3618⟩,⟨(R u6 Z644 6),(R u32 Z1535 32),(R u128 (R u112 Z2471 112) 128),Z3880⟩,⟨(R Z896 u114 114),Z1799,Z2761,Z3970⟩⟩,⟨⟨⟨(R u6 Z260 6),Z4079,(R u6 Z260 6),(R u6 Z260 6)⟩,(R u71 Z1153 71),(R u121 Z2102 121),Z3422⟩,⟨Z474,Z1375,Z2283,Z3716⟩,⟨(R u7 Z688 7),(R (R Z1584 u96 96) u127 127),(R u121 Z2529 121),Z3905⟩,⟨(R u52 Z958 52),(R Z1875 u5 5),(R u120 Z2836 120),Z3991⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4113,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u57 Z1226 57),(R Z2142 u58 58),Z3491⟩,⟨Z531,(R (R (R Z1424 u76 76) u96 96) u124 124),Z2337,Z3778⟩,⟨(R u71 Z729 71),(R u65 Z1682 65),Z2606,Z3928⟩,⟨(R Z1027 u5 5),(R u6 Z1921 6),(R u121 Z2933 121),(R Z4014 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4039,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u6 Z1076 6),Z1979,Z3318⟩,⟨⟨(R u1 Z373 1),(R Z4156 u126 126),(R u1 Z373 1),(R u1 Z373 1)⟩,(R Z1293 u58 58),(R Z2195 u59 59),Z3574⟩,⟨Z613,(R u32 Z1492 32),(R Z2406 u48 48),Z3861⟩,⟨Z845,Z1774,Z2707,Z3952⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4062 u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1120 7),(R u57 Z2067 57),Z3375⟩,⟨Z433,(R Z1347 u59 59),Z2238,Z3641⟩,⟨(R u6 Z653 6),(R u32 Z1541 32),(R u128 (R u112 Z2480 112) 128),Z3884⟩,⟨Z921,Z1832,(R u120 Z2782 120),(R Z3977 u127 127)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4085,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1163,(R u121 Z2109 121),Z3434⟩,⟨Z484,(R u32 Z1381 32),(R Z2299 u61 61),Z3725⟩,⟨(R u7 Z700 7),(R (R u32 Z1609 32) u64 64),(R u52 (R u50 Z2545 50) 52),Z3909⟩,⟨Z985,Z1886,Z2845,Z3995⟩⟩,⟨⟨⟨(R u71 Z308 71),(R Z4120 u124 124),(R u71 Z308 71),(R u71 Z308 71)⟩,(R u57 Z1234 57),Z2161,Z3517⟩,⟨Z548,(R Z1450 u61 61),(R Z2351 u48 48),Z3801⟩,⟨Z739,(R u50 Z1701 50),(R (R Z2642 u116 116) u123 123),(R Z3934 u124 124)⟩,⟨Z1041,(R u70 Z1940 70),(R u121 Z2944 121),(R Z4018 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4026 u76 76),(R u1 Z10 1),(R u1 Z10 1)⟩,(R Z1053 u69 69),(R u70 Z1951 70),Z3178⟩,⟨⟨(R u71 Z313 71),Z4127,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u121 Z1251 121),Z2167,Z3546⟩,⟨Z580,(R Z1477 u125 125),Z2360,Z3824⟩,⟨(R (R Z786 u76 76) u96 96),Z1721,(R u52 (R u50 Z2649 50) 52),Z3940⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z4047 u127 127),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u70 Z1091 70),(R u71 Z2002 71),Z3327⟩,⟨⟨(R u1 Z386 1),(R (R Z4165 u124 124) u126 126),(R u1 Z386 1),(R u1 Z386 1)⟩,Z1309,(R Z2220 u123 123),Z3591⟩,⟨Z625,Z1499,(R u112 Z2415 112),Z3868⟩,⟨(R u50 Z863 50),Z1783,(R Z2748 u125 125),Z3959⟩⟩,⟨⟨⟨Z141,Z4068,Z141,Z141⟩,(R u7 Z1129 7),(R u57 Z2078 57),Z3384⟩,⟨Z443,Z1360,Z2251,Z3682⟩,⟨(R u70 Z668 70),Z1550,(R u57 (R u50 Z2496 50) 57),Z3897⟩,⟨Z931,(R Z1849 u116 116),Z2820,Z3982⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4103,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u120 Z1196 120),Z2124,Z3446⟩,⟨Z512,(R u32 Z1388 32),(R Z2326 u125 125),Z3750⟩,⟨Z709,(R u1 Z1653 1),(R u52 (R u50 Z2554 50) 52),Z3917⟩,⟨(R Z1002 u116 116),(R Z1900 u69 69),(R u128 (R u120 Z2905 120) 128),Z4005⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4031 u76 76) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u6 Z1063 6),(R u7 Z1968 7),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4134,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u121 Z1258 121),Z2171,Z3563⟩,⟨(R Z601 u5 5),(R u32 Z1482 32),Z2382,Z3837⟩,⟨(R u1 Z804 1),(R Z1744 u114 114),(R u52 Z2656 52),(R Z3944 u76 76)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4052,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u70 Z1100 70),(R (R Z2035 u48 48) u56 56),Z3335⟩,⟨(R u65 Z405 65),Z1319,Z2225,Z3614⟩,⟨(R u6 Z635 6),(R (R Z1531 u96 96) u126 126),(R u128 (R u112 Z2464 112) 128),Z3876⟩,⟨Z876,Z1794,Z2753,Z3967⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z4075 u126 126),(R u6 Z255 6),(R u6 Z255 6)⟩,(R u71 Z1148 71),(R u121 Z2096 121),Z3390⟩,⟨Z466,(R Z1372 u123 123),Z2276,Z3710⟩,⟨(R u70 Z679 70),Z1572,(R u57 Z2506 57),Z3902⟩,⟨Z942,Z1860,(R Z2829 u56 56),Z3986⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z4110 u124 124),(R u7 Z287 7),(R u7 Z287 7)⟩,(R u57 Z1220 57),(R Z2138 u58 58),Z3469⟩,⟨(R Z521 u76 76),(R u32 Z1394 32),Z2334,Z3763⟩,⟨(R u71 Z723 71),(R u65 Z1676 65),Z2594,Z3921⟩,⟨Z1019,Z1905,(R u57 Z2928 57),(R Z4011 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4036,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u6 Z1071 6),(R u7 Z1976 7),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z4139 u127 127),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1275,(R Z2191 u59 59),Z3569⟩,⟨Z609,Z1487,Z2399,Z3858⟩,⟨(R u65 Z828 65),Z1760,(R u52 Z2667 52),Z3948⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4058,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1110,(R u120 (R u112 Z2051 112) 120),Z3353⟩,⟨Z424,(R Z1344 u59 59),Z2232,Z3619⟩,⟨(R u6 Z648 6),(R u32 Z1538 32),(R u128 (R u112 Z2473 112) 128),Z3881⟩,⟨Z898,Z1821,Z2762,(R Z3973 u124 124)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4080,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u71 Z1155 71),(R u121 Z2104 121),Z3425⟩,⟨Z478,(R u32 Z1376 32),Z2289,Z3718⟩,⟨(R u7 Z691 7),(R (R Z1585 u96 96) u127 127),(R u121 Z2531 121),Z3906⟩,⟨(R u52 Z964 52),Z1881,(R u120 Z2838 120),Z3992⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4114,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u57 Z1229 57),(R Z2143 u58 58),Z3495⟩,⟨Z534,(R (R (R Z1426 u76 76) u96 96) u124 124),Z2339,Z3780⟩,⟨(R u71 Z730 71),(R u65 Z1685 65),(R Z2620 u59 59),Z3929⟩,⟨Z1035,(R u6 Z1924 6),(R u121 Z2934 121),(R Z4015 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4042,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u6 Z1077 6),(R u71 Z1991 71),Z3319⟩,⟨⟨(R u1 Z376 1),(R Z4157 u127 127),(R u1 Z376 1),(R u1 Z376 1)⟩,(R Z1294 u58 58),(R Z2196 u59 59),Z3575⟩,⟨Z616,(R u32 Z1493 32),(R u112 Z2409 112),Z3862⟩,⟨(R u50 Z849 50),Z1775,(R Z2721 u61 61),Z3955⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4063,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1122 7),(R u57 Z2070 57),Z3376⟩,⟨Z434,Z1349,Z2239,Z3651⟩,⟨Z656,(R u32 Z1543 32),(R u112 Z2483 112),Z3885⟩,⟨Z925,Z1834,(R u120 Z2783 120),(R Z3978 u127 127)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z4087 u124 124),(R u70 Z272 70),(R u70 Z272 70)⟩,(R u32 Z1168 32),Z2117,Z3437⟩,⟨Z490,(R u32 Z1382 32),(R Z2301 u61 61),Z3733⟩,⟨(R u7 Z701 7),(R (R u32 Z1610 32) u64 64),(R u50 Z2547 50),Z3910⟩,⟨Z998,Z1889,(R u128 (R u120 Z2887 120) 128),Z3996⟩⟩,⟨⟨⟨(R u71 Z309 71),(R Z4121 u126 126),(R u71 Z309 71),(R u71 Z309 71)⟩,(R u57 Z1235 57),Z2163,Z3519⟩,⟨Z550,(R Z1451 u61 61),(R Z2353 u48 48),Z3803⟩,⟨(R u32 Z745 32),Z1704,(R Z2643 u116 116),(R Z3935 u126 126)⟩,⟨Z1043,(R u70 Z1941 70),(R (R (R u121 Z2945 121) u123 123) u125 125),(R Z4020 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4027 u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1054 u69 69),Z1952,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z4129 u124 124),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u121 Z1252 121),Z2168,Z3548⟩,⟨Z590,(R Z1479 u125 125),Z2362,Z3830⟩,⟨Z792,Z1724,(R u52 (R u50 Z2650 50) 52),Z3941⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4048,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u70 Z1093 70),(R u71 Z2003 71),Z3328⟩,⟨⟨(R u65 Z396 65),(R (R Z4166 u124 124) u127 127),(R u65 Z396 65),(R u65 Z396 65)⟩,Z1316,(R Z2221 u123 123),Z3593⟩,⟨(R Z627 u69 69),Z1500,Z2419,Z3873⟩,⟨Z866,Z1784,(R Z2750 u125 125),Z3960⟩⟩,⟨⟨⟨Z164,Z4071,Z164,Z164⟩,(R u7 Z1130 7),(R u57 Z2081 57),Z3385⟩,⟨Z453,Z1365,(R u112 Z2254 112),Z3689⟩,⟨(R u70 Z673 70),Z1552,(R u57 (R u50 Z2497 50) 57),Z3899⟩,⟨Z933,(R Z1850 u116 116),Z2821,Z3983⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4104,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u120 Z1202 120),Z2130,Z3458⟩,⟨Z513,Z1391,(R Z2327 u125 125),Z3754⟩,⟨(R u71 Z714 71),Z1661,(R u52 (R u50 Z2557 50) 52),Z3918⟩,⟨(R Z1003 u116 116),(R Z1901 u69 69),(R u120 (R Z2908 u116 116) 120),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4032,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u6 Z1065 6),(R u7 Z1971 7),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4135,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u121 Z1260 121),Z2177,Z3564⟩,⟨(R Z602 u5 5),(R u32 Z1483 32),Z2394,Z3840⟩,⟨(R u1 Z809 1),Z1746,(R u52 (R u50 Z2661 50) 52),Z3945⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4053,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u70 Z1102 70),(R u120 Z2043 120),Z3337⟩,⟨(R u65 Z409 65),Z1320,Z2226,Z3615⟩,⟨(R u6 Z638 6),(R (R Z1533 u96 96) u126 126),(R u128 (R u112 Z2467 112) 128),Z3877⟩,⟨Z882,Z1795,(R u50 Z2758 50),Z3968⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z4076 u127 127),(R u6 Z256 6),(R u6 Z256 6)⟩,(R u71 Z1150 71),(R u121 Z2098 121),Z3415⟩,⟨(R Z468 u76 76),(R Z1373 u123 123),Z2278,Z3713⟩,⟨Z682,(R (R Z1582 u96 96) u127 127),(R u121 Z2525 121),(R Z3903 u76 76)⟩,⟨Z951,Z1869,(R u120 Z2833 120),Z3987⟩⟩,⟨⟨⟨(R u7 Z295 7),(R Z4111 u126 126),(R u7 Z295 7),(R u7 Z295 7)⟩,(R u57 Z1223 57),(R Z2140 u58 58),Z3470⟩,⟨(R Z522 u76 76),Z1395,Z2335,Z3775⟩,⟨(R u71 Z726 71),(R u65 Z1679 65),(R u52 Z2600 52),Z3922⟩,⟨Z1022,(R u6 Z1912 6),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R Z4012 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4037,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u6 Z1073 6),(R u7 Z1977 7),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4153,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R Z1291 u58 58),(R Z2193 u59 59),Z3570⟩,⟨Z610,Z1488,Z2401,Z3859⟩,⟨(R u65 Z830 65),Z1763,(R (R u52 Z2672 52) u56 56),Z3949⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4060 u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1113 7),(R u120 (R u112 Z2054 112) 120),Z3372⟩,⟨Z425,(R Z1345 u59 59),Z2233,Z3620⟩,⟨(R u6 Z650 6),(R u32 Z1539 32),(R u112 Z2474 112),Z3882⟩,⟨Z913,Z1826,(R u50 Z2770 50),(R Z3974 u124 124)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z4081,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u71 Z1156 71),(R u121 Z2106 121),Z3427⟩,⟨Z480,Z1378,Z2294,Z3719⟩,⟨(R u7 Z694 7),(R u32 Z1590 32),(R u121 Z2532 121),Z3907⟩,⟨Z980,Z1883,(R u120 Z2839 120),Z3993⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4117,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u57 Z1231 57),Z2148,Z3498⟩,⟨Z540,(R (R (R Z1427 u76 76) u96 96) u124 124),Z2346,Z3786⟩,⟨(R u71 Z732 71),Z1687,Z2632,Z3930⟩,⟨Z1037,(R u6 Z1925 6),(R u121 Z2942 121),(R Z4016 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4043,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1079,(R u71 Z1997 71),Z3320⟩,⟨⟨(R u1 Z377 1),(R Z4159 u124 124),(R u1 Z377 1),(R u1 Z377 1)⟩,(R Z1295 u58 58),Z2214,Z3578⟩,⟨Z618,(R u32 Z1494 32),(R u112 Z2410 112),Z3863⟩,⟨(R u50 Z854 50),Z1777,(R Z2722 u61 61),Z3956⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4065,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1124 7),(R u57 Z2072 57),Z3378⟩,⟨Z437,Z1353,Z2243,Z3656⟩,⟨(R u70 Z661 70),(R u32 Z1544 32),Z2488,Z3886⟩,⟨Z926,(R Z1846 u116 116),(R (R Z2804 u114 114) u126 126),(R Z3979 u76 76)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z4088 u126 126),(R u70 Z273 70),(R u70 Z273 70)⟩,(R u32 Z1174 32),Z2118,Z3441⟩,⟨Z493,Z1384,(R Z2302 u61 61),Z3735⟩,⟨(R u7 Z703 7),(R (R u32 Z1612 32) u64 64),(R u50 Z2548 50),Z3912⟩,⟨(R Z999 u116 116),Z1890,(R u128 (R u120 Z2894 120) 128),Z3998⟩⟩,⟨⟨⟨(R u71 Z310 71),(R Z4122 u127 127),(R u71 Z310 71),(R u71 Z310 71)⟩,Z1237,Z2164,Z3524⟩,⟨Z551,(R Z1452 u61 61),(R u112 Z2356 112),Z3806⟩,⟨(R u32 Z751 32),(R u50 Z1707 50),(R (R Z2644 u116 116) u123 123),(R Z3936 u126 126)⟩,⟨Z1045,(R u70 Z1944 70),(R u121 Z2982 121),(R Z4021 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4029 u76 76) u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,Z1057,Z1958,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z315,(R Z4130 u126 126),Z315,Z315⟩,(R u121 Z1255 121),Z2169,Z3550⟩,⟨Z596,(R Z1480 u125 125),(R u112 Z2366 112),Z3833⟩,⟨(R u1 Z795 1),Z1730,(R u52 (R u50 Z2651 50) 52),Z3942⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4049,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u70 Z1095 70),(R u71 Z2004 71),Z3331⟩,⟨⟨(R u65 Z399 65),(R (R Z4167 u126 126) u127 127),(R u65 Z399 65),(R u65 Z399 65)⟩,Z1317,(R Z2222 u123 123),Z3596⟩,⟨(R Z628 u69 69),Z1512,Z2421,Z3874⟩,⟨Z872,Z1786,(R Z2751 u125 125),Z3961⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4072,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u71 Z1142 71),(R u57 Z2083 57),Z3386⟩,⟨Z454,(R Z1370 u123 123),(R u112 Z2260 112),Z3707⟩,⟨(R u70 Z676 70),Z1553,(R u57 Z2499 57),Z3900⟩,⟨Z937,(R Z1851 u116 116),Z2823,Z3984⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4107,(R u7 Z285 7),(R u7 Z285 7)⟩,(R Z1210 u96 96),Z2132,Z3465⟩,⟨Z516,(R u32 Z1392 32),(R Z2328 u125 125),Z3756⟩,⟨(R u71 Z717 71),(R u65 Z1670 65),(R u50 Z2560 50),Z3919⟩,⟨Z1004,(R Z1902 u69 69),(R u57 Z2926 57),(R Z4009 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4033,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u6 Z1067 6),(R u7 Z1973 7),Z3231⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z4137 u124 124),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u121 Z1261 121),Z2183,Z3566⟩,⟨(R Z605 u5 5),(R u32 Z1484 32),Z2396,Z3841⟩,⟨(R u1 Z811 1),Z1748,(R u52 (R u50 Z2662 50) 52),Z3946⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4054,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u70 Z1103 70),(R u120 (R u112 Z2045 112) 120),Z3339⟩,⟨Z417,Z1321,Z2227,Z3616⟩,⟨(R u6 Z642 6),Z1534,(R u128 (R u112 Z2469 112) 128),Z3879⟩,⟨(R Z894 u114 114),Z1798,(R u50 Z2760 50),Z3969⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4078,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u71 Z1152 71),(R u121 Z2100 121),Z3417⟩,⟨(R Z469 u76 76),(R Z1374 u123 123),Z2281,Z3715⟩,⟨Z686,(R (R Z1583 u96 96) u127 127),(R u121 Z2528 121),(R Z3904 u76 76)⟩,⟨Z957,(R Z1874 u5 5),(R u120 Z2835 120),Z3988⟩⟩,⟨⟨⟨(R u7 Z296 7),(R Z4112 u127 127),(R u7 Z296 7),(R u7 Z296 7)⟩,(R u57 Z1225 57),(R Z2141 u58 58),Z3472⟩,⟨Z528,Z1403,Z2336,Z3776⟩,⟨(R u71 Z727 71),(R u65 Z1681 65),(R u52 Z2601 52),Z3927⟩,⟨(R Z1025 u5 5),(R u6 Z1914 6),(R u121 Z2932 121),(R Z4013 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4038,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u6 Z1074 6),(R u7 Z1978 7),Z3317⟩,⟨⟨Z368,(R Z4155 u124 124),Z368,Z368⟩,(R Z1292 u58 58),(R Z2194 u59 59),Z3572⟩,⟨Z612,Z1490,(R Z2404 u48 48),Z3860⟩,⟨Z840,Z1769,Z2700,Z3950⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4061 u126 126),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1118 7),Z2064,Z3373⟩,⟨Z431,(R Z1346 u59 59),Z2237,Z3623⟩,⟨(R u6 Z651 6),(R u32 Z1540 32),(R u128 (R u112 Z2475 112) 128),Z3883⟩,⟨Z916,Z1829,(R u50 Z2771 50),(R Z3976 u126 126)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4084,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1158,(R u121 Z2107 121),Z3433⟩,⟨Z481,Z1379,(R Z2297 u61 61),Z3722⟩,⟨(R u7 Z695 7),(R u32 Z1601 32),(R u52 (R u50 Z2542 50) 52),Z3908⟩,⟨Z983,Z1884,Z2844,Z3994⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4118,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u57 Z1232 57),Z2152,Z3505⟩,⟨Z543,Z1428,Z2348,Z3793⟩,⟨Z735,Z1693,(R (R Z2641 u116 116) u123 123),(R Z3933 u124 124)⟩,⟨Z1039,(R u70 Z1938 70),(R u121 Z2943 121),(R Z4017 u76 76)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4045 u124 124),Z35,Z35⟩,(R u70 Z1086 70),(R u71 Z1999 71),Z3321⟩,⟨⟨(R u1 Z382 1),(R Z4160 u126 126),(R u1 Z382 1),(R u1 Z382 1)⟩,Z1306,(R Z2217 u123 123),Z3579⟩,⟨Z619,(R u32 Z1496 32),(R u112 Z2412 112),Z3864⟩,⟨(R u50 Z858 50),Z1778,(R Z2725 u61 61),Z3957⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4066,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1126 7),(R u57 Z2074 57),Z3380⟩,⟨Z440,Z1354,(R Z2245 u48 48),Z3663⟩,⟨(R u70 Z664 70),Z1547,(R u57 (R u50 Z2490 50) 57),Z3895⟩,⟨Z928,Z1847,Z2806,(R Z3980 u76 76)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z4089 u127 127),(R u70 Z277 70),(R u70 Z277 70)⟩,(R Z1186 u56 56),Z2121,Z3443⟩,⟨Z495,Z1385,(R Z2323 u125 125),Z3746⟩,⟨(R u7 Z704 7),(R (R u32 Z1613 32) u64 64),(R u50 Z2551 50),Z3915⟩,⟨(R Z1000 u116 116),Z1892,(R u128 (R u120 Z2899 120) 128),Z4003⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4123,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u121 Z1246 121),Z2165,Z3531⟩,⟨Z552,(R Z1453 u61 61),(R u112 Z2357 112),Z3818⟩,⟨(R Z761 u48 48),(R u50 Z1710 50),(R (R Z2645 u116 116) u123 123),(R Z3937 u127 127)⟩,⟨Z1048,(R u70 Z1949 70),(R (R (R Z2998 u114 114) u124 124) u126 126),(R Z4022 u76 76)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
