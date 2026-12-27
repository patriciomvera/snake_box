import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s2337057 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3293515) (lf 286725) (lf 286725)) (lf 1400875) (lf 9445602263833815416992) (lf 1925227)) (node (node (lf 1543675923) (lf 3473791) (lf 1543675923) (lf 1543675923)) (lf 62126769446959) (lf 12175256455500821782594) (lf 140203773452495)) (node (node (lf 120407194837147) (lf 100065759117336) (lf 120407194837147) (lf 120407194837147)) (lf 35737953542169) (lf 6107603027) (lf 140203773386943)) (node (node (lf 2886000675) (lf 139651399532616) (lf 2886000675) (lf 2886000675)) (lf 9298010295745849426076) (lf 1135028616763703500) (lf 3490077))) (node (node (node (lf 172037) (lf 3391845) (lf 172037) (lf 172037)) (lf 837765199746654370) (lf 5167980613) (lf 7584194667)) (node (node (lf 46732801155093) (lf 15704563818) (lf 46732801155093) (lf 46732801155093)) (lf 132504104607917) (lf 7315497035) (lf 141303419363561)) (node (node (lf 2214830101) (lf 128654135607336) (lf 2214830101) (lf 2214830101)) (lf 136901614297257) (lf 120960574849172) (lf 1157564759124410608)) (node (node (lf 95119098552483) (lf 136355146301546) (lf 95119098552483) (lf 95119098552483)) (lf 96111964126363120197550110) (lf 140202699612367) (lf 3457321))) (node (node (node (lf 40134926082057) (lf 3195245) (lf 40134926082057) (lf 40134926082057)) (lf 11879686309) (lf 113812943986883) (lf 1135037413930401964)) (node (node (lf 87421443301523) (lf 12885426183) (lf 87421443301523) (lf 87421443301523)) (lf 29140480991253) (lf 1695823) (lf 203416228479026)) (node (node (lf 2214846491) (lf 102266795671606) (lf 2214846491) (lf 2214846491)) (lf 11584825526706189451290) (lf 8120770585) (lf 3482023)) (node (lf 88858040197222780681601030) (lf 140200551833759) (lf 7315431461) (lf 3522869))) (node (node (node (lf 1302663) (lf 3539315) (lf 1302663) (lf 1302663)) (lf 7449468967) (lf 128107132035271) (lf 69826438291503)) (node (node (lf 720660063086346376) (lf 17046757502) (lf 720660063086346376) (lf 720660063086346376)) (lf 105015642742935) (lf 16040714443) (lf 17249050845)) (node (node (lf 12819095703) (lf 136351925076026) (lf 12819095703) (lf 12819095703)) (lf 35738221977629) (lf 122060556427418) (lf 3293455)) (node (lf 26940786663461) (lf 106115691421881) (lf 1071984270166769830) (lf 3350935)))) (node (node (node (node (lf 9518817198302440767492) (lf 3391829) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10994520702001000833058) (lf 5570601027) (lf 13355938164705535475754)) (node (node (lf 5570224147) (lf 11275378728) (lf 5570224147) (lf 5570224147)) (lf 62126769446953) (lf 120410282221763) (lf 8855513644349823500462)) (node (node (lf 102815008776339) (lf 116558433779736) (lf 102815008776339) (lf 102815008776339)) (lf 66524279119897) (lf 6107586579) (lf 1153061708313116862)) (node (node (lf 11476967587) (lf 131955623329876) (lf 11476967587) (lf 11476967587)) (lf 35738356244511) (lf 1135028616360984732) (lf 3391779))) (node (node (node (lf 1220741) (lf 3539301) (lf 1220741) (lf 1220741)) (lf 3288703019) (lf 112713432342723) (lf 7584194637)) (node (node (lf 99516071190675) (lf 2064389) (lf 99516071190675) (lf 99516071190675)) (lf 8855301943827497320592) (lf 100344827939109294114947140) (lf 132507057856689)) (node (node (lf 10805813403) (lf 139649252048936) (lf 10805813403) (lf 10805813403)) (lf 136901614280857) (lf 1622166) (lf 1157563659344281792)) (node (node (lf 774711505958748292) (lf 16913399920) (lf 774711505958748292) (lf 774711505958748292)) (lf 140200686117051) (lf 1144036915530023070) (lf 3244331))) (node (node (node (lf 7379382255801213173892) (lf 3309935) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 15906218149) (lf 127007486189767) (lf 69826572574827)) (node (node (lf 10671562903) (lf 14227767303) (lf 10671562903) (lf 10671562903)) (lf 11363464594523139899412) (lf 5302214727) (lf 2072789)) (node (node (lf 4228112411) (lf 126456051843126) (lf 4228112411) (lf 4228112411)) (lf 103916399583387) (lf 51133398278171) (lf 3178761)) (node (lf 127004935774371) (lf 9371810785588751483038) (lf 1603340847549022244) (lf 3473719))) (node (node (node (lf 1695903) (lf 3424633) (lf 1695903) (lf 1695903)) (lf 12819243183) (lf 128106595131529) (lf 132507192090831)) (node (node (lf 828750302635262088) (lf 12215001142) (lf 828750302635262088) (lf 828750302635262088)) (lf 855785096552431766) (lf 8781650092566125297862) (lf 16980484285)) (node (node (lf 1318945) (lf 116561118134336) (lf 1318945) (lf 1318945)) (lf 106115557187741) (lf 1810525) (lf 3195157)) (node (lf 10920724719606218129416) (lf 141300197744817) (lf 132506789404841) (lf 3522881)))) (node (node (node (node (lf 1204359) (lf 3391835) (lf 1204359) (lf 1204359)) (lf 129204361732267) (lf 97322144410151951708749891) (lf 131407411765419)) (node (node (lf 10134659219) (lf 12483338298) (lf 10134659219) (lf 10134659219)) (lf 97318524526761) (lf 129206509461699) (lf 1974385)) (node (node (lf 837756402579759250) (lf 16912678936) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524279021593) (lf 5704933397) (lf 141304359002305)) (node (node (lf 29139809902627) (lf 136354072559706) (lf 29139809902627) (lf 29139809902627)) (lf 69823350956087) (lf 6376087583) (lf 3178789))) (node (node (node (lf 188423) (lf 3457383) (lf 188423) (lf 188423)) (lf 4094042157) (lf 918844288368394372) (lf 132507057873101)) (node (node (lf 117108525703317) (lf 10200743943) (lf 117108525703317) (lf 117108525703317)) (lf 3557187619) (lf 15906480331) (lf 9445818464107210014896)) (node (node (lf 10805813397) (lf 109963242962996) (lf 10805813397) (lf 10805813397)) (lf 136901614182553) (lf 991317) (lf 3219847)) (node (node (lf 1368103) (lf 17047715966) (lf 1368103) (lf 1368103)) (lf 140200686117039) (lf 843875) (lf 3211569))) (node (node (node (lf 630813) (lf 3457393) (lf 630813) (lf 630813)) (lf 3288719403) (lf 15503777987) (lf 69826572574799)) (node (node (lf 12282159251) (lf 15704342535) (lf 12282159251) (lf 12282159251)) (lf 846777897163456660) (lf 7449731143) (lf 2039929)) (node (node (lf 6375858207) (lf 16912924726) (lf 6375858207) (lf 6375858207)) (lf 855787295844155546) (lf 12765570287955624935450) (lf 3244301)) (node (lf 100617059360931) (lf 35738356260913) (lf 1612349146651181094) (lf 3391803))) (node (node (node (lf 270353) (lf 3539321) (lf 270353) (lf 270353)) (lf 16040452267) (lf 1044949476249747592) (lf 132507192058031)) (node (node (lf 50029725442067) (lf 15704342545) (lf 50029725442067) (lf 50029725442067)) (lf 31339772813353) (lf 7583965261) (lf 210015244632158)) (node (node (lf 87045020344130017658339344) (lf 136352327729216) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 139100906021045) (lf 6241820749) (lf 3227927)) (node (lf 128104984289447) (lf 106115557105825) (lf 136905372803273) (lf 3227973)))) (node (node (node (node (lf 1597587) (lf 3408225) (lf 1597587) (lf 1597587)) (lf 102816082649251) (lf 111063963566275) (lf 1071986469458493610)) (node (node (lf 1220629) (lf 14228168788) (lf 1220629) (lf 1220629)) (lf 132503030849705) (lf 1053955576194228418) (lf 1657386792662171728)) (node (node (lf 2214830107) (lf 102265856147496) (lf 2214830107) (lf 2214830107)) (lf 106115288719529) (lf 14832804037) (lf 141304224751857)) (node (node (lf 3020234789) (lf 136354877866086) (lf 3020234789) (lf 3020234789)) (lf 69823216705583) (lf 69825364451359) (lf 3227943))) (node (node (node (lf 1237127) (lf 3441003) (lf 1237127) (lf 1237127)) (lf 11879686315) (lf 1630279) (lf 139104396091597)) (node (node (lf 7822230220957885309060) (lf 12080701492) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 92484965266054652776169490) (lf 14832738501) (lf 9445818463007429755056)) (node (node (lf 14832345237) (lf 131953475846196) (lf 14832345237) (lf 14832345237)) (lf 34638710399019) (lf 8120868889) (lf 3326211)) (node (lf 56628003282983) (lf 140200551866551) (lf 7181492323) (lf 3375413))) (node (node (node (lf 1679517) (lf 3391859) (lf 1679517) (lf 1679517)) (lf 3154468903) (lf 44535120437257) (lf 61030076833839)) (node (node (lf 88520954929301) (lf 16643981319) (lf 88520954929301) (lf 88520954929301)) (lf 11437260579666835947542) (lf 14966989007) (lf 16712016057)) (node (node (lf 14966595743) (lf 116560715481146) (lf 14966595743) (lf 14966595743)) (lf 35738222026805) (lf 122610379350171) (lf 3162383)) (node (lf 6715398561535624495238) (lf 11806208975238779568176) (lf 131407143297191) (lf 3178813))) (node (node (node (lf 1319057) (lf 3359103) (lf 1319057) (lf 1319057)) (lf 8781505959783715651750) (lf 58829979623499) (lf 131407411994831)) (node (node (lf 10404224882845128286226) (lf 2064401) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 66524816023607) (lf 132505178579145) (lf 1720444884026638398)) (node (node (lf 864779649745649808) (lf 128656283091016) (lf 864779649745649808) (lf 864779649745649808)) (lf 106115557138589) (lf 121510733455517) (lf 3244315)) (node (lf 8560118009301034123428) (lf 9445602264933595545776) (lf 1117024664621465800) (lf 3342663))))) (node (node (node (node (node (lf 286739) (lf 3342667) (lf 286739) (lf 286739)) (lf 58827831877675) (lf 1597507) (lf 61030211084331)) (node (node (lf 1812111379) (lf 3506559) (lf 1812111379) (lf 1812111379)) (lf 35737416605737) (lf 12175328513094859710530) (lf 140203773452463)) (node (node (lf 102814874558611) (lf 102264782405656) (lf 102814874558611) (lf 102814874558611)) (lf 66524816023605) (lf 5704933443) (lf 140754603065566)) (node (node (lf 3422871587) (lf 119860995244116) (lf 3422871587) (lf 3422871587)) (lf 9298023808193998979228) (lf 995415378645057692) (lf 3178785))) (node (node (node (lf 303109) (lf 3424613) (lf 303109) (lf 303109)) (lf 1053937981860438178) (lf 5704851525) (lf 62129722712109)) (node (node (lf 46732801187861) (lf 16107217008) (lf 46732801187861) (lf 46732801187861)) (lf 132504104607913) (lf 6241755205) (lf 132507192074417)) (node (node (lf 4093911069) (lf 131952670539816) (lf 4093911069) (lf 4093911069)) (lf 136901614297241) (lf 14966907031) (lf 1157564759124410560)) (node (node (lf 99517145063587) (lf 16913350762) (lf 99517145063587) (lf 99517145063587)) (lf 106115691405495) (lf 140202699612319) (lf 3522857))) (node (node (node (lf 79791760533807327459983364) (lf 3309933) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 12685025453) (lf 13490512067) (lf 1135039063399170220)) (node (node (lf 100615582834835) (lf 12886007872) (lf 100615582834835) (lf 100615582834835)) (lf 11363464596172608782372) (lf 5436465227) (lf 2072825)) (node (node (lf 4228128799) (lf 105565330604086) (lf 4228128799) (lf 4228128799)) (lf 11584834533905444192282) (lf 1794139) (lf 3514795)) (node (lf 88859811084653856798556166) (lf 7084410014100092207262) (lf 195720318304324) (lf 3359031))) (node (node (node (lf 1433735) (lf 3252619) (lf 1433735) (lf 1433735)) (lf 7449600047) (lf 114912455614601) (lf 110620845065368920025317422)) (node (node (lf 828750302635278484) (lf 11274616849) (lf 828750302635278484) (lf 828750302635278484)) (lf 104465954168998) (lf 14966972615) (lf 17249050813)) (node (node (lf 14966579351) (lf 16912957498) (lf 14966579351) (lf 14966579351)) (lf 11658630518499585654812) (lf 999920078253801626) (lf 3326223)) (node (lf 31338833174565) (lf 141300197744829) (lf 130857387475110) (lf 3375425)))) (node (node (node (node (lf 1204357) (lf 3424597) (lf 1204357) (lf 1204357)) (lf 10994736874783114616866) (lf 5033746499) (lf 13355938164155175485482)) (node (node (lf 3422773267) (lf 12080021509) (lf 3422773267) (lf 3422773267)) (lf 91880723694654925561987088) (lf 129206375243971) (lf 9372026984762365821102)) (node (node (lf 120407194820755) (lf 126454038577176) (lf 120407194820755) (lf 120407194820755)) (lf 35737953443865) (lf 12470404363979179180050) (lf 140203706269886)) (node (node (lf 11476983971) (lf 136353669906516) (lf 11476983971) (lf 11476983971)) (lf 69823350956091) (lf 1826911) (lf 3424547))) (node (node (node (lf 1351813) (lf 3359079) (lf 1351813) (lf 1351813)) (lf 3020251173) (lf 117111478853827) (lf 7584194605)) (node (node (lf 117108257235091) (lf 2064517) (lf 117108257235091) (lf 117108257235091)) (lf 8855301943827497287824) (lf 14027432139) (lf 141303419347153)) (node (node (lf 10537361557) (lf 100067638165556) (lf 10537361557) (lf 10537361557)) (lf 106115288604825) (lf 14899789974) (lf 3162371)) (node (node (lf 810740302977712260) (lf 139654083887216) (lf 810740302977712260) (lf 810740302977712260)) (lf 106115691372719) (lf 778273) (lf 3260715))) (node (node (node (lf 7379454313395251101828) (lf 3375473) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 15906349229) (lf 15503794375) (lf 69826572574823)) (node (node (lf 12282175639) (lf 14228185172) (lf 12282175639) (lf 12282175639)) (lf 11363464596172608667668) (lf 6375989323) (lf 2072757)) (node (node (lf 6375596059) (lf 128655075131446) (lf 6375596059) (lf 6375596059)) (lf 105015911211163) (lf 12765570287955625001034) (lf 3227913)) (node (lf 100617059377319) (lf 9371810785588483047582) (lf 195720318058532) (lf 3522871))) (node (node (node (lf 1695919) (lf 3449251) (lf 1695919) (lf 1695919)) (lf 16040468655) (lf 1044949476249747652) (lf 132507192090799)) (node (node (lf 1269787) (lf 14227767313) (lf 1269787) (lf 1269787)) (lf 104465886920854) (lf 1712209) (lf 1153060608667254972)) (node (node (lf 4362346527) (lf 126456722931776) (lf 4362346527) (lf 4362346527)) (lf 139101174472891) (lf 6241869909) (lf 3227925)) (node (lf 97318121824421) (lf 141300197744801) (lf 136904835915977) (lf 3547567)))) (node (node (node (node (lf 1335431) (lf 3440987) (lf 1335431) (lf 1335431)) (lf 102815948431523) (lf 13356277955) (lf 130857723322570)) (node (node (lf 10403094675) (lf 12885991488) (lf 10403094675) (lf 10403094675)) (lf 106114751783085) (lf 129207314800843) (lf 62129856946225)) (node (node (lf 981871590655615122) (lf 139648178307096) (lf 981871590655615122) (lf 981871590655615122)) (lf 94300641436780481776779288) (lf 46734814781461) (lf 141304358969585)) (node (node (lf 2751766563) (lf 16913219674) (lf 2751766563) (lf 2751766563)) (lf 69823350956079) (lf 8523604047) (lf 3195173))) (node (node (node (lf 319495) (lf 3539303) (lf 319495) (lf 319495)) (lf 7315267629) (lf 954873085387358340) (lf 132507057873069)) (node (node (lf 117110136316053) (lf 11274616839) (lf 117110136316053) (lf 117110136316053)) (lf 3557187603) (lf 14027432133) (lf 8892402629997261095088)) (node (node (lf 12684894365) (lf 116560312827956) (lf 12684894365) (lf 12684894365)) (lf 9150449853405433594024) (lf 696345) (lf 3227907)) (node (lf 30239321546787) (lf 140200686117023) (lf 876643) (lf 3244337))) (node (node (node (lf 630829) (lf 3482023) (lf 630829) (lf 630829)) (lf 3288719399) (lf 15503843527) (lf 69826572574767)) (node (node (lf 12282224791) (lf 15704580202) (lf 12282224791) (lf 12282224791)) (lf 1499191) (lf 7449862223) (lf 25233924152)) (node (node (lf 10805829787) (lf 139650191573046) (lf 10805829787) (lf 10805829787)) (lf 103366643761306) (lf 12765561280206010400794) (lf 3260685)) (node (lf 127005338427555) (lf 35738356228145) (lf 1612345298024710182) (lf 3440955))) (node (node (node (lf 401425) (lf 3187075) (lf 401425) (lf 401425)) (lf 12819226791) (lf 1044949476249731208) (lf 140203907735759)) (node (node (lf 50031738724379) (lf 16107044881) (lf 50031738724379) (lf 50031738724379)) (lf 31339772813337) (lf 7583965257) (lf 210015244632126)) (node (node (lf 106113677910169) (lf 16913006656) (lf 106113677910169) (lf 106113677910169)) (lf 139100906021037) (lf 6241820701) (lf 3277079)) (node (lf 128105521160359) (lf 141300197728417) (lf 136905372803241) (lf 3342661)))) (node (node (node (node (lf 1597603) (lf 3490145) (lf 1597603) (lf 1597603)) (lf 129204361715875) (lf 1613893) (lf 129758144315562)) (node (node (lf 29138736029715) (lf 15435874309) (lf 29138736029715) (lf 29138736029715)) (lf 132504104607919) (lf 1679437) (lf 1657386792662171696)) (node (node (lf 1946378261) (lf 105564391079976) (lf 1946378261) (lf 1946378261)) (lf 106115288719513) (lf 121510330671253) (lf 141304224751809)) (node (node (lf 3557105701) (lf 16913317990) (lf 3557105701) (lf 3557105701)) (lf 69823216705567) (lf 14967070927) (lf 3309863))) (node (node (node (lf 1368199) (lf 3457387) (lf 1368199) (lf 1368199)) (lf 11611234469) (lf 56629748359235) (lf 139104396091565)) (node (node (lf 1237015) (lf 12214255623) (lf 1237015) (lf 1237015)) (lf 1482805) (lf 15906480325) (lf 811091)) (node (node (lf 14832607389) (lf 136351522422836) (lf 14832607389) (lf 14832607389)) (lf 34638710399003) (lf 991305) (lf 3350935)) (node (lf 56628540153895) (lf 140200551866543) (lf 6913024067) (lf 3391797))) (node (node (node (lf 1679533) (lf 3424627) (lf 1679533) (lf 1679533)) (lf 4228243499) (lf 12101424440460528091144) (lf 69826438324303)) (node (node (lf 101715094462613) (lf 16644104312) (lf 101715094462613) (lf 101715094462613)) (lf 11437233557518980268054) (lf 16040730831) (lf 141303956185273)) (node (node (lf 10671579287) (lf 126456320278586) (lf 10671579287) (lf 10671579287)) (lf 33539064504365) (lf 121510733373595) (lf 3211535)) (node (lf 8486285992611741450374) (lf 11806208975238779568160) (lf 130857454854342) (lf 3277117))) (node (node (node (lf 1450129) (lf 3383707) (lf 1450129) (lf 1450129)) (lf 1450033) (lf 58829174300739) (lf 131407411994799)) (node (node (lf 10404368998033204142098) (lf 2064529) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 66524279136297) (lf 941365585509941392) (lf 141304358887647)) (node (node (lf 864779649745617040) (lf 131954818023496) (lf 864779649745617040) (lf 864779649745617040)) (lf 139101174472877) (lf 139103053766861) (lf 3277083)) (node (lf 8560118005452542083208) (lf 9445602264933595545760) (lf 1117024664621465768) (lf 3457353))))) (node (node (node (node (node (lf 548883) (lf 3440973) (lf 548883) (lf 548883)) (lf 58827831894059) (lf 4765294659) (lf 61030076801067)) (node (node (lf 5570207763) (lf 3539327) (lf 5570207763) (lf 5570207763)) (lf 62125695672361) (lf 120410416455883) (lf 9372026984762366017742)) (node (node (lf 120407060603027) (lf 105563317338136) (lf 120407060603027) (lf 120407060603027)) (lf 31339638497305) (lf 5704933395) (lf 140754603065534)) (node (node (lf 87650737709102135901454371) (lf 126458065109076) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1564735) (lf 1135028616763703452) (lf 3211553))) (node (node (node (lf 565253) (lf 3457381) (lf 565253) (lf 565253)) (lf 1053944578930204834) (lf 5704884293) (lf 7315742797)) (node (node (lf 83418980732527781374738436) (lf 16643981317) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 7084346957107568115856) (lf 7315497029) (lf 141303419363537)) (node (node (lf 4093878293) (lf 136350717116456) (lf 4093878293) (lf 4093878293)) (lf 106115288703129) (lf 1818822) (lf 1157564759124345024)) (node (node (lf 99517413531813) (lf 139653681234026) (lf 99517413531813) (lf 99517413531813)) (lf 106115691405487) (lf 17114587343) (lf 3162411))) (node (node (node (lf 110512261243017) (lf 3342701) (lf 110512261243017) (lf 110512261243017)) (lf 15906250925) (lf 127007083520195) (lf 1957999)) (node (node (lf 10268893331) (lf 13422362631) (lf 10268893331) (lf 10268893331)) (lf 11363464596172608782356) (lf 5436465223) (lf 2040021)) (node (node (lf 6375612447) (lf 109963377180726) (lf 6375612447) (lf 6375612447)) (lf 105016045559979) (lf 52233044189267) (lf 3547567)) (node (lf 96218610196643) (lf 9371810785588751548590) (lf 195720318304292) (lf 3408183))) (node (node (node (lf 1695879) (lf 3375481) (lf 1695879) (lf 1695879)) (lf 11879702699) (lf 128106595147913) (lf 132507192090855)) (node (node (lf 828746454143238280) (lf 12080021521) (lf 828746454143238280) (lf 828746454143238280)) (lf 104465954168982) (lf 16040714439) (lf 141304224653533)) (node (node (lf 14966841503) (lf 139650460008506) (lf 14966841503) (lf 14966841503)) (lf 106115557187765) (lf 120960977551514) (lf 3522835)) (node (lf 10920724719606218145828) (lf 106115691389105) (lf 136905372803303) (lf 3408193)))) (node (node (node (node (lf 1335429) (lf 3490133) (lf 1335429) (lf 1335429)) (lf 10994736881380318609451) (lf 5570617411) (lf 131407546245323)) (node (node (lf 5570256915) (lf 12080685108) (lf 5570256915) (lf 5570256915)) (lf 91882494582086001678942224) (lf 129207314784459) (lf 9372026984762097385646)) (node (node (lf 120409073901723) (lf 131951596797976) (lf 120409073901723) (lf 120409073901723)) (lf 66524816023593) (lf 1744981) (lf 141304359002361)) (node (node (lf 93469629776035) (lf 16913170516) (lf 93469629776035) (lf 93469629776035)) (lf 35738356211759) (lf 6376087631) (lf 3457315))) (node (node (node (lf 1613957) (lf 3408231) (lf 1613957) (lf 1613957)) (lf 4094009387) (lf 117111747289283) (lf 13429734148749316948012)) (node (node (lf 99516339626131) (lf 17046741118) (lf 99516339626131) (lf 99516339626131)) (lf 3691421747) (lf 13758980293) (lf 141303419314353)) (node (node (lf 12684861595) (lf 102266661453876) (lf 12684861595) (lf 12684861595)) (lf 136902151184553) (lf 14899789974) (lf 3187075)) (node (node (lf 810742502000967812) (lf 16913465464) (lf 810742502000967812) (lf 810742502000967812)) (lf 106115691372703) (lf 6376005665) (lf 3309867))) (node (node (node (lf 368645) (lf 3408241) (lf 368645) (lf 368645)) (lf 8707709976289488486564) (lf 13893165251) (lf 62129856897103)) (node (node (lf 100615985488019) (lf 15435874311) (lf 100615985488019) (lf 100615985488019)) (lf 12685090997) (lf 7449731147) (lf 1745077)) (node (node (lf 4228112407) (lf 131953610063926) (lf 4228112407) (lf 4228112407)) (lf 104466222637226) (lf 104575551798932480008470554) (lf 3178765)) (node (lf 127005338443943) (lf 9371806279240076607646) (lf 1892455) (lf 3211577))) (node (node (node (lf 927837191354318982) (lf 3473785) (lf 927837191354318982) (lf 927837191354318982)) (lf 11745452199) (lf 936859236700815496) (lf 140203907735783)) (node (node (lf 32437673631771) (lf 14228267092) (lf 32437673631771) (lf 32437673631771)) (lf 1515577) (lf 7583965263) (lf 2089087)) (node (node (lf 4362346525) (lf 128655746220096) (lf 4362346525) (lf 4362346525)) (lf 103916399665325) (lf 6241869901) (lf 3277077)) (node (lf 101716168335525) (lf 106115557171377) (lf 136904835915945) (lf 3490115)))) (node (node (node (node (lf 1597575) (lf 3490139) (lf 1597575) (lf 1597575)) (lf 129204227498147) (lf 13624713411) (lf 130857723322538)) (node (node (lf 10403111059) (lf 13422862408) (lf 10403111059) (lf 10403111059)) (lf 132503030849709) (lf 129207314768067) (lf 62129856716849)) (node (node (lf 981886983952629915) (lf 98967321215016) (lf 981886983952629915) (lf 981886983952629915)) (lf 106115288719541) (lf 5704818709) (lf 141304358969537)) (node (node (lf 3557072931) (lf 128658296356966) (lf 3557072931) (lf 3557072931)) (lf 69823350956063) (lf 8523603999) (lf 3227941))) (node (node (node (lf 581639) (lf 3359083) (lf 581639) (lf 581639)) (lf 4094009381) (lf 954875284410613892) (lf 139104127639757)) (node (node (lf 6641530511650192507012) (lf 11275395112) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3959873587) (lf 14832771277) (lf 9445818464107209818288)) (node (node (lf 14832378013) (lf 126455917625396) (lf 14832378013) (lf 14832378013)) (lf 9150449853405299277976) (lf 8120868937) (lf 3260675)) (node (lf 56627600613411) (lf 105015911309487) (lf 811075) (lf 3309873))) (node (node (node (lf 9887797121271134814212) (lf 3539313) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 4228259887) (lf 8486430125394151096454) (lf 69826438324327)) (node (node (lf 6715326495144419672198) (lf 16107044871) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 31339772698647) (lf 14027448523) (lf 17249018089)) (node (node (lf 10805829783) (lf 105565599039546) (lf 10805829783) (lf 10805829783)) (lf 104466155389082) (lf 12765570287405265141786) (lf 3293453)) (node (lf 127005875298467) (lf 35738356162593) (lf 131407277777095) (lf 3473723))) (node (node (node (lf 663569) (lf 3219847) (lf 663569) (lf 663569)) (lf 16040452263) (lf 1663051) (lf 140203907735727)) (node (node (lf 50031738740763) (lf 16643981329) (lf 50031738740763) (lf 50031738740763)) (lf 66524279136309) (lf 114912858317001) (lf 210015244501054)) (node (node (lf 106113677893785) (lf 139650862661696) (lf 106113677893785) (lf 106113677893785)) (lf 139100906021021) (lf 121510733455565) (lf 3162395)) (node (lf 128105521160357) (lf 141300197630113) (lf 132506789159081) (lf 3211591)))) (node (node (node (node (lf 873787397950718084) (lf 3514795) (lf 873787397950718084) (lf 873787397950718084)) (lf 129205167055019) (lf 5167947843) (lf 130857655943338)) (node (node (lf 46732801122323) (lf 15436128358) (lf 46732801122323) (lf 46732801122323)) (lf 106114751766697) (lf 5436448843) (lf 1657386792661942320)) (node (node (lf 4093878299) (lf 116559507521576) (lf 4093878299) (lf 4093878299)) (lf 136902151184567) (lf 14832803989) (lf 141304224686273)) (node (node (lf 3557138469) (lf 139653412798566) (lf 3557138469) (lf 3557138469)) (lf 69823216672815) (lf 17114587355) (lf 3408169))) (node (node (node (lf 1630343) (lf 3539307) (lf 1630343) (lf 1630343)) (lf 12684992683) (lf 56630151028807) (lf 1135039063399416012)) (node (node (lf 30238650327059) (lf 12214919222) (lf 30238650327059) (lf 30238650327059)) (lf 31339638579221) (lf 15906611405) (lf 811059)) (node (node (lf 8117414157133615939732) (lf 16912908340) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 11584834534455804051498) (lf 598041) (lf 3416479)) (node (lf 56628540137507) (lf 140200551866527) (lf 6913024035) (lf 3424565))) (node (node (node (lf 918828892453732484) (lf 3473779) (lf 918828892453732484) (lf 918828892453732484)) (lf 7449468971) (lf 128106595147973) (lf 69826438324271)) (node (node (lf 101715631349911) (lf 2064391) (lf 101715631349911) (lf 101715631349911)) (lf 11437260579116744491030) (lf 13893198023) (lf 140754200363192)) (node (node (lf 12819095707) (lf 128655343566906) (lf 12819095707) (lf 12819095707)) (lf 33539064504349) (lf 122610245001371) (lf 3244303)) (node (lf 8486322024707295297670) (lf 11806208975238511067168) (lf 130857454854310) (lf 3277119))) (node (node (node (lf 1712273) (lf 3408255) (lf 1712273) (lf 1712273)) (lf 35737416622121) (lf 58829979639883) (lf 140203773485263)) (node (node (lf 10404369013426501148690) (lf 92369177608216) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 66524279136281) (lf 1080978823360118928) (lf 141304358887615)) (node (node (lf 2617548835) (lf 136352864600136) (lf 2617548835) (lf 2617548835)) (lf 139101174472861) (lf 139103053766813) (lf 3375389)) (node (lf 8560118009301034123400) (lf 9445602264933595480224) (lf 1117020816129196200) (lf 3195211))))) (node (node (node (node (node (lf 548899) (lf 3277139) (lf 548899) (lf 548899)) (lf 58827831861283) (lf 5033730115) (lf 13355938164705535475786)) (node (node (lf 1812127763) (lf 11274616837) (lf 1812127763) (lf 1812127763)) (lf 62126769446957) (lf 129206509478091) (lf 9372026984762366017710)) (node (node (lf 120409073885339) (lf 109961363914776) (lf 120409073885339) (lf 120409073885339)) (lf 66524279119913) (lf 6107586627) (lf 140754602934462)) (node (node (lf 11208532131) (lf 128657088397396) (lf 11208532131) (lf 11208532131)) (lf 35738356244535) (lf 1135028616763637916) (lf 3359011))) (node (node (node (lf 1122437) (lf 3506533) (lf 1122437) (lf 1122437)) (lf 1417261) (lf 97926090784102505085681668) (lf 7315742765)) (node (node (lf 86321931657363) (lf 16644087928) (lf 86321931657363) (lf 86321931657363)) (lf 8855234388183685070992) (lf 7315628109) (lf 141303419347177)) (node (node (lf 85837127663781805736280084) (lf 16912810024) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 136902151184565) (lf 1818774) (lf 1157564758855909568)) (node (node (lf 6641602578041397330052) (lf 136355548954736) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 106115691405471) (lf 17114587295) (lf 3195179))) (node (node (node (lf 6198790635083801870468) (lf 3285391) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 12684992677) (lf 13893181639) (lf 62129856929895)) (node (node (lf 100615985504407) (lf 13422878792) (lf 100615985504407) (lf 100615985504407)) (lf 11363446580124630417428) (lf 6376005711) (lf 2039989)) (node (node (lf 2080595991) (lf 116560447045686) (lf 2080595991) (lf 2080595991)) (lf 105016045559963) (lf 51133398278219) (lf 3383707)) (node (lf 100616656707747) (lf 9371810785588751548574) (lf 195719646969892) (lf 3424567))) (node (node (node (lf 1433759) (lf 3408249) (lf 1433759) (lf 1433759)) (lf 11879702695) (lf 128107132035269) (lf 140203907735787)) (node (node (lf 828750302635278472) (lf 12080783412) (lf 828750302635278472) (lf 828750302635278472)) (lf 101167352037526) (lf 16040845519) (lf 16980484317)) (node (node (lf 8191210140627843104918) (lf 109964048269376) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115557187757) (lf 122060489179290) (lf 3178773)) (node (lf 10920724715757726105608) (lf 141300197744825) (lf 132506789404873) (lf 3440961)))) (node (node (node (node (lf 1597573) (lf 3359067) (lf 1597573) (lf 1597573)) (lf 102816082665643) (lf 6644392003) (lf 130307900137643)) (node (node (lf 82814444134824463330082835) (lf 12214902838) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 91882494649641645491191824) (lf 120410416439491) (lf 9372022478413690945710)) (node (node (lf 120409073868947) (lf 136349643374616) (lf 120409073868947) (lf 120409073868947)) (lf 66524816023577) (lf 5704933445) (lf 141304359002353)) (node (node (lf 1351717) (lf 139652204838996) (lf 1351717) (lf 1351717)) (lf 35738356211743) (lf 8523604059) (lf 3522851))) (node (node (node (lf 73735) (lf 3424615) (lf 73735) (lf 73735)) (lf 3288703013) (lf 117111747322053) (lf 139104396091627)) (node (node (lf 99516339658901) (lf 139271) (lf 99516339658901) (lf 99516339658901)) (lf 3959857203) (lf 14832738507) (lf 9445818464107210014928)) (node (node (lf 14832345243) (lf 105565196386356) (lf 14832345243) (lf 14832345243)) (lf 136902151184537) (lf 696393) (lf 3195139)) (node (node (lf 810742502202318980) (lf 139654620758136) (lf 810742502202318980) (lf 810742502202318980)) (lf 140200686117047) (lf 1585318752055590944) (lf 3178801))) (node (node (node (lf 368669) (lf 3441009) (lf 368669) (lf 368669)) (lf 1433647) (lf 127007486173379) (lf 62129856897071)) (node (node (lf 10671546515) (lf 15436144742) (lf 10671546515) (lf 10671546515)) (lf 12685058213) (lf 6375989319) (lf 138555109834932)) (node (node (lf 6375596055) (lf 136351656640566) (lf 6375596055) (lf 6375596055)) (lf 104466222637210) (lf 12765570287955625000986) (lf 3195149)) (node (lf 127005875314855) (lf 1581121) (lf 1612349146651181126) (lf 3359035))) (node (node (node (lf 139273) (lf 3506553) (lf 139273) (lf 139273)) (lf 12819226795) (lf 1044945627757707400) (lf 132507192058063)) (node (node (lf 32437539397651) (lf 15435874321) (lf 32437539397651) (lf 32437539397651)) (lf 35737953558581) (lf 5436448841) (lf 69826438225983)) (node (node (lf 4362346521) (lf 131954281152576) (lf 4362346521) (lf 4362346521)) (lf 103916399665309) (lf 6241869853) (lf 3211543)) (node (lf 128104447402149) (lf 141300197728441) (lf 128108608430249) (lf 3178821)))) (node (node (node (node (lf 1335443) (lf 3318163) (lf 1335443) (lf 1335443)) (lf 129205167038635) (lf 13624729795) (lf 1071986469458493610)) (node (node (lf 84672462880915) (lf 14227767301) (lf 84672462880915) (lf 84672462880915)) (lf 106114751783081) (lf 981897982156300482) (lf 62129722499121)) (node (node (lf 1286173) (lf 100066832859176) (lf 1286173) (lf 1286173)) (lf 101717107974297) (lf 12544200348022960848916) (lf 141304358904001)) (node (node (lf 29140078370853) (lf 131956831289446) (lf 29140078370853) (lf 29140078370853)) (lf 69823216705591) (lf 69825364451407) (lf 3211559))) (node (node (node (lf 1122439) (lf 3391851) (lf 1122439) (lf 1122439)) (lf 7315365933) (lf 954875284611965060) (lf 139104127639725)) (node (node (lf 7822230220957683957892) (lf 12080021511) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3691405331) (lf 15906513101) (lf 9445818464106941382832)) (node (node (lf 12684861589) (lf 128654940913716) (lf 12684861589) (lf 12684861589)) (lf 1531963) (lf 5704851481) (lf 3293443)) (node (lf 30239724216359) (lf 105015911309471) (lf 811043) (lf 3195187))) (node (node (node (lf 1417373) (lf 3359091) (lf 1417373) (lf 1417373)) (lf 7449485359) (lf 1646665) (lf 61030076833871)) (node (node (lf 1253401) (lf 16107233392) (lf 1253401) (lf 1253401)) (lf 11437260579666835947558) (lf 14027448519) (lf 17249018041)) (node (node (lf 12819112095) (lf 109963645616186) (lf 12819112095) (lf 12819112095)) (lf 1548349) (lf 122610379350219) (lf 3326221)) (node (lf 127005875364007) (lf 35738221944865) (lf 128108608413863) (lf 3522875))) (node (node (node (lf 1187977) (lf 3416479) (lf 1187977) (lf 1187977)) (lf 16040583343) (lf 50032947060803) (lf 140203773485287)) (node (node (lf 50031738707987) (lf 16644186232) (lf 50031738707987) (lf 50031738707987)) (lf 35737953558569) (lf 132505178595529) (lf 1720444884026638398)) (node (node (lf 725166411895472272) (lf 116561655005256) (lf 725166411895472272) (lf 725166411895472272)) (lf 106115557138605) (lf 139103053766869) (lf 3195163)) (node (lf 6789194545579406164104) (lf 7121298999747529801888) (lf 136904835670185) (lf 3227975)))) (node (node (node (node (lf 73733) (lf 3375461) (lf 73733) (lf 73733)) (lf 129205167022243) (lf 5704818755) (lf 1941613)) (node (node (lf 29139004497941) (lf 15704342533) (lf 29139004497941) (lf 29139004497941)) (lf 132503030833321) (lf 5167996997) (lf 1657386792527724592)) (node (node (lf 6241361947) (lf 126455112319016) (lf 6241361947) (lf 6241361947)) (lf 101717107875993) (lf 14295802005) (lf 141303956250817)) (node (node (lf 88253503491431971867082756) (lf 131957099724906) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 69823216672799) (lf 14967070879) (lf 3424553))) (node (node (node (lf 1122313) (lf 3178861) (lf 1122313) (lf 1122313)) (lf 15906218155) (lf 12027628456416746422278) (lf 1135039063399415980)) (node (node (lf 10256524826167014998022) (lf 12483354682) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 33538661834773) (lf 8707854109071898132676) (lf 679987)) (node (node (lf 1302559) (lf 139650057355316) (lf 1302559) (lf 1302559)) (lf 11584834534455804051482) (lf 991257) (lf 3449251)) (node (lf 56628540203047) (lf 140200551833775) (lf 7181459523) (lf 3473717))) (node (node (node (lf 9961593105864873607174) (lf 3506547) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 4228243495) (lf 110514274869385) (lf 69826438291535)) (node (node (lf 6789122479188201341064) (lf 2064519) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 105015777091735) (lf 14966972619) (lf 17249050861)) (node (node (lf 14966579355) (lf 131953878499386) (lf 14966579355) (lf 14966579355)) (lf 35738221977645) (lf 122060556427466) (lf 3260687)) (node (lf 1384489) (lf 11806208974138999439392) (lf 127558852591782) (lf 3309887))) (node (node (node (lf 1204243) (lf 3441023) (lf 1204243) (lf 1204243)) (lf 62125695688745) (lf 58829979607107) (lf 140203773485231)) (node (node (lf 102815008792731) (lf 98966247473176) (lf 102815008792731) (lf 102815008792731)) (lf 35737953542185) (lf 1080978823360086160) (lf 141304358756543)) (node (node (lf 2885984291) (lf 16913072200) (lf 2885984291) (lf 2885984291)) (lf 7084401006900703232156) (lf 139103053717709) (lf 3391773)) (node (lf 8560118009301034107016) (lf 9445602264933327044768) (lf 1117024664621220008) (lf 3244363))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x26ce17a82f9125d 0x26cc4a183031255 0x26de1818942936b 0x184a4dcc0cb0a51) (w 0x21ec43249bb882a 0xbe436086d310ae 0x26fe3ad805e937b 0x17c39788750eb5)) (q (w 0x6f40df89c18012 0x271624784189387 0x112c29244418882 0x27261cb86f2938f) (w 0x157a4e5c365069d 0x273e24989cd8b42 0x274631b863500b9 0x21944e9c87b0f85))) (q (q (w 0x1cac439874c93ab 0x276600489d780aa 0x224edc4950c35 0x1cb404e872b8e56) (w 0x277e32385d093bb 0x1543a7c7310e9d 0x6324f1c75b13c3 0x9cc0c649e5831e)) (q (w 0x92c258805c93cf 0x27424f4c6150c3a 0x15ec02e49eb86ea 0x240ce89d693db) (w 0x27be0dd82d693af 0xd3a412c7411049 0x43c2b049f1874e 0xef42d3870a93e7)))) (q (q (q (w 0x27de429883093eb 0x21dc43349f98f92 0x1c0a4fec82113f7 0x280633989ff8e1e) (w 0x280e1de83bb00d9 0x1592502c20f06a1 0x16cc3054a078962 0x282e38987029413)) (q (w 0x20d2506c27700d9 0x199430e483590f6 0x2846337806c941f 0x284e2d986210c11) (w 0x1b250ac21f0c39 0x283250bc68309ca 0x9441044a0d89ca 0x1cbc2da80089433))) (q (q (w 0x16c42e247318e62 0x287643d882a9437 0x6ec16385d30f72 0x1eaa50fc2ad05e2) (w 0x28863bd87ab908e 0x225a511c5eb0bbd 0x27ec3dd4a258a02 0x1fde43187f693f7)) (q (w 0x21fa513c44b0bbd 0x10e42944a2990d6 0x28b622585289457 0x28be0118021058d) (w 0x1d1c3e74a31855e 0x1e62519c33d0f9f 0x16c42e3479990c6 0x219c39e8821146b))))) (q (q (q (q (w 0x28e62ce852c946f 0x28ee434886b109d 0x21e251eca1d10c9 0x29064328a3f90f6) (w 0x2022521c8250f7d 0x1d0c406480990ee 0x21dc3dd82c68e87 0xdec02e480d90ce)) (q (w 0x1f063a287c0948b 0xb92523c4950acd 0x163c37a4a49862a 0x293639e882c9497) (w 0x159a527c9d30f71 0x215a528c59b0926 0x294e36087b910f6 0x17423a0c7410f41))) (q (q (w 0x1a6a3d0c86d13ee 0x295643c87471096 0x1bd252bc2a307fd 0x29663dc874710f2) (w 0x1dda52dc36b069d 0x3ec3ad877790ea 0x134c379475b80be 0x5941e54a5d8dea)) (q (w 0x298643286d294bf 0x1bcc531c8790e8e 0x1dd6439877494cb 0x21a2533ca630de9) (w 0x207c51a4a698e7e 0x1f8a535c8790e8e 0x1bca3e1c7c310f6 0x18ec02e4a6d9452)))) (q (q (q (w 0x29c643b882094df 0x1eea539ca630de1 0x20343694a7590ee 0x29de3ec8362901b) (w 0x173a53cca750fc9 0x9cc0364a7b8872 0x29fe22585da94fb 0x1694540c6810e05)) (q (w 0x2a16538879c9507 0xb92543c1cf0bb9 0x192c2e84a898746 0x16c42e94a8b8b62) (w 0x2a3e2d885ce951b 0x18e45374a918c96 0x940118a348c73 0x1d1c40f85c694df))) (q (q (w 0x6c40f34a9390f2 0x2a5e51f881e952b 0x1bc23cfc86b0f3d 0x1d143d14a998cbe) (w 0x1d1c4158a8c8f47 0x43c1aa4a6194c2 0x2a7615682c69537 0x226a54fc41308a9)) (q (w 0x1cec3b1489b94de 0x211c3ee473b80be 0x1d8e02f83a10ebe 0x1bd23eeca1d103d) (w 0x199c5054aa18722 0x2a960d882e69547 0x192c3a388790df1 0x219c3694aa7903e)))))) (q (q (q (q (q (w 0xe443794aa98e7a 0x2ab60d885e29557 0x176a3ddcaa90f75 0x111c2954aa98cde) (w 0x1fee42987fa955f 0x7ea558c1c705cd 0xa8c1fc4ab3838a 0x2ade32286f0956b)) (q (w 0x284255cc5e70bb9 0xebc3834a118ce2 0x19cc27b86b69577 0x27b62be89ec957b) (w 0x2afe0aa816107f9 0x2aa2560c4b90869 0x112c4be4aa988a6 0x2b1618c82e29587))) (q (q (w 0x2b1e33881d30bb9 0x7f2522c37d1489 0x19944d04ac9839e 0x2b2e2d885b31332) (w 0x2b3620a84ad0869 0x3dc23f847913b1 0x81c2a7854b01e6 0x2841624acf8406)) (q (w 0x1cae396872a95a3 0x1d3402a472d8566 0x2b4e2f785da8e9b 0xc0c15783590585) (w 0x2b5e1ac83da95ab 0xf7204fc09f0589 0x2aaa56cc16b071e 0x12842404adb8caa)))) (q (q (q (w 0xb6256ec60b0c12 0x278c02f4adf855a 0x1cbe43a872e93c7 0x16cc570c6210b85) (w 0xb5c53687c695c7 0x189421285c295cb 0x162c2af4ae78b66 0x2bae32a85d095d3)) (q (w 0xb62576c4f30d3d 0x19542e74aef856a 0x1d1c40f85c495e3 0x1d143f44af390f2) (w 0x1fa624c85668e8b 0x171257ac4990abd 0x20842e24af78b66 0x284a39ec8670e7a))) (q (q (w 0x7542f14af9959e 0x2bf632486f095f7 0xb1a57fc2890d35 0x10e42364b018336) (w 0x1d1c42b86c09607 0x215e1ac833e8e8f 0x2c162d881bd0ba1 0x39a583c0cb01cd)) (q (w 0x20ba584c0cb0636 0x2c3643f8b0b90d6 0x21fc3e3c86b0f8d 0xe4455082d7161f) (w 0x174452688589623 0xb1a526c1bb0d82 0x1b0c47b4b138142 0x187c2e14b158a62))))) (q (q (q (q (w 0x2c5658a88ec962f 0x1cfc58cc87f0de1 0x66c50d473f905e 0x2c7615682c29637) (w 0x2c7e32385b90b9d 0x184a590c19b0585 0x21ec4254b238d1a 0x21e634c884b90f2)) (q (w 0xb62592c3030da5 0x43c3f44b278176 0x207440d4b298032 0x2aee3888aba9037) (w 0x2bda3aec75d00bd 0xe2c3794b2b8c42 0x2cbe4298850965b 0x1bd2598c1c90bb9))) (q (q (w 0x216a599ca91161a 0x28a636086f11452 0x149a59ac5b10c96 0x29043784b27964e) (w 0x2cde21c85249483 0x1bca59cc095069d 0x191430a4b3b870a 0x6404a87e8967b)) (q (w 0x1f2e3f587ca967f 0x208a5a0c3c30e15 0x21ac405482390d6 0x2d0e144869e9017) (w 0x286a386c70d0e05 0xee41754b45831e 0x2d2615782c2968f 0x1c2c38183a90e51)))) (q (q (q (w 0x173c3ee85c29697 0x2d3620a84988fbb 0x1d625a7ca430585 0x2a140f3475990e6) (w 0x16c42d98994950b 0x2d4e46d806c96a3 0x2d3e0cd8b4f1635 0xf045aac5a70e0d)) (q (w 0x1b45018b5496af 0xabc15689409407 0xa6433a86b696b3 0x19d41dd870496b7) (w 0x29f601d8a7c96bb 0x1b025afc1610a4d 0xe1c16b4b6190b2 0x13ea5b1c2f7056a))) (q (q (w 0x31c17244b7896e 0x16c1bf40c7875a 0xf8c1714b6580b2 0x27ec16143e387de) (w 0x20be536882e96cf 0xf1243cc8791391 0xbaa1e2c3c700ce 0xe2c4a143c783aa)) (q (w 0x2da64e486f314db 0x2dae15a8397067d 0xb8a562c1cf1589 0x16c31f4b6d839e) (w 0x4b44f4463d8c7a 0xd3a31fc355069a 0x17400e83690206 0x17424f4c4870922))))))) (q (q (q (q (q (q (w 0x58c0364b6f8b62 0x124420c4b7189ce 0x2dd629f890896e7 0x2dde18c8a890196) (w 0x1b745bcc71b1319 0x14f44bb8b7b8bee 0x2df618c80cb1212 0x262a5bfc5f70db9)) (q (w 0xc645448b7716fa 0x2df6275846c96ef 0x2e060a9812902ed 0x7da5bec43916f9) (w 0x1c2a5c1c27b0362 0x63c5c14b858b3a 0x20c42e2869b0ba2 0x21dc429882110a2))) (q (q (w 0x2e0e2d8886710da 0x26325c3c7111319 0x280c13583f906d6 0x2e1c38287070b4a) (w 0x1492501c8cb11da 0x27a43094b898886 0x10e4036852509ce 0x2a4410f821d042e)) (q (w 0x214c3108831130e 0xbd4369886d1706 0x1b2c36f834d1266 0x23b444c898d06d6) (w 0x251c5bd898b1196 0x192c02280c916ee 0x17424f4ca03131e 0x261c43d86551056)))) (q (q (q (w 0x1aac2e38617103e 0x11bc238841b159a 0x774221826d04ea 0x63c0d88187003a) (w 0xa8c2fa81ff03fa 0x11406289e91312 0x16c42e688cb1132 0x185e501898f16ee)) (q (w 0x1bc4355c58b0a49 0x185c5ba482b8872 0x1baa30bcb7b1316 0x11b42148ac10976) (w 0x1b402e844709ea 0xfec14b829d02ea 0x23b444c836b07f2 0x27a64c680451196))) (q (q (w 0x352501c6170192 0xdac1fd8b3902aa 0x232c30b8a03131a 0x24c1a7415596ee) (w 0xa2a30bc6c7016e 0x13ac431869d0f66 0x1014213846d0fe2 0x7dc0c785c70836)) (q (w 0x2a440d881bf0872 0x208442888311516 0x21dc42986290c56 0x77c433886d1706) (w 0x208632585b108ae 0x1b4c17a86cb1265 0x263c390882110a3 0x23ac44b8989170e))))) (q (q (q (q (w 0xfd45bb8947079e 0x4c41f986171316 0x226402280e501ce 0x774136834c8c2f) (w 0x17d40fe81ff030e 0x232c1fa83f30c2e 0x1140738b770b9a 0x114073817313d2)) (q (w 0x110c294415582aa 0x208610f834c8c2f 0x163c4f4c6550de1 0x2de45ba898a9407) (w 0x2e041a74b3982aa 0x23b44c6836b07f6 0x1b20aac1551672 0x14a429280c909b2))) (q (q (w 0x1140fe8471039a 0x2dc259cc5ef0896 0x177c2ed8525039a 0x5544c285ef0896) (w 0x112c29488ed1196 0x14920aac155130a 0x19142ed4b7189b2 0x2dee322870a96ef)) (q (w 0xd325c1c04501cd 0x6240d64b878316 0x24c09580b69717 0x2e3e3108986971b) (w 0x2dd25c8c21d0699 0x2e4e196898b0656 0x218c3f8415582aa 0x1b04206843e8fe3)))) (q (q (q (w 0x21dc42c85b10b9e 0x21b4429883110ce 0x1543a787b09063 0x1cbc004474f8516) (w 0x20ae4158a908e5f 0x263242cc5ed0db9 0x17cc36e4b958d86 0x2e6629d8976972f)) (q (w 0x5565ca898b02aa 0x1d5602a88170ea9 0xe7c5cdc5950de9 0x98c13082d6973b) (w 0x1d663ac805e973f 0x1725d0c2170699 0xd3a5d1c6310c66 0x21dc41b4ba582be))) (q (q (w 0x1ef643587bc906f 0x3a25d3c60f0ac9 0x214c41d4ba9808a 0x24cc17a8a649077) (w 0xe144c6864b0d96 0x262c5d5c3a3128e 0xea44c7898916f2 0x13a25d6c98502aa)) (q (w 0x1142384baf8926 0x13dc29f84471212 0x18725d8c98b0bea 0x260c2498a510696) (w 0x2ec65d88b989767 0xe941d3806d175a 0x2de44c588cb11da 0x2ce44844bad82aa)))))) (q (q (q (q (q (w 0x21ac43486d305fa 0x17bc5bb86f310fe 0x262c46588ed0892 0x124c33c86129673) (w 0xe1459c8b9896ef 0x23b41d283a700da 0x251c1d4898f1196 0xf9c5d683e90746)) (q (w 0xfa65bc898b02aa 0x5541d48bab131d 0x26144c48b951316 0x1ac426d86b89673) (w 0x1bd42c78bb296f3 0x2ec40364bab870a 0x232c47683a5074e 0x10025d6c98b02aa))) (q (q (w 0x1b0c5d64bb182ea 0x1bca59ccb39131a 0xfa442c484b9096 0x21a442848599672) (w 0x261c5d5887f10d6 0x2cea428c6450c92 0x1b2c49982f514c6 0xe9c036898d10a2)) (q (w 0x263c46588ed074a 0x5541d189470752 0x214642c898b1312 0x214242cc4530bc5) (w 0x135c2ed48519726 0xa8c50885e90d6e 0x1b41f48b3910a2 0x232c47683a5074e)))) (q (q (q (w 0x124c2af415582aa 0x214602d838287d3 0xf6a434c13b0b12 0xaa2508c16f0602) (w 0xb45664b398472 0x2cee2568b4c959b 0x2e025a6c0291719 0xac0d34b8180f2)) (q (w 0x6ae01581aa834f 0x6b20d4c02b0351 0xb421b41ad8056 0x10c60168430886f) (w 0x76a21ac02d0869 0xec0ee41db8076 0x5e603c817883bb 0xaa20d7c02b035d))) (q (q (w 0xa405c42a980f6 0x76601d81d88173 0x283206ac03901a9 0x1e40bb4a0d807a) (w 0x28661148a1882ef 0x11a024c0370091 0x1e40bd4047806e 0x5ee03d82aa80f3)) (q (w 0xa9a152c07b0549 0xa405b42a780f6 0xa601480b4816f 0x13ea05ac07d09f9) (w 0xdc02542ab80fa 0x10ce01684328097 0x13fa22ac03d08a9 0xb456044fb80fa))))) (q (q (q (q (w 0x13f601e8a9e805b 0x2ce203ec07d096d 0x8ec5c5407b80f6 0x10e00f8042896f) (w 0x10fa213c025084d 0xcc0e0443f806a 0x70e01981c28383 0xa2a0cfc023033d)) (q (w 0x84052428b80e6 0x1c60388170814b 0xa3a0b8c0730519 0xc405f428d80e6) (w 0xa3e01e8a16817f 0x2e0a27fc31b018d 0xcc45bf4a178662 0x270e01989c2953f))) (q (q (w 0x223eec5b10fb9 0x1cd400447338e66 0x1cde39b80088e6b 0x152004c7390011) (w 0x1d4402a47398ea6 0x1563ab80548ea3 0x17a3a9c75f00bd 0x1d94047405f8ec2)) (q (w 0x1d5e3c08126811f 0x49a3afc77f024d 0x1e1c0c241278efa 0x1d963c781848ec3) (w 0x6123bec78b0309 0x1e340c2477f8f12 0xae63db82b8830b 0x12a2208c7ed0821)))) (q (q (q (w 0x201c28544a9900a 0x1e0642e86c08a17 0x1b023c3c85b0d81 0x2184360478990be) (w 0x61642981848d83 0x1d5a3c5c81d1029 0x20742084757903a 0x1e363f587d68823)) (q (w 0x1d92047c7eb011d 0x21ec40747658fd6 0x1d8643d87608f1f 0x20423dbc8770fa1) (w 0x21dc3af47d190ee 0x1dfe43b877e8ebf 0x1df23ebc87716c1 0x21ac3c3477d90d6))) (q (q (w 0x1e9643987a48f0f 0x1e4a3b4c8750ed1 0x21d43d3479390ea 0x1fae43a87fc8f4f) (w 0xae23f6c8751081 0x218c3a542b990ea 0x1dae431876a8e97 0x1e523b8c8630ee1)) (q (w 0x218c399479590c6 0x1cd642387348e67 0x1d4a39cc8470e71 0x205c4004753908e) (w 0x1cde40b87368ffb 0x2202fc81700bd 0x1f8402a40098fc2 0xe601c801c80ab)))))))) (q (q (q (q (q (q (q (w 0x72032c0650039 0xec00e4037806e 0xf601e801c8077 0x72030c0610039) (w 0x22fc00e406380c6 0x200645a801c8fc3 0x72402c8cf0039 0x231c00e48079172)) (q (w 0x2046469801c901f 0x7240ac8e10039 0x237c00e481791b6 0x210645e801c903b) (w 0x72423c8c30039 0x235c00e48539196 0x46008806c803b 0x1b2009c01300d9))) (q (q (w 0xbc0214015802a 0x9c024402f80de 0x11e01380468087 0x1ea024c0270095) (w 0xac25b404b84ca 0x9e01380368057 0x1f8201bc3a314b5 0x2224400406d9122)) (q (w 0x12de44e880480f7 0x203a3f0c88d100d 0x22844084801912a 0x201e4568814900b) (w 0x2072407c8a7102d 0x223c42048119156 0x205e4498846902b 0x7240ec89910a5)))) (q (q (q (w 0x66450d401d9146 0xb5c3e183d89083 0xad41c382f70376 0x69e11d81a68f87) (w 0xc2e0b7830b07bd 0x211e309823f0c39 0xf62429c4950831 0x2c8217bc38705ee)) (q (w 0x24aa42dc2af05fe 0x69a42ec8ff0646 0x211c32141a78312 0xec2f1485f8c26) (w 0x1640884861807a 0x21ae11c861490c7 0xb92122c2a7048a 0x6143e442a781a2))) (q (q (w 0x12603b8048830b 0x25f203bc42b08d9 0x241a439c90f0a7a 0x21ce439853b0a7e) (w 0x1bd243ac53d1301 0x16cc2e14877872e 0x2554550894090f7 0x22360af81109113)) (q (w 0x29b2447c6470c0d 0x250a448c6f510ee 0x2222449c38b072e 0x16e457548899122) (w 0xf401c8528912b 0x18744238220913b 0x184a450c06b09be 0x2e8c30a48a39746))))) (q (q (q (q (w 0x21dc4d748ad843e 0x178a45ac94f12c2 0x9d40c648b983a6 0x5640bb48bd84e2) (w 0xc4402081e8917f 0x231e0af81129187 0x232e17e82fb11f9 0x232c48b83111201)) (q (w 0x13c427689e29197 0x234e10f863e919f 0x235e26c84e308e1 0x236e2d285a70029) (w 0x216a46fc2b505ad 0xbd448b485b86b2 0xc1c49548e1922a 0x1b4c470c8e105f6))) (q (q (w 0x246c183892e94b7 0xc34181891494db 0x1ddc4df4a6d94da 0xe2c52c885a9583) (w 0x2bae0508b0094b3 0x1f5c590c5b11309 0x2d863eb887c9673 0x1dc43ae4b8b90ee)) (q (w 0x2e4e56080f8971b 0x1f0a5d5c2af0fad 0x1dac3a847c38512 0x2ece07b89d8975b) (w 0x2ed639987a90415 0x2ede05287350ed9 0x278a5dcc3070da5 0x189c1ae839b0732)))) (q (q (q (w 0x1bd4378865b0c4a 0x26fc31289e09777 0x21f43784bbd8b8a 0x16e432a8a28977f) (w 0x2f061cb82d89453 0x3ec052876b0ef1 0xf6c08c80830282 0x2f0e162833f1422)) (q (w 0xbc40dd8b0f11bd 0xcf2587c877072e 0x2f163e98813159e 0x142428380f51381) (w 0x2f260dd8894978f 0xb0a5e5c2890615 0x2f3e1ad8bcd832e 0xc6c5e8c0cb05c9))) (q (q (w 0x139c0b185a897a7 0x2f564e38a2d14fe 0x29ca5ebc16907f9 0x6d44e04bd98caa) (w 0x141c3eb4bdb8372 0x149a5efc5bf17bb 0xc8c4a94be18196 0x2f8e18582f71226)) (q (w 0x15425f2c6c91361 0x2eec5a44be78ad2 0x29c453a8a3f0b8a 0xc1c369886710ca) (w 0x26b25ddc19b0b66 0x23745dd8be98d8a 0x264c2c788a911f2 0x28b25f5cbe50d92)))))) (q (q (q (q (q (w 0x1b244934bed8196 0x1b4a5f5cbeb17df 0x1b245f44bf194da 0x163c364899297d3) (w 0x18b402a884497e7 0x26fc25289e097eb 0x2c6c54c8bf78b8e 0x2f9a5fcc19b0b62)) (q (w 0x184c2908be788ea 0x17142e3861f0836 0x15b426689e297f7 0x2fec35d854f0aaa) (w 0x264c46e88f91346 0xe6419d86450d92 0x29c437a86f10736 0x28c44328a3f0fa2))) (q (q (w 0xd6c1ae82c70132 0x1b4c4338a750586 0x2fcc0cd8307055e 0x2f945f58bef17d2) (w 0xe2c1868a66899b 0x299e28487329463 0x133626686c91279 0x162c5f5c0bb0a4d)) (q (w 0x2fce06580e297df 0x1b0c5fdc5311249 0x25da5fec927123a 0x144c1634bff8a7a) (w 0x14143954c018b8e 0x130c2414c038a06 0x1c42d7849d0987 0x1cbc00487851006)))) (q (q (q (w 0x103c52c85b30b6e 0x3cc07ac0f701ea 0x14cc207c54f0a96 0x15ac2c78787093b) (w 0x229446c89910a02 0x1f4440d86c31316 0xabc43f887d1106 0x14cc5e9890e8f0b)) (q (w 0x262c45a8971180b 0xe2c1c283370d86 0x293c42d4c078dea 0x302632589c8949f) (w 0x163c605c6c31321 0x12723c2c785180e 0x220c3c387d11036 0x2374157887f10fa))) (q (q (w 0x163c2b585011152 0x244418e8bd0893b 0xe2c299895112e6 0x127437a8877070a) (w 0x26344c989ad0b1e 0x2f9c375449d8f0a 0x15b44f047858c26 0x1aec328854f137e)) (q (w 0x187c31785c51312 0xd6c19d89870f0a 0x2d245dd835706ba 0xe6c1cc86450336) (w 0x1f4451f86f50de2 0x219c4328a7114ea 0x23244c1898d0da6 0x2ff4183889711d6))))) (q (q (q (q (w 0x1aec28985c68677 0x14c419d4513858e 0x1e161578bce8677 0x15c44f04bcf860e) (w 0x14c44c145718ae6 0x127419d858f17cf 0x26ba19dc4cd17fa 0x2ff6361849d8a62)) (q (w 0x133419d89b1131e 0x301e3c688848677 0x179c606c6650bb5 0x14c449d4c0f8896) (w 0x24cc608c93d0d86 0x2cea19dc4cd0676 0x1dac3ae44cd89be 0x20c08c827d014a))) (q (q (w 0xcfc1ec8a1107b6 0x9743ad4119858a 0xe2c1ac8bc28eb7 0x1edc43f87bd055e) (w 0x2f0e442874510fa 0x1b0c609c6c51319 0x305e0cd85ca982b 0x1eee0cd87bb1691)) (q (w 0xabc1c583590231 0x4455f80968233 0x8e4108821510c2 0x18542ad8493092a) (w 0x1b9e37389ed0c26 0x128c04d80710b5d 0x2784397878309e2 0x16dc32889bf0eb2)))) (q (q (q (w 0x172c2e289890b6a 0x1b9c375861f0c5e 0xe643228bf9130a 0x1bd437889870736) (w 0x225c44c88ed1776 0xd741ab88c911d6 0x1eec1ac896906b6 0x206c4328a3f14e2)) (q (w 0x29d4163809910de 0x66c15786d310ce 0x19745de4071860e 0x19845fb409b8b66) (w 0x1e0e0cd85b11636 0x20740c681d30025 0x124c3078495035e 0x18dc4e88101020a))) (q (q (w 0x1b9c37585610abe 0x26c4c38783130a 0x225c44c88ed0c8a 0x24740cd88c911d6) (w 0x16cc31286088137 0x5dc55f82ea8dcf 0xfe40f2831b0362 0x1a44150828d07fa)) (q (w 0x18a42788698977b 0x15f45de89ec97ef 0x2fdc4c4862f0dd6 0x27843d786e7130e) (w 0xce44a389bf0eb2 0x1bcc4e483850732 0x162c2ca85930136 0x28fc163809900e2))))))) (q (q (q (q (q (q (w 0x29d441b8b2f0e82 0x21b4432896914e2 0xd641ae835b10ce 0x66c3dd86d306ae) (w 0x23ac464898b060e 0x23b444c891d112e 0x263a038c2af0d92 0x462038c0710d92)) (q (w 0x21c453a87b70e8a 0x134c2ca86d310ce 0xe2c5e186f30dea 0x26e18388f911ba) (w 0x25fc41889c71335 0x2fdc14689111186 0x27843d787f917c2 0x25444df87590e76))) (q (q (w 0x237437989c90732 0x1d0459788a911f2 0x4664328a3f10da 0x16ba19ccb2712a1) (w 0x1a7c251827b17ae 0x198c31484f10b96 0x26fc02f89e11092 0xbac29185e28cc7)) (q (w 0x54008803a8dcf 0x21260ac83fc9063 0x75c0f2827b1062 0x1b9e37381b103aa) (w 0x271c44ccbe110e5 0x266c33184c10dce 0xe64322895117f2 0x1bc443b83850736)))) (q (q (q (w 0x23e446e8bbb0dea 0x25cc47d88a91156 0xd741ab89b10136 0x2cbc53887bb06b6) (w 0x219451f886d0e82 0x1b4c433886f1036 0x13064d683070336 0x1084277843908b5)) (q (w 0x26fc0d889e10bc6 0x230c020825703ce 0x2f8419c445b8c8a 0x271c4bf845b1222) (w 0x46437787831336 0x13042c585950b26 0x29c43a087fb13a6 0xd6c433886d10ca))) (q (q (w 0x66c3dd86d306ba 0x26c44d683070136 0x237447c88a9124e 0xcec2a18c1500e2) (w 0x9445604071855e 0xb141ec808301f6 0xe2c1ac833f067a 0x1edc43f87bd055e)) (q (w 0x26e442874510fa 0xd7408cc0a30589 0x5ac1ed4339855e 0x85430a445b86b2) (w 0x284453c82c48983 0x16fc3c344ef8142 0x9fc46745bf8a06 0xb6213fc69b0d32))))) (q (q (q (q (w 0x28841054663828e 0x192c4b546e781f6 0x23b62d583da8ff7 0x1ccc3d585bf0415) (w 0x3ec46c87790ef6 0x9f40bf809d0a62 0xcfc19e8b49058a 0xe2c1ac845b07b2)) (q (w 0x22143a2887d0f6e 0x1e1419c82af145e 0x25c213ec87f0f7a 0x9f613e87858a62) (w 0x9f437a838b0f09 0x1d6c19e47ab8a86 0x253a510c7b7067e 0x2e3405f4a2f97c2))) (q (q (w 0x1f12560c2d9173e 0x236447a8ac11442 0xabc19c82c5013a 0x2b04043833e9443) (w 0x1ee44e987cf05b2 0xabc46c88f51442 0x1b0c0cd8bfa9443 0x29d43f288ec971b)) (q (w 0x2fec3d58b8d1692 0x1eae1c583590d86 0x1e125c6ca690fa5 0xd0a3c2c6c30f56) (w 0x1dec3ae80fb04ba 0x7923d5c7350e66 0x28ba5ddc25704c2 0x274050890f1582)))) (q (q (q (w 0x253a517c8f511b2 0x14a405d80cb05b2 0x1f5c2d889990896 0x1ef43e382c70a22) (w 0x1e0a5dec87f10fa 0x112c3e2899914e2 0x23644528525145e 0xd741ad8a1f11ea)) (q (w 0x253c4cc8a210b62 0x149406584390896 0x162c2ca85930a4e 0x243c5de86f50de6) (w 0x150c297853312fa 0x26821adc19b055e 0x30144a747838b66 0xd6e1ad8385072e))) (q (q (w 0x1be037807303d1 0x1e145fd853106b5 0x114c418435b8d86 0x44407478583aa) (w 0x14a42cd84430026 0x25f41d583ad0a4e 0x243c2978bd10196 0xc144a788f712e2)) (q (w 0x1b0c178830705fe 0x1b0c5fd835b05da 0x25d41c3895286b7 0x28be1ac84ee943f) (w 0x1c419d835b17f9 0xe5c5e8895086b7 0x4c0ed4bbd870a 0xb9c2cd85d70756)))))) (q (q (q (q (q (w 0x32c293852905ca 0x164c3d545d789fe 0x1bd43798b9d0366 0x274c3e78a3f05ae) (w 0x207c3dc8c008f57 0x2ef42eb89510f56 0x1aec28185050dba 0x22a447c88dd055e)) (q (w 0x26b41ae832f11f6 0x1eae2a189270a62 0x175e19785d70db9 0x21f416c8bef0de9) (w 0x17ac4cd47cf8f8a 0x1f5c29785b112fe 0x175c36e89510f9e 0x23ec15787ab177a))) (q (q (w 0x1eae29889ad065e 0x2ef42eb87cf12a1 0xabc53a832f11f6 0x2d225e1c531135a) (w 0x249c0cd8bc30f56 0x1f3c06589508f57 0x28fc37a858b0a4e 0x216c5e1c7b914ea)) (q (w 0xabc3d589730716 0x23ec2eb47ab924e 0xbc44a882ff12e6 0x249c3d58307135a) (w 0x1eae0c582208baf 0x2f5e28185050e5d 0x175c5f7c5331221 0xcec038835b1362)))) (q (q (q (w 0xcee2db873080e3 0x29fa1adc44b0bc5 0x192c49a45d78bce 0x1b2449947319272) (w 0x1c45fcc93d1822 0x243c5e9897080e3 0x2ff64fb878097f7 0x82a600c0a30591)) (q (w 0xc1c3dd46058c0a 0x28ce51987b88f77 0x301600180070a15 0x251c608cbe11211) (w 0x30662c58be0982b 0x266260dc38517a1 0x2eb40524c1d8caa 0x307e009880e975b))) (q (q (w 0x167c2cd83ab16a5 0x4c03d4b5397a2 0x51c04380fa9843 0x15445780089847) (w 0x2622457c4831006 0x1f82612c9850c96 0x239c00880150026 0x309e25582aa91cf)) (q (w 0x2f02614c53f11fd 0xe644df4c2b856a 0x14c45fd4c2d8736 0x14c45f0890e97f7) (w 0x3044618c58b185f 0xe145fd4c118b16 0x26125fdc6f50716 0x14ec325897717da))))) (q (q (q (q (w 0x24244b4871d1312 0xe2c5fd898d1316 0x1c460886f50de2 0x3046298891c97f7) (w 0xabc5174c33924a 0xabc1ae809e945f 0x14cc29f898a813f 0x6460c882c6986b)) (q (w 0x14925fdcc3517f5 0x192c4cc852f1586 0xd644b8871d134e 0xe5c17889c91442) (w 0x150c29889ad129e 0x28862c985950b16 0x2b0416c80811601 0x219c4328a7513a6))) (q (q (w 0xc1c1cb89c90da6 0x23ac464898b128e 0x164c2ca82af1442 0x251a510cc33186a) (w 0x21dc45a8ac38a62 0x1c419b8bfb1442 0x260c2988990916b 0x2fb44be49838b1e)) (q (w 0x269c32589990a5e 0x253c48789710e3a 0x1bc443b8531135a 0x25da510c6f50716) (w 0x24244c5853b17da 0x251c378864b130a 0x25a438e898910ee 0x1bd41c58a21131a)))) (q (q (q (w 0x1c445a8983186a 0x2740a5875a916b 0xabc162833f067a 0x1b4c4ea88de8eb7) (w 0x266c1cb89d58376 0xc1c5f089c712a2 0x1b24493891112fe 0x28862c588b50a76)) (q (w 0x1a6434e82330515 0x2882619c4f317f7 0x6ec4cc4a218a7e 0x30de36489ac986b) (w 0xa2510c8b51442 0xb8a014c12b0126 0x11d43094c3983a2 0x30f65f0890a9877))) (q (q (w 0x159261fc6c91169 0x306c37a4c4182be 0xc6c488887712a2 0x1c8c4a8853f1222) (w 0x288443b8071187e 0x153a45ac8b5186e 0x2ee44d64a2181e6 0x21fc53486c9124e)) (q (w 0xd645084c1b916a 0x2ec5e0894e987f 0x28862b78a209783 0x3d62a780f50a95) (w 0x2f065168bed1781 0x3042621c4391371 0x2ee643f8a691772 0x2bae43f87bd15d5))))))))) (q (q (q (q (q (q (q (q (w 0x243c2978bc112f9 0x21fc3e382af15d6 0x1742622c9251316 0x266406585b1154a) (w 0x2bac4878aa58636 0x2664587864b129e 0x21fc58582af188a 0x150c13e871d134e)) (q (w 0x1e1213ec9251316 0x14b427f82e70756 0xc6c47b88a717a2 0x30d416b48a78196) (w 0x25f44a78bc1072e 0x2bac487852f185e 0x1f1c157827d0b16 0x2ee44c58925135a))) (q (q (w 0x22d443f8c1b00e2 0x14cc07a87d684fb 0x260c4c885010ad6 0x1ef4157833904fa) (w 0x206c43e87d110fe 0x236445289251106 0x306c45a8bb91316 0x23dc5a988a681eb)) (q (w 0x1f5a13ec90f12e2 0x2644280856b081e 0x21f43e882af04fa 0x229449288831036) (w 0x120a13ec98b11b2 0x192c552440f89da 0x21fc585827d1332 0x30c44d3890f12e2)))) (q (q (q (w 0xc144a789710e3a 0x3d417682f105fe 0x2ee449289ad1316 0x3d645a80711836) (w 0x254213ec76b0149 0x157a3b5c31d0e36 0x117421848a79882 0x1b1407a48b58826)) (q (w 0x260e446856491ef 0x2a9630986e50abd 0x28418282af1601 0x2c063fa843e95d7) (w 0x2d4e05d82f105b1 0x204441880cd05c9 0x111422481d503ae 0x22ac2f585db0bba))) (q (q (w 0x14bc4bf40cd91f6 0x192c4cd80cd1157 0xe144a8876b0c8a 0x26a437a88770de2) (w 0x27dc54840cd8e3e 0x17ac53f476b8f7e 0x266c22588aa9773 0x254429289c90c96)) (q (w 0x162c29989111832 0x33638f89a9019a 0x2bae43f87bd15d5 0x2fb45168b5312a1) (w 0x310c5994b53855e 0x2d4c4cd8b0f12a2 0x22ac19787c7177a 0x2bae43f8aeb1222))))) (q (q (q (q (w 0x10e42258a911335 0x22ac38f89a90a4a 0x21fc5858aeb0b16 0x33638f89a9019a) (w 0x27243e787b70eb5 0x306419c89510136 0x163c2ca85931786 0xbfc517891114b2)) (q (w 0x3344b9838b06b2 0x1b0c46e88f9131a 0x3d4157807111ee 0x26c36189268137) (w 0x4c40bc409b81ea 0x3d61808a2e819b 0x2b42467c075119d 0x162c60a48f7860a))) (q (q (w 0x2b4604080be945f 0x1a62575c09b17c9 0x263a587c4f1094a 0x26bc5758b538a62) (w 0x5bc0524aeb8136 0x244c0b48b06977b 0xf7c5f1803f12a6 0x1f940f482f70616)) (q (w 0x216c3df8a750e82 0xa2417f83590336 0x1c6c4ba87191356 0x1c44d88aeb1252) (w 0x12b421840718136 0x6d42e842f7882a 0x14c449945bd8b7a 0x24ec38dc6c90e33)))) (q (q (q (w 0x2a42575c071127a 0x2baa5e0c87f1616 0x1c6038893d0d86 0x25c2575c53b1261) (w 0x305a5e1c30705fe 0x1d325f1c4250c52 0xd7460049dd93ba 0x16e43eb4be5855e)) (q (w 0x79c129828c9803 0x1924379428d83d2 0x1be0cd806e982b 0x1bca60dc42315c5) (w 0x1cc34e4c318ca6 0x20943c0407380ea 0x2a5e54b8afc80eb 0x192c4ca4c3595c6))) (q (q (w 0x2caa620c6f115fa 0xc6c5f94b2b8336 0x3dc07980a497e7 0x1d5e0798756988b) (w 0x311e0bf822b0415 0x1ad24fdc9fb0589 0x14042a74c498542 0x313633285dc9897)) (q (w 0xe2627c5971531 0x277a628c013002a 0x11423749df8b72 0xb6412f82da98a7) (w 0x133c0a889be98ab 0x31660ad80d498af 0x1aaa62dc9e118ad 0x101421f4c5d8872)))))) (q (q (q (q (q (w 0x316e01a8c5a98bf 0x31862db82b10fad 0x1724ebc19513ad 0x15842b3813b095e) (w 0x319603a85c298c7 0xd32633c49f084d 0x1af41614c698772 0x2caa636c5c518d7)) (q (w 0x213203ac5b300ea 0x31c657f8c6f94e2 0x31ce2d986490b86 0x31d612c81810411) (w 0x28ee34c8a3b0da5 0x31de1a7823d06a9 0xb6463cc7d70f89 0x67457b4c7b870e))) (q (q (w 0x31f60ac817895ef 0x276263fc4df0ac9 0x792640c425083e 0x16dc3954c838512) (w 0x1e440cf4c858b6a 0x1cf436947919806 0xb5a643c19b0e7b 0x87430a4c898722)) (q (w 0xe745cf86f29917 0x72c1d582e8973f 0x219451f8aa0991b 0x19442c986f0991f) (w 0x2e6e1cd8b9a9923 0x293222dc38908b5 0xd32526c6470b72 0x32561d48c9386d6)))) (q (q (q (w 0x6ec17d87a10da5 0x159c30883548f43 0x1f2c16d4c97821a 0x326e20384809933) (w 0x204264ec7871789 0x2c006800f0d86 0x3c364881c993f 0x203c298800d0016)) (q (w 0x340058811193e 0x1c7455a400b801e 0xd8c39c87da801b 0xd341368222801f) (w 0x327e04180f8956b 0xe7c16c814f0de9 0xe7e32d8758829f 0x284a650c1d90bc5))) (q (q (w 0x17c436e4ca38c92 0xe1c56b4ca58e3e 0xd8408c4ad785de 0x329e11183528233) (w 0x32a610e83bb06a9 0x1872655c2770795 0x133c2e74cad843a 0x32c6291846c995f)) (q (w 0x31ea659c21d06a9 0x149a63dc2ad05de 0x23a65ac0e118fa 0x8bc1ec408f813a) (w 0xd3265bc35f0586 0xd7c5e64cb98776 0xadc28287d6979b 0x32ee12983d8856f))))) (q (q (q (q (w 0x32f60c1817d0585 0x1f5a65dc25f1975 0x9cc0ed4cbf8566 0xc6c0658a889983) (w 0x1c2c35087069987 0xaa613482a8998b 0x1bd2663c2e10a59 0x184a0a1c143028a)) (q (w 0x33262af814589ce 0x1c12665c70f0e0d 0x4643a64ccd8772 0x334632a86f2999f) (w 0xfec1fb86ad0e41 0x334e06982ea87f7 0x33561ac82af169d 0xb2a66bc4550a59))) (q (q (w 0x2a1a66cc35f033a 0x19dc3824a878bd2 0x322e33d8c8a99b7 0x33760ca82b1058d) (w 0x6640c9c19313b1 0x6e45dd85d08333 0x79411989e093b3 0x64a5ddcbdb137e)) (q (w 0x2eea0c9ca1b1082 0x16c40cc819313b2 0x109420f89d68327 0x21060c081c28333) (w 0x12da4ebc5311039 0x2eee322864b10c2 0xbd41568b670da5 0x337e09a817696cf)))) (q (q (q (w 0x8825ddc00b1775 0x19142f14ce18476 0x3396096811099c7 0x339e09d812f06a1) (w 0x27424f5c00b13d5 0x2c02e49d18016 0x27b600589ec80bb 0x18e2522c00b1489)) (q (w 0x2c5d146398016 0x18fe005863e9747 0xf2430c00b10c1 0x2c44e403d8016) (w 0xee005803a913b 0xe2032c00b00c9 0x2c03040398016 0x228e00588a280c3))) (q (q (w 0x234a031c00b00c5 0x2c45648d38016 0x20c60058830915b 0x31423c2c00b0f09) (w 0x2c6314c518016 0x318e14389e28017 0x33a615682ef05ad 0x2b8a63fcc7f0ac1)) (q (w 0x172a675c6d313fa 0x1ae22e5c0250046 0x2052676c71d0546 0x23a40098011002a) (w 0x33be1d8870491d3 0x1c1a678c7110d06 0x7342ee4cf38766 0x31ac2e34cf58bd2))))))) (q (q (q (q (q (q (w 0x2e4a635c8230f7a 0x15542a58149023e 0x5262838a66823f 0x220a463c12d118d) (w 0x20e457c4a678f16 0x2be62d987871026 0x18fa5c9c2551861 0x279e306824913ce)) (q (w 0x30c61b6836f00b9 0xb9267bc21f0c35 0x181a660c2e71982 0xdf44e84cf98c42) (w 0x33f615186b099f7 0x4a40d481eb07ed 0xb8c1a6834f0316 0x15c1d1831505a2))) (q (q (w 0x7ac09589ca83d7 0x1af416341eb8746 0xac40c84cff8b8e 0x1a6463785c28323) (w 0x1592279c4f30846 0x43c1a94d01821e 0x27f64fe85c69a07 0x341617581f305c9)) (q (w 0x157a683c23307b1 0x134c34c4d09892a 0xe7437944c7898e 0xa046314d0b8ca6) (w 0x318e00b81108503 0x29fa686c2ad0589 0xbe45324d0f8bde 0x105c22a4a658722)))) (q (q (q (w 0x344e2c78aa09a23 0x7fc0fe81870359 0x19244258afe9a2b 0x6ec41785d09097) (w 0x1d3268bc3910b62 0x1b2458a4d198c56 0x346e18686d2962b 0x1bd268ec1af0319)) (q (w 0x34862ca8d1f872a 0xf7a691c23102e1 0x1bda692c233046e 0x97c5b74d27961a) (w 0x2ae2694c6610de6 0x5f42e24ab98cda 0xab416d417d8b6e 0x34b61d487049a57))) (q (q (w 0xf6c1ef825502e1 0x29c453a8c6c84ab 0x2bbe1c38aee9a5f 0xb8a698c017016d) (w 0x87c30a4d33838e 0x29ee53d846c9a6b 0x20ca47dcb1511f5 0x79258ac2ad1932)) (q (w 0xb1211ac2350462 0x44264cc0a105e6 0xbbc58e4d378032 0x34e61cb88de963b) (w 0x34ee48486c91221 0x29f2418c0131061 0x1b0c4a74a7d91f6 0x4c4304d3d92a2))))) (q (q (q (q (w 0x34fe47d8011002a 0x4c0088015102d 0x25462c481791f6 0x33860c48ce098b3) (w 0x1eaa688c4dd1a21 0x101c63347ab84da 0x323618c8c8c98cf 0x315a6a0c6770bc5)) (q (w 0x19c467a4c57806a 0x2bc62dc8af099eb 0x2f32450c4e71141 0xbfc66a4bcd85fe) (w 0x33e62d98cf899ab 0x2f6a643c307190d 0x14cc6174bdb8066 0x26e376809a985f))) (q (q (w 0x1c20ccc0230331 0x77c0384d438dda 0x160402c85849a8b 0x1a1403586868b03) (w 0x1a163138af68b0b 0x31ca04dc2bb0135 0x77c6a146878c42 0x31ce15d8d4495ef)) (q (w 0x23a401d803905d5 0x169c46d80130022 0x23ec4184d4391f6 0x351606985269063) (w 0x7f26a3c2751061 0x1140ff4d49808a 0x1c2c27285249a97 0x4444e4d4d8b4a)))) (q (q (q (w 0xf041df8013002a 0x5845064d4f91f6 0x354e07a89109aa3 0x24f4362898d17c2) (w 0x35562d286c70d86 0x11bc23884b30869 0x5400888109aaf 0x25fa6acc8fb0026)) (q (w 0x2cac60d8927153e 0x25fc54f89109837 0x335427980f5124e 0xebc1dc897312c6) (w 0xe1431086470b62 0x356e223852499ab 0x9dc3444d5d8b4a 0xeec57c89629abf))) (q (q (w 0x264c6ac856b0a02 0x1c0c2c5859d02ca 0x13cc4bf8d5d1abe 0x1b4466a8d3d055a) (w 0x1b1c49e86c5131a 0x16c447c88dd1152 0x268c310899b0c8e 0x2fba57cc6c31352)) (q (w 0x14043c088251836 0xd5406888c69837 0x25444b182eb18d2 0x264c60d82ad055e) (w 0x9c413a87070b3a 0x1c1438384e70d12 0x1b144c689a315f2 0x26a42d886c7127a)))))) (q (q (q (q (q (w 0x22aa463c6c31336 0xe1c07a8911153e 0x306e33f870495f3 0x169c6ac4cd58776) (w 0x353636187071a9a 0x35862d2867d0e05 0xef44b98af912c5 0x26346a68d590766)) (q (w 0x1b1c361893d0d8a 0xec457c89729ac7 0x19fc66a870512c6 0x1b1c49e8d611ac6) (w 0x2be636186c5131a 0x258c1d8835912e5 0x335633f8cd50e0a 0xef44b9835912c5))) (q (q (w 0x35346ac8d638766 0x1b1c361893d19aa 0x1a4c2e84cd59ac2 0x1efc3a089f703ca) (w 0xbc40cd8b4f0586 0x335457c89270376 0x16c4363893d055a 0x19fc6a646938d86)) (q (w 0x2be66b08d4f0e0a 0x254266ac3bf1835 0x26a4463869315f2 0x258a349c6c31336) (w 0xee46ac89731aaa 0x1b0c1e083af077e 0x140452948c7870a 0x16740508993058a)))) (q (q (q (w 0x2d6c03e8a9f1222 0x187c5a789270be6 0xf0c035826f0c2a 0xab42d883cf05de) (w 0x25cc55181650cce 0x35846ac8b5d0762 0x1b144c68aa302ca 0x231c69e86c7127a)) (q (w 0x3272050c6d10d86 0x16744c9856b0a02 0x23744548b5d12c6 0x162c156838511f2) (w 0x2a8c2d28d589547 0x3562551c5b102ca 0x1c0c13b867316be 0x263405089a31546))) (q (q (w 0x1b444638d3d0d8a 0x28636386c3127a 0x231e33985a50e05 0x258c1dd8aa39ab2) (w 0x2a8a57ccd6306b2 0x358c57c89730762 0x1b0c363893d0142 0x1c1433a8d4c8143)) (q (w 0x1b0c4cd86930142 0x1a4e09b83828143 0x18fe47d821d0c7d 0x1e4098804501c9) (w 0x72c1714aa382f2 0x249c20d8c5295f3 0x13cc5268c6512fe 0x18fc4d186470c42))))) (q (q (q (q (w 0x34f41568c7b12c6 0x2fbc28085b117a2 0x2c7a526c0bb0a46 0x5a450b4b4f97fa) (w 0x258c42d8ad7124e 0x25fc5a789a30c7e 0x1d1c3f187b90a5e 0x10e415685331222)) (q (w 0x293417285291a7a 0x169c6ac89930a02 0x1bfc37d85a50b3a 0x24f4362898d0da2) (w 0x1b5c36a85b10d8e 0x1c4c4d4871512e6 0x32429341698d86 0x356429989110fc7))) (q (q (w 0x25fa526c4e50cfe 0xeec6ac852f1aba 0x149c05d8c7b12c6 0x1c2c2d88b5f0a02) (w 0xab45a789a3149a 0x293621c85010b62 0x29344a88be117dd 0x24f4362898d0a4a)) (q (w 0x1622526c6c30d8e 0x159c2af812f0972 0x12ac05a4b5b959a 0x12d42c44bfd89aa) (w 0x2ff42b3855f025e 0x327610c834c98f7 0x4440138d4d8776 0x110c0ad80951ab2)))) (q (q (q (w 0x21a40978d5d0a4e 0x35626aac5670abe 0x1c2c30a816104de 0xbbc1c384ee9ac7) (w 0xd641578d3d1222 0x35644b180d30192 0x1bf433f861119ce 0x126402b86431ac6)) (q (w 0x263436884af0b12 0x1c4c363893d0d8a 0x149c361871512e6 0x190c02b811089df) (w 0x19fc3858d630776 0x56c6ac80950932 0x4441c18d4c8da3 0x9c368805900b6))) (q (q (w 0x15840ad80951ab2 0x137420b852709de 0x1b1c23584731aaa 0x29344c98c7b16b6) (w 0x1b5438a89731352 0x284389899b02d2 0x263445586c30d8a 0x12fa050c6c50d86)) (q (w 0x3a20b4c45f08c6 0x170a231c0c5016e 0x4462844ef8b62 0x354438146d191f6) (w 0x442526c8fb0e0e 0x15c2c44c51812a 0x157c09781109a9b 0x5841e14d558ace)))))))) (q (q (q (q (q (q (q (w 0xbbc17f89169ac7 0x35960cd8918922f 0x12626b3c9c70141 0xad44954d69895e) (w 0x195468b4d6b925a 0x1744f380629adb 0x12542468107021e 0x1b0c49e49e791f6)) (q (w 0x21f437c4d6f8d8e 0x108c3ee4d718fae 0x33c08580969ae7 0x35de0e481fa9aeb) (w 0x35e60b1816505c9 0x309a6bdc0711259 0xcc45d44c2789aa 0x35fe0b080969afb))) (q (q (w 0x1c0a6c0c2950d69 0x52c64f4d838ce6 0x1a6264fc5530a96 0xbf44954d8589da) (w 0x362628785c69b0f 0x24da6a4c5f51a91 0x41c1a94d8b8caa 0x363e0ae85609b1b)) (q (w 0x363a6c8c4170a49 0x114c2924d8f82ca 0x365626e85249b27 0x31426cbc18f0499) (w 0x1a0c3854c5182b6 0x366e06882ea9b33 0x88a513c5ef144d 0x125a6cec01b0922)))) (q (q (q (w 0x2e5a24bc4dd082e 0x1b25cbc32d0e3e 0x23ec0098011002a 0x184c138822080db) (w 0x15d42b24d9f8c36 0x192c6938a8a9b43 0x1bdc5868b6e9a4f 0x4943ac8a769b47)) (q (w 0x13440a6823107a2 0x27640f282c3058e 0x2dbc2e982d705b6 0x28744e987a30f82) (w 0x66c2e3881f1052 0x53617881bb0b62 0x2e921e8ca851469 0x9c438544d182ca))) (q (q (w 0x31423d1c3bb069a 0x28e42af8a77825e 0x2e962708a858ace 0xb9c2ef8d510bb9) (w 0x546104d5191f6 0x274430a4c2191f6 0x23ec6184da591f6 0x26ac1c8896e9863)) (q (w 0x1c146a382ea9b4f 0x23ec00a8c1e9b53 0x36ae18f8bd0983f 0x1726d6c2470359) (w 0x36be47d85790aea 0x1782583c31f160d 0x4400a8013007a 0xb0a6d8c8fb1062))))) (q (q (q (q (w 0x36ce0ce8a1b046e 0x13442ac80110225 0xd3c383827109ce 0xea438286eb069a) (w 0x1726dac8fb0e22 0xd341a78217020e 0x14144e14db791f6 0x23ec4f54db98a06)) (q (w 0x274647d89d093d7 0x283202ec8fb00b9 0x23ec0214a0d91f6 0x11e47d80468087) (w 0x27b2147c8fb051d 0x23ec52249ed91f6 0x18e647d8638948b 0x236a5d1c8fb1745))) (q (q (w 0x23ec00a48db91f6 0x4647d8010802b 0x228a009c8fb0025 0x23ec46948a391f6) (w 0x22b647d88ac91a7 0x2a3c2c8fb0f09 0x23ec67d400b91f6 0x9c43348c2091f7)) (q (w 0x42610c6130c36 0xd3267dc6690cd6 0x8dc6834dbb8426 0x36f61d182e29a0f) (w 0x1724f1c47913c5 0x1726dfc37506e6 0xcf26e0c36906ce 0x2e361c586d3171a)))) (q (q (q (w 0x225210dc21b0025 0x250a39fc6550e7e 0x24026e1c30f05fa 0x370e6e1890505f2) (w 0xb0a5d0c3731741 0x17253cc3d914f2 0x15842af8107091a 0xde41bb805c9b8b)) (q (w 0x1ab4353824c86ef 0x371e0e782e686f3 0x2a226e4c5e919d9 0x19741cf4dcb8636) (w 0x37361dc870a873f 0x1c0a46dc8db0a59 0x1a0c3684dcf8e52 0x1e142964dd18d02))) (q (q (w 0x1a0442c478583ae 0xf20eac1d50026 0x374e22884530022 0x1b423cac7950ea1) (w 0x14b26eac66f0ce2 0x9dc0094dd781a2 0x201a6ecc4e702ca 0x1ad26edc011002a)) (q (w 0x136403b4ddd84d2 0x29143754077938e 0x37861d1834e9bbf 0x177a6f1c4510bc5) (w 0x1240704de59a8e 0xf046694de7863e 0x37446f1803899a7 0x378e66982eb1b36)))))) (q (q (q (q (q (w 0xf26f4c0d31ba1 0x113446d4deb88a2 0xa5c0fb48db802a 0x37be0e582ea9bdb) (w 0x37c6065831b05d1 0x14aa61ec53f1879 0x1c0c1e08de9141a 0xb842f14df38e0e)) (q (w 0x374c69f806511b6 0xefc1e086fd03aa 0xf1c6f5852c83ab 0x7560ea870b1bd2) (w 0x375c38585d91b35 0xefc1e08dd28bb3 0x176600b8dd70bb2 0x7562ec81d51be5))) (q (q (w 0x169434187011a85 0xefc69f45d983aa 0x16942d385d90e0a 0x148c45c45d983aa) (w 0x350c0eb82eb1bc6 0x16942ec86ff0df6 0x10421341d583aa 0x134411e82228bb3)) (q (w 0x31c246dc15f06aa 0x20c2638cb2b0c42 0x16943684d438b4a 0x378e4e38a2d0b4e) (w 0x2eca6a1c5a71a85 0x3243684bb381e6 0x149429384531bd3 0x37d60d282d09be7)))) (q (q (q (w 0x35da6fbc6770e15 0x19ac3684d778346 0x2cec2b24df98cd2 0xc6c0bb4dfb98fe) (w 0xe8c08683f907fa 0x27b41bd857d006e 0xa8c2f481fc9bfb 0x2d3e2dc8b4e9bff)) (q (w 0x17426edc0131bb5 0x28f43694e018cb2 0x79a702cb6f1c07 0xe02703c19b05fe) (w 0xf2a1c0c05900b6 0x56c1aa4e0984e6 0x12344514e0b82c2 0x4dc1a948a380ba))) (q (q (w 0xb9c4744e0d820e 0x172707c2ed05ea 0x1b2421a4e1186ea 0x24dc4d98cea9c27) (w 0x33aa70ac92b1272 0x26a44b989a30606 0x385670a893a9c2f 0x247270bce171359)) (q (w 0x30d44c44e199656 0x268a70dc98f130e 0x38764d489b1186a 0x93270fc59b0abd) (w 0x16cc6434e21853a 0x248c4d389391c47 0x15742924923933e 0x31fe63f8e1f09ba))))) (q (q (q (q (w 0x26c44d1873f1335 0x536156814c9c4b 0x266c4938951127a 0x1ad2713c8dd11f2) (w 0x38ae1528e298e46 0x2682716c8230b8d 0x27f43694c1d983a 0x26b45368b5113fb)) (q (w 0xf9c1f286b49c5f 0x38c643f86f487cb 0x1492719c1110ac9 0x16e44c24e3588ba) (w 0x3d44864e37930e 0x24364af896f1272 0x2da71cc5b90ba1 0x4c607280e70262))) (q (q (w 0x38ee4d48ae31345 0x258a71ec07112c1 0x4ac0884e3f80e2 0x390e04d89629c83) (w 0x158a719c0171c65 0x38cc722c16502ba 0x25d468d89ae9c67 0x28fc43686f51252)) (q (w 0x162c2e3881f104a 0x1bd45a9492996a2 0x162c2e3881f147e 0x392654986f49c8f) (w 0x10d456680591c65 0x9bc30a4e338036 0x296c4b04e4b84ee 0x16cc7234e4d80e2)))) (q (q (q (w 0x24a2727c9a5135e 0x24a61c28cf713ca 0x26ac4a982f919d5 0x391a4f2c9a512ea) (w 0x1b4c17681f7031e 0x279437a887f14d2 0xe144d689290bea 0x24a667b8b510b16)) (q (w 0x26ba728c3470ac9 0xd1c37549e593ca 0x1b4a729c5650e4e 0x17d47294e559b86) (w 0x24a4365818d035e 0xeec1d2821914fa 0x59400983b504d2 0x268c31089a89253))) (q (q (w 0x21fc4118e3a9ca7 0x162c72bc9b10dea 0x39643658d1c9cb3 0x22e449485f70be2) (w 0x4c53e82190776 0x11742af81651bb2 0x10cc02d8cf708d2 0xe1420d8435159a)) (q (w 0x24a67198c7f0036 0x34761dd83bd0025 0x9cc719c2190319 0x39762ce855e9cb7) (w 0x397e7258c7f1676 0x39862f486cd035d 0x398e4d18c351351 0x10c402c81111bf5))))))) (q (q (q (q (q (q (w 0x3996033801b002e 0x9dc732845d1171 0x39a629f89129ccf 0x162c4d68b511c92) (w 0x1b340d781f51752 0x390409480570d92 0xe1420d8dfb0222 0x2cec6aa8e671cbe)) (q (w 0x6340c7801718fe 0x19c139826f1cca 0x392c49486c51252 0x397e63f8d8f0026) (w 0x3984731ce6313c9 0x6c20d843100b6 0x157c2c583b5074a 0x396c1dd86c91676))) (q (q (w 0x31fc4948d8f0026 0x179c7314e5b9cbe 0x162c1da841b1cb6 0x1b241d28b3b0abe) (w 0x24a46c780130776 0x38a272dce5f18fe 0x38ba714c4310966 0x10bc2fa805d1b2e)) (q (w 0x1b3472b8e290836 0x6c1c2841b1cb6 0xe94134826f04ee 0x41c6c780130776) (w 0x31fc59d855f0b16 0x24a46fd83470d92 0x392c49486c51cbe 0x24a663f8d8f0026)))) (q (q (q (w 0x31fe22e84130865 0x10da6cbc4b30d69 0x218a714c4670966 0x38be21984370032) (w 0x24f44b9885b124d 0x14d44c34e5b92c6 0x14c44c64e5f92f2 0x256429989029cc3)) (q (w 0x2b844d4490380e2 0x39040744ae19346 0x399637f87229cc7 0x398e04a8e6318b1) (w 0xf94733c3eb0a52 0x1ad42f88e650756 0x9a413b8e2918fe 0xf960338e2f08d2))) (q (q (w 0x39964d88e431add 0x14c44d64e6b8bee 0x39060498e409cdb 0x395a736ce6d1c35) (w 0xe1420d83e50b3a 0x2b342b2855f0b16 0x4b469b843487cb 0x1bfc37586cb16ca)) (q (w 0x391a5b2c0670762 0x2fe403889611aca 0x15c09681a905a2 0x2d4429482df18a2) (w 0x39041c285e70bea 0x269457189aa9a6f 0x1bac0968c5095c7 0x106c69b87270a52))))) (q (q (q (q (w 0x2d941e28e2f18fe 0x24a42b283e50abe 0xf943618067159a 0x34de38e86b496cb) (w 0x7da1f3c3e71ccd 0x1b2c3758dad07c2 0x1b0c2f185fb07ce 0xf945b283ab1a6e)) (q (w 0x9a42b28e2f08d2 0x24a4033827704e6 0xf867148c7f159a 0x5400888630869) (w 0xf9e298895887cb 0xf942b2486380e2 0x399e566856496cb 0x39147338e1f07c9))) (q (q (w 0x26b21f0c3e1159a 0x1bd443f8a690da6 0x1b543914e1f9362 0x38a420d8e590d6a) (w 0x127624e898e9ccf 0x29a43698adf129d 0x38c624e8e310f8e 0x25c24dbc9b3136d)) (q (w 0x26de4db894f05de 0x38c4737c0bb0a51 0x26dc718c58b18fe 0x399c36586c317f2) (w 0xeec13483b50abe 0x2b341c28277074a 0x166c00a4e6787c2 0x39ce2f68ca09ce3)))) (q (q (q (w 0x2272728ce510dd5 0x2b342b28e75821e 0x39e60d5824c9cef 0x39144948e711ced) (w 0xf84566855f1cce 0x157c6ca8b3a87c3 0x119c25982aa9b2b 0x1b3470b8e149ccf)) (q (w 0xec435a86c50836 0x399c6ac8269077e 0x36542d087010dfe 0x1bfe1f08dfb02ba) (w 0x268c6cac6551335 0x1ac59d855e9c2f 0x1ad436287229cef 0x9dc134806b1cce))) (q (q (w 0xf846c786ff0792 0xb9c1768e1e9cf7 0xb9c18f88729cfb 0x178c22e85230bfe) (w 0x249c34389a89cff 0x17b44d189731362 0x18a343c41b1cfe 0x1174215852901a2)) (q (w 0x39fc36285f89cff 0x9cc73b8e7b0d0e 0x24a41e483c504ee 0x1a1e37f83e11b1e) (w 0x1b44068844d0079 0xeac2938e7b8a4a 0x4444e4e819b1e 0x3a162cd8e83802a)))))) (q (q (q (q (q (w 0x363c49483ab1d02 0x1b3471f4e878d0e 0x2fe417a89509d13 0xe144d68e1f0d9a) (w 0x399c35a871f0b16 0x1ac13b82691cee 0xf846c78e87079a 0x24fa743c6870dfe)) (q (w 0x24d24a9c95305ea 0xeac7424d8b9b16 0x35966b2892c9d17 0x363c7454e8d80e2) (w 0x14ec4d74e819d02 0x106c70e4e8b9302 0xf3473b8e8f8b16 0x1bfc3438e871d02))) (q (q (w 0xf843648d8f1252 0x2cec20a80648d0f 0x29f43688e7c8dff 0x1b142c583850b36) (w 0x356273bc3b50772 0x17e273ec3bb139a 0x399c36287230d6a 0x195437c4e818bc6)) (q (w 0x104c2158e809d0f 0x3824035826900c6 0x39dc73e83cb1956 0x1bfc2af86c91b1e) (w 0x1a1c4948dfb021e 0x166c6ac4e0987c2 0x1bfc2af8e09074a 0x1a1c6fd810f0d92)))) (q (q (q (w 0xf8649483e11b1e 0x3a21e1c06b0785 0x215a343c0e105be 0x2c345784857855e) (w 0x24ec157833e9c13 0x2bdc4934e7792c2 0x1a2c69f4af792c6 0x4426f8d009cfb)) (q (w 0x27cc37f855e9d03 0x2c365868cd08dff 0x2d92748c2770c25 0x22842af4b65959a) (w 0x2b347228e9116ca 0x3a5672583e09d27 0x3a5e368803d1471 0x363c4e780150022))) (q (q (w 0x3a6674a892907c2 0x159408880571b3d 0x363c7424e9b85ee 0x26a74ece951252) (w 0x1b446ed82e70632 0x157c2498a7d00da 0x2fe474e83cd0792 0x3a4c6c78e990d9a)) (q (w 0xf3674a892907c2 0x18a1f4c3e90021 0x1a32749c2771376 0x307a74cc5f10bd6) (w 0x20740328e990a62 0x1c0427380150866 0x34042af8e930c26 0xf844948acd1c8a))))) (q (q (q (q (w 0xe42954701879a 0x3a4e6848e45807a 0x3a4a74cc2f90da5 0x24a41f083cd13e6) (w 0x15941a5861a9d27 0x3a0444e4e9d85ee 0xf844948e9d0856 0x363c1e68e931d2a)) (q (w 0x57408843cd8e02 0x16742b343e1825e 0x159a380c01907c2 0xb400c892987c2) (w 0x3a5656683cd1d27 0x1cfc70f81e31c8d 0x179c2fa899b124e 0x26c44d68e1d0b66))) (q (q (w 0x78e2c583851346 0x26a45708aa71335 0x17c42f589b116a2 0x3a542c5838503c6) (w 0xb4566841b0e02 0x1c061e684b9086e 0x3102553c6e10d69 0x63c4868e4f1526)) (q (w 0x2c1c16f81f70d96 0xe141d581790a52 0x5942f18b5104d2 0x162c70d827704e6) (w 0x63c7248e4e85bf 0xb7c1e28a45049a 0x2d44134826f070a 0x162c13b82730bc6)))) (q (q (q (w 0x9a42f18aa70bf6 0x15f44f6827704e6 0xf161508d3685bf 0x16740b282df1ce1) (w 0xf8438085670d86 0xb421b801908d2 0x106c5668c7f1c52 0x159a16fc3cd0972)) (q (w 0xf86034815d1676 0x266c4d487c3124d 0x1c064b1895112e6 0xb7a3e1c2771bb9) (w 0x249a16fc3cd0a32 0x25444cd89ad13aa 0x2b3474949d592c6 0x1c061ac87009527))) (q (q (w 0x2a4e1e685191525 0xb400d88a10029 0x155c74881650a32 0xb7e16f83cd1526) (w 0x18a450c4e70029 0x33444c24a93831a 0x25fa553c987131e 0x9dc2f14c418a76)) (q (w 0x5942cd8a7d002a 0x391e03889649bbb 0x24a229ec53d1211 0x1a32494c019092a) (w 0x39262ab861309ce 0x1a32727c34b0acd 0x85c30a861b0926 0xb41e64e919c96)))))))))) (q (q (q (q (w 0x3a562ce85249d27 0x3a4e1e685191d25 0x167474a8a0d0e05 0x3a7e0098e849d3b) (w 0x3a861db85250b36 0xf2c0b081650a55 0x5941f04ea39d42 0x28b42cd86d087c3)) (q (w 0x17d42184ea5938e 0x168433984e89d4f 0x3aa61dd83bd002a 0x392c4dd86690029) (w 0x10dc20d816503c6 0x38a475483cd0972 0xb7c74984150826 0x1a8c27480149d57))) (q (q (w 0xde61bc824d0f86 0x2a9a3e1ceab16b5 0x171c40f8a3f0a62 0x35b44b84aa796a2) (w 0x26844928999129e 0x9340c78aa7135e 0xe141378269076a 0x2a9e1b98ea91d46)) (q (w 0x6ac2b3834b06f1 0xf1400a86cb09ce 0x106c1f08aa7074a 0x3a4c20984150036) (w 0x10dc2fa85e71c52 0xf344f683730972 0x186a1bcc7c305be 0x27b41bc83c5842e)))) (q (q (q (w 0x105416f83cd0f86 0x14641e643799d26 0x168400a437986f2 0x2d6c0f187c38776) (w 0xf3425c84370836 0x78e16f8e9307c2 0x3a82553cddd0a49 0x15641a94d6d876a)) (q (w 0xdcc1e5826f0a4a 0x166c2744ddd93da 0x35b46ee83a5002a 0x78c5538e950b0a) (w 0x104c20a82df07c2 0xf3471483791d26 0x159c0b288a083c7 0x186c72589bb0696))) (w 0x4e9882a 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,15089733908562725355524),(5,999919526484476058),(6,76473450290568017609162921),(7,188186231035255645813549957124),(8,113261375897747),(9,113261375938718),(10,113262785314974),(14,1080970574069645424),(19,106663500726409),(20,98966449619093),(21,12080996517),(22,121510263562434),(23,145140366901257),(27,1139516821147672730),(28,106663500767378),(29,106663836401810),(30,109414427410578),(33,13423018121),(35,11275534473),(36,13423149193),(37,131954281685163),(42,15089778950057228369924),(46,13691617436),(47,14942214005766452543494),(48,106663500832914),(49,106664373272722),(50,113812473921682),(54,927843789497942074),(55,1333096279584350225),(56,139650057699387),(57,202317723713553),(58,4169446090902021226537),(59,69823325328075872181706888),(60,105563922088088),(61,873790697559441448),(62,130306155331784),(71,1072081766720310875290756890643),(77,92367500042293),(79,11363460092572981239833),(80,17114800358),(82,10182981046451145187346),(90,131955422773452),(91,954862087519248530),(92,954862087519273109),(95,1252017190694215698),(99,869295895434485913),(102,105563922088085),(106,819742003801809042),(122,3136239260595223175193),(140,93090424349583742737989661),(143,3858156880637391879129872562009310750438457350),(147,124522753891449939326877716),(152,64079857652126527008161928),(161,210015244001311),(162,1062978719642673354),(164,14647124667723489001476),(166,255036201971791824994812690438),(167,115463853326510728799469599),(170,954869236425367636),(180,71334740848004541286244489),(184,11216124826914795126824),(187,88521290514584),(188,105563922088092),(189,1080969475564880040),(190,195720317820963),(194,93997598262078939068661795),(200,11363446580124026429460),(201,2194800032385321308686015562851482927395126465505192361988),(204,210470662604424519479910858758),(207,10773132750418941878306),(211,98967523492005),(212,94569275629730),(213,98967322140834),(214,98967590576290),(215,98967590600869),(224,10846928735012546469922),(225,10847144907794660253730),(234,140203236188214),(236,819750800968704162),(237,1035923583082487970),(238,1035927981531652258),(241,614089594743031565091272695999),(245,7121289991998452179101),(269,1058459173606678686),(282,10920747242002669969446),(290,8855509141296394911912),(298,6491123774564741343056225133461536),(318,14647093112288856678418),(319,500914421684394344904658361086213282119684),(320,18776927656597554358921924727409786884),(325,11215908654132681343016),(326,6166585413865649138679527527186440),(327,1148549312122773662),(338,864788446912544936),(339,104465954168979),(340,1080969476504428716),(341,114912791199944),(347,1878054926387961875),(348,118779101842672837326028818),(367,8707912661913830940858),(379,13624737989),(389,11806208974138462511129),(412,11363577187812761837597),(413,1769969080590188548),(429,130857387499686),(443,112163139592373),(444,74962293209728156698190015),(448,1135019818724311220),(463,117572721930475793989894150),(481,7637816842660053696670),(482,1062978718233223341),(483,1040435979809480854),(486,8707912662465063198911),(488,31132348864494847419252744),(496,1053962722549948575),(497,1157531219791372454),(498,64080669385445107446300827),(499,116560715784250),(500,71032583247640517277892755),(509,5152356036069321987485702773211296),(519,99740549559793661095010370),(520,129660910084843282132140099),(531,11953868503918762827842),(536,112163609419970),(537,116561655931074),(538,116561924366530),(539,116561924391109),(543,1468216364308684866),(544,986402131338100931),(554,1035941177416278210),(557,11806208973589243666463),(561,524942193886252037747258876040),(587,119860459299015),(590,139654621462654),(596,126941195970631135958483012),(603,1035934577795940454),(608,1071986469458256035),(609,12175328514744127152194),(611,1657386792527847503),(614,128657827389637),(616,122608164495519),(628,71335294313374398174191803),(631,195720318345284),(633,4169459615997574684745),(637,131955422773448),(638,1035941177416278213),(639,106115154305177),(645,14757800629119163580434),(649,881506398395621404264207106084),(670,116558433779785),(696,14499559723433250127876),(704,138553297944788),(706,1144046262788374758),(734,1612349146650714147),(735,1896074272699867186),(741,23891640325),(747,132507124949193),(748,802210535703354209212077121545),(770,90069069184355891866329122),(779,13490479254),(796,139104396091548),(798,138554573168874),(799,1071985916682657967),(817,93694038668630720082337819),(834,195720250826797),(835,7047480482860056608904),(841,9298023808193998979221),(853,1622111),(864,237501088940082),(872,113261375897751),(883,17614096474918247351157474233877225490),(895,70730351792736861527957666),(896,41875550215040179770996641308596461621),(902,1148557009912447198),(908,116560313131060),(909,139100301500468),(917,14351864145614343290884),(918,117570471166459236979884036),(919,14499438098204019703812),(920,8855473082259450224692),(921,14647012050793696116740),(922,14794586003383372529668),(923,14942159955973048942596),(924,14794631044877875544068),(925,15089787958356128956422),(926,544994935116857380),(927,572015983461122086),(928,3481897),(929,3514709),(930,3547457),(931,227055728476210),(933,3252489),(934,14315015698961427202052),(935,1541621601013594069809542570573828),(936,14610163604140780027908),(937,14794640053176776130566),(938,14942204997467551956996),(939,1062180362358285082164988190740),(940,14351918195407746891782),(941,1925044882429983957060518835195988198909772343714011807750),(942,14610172612439680614406),(943,126033911165968225795260436),(944,124825206662251983023669283),(945,1582186424452580546205703156662278),(946,130869835760325128897200163),(948,3219733),(949,1391682111429992518),(952,3252503),(954,3186971),(955,3219739),(958,127243058301481241373081635),(959,126034132481866612198375459),(960,233103042428978),(961,136355146301539),(962,8523395661787611512982),(963,231453774987314),(964,235302065684530),(965,3514715),(966,3547451),(967,3383643),(968,1724210330074572507794143667339268),(969,3219749),(970,10810134324956612395012),(972,3252519),(975,3449129),(976,4464607518428148195369),(977,1148539963388158127),(978,3186987),(979,3219755),(981,102266125508775),(987,3416379),(989,544968544220520489),(990,3449141),(992,3547445),(993,77077249234685017944711326),(995,3449143),(997,3547447),(999,15348263060567642005554),(1000,3416411),(1003,229254751731762),(1006,495455339551440964),(1008,873797294629208116),(1009,14899470489),(1012,70730351788226115544826010),(1013,3219787),(1014,3219821),(1016,3252549),(1019,3252551),(1021,8486367034861421453376),(1022,3318091),(1024,900826588974825544),(1026,1053948976305422442),(1027,1144020968852832382),(1028,3416405),(1029,3449173),(1030,4464364296557258113044),(1031,1116999371088609400),(1032,138551485546642),(1034,873798394140835894),(1035,927847088032825408),(1037,3514721),(1038,954869784503271508),(1040,1058450378654703779),(1041,3449189),(1042,3481957),(1045,14094924830807268638823),(1047,197370860912702),(1048,113261375971486),(1050,3383659),(1051,3416427),(1053,3481963),(1056,10847144907794861588519),(1059,130857655943341),(1060,77379480572492335946268831),(1061,38387564223372722646269993),(1064,9298082356639026282652),(1065,1058466322244468931),(1067,11584848046354197815322),(1068,130857387548838),(1069,1387144423317872681),(1070,9187311813598091051032),(1071,9298240007917838893258),(1072,1071983717927633042),(1073,9371900854832117121145),(1076,9298154425228381888692),(1077,1071986469458288813),(1081,16644636824),(1082,139651399532569),(1083,1720444882952609847),(1084,38387564232380472663433271),(1085,195720318378052),(1092,14094177265709348806750),(1094,1004404981955256466),(1095,109411956125732189210689610),(1096,14094177263506634293307),(1097,864791192536604731),(1098,1612358492768493606),(1100,136354341650615),(1101,23892639749),(1102,13020446866),(1105,8892402629446632571036),(1107,120960977551519),(1109,16913072213),(1110,8892402629444485013660),(1111,17613853160288775911932482322849480708),(1114,128106796474565),(1116,1071983718196175011),(1118,131403384914083),(1119,122606352302232),(1121,89464975092337560468619289),(1123,140754603090127),(1125,819747501359702073),(1127,279798931323641768027426439172),(1129,1071985916682657955),(1131,1044957722989633672),(1133,70730388551099426396192927),(1135,11437260581316170539046),(1136,819754099503210553),(1139,927840490963058740),(1140,927841590474686518),(1142,11806344084877002375224),(1147,93090424327064095132295193),(1149,1139541013624791229),(1153,9371900854832117121176),(1158,594269254159323561075246014526),(1163,819747495520706613),(1169,74962256307203669542961260),(1172,71032583252144118314819770),(1193,9371765743541136859193),(1217,67405731997307390244651154),(1241,864790092622274615),(1242,864791196093849657),(1243,9150449851756030926901),(1244,13289054361),(1245,1071986469458452675),(1246,4464553463685533065266),(1247,14462598659850004201478),(1248,1582191371073917402547305542893572),(1249,2089281327771555914135819929124868),(1250,986402131136774339),(1251,15503966409),(1252,1720444884026351671),(1253,869299194237984922),(1254,1148538865957069002),(1255,1148547112361484495),(1256,139104127639708),(1257,3383607),(1258,623996741686987809061907972152),(1259,954869784503271545),(1260,886454532439454422123831173156),(1261,1062978719374139562),(1262,115708633757849303062952971453800430747652),(1263,1612350796187099174),(1264,14499483139698522718212),(1265,145655974592827369775372087065332959723524),(1266,628948502213280389916307472452),(1267,586854611093760847591421329563),(1268,1720444883825385566),(1269,1139541013624758459),(1270,139103053766828),(1271,93695551328666912121307177),(1272,869298094726176922),(1273,999920078253678739),(1274,140203705983135),(1275,3481959),(1276,2941239),(1277,13909115278344526905364),(1278,544989435545452580),(1279,1148557009375576286),(1280,1148557009375445199),(1281,1720444883825385563),(1282,7010609527555657932954),(1283,1067474072664383642),(1284,1630363545428901930),(1285,1148554810352320734),(1286,131404995747998),(1287,1085496718316355754),(1288,11806208975238779543577),(1289,1630365194897940522),(1290,1071985917487964323),(1291,9187383865151929393302),(1292,1342104578082299938),(1293,195720318345252),(1294,3383655),(1295,9371810780636921716795),(1296,12765570287405265018909),(1297,1121523314298765478),(1298,116554340130821),(1299,127007083274406),(1300,4685954936513512489010),(1301,1228871),(1302,15503794326),(1303,954815353442451480),(1304,4686017981958547005481),(1305,11400367093718708535338),(1306,195719982514212),(1307,207264854605860),(1308,140202431004822),(1309,4464621033075992297528),(1310,3088743),(1311,3383679),(1312,207266465562718),(1313,2924853),(1314,139101912703165),(1315,1058467972921188506),(1316,869299193969549462),(1317,210015244476478),(1318,1153061707239186583),(1319,1400655222199984169),(1320,129207314800794),(1321,169881123831858),(1322,1724940787072729136),(1323,77380144655278989221634208),(1324,4685896368825286697001),(1325,1693453527530406009),(1326,210015244378174),(1327,9371950397727291392174),(1328,544992184458739750),(1329,25703686200),(1330,572023680512041015),(1331,3137883),(1332,3449209),(1333,210563389489188),(1334,864790095776915513),(1335,23891599365),(1336,3416421),(1337,572023680512278584),(1338,3416373),(1339,121508518387863),(1340,160950945671164982053787009060),(1341,886427939687426135477235540066),(1342,113262516822174),(1343,130857454854345),(1344,1153061707843354831),(1345,140754603008207),(1346,9408839397119228428474),(1347,1085498367583641769),(1348,869297544769233046),(1349,1612358493171146790),(1350,196819494158374),(1351,196819964190790),(1352,1612358493171146822),(1353,7158124924003725639826),(1354,10921224623562902765576),(1355,1607854893543809118),(1356,1720444883556876367),(1357,986392784549527699),(1358,11363446581224343371796),(1359,1153058407294771353),(1360,1720444882952658999),(1361,60755606814114671471345814),(1362,77682819034727140338393290),(1363,1040451923734978751),(1364,132506722296015),(1365,1720444884026400823),(1366,130857387474983),(1367,122059683864726),(1368,828762948092846230),(1369,70124486727690471777525896),(1370,70729171056983362176868514),(1371,210022760964190),(1372,1148550411634417830),(1373,1148557008100139191),(1374,77380661380308926490812592),(1375,9445602263833278406807),(1376,3456766604104390090580079209756419800803966982),(1377,116560447348790),(1378,1040437629546848425),(1379,1085495069048692899),(1380,70126220762173494508462216),(1381,1117025214779031651),(1382,14228742341),(1383,470968576149796767899684002923542193684484),(1384,1252017190694215701),(1385,1071983718397690025),(1386,11363739320698083385380),(1387,11806208973589176557600),(1388,11806208971939909074975),(1389,14093884488297558319159),(1390,7343049350197241128486661276581930),(1391,11437260579666835972118),(1392,13135216819544397725764),(1393,13135225826743652696132),(1394,38387453335714659312222246),(1395,195720251088973),(1396,120960977551455),(1397,109963243364404),(1398,1657386792527667248),(1399,11437274092115052650518),(1400,1612358492768493638),(1401,210563725279268),(1402,70730351792736862132076738),(1403,1135009372759720063),(1404,855785096552505513),(1405,1071983718196240547),(1406,1720444884228071518),(1407,13577312605488510672937),(1408,1765453939715137602),(1409,936859236566106183),(1410,1612349146650828835),(1411,824251651280019592),(1412,869295344135118984),(1413,3449191),(1414,1616862092395864126),(1415,1657386792661917765),(1416,38386863053415099488682022),(1417,93090424309049696622772249),(1418,13245014476742717653014),(1419,195728975347780),(1420,230905965559902),(1421,1603340847884443689),(1422,11363487116369903132708),(1423,1612350796187099206),(1424,126458065084500),(1425,628946084214071732560241180846),(1426,206716306726965),(1427,11437981158905817260082),(1428,70730351788226115544768659),(1429,1603343596931948585),(1430,1720444884026400827),(1431,3481969),(1432,1071984270166532259),(1433,4685981958111276613694),(1434,4685981958111276711986),(1435,1818695),(1436,15385620501941931622450),(1437,128656686538949),(1438,129758144053359),(1439,70730351788226115544473747),(1440,631421359313030172756741046430),(1441,13577312604387119996969),(1442,195724143591527),(1443,1148520721598955670),(1444,11363464597822077575204),(1445,77078319276470424458477755),(1446,116560313409685),(1447,4169446102448839639090),(1448,15705358435),(1449,139652204839033),(1450,140754602672287),(1451,140754602614943),(1452,102266795630643),(1453,1135029166586626245),(1454,1153061708514156719),(1455,14899732639),(1456,210563054059570),(1457,11437274092114985426982),(1458,544759813796538558993397039262),(1459,544968543952085028),(1460,14094177263506634424379),(1461,11585127268431583174682),(1462,1040435979876753577),(1463,196819964190758),(1464,14027448518),(1465,1058459725174702275),(1466,116558434082900),(1467,1062978720179642575),(1468,9445818463007429746864),(1469,140202632265839),(1470,905331286368460871),(1471,1153058407294894249),(1472,10805797016),(1473,7416419872882147139734),(1474,140203706245310),(1475,855787295844130979),(1476,14899814595),(1477,38387010757986372278476850),(1478,314473342382876910356147879978),(1479,1053958868621434964),(1480,1058450378654703791),(1481,1720444884227596335),(1482,16711843924),(1483,136905372475561),(1484,116561655308372),(1485,210015244214303),(1486,210015244181535),(1487,115463853326510728799469615),(1488,1139539911093215405),(1489,132507057873052),(1490,77077839544019370745839802),(1491,8744815157811736830106),(1492,7416419872882147139732),(1493,1878054926186668085),(1494,1703910586891928834940339568640004),(1495,71939757236704607144108230),(1496,77378373745326615895974041),(1497,15121510078609214046209153087049875460),(1498,2150098839976533167854894152990724),(1499,1703885825068828578298268649308164),(1500,136905171460297),(1501,7158066364011812626543),(1502,83418980899165915859558418),(1503,228706942304350),(1504,1724948483855409222),(1505,1116998264529788969),(1506,38365611197765780921311502653806152128594427559940),(1507,15121652085187000624538223610226065412),(1508,13208440772759499759657),(1509,11806425149670160670745),(1510,11363487112521276825641),(1511,11363739317399145783337),(1512,104465954168985),(1513,106115624263833),(1514,1144041864204861641),(1515,14499523693536048365572),(1516,4686017989107923009592),(1517,2089281327771039405301756061679620),(1518,1878054926790713394),(1519,1878059874593038386),(1520,14899667097),(1521,13134590733973505613865),(1522,11363577187812560371741),(1523,119860995498074),(1524,1745016),(1525,1818647),(1526,127007083389081),(1527,16912678997),(1528,1693459025088544889),(1529,869295344135118996),(1530,277331515939561721611654660100),(1531,202317723713613),(1532,1474612),(1533,911215751445790194745162973224),(1534,16107839691),(1535,116561655005209),(1536,1878059875398467634),(1537,14351949740946371952644),(1538,1801489334609272867),(1539,3137851),(1540,14093884491596093153335),(1541,139102851629146),(1542,1085496718383702214),(1543,132506923622601),(1544,116559507824680),(1545,16913473620),(1546,1720444884228071486),(1547,1603340845535633449),(1548,12282175583),(1549,1153061708111528111),(1550,9150639029325103300719),(1551,9150512897751291936888),(1552,596758434229790089760484769832),(1553,1270064574820999191),(1554,8855473099851636269140),(1555,14027415752),(1556,98966248038452),(1557,11437553315291949621270),(1558,118479416146543790858043398),(1559,136354341511253),(1560,112162871140533),(1561,911215751445790190896872276008),(1562,572019282264440900),(1563,16644743288),(1564,855785096552505507),(1565,130857723322443),(1566,1035949972367810662),(1567,11806208975238712434713),(1568,16913072249),(1569,12282175559),(1570,83419239239165634297397269),(1571,1342130966160039973),(1572,77380144857966262831554733),(1573,12765570287955625025562),(1574,1085496718383702182),(1575,1720444883556851791),(1576,102265051635863),(1577,8560194582591139291289),(1578,11437233557518980341782),(1579,14462675234789779685392),(1580,100065961246871),(1581,1927017100693637863179502787624964),(1582,778311),(1583,1468216364308684869),(1584,229253677752355),(1585,837759151493054619),(1586,486442641329258546),(1587,1459212463790161989),(1588,1148521271623344298),(1589,15532464787827211018276),(1590,107605761626473150496022564),(1591,3023205),(1592,4169459615445604016169),(1593,139641936584745),(1594,1342104577746755623),(1595,104466155413658),(1596,170980635459634),(1597,9298239999120672194769),(1598,122608432717980),(1599,128107333345477),(1600,1724175665335251888982071854546948),(1601,89464679908407982143356964),(1602,1751954682080706564),(1603,544994935116832809),(1604,93696436785893249061896230),(1605,1062978720179380399),(1606,869295345141883030),(1607,1697926884815806519),(1608,210015244656719),(1609,1139516821349032106),(1610,1148557006153932970),(1611,72241988691608263229661343),(1612,93090424327065194845323289),(1613,12175256455500821782597),(1614,855787295844196515),(1615,7018411948854286449054533474811925),(1616,71939609554645283163668642),(1617,1630372891680661546),(1618,1121528811856863416),(1619,70729097265496320885670042),(1620,1148547110146531482),(1621,9372022455321329320094),(1622,1071985917487964335),(1623,13208364209366475989071),(1624,8228184716111026249864),(1625,1058450378587496602),(1626,7084252369969044684936),(1627,792374714829109685930913316909),(1628,1148521271623278762),(1629,11806208974138999431207),(1630,11363464596172608692259),(1631,1878054926186618899),(1632,8486331036854419472534),(1633,106115422937241),(1634,1148550411768807614),(1635,999907981746692263),(1636,8707921669664318021834),(1637,1148557009375445182),(1638,1153061708312830135),(1639,528169410463327217399738393935476636647428),(1640,1720444883825385534),(1641,140200014823583),(1642,1153061708111470767),(1643,8486502186286791016598),(1644,11363487114170745593876),(1645,1153061708111863998),(1646,1387139475112747028),(1647,121506840690840),(1648,102266259726501),(1649,127006881923183),(1650,851282594758877330),(1651,995399983804268701),(1652,11437274093764252966950),(1653,544997684500004920),(1654,76473450484245892672528553),(1655,1153061708312879279),(1656,1148557008704118959),(1657,1153061707239137439),(1658,132506654728361),(1659,1062978718233223331),(1660,1630365194897940554),(1661,1085498917607686291),(1662,77380144857966264442167465),(1663,107605761446326966176481300),(1664,990912328102273171),(1665,986391685037899923),(1666,1049443179064270998),(1667,11806407135271785529389),(1668,1058467972988494019),(1669,1720444884227645487),(1670,11363464596172743024660),(1671,130857387499689),(1672,126457461932231),(1673,1720444882751332407),(1674,70124486750212318741995656),(1675,4685968447310448222249),(1676,117269973957713831009583108),(1677,206716306726953),(1678,1148531167496462499),(1679,1720444882952658975),(1680,210015244263455),(1681,11216124833512066236456),(1682,11806407135271382786080),(1683,4685981958111276548134),(1684,1720571878760570927),(1685,11437233557519181594646),(1686,1153061708312879291),(1687,15385070979222629425188),(1688,954862087989067925),(1689,855785096552456355),(1690,1071986469458370723),(1691,76473450493255290950525104),(1692,11437553315291949621286),(1693,10201235480),(1694,12214796342),(1695,1071983718733037726),(1696,1148547113099509926),(1697,140202699243687),(1698,14899667103),(1699,131405465313438),(1700,72845197051658138817970329),(1701,70125113957525223174865049),(1702,1135028616360984749),(1703,140201558532279),(1704,8560329686730864517286),(1705,76167934828761752325808181),(1706,8191340768108593004690),(1707,8560244123836442230920),(1708,138552290951326),(1709,14899863753),(1710,17114456265),(1711,8855513644349823500479),(1712,140754603040975),(1713,7084410014100092207255),(1714,837768498012176421),(1715,140204444467401),(1716,1053963822665654466),(1717,837769598329061427),(1719,2039860),(1720,38387453497865138430525490),(1721,4058770141606411051078),(1722,120407194763411),(1723,70126220762172394527023240),(1724,122607896027295),(1725,1144016572014460980),(1726,9187383865151929393300),(1727,860274950338150547),(1728,77380144857966262831407277),(1729,1153061708514443471),(1730,1657386792662171727),(1731,6715425557287482589209),(1732,1603335349118591012),(1733,8634112153374935605300),(1734,986391685037899933),(1735,120960977461407),(1736,14899830979),(1737,15503966415),(1738,1135033558458294379),(1739,77380144857966262630260912),(1740,1148544913472209071),(1741,104465886920851),(1742,7637866384454172639403),(1743,8707921659766498492578),(1744,986405430141468826),(1745,4685968447312394436646),(1746,1139541563380416668),(1747,9372026958915654115383),(1748,77380661222659848177696918),(1749,104465886945433),(1750,103915929772194),(1751,121510733455532),(1752,8781695141206715383966),(1753,107605761603952953134563373),(1754,77078356115889534470152348),(1755,8670956115124821655739),(1756,2089298664070889265111775794298884),(1757,855787295844180131),(1758,869297544769233062),(1759,139101912670395),(1760,112163139592379),(1761,864791194214801465),(1762,8670969634721742938284),(1763,1040432681274646678),(1764,76473450484245342916714665),(1765,869297544701878422),(1766,1148548761762881719),(1767,77078319276470424458477760),(1768,1148549312122437783),(1769,1040440927007817886),(1770,1085498917339250839),(1771,122059079737491),(1772,131406606360739),(1773,1144027566728003710),(1775,9445872506202152861889),(1776,869298094726373530),(1777,140203236335790),(1778,8818588629354134683806),(1779,60453117100285434277314708),(1780,113261375856791),(1781,127006948999314),(1782,58337459986447837458366600),(1783,855784546259771542),(1784,869299193969426585),(1785,127008492601497),(1786,6936804533563641110676),(1787,1148547113099706558),(1788,1085498917607686295),(1789,1053963273782206618),(1790,633901772826652601057090658480),(1791,72846303896839356083912840),(1792,13208350698567593484326),(1793,24093073464),(1794,544996034964029478),(1795,10920765254751643549704),(1796,1724948483452756038),(1797,102815747006615),(1798,986391134141128853),(1799,510083890583760593311727296565),(1800,1139522868595876012),(1801,139101912735938),(1802,614090803668666511792611557428),(1803,1135035764393893999),(1804,107602220121856116385284149),(1805,76775645036643200524779588),(1806,9372081028507649163332),(1807,9372081032896300171320),(1808,71333744647247422305935524),(1809,544994935720812585),(1810,9372081025208845844518),(1811,76170812957749643903008826),(1812,128107333427397),(1813,345768760504175044473128956632009121562792),(1814,231453774872612),(1815,7822320315492702863515),(1816,42208019480700248322698533200862838837),(1817,842269348727128227),(1818,128108004450501),(1819,1053968770869780564),(1820,1612349146919657510),(1821,1603420021917040708),(1822,9372062984418702459000),(1823,1144052856300929192),(1824,102265185853589),(1825,1135009371954077749),(1826,122058811130002),(1827,1144016572014461054),(1828,5152326321881675633142842877763758),(1829,129758144225455),(1830,113648399106759561259155624),(1831,8191340768108928786603),(1832,633901773380059441162662437051),(1833,138554573144173),(1834,1693459025222631545),(1835,76776087785534661946015806),(1836,76776087785534670603059262),(1837,11364329362076781150376),(1838,140202498285770),(1839,1053958874460004458),(1840,16913170553),(1841,460569311917199240846988468360),(1842,1144052860528836776),(1843,128107132076229),(1844,139648178307193),(1845,9372081033455385256122),(1846,628949711434274954414356414532),(1847,1622039),(1848,1004423126514516126),(1849,616566079247609626062098907298),(1850,986394983572717723),(1851,777501304935034428973220593690),(1852,584364524697841972512619298978),(1853,8191178623127234265239),(1854,76775645036653653402173598),(1855,70427788210859388974784674),(1856,67405731997299143102152851),(1857,113261375930526),(1858,1004423125105131678),(1859,14093884488297558556734),(1860,1144052858112917672),(1861,139654621364350),(1862,1144016572014460965),(1863,9372081028507650220229),(1864,5152326321881675633140641840980141),(1865,8707912661913830965439),(1866,17114554566),(1867,631415616325100193510298206354),(1868,206716306726967),(1869,39216992786671689746988098661119148178),(1870,1153061707037794462),(1871,1004423127252713630),(1874,1040451923936133278),(1875,8892380094404589273257)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2337057,get4 s2337057 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2337057 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x78c2158aa70bf1 0x3a4c274841306f2 0xed465341e385be 0x12e428c843486f3) (w 0x93436381aa9143 0x4bc1a5834700ba 0xea43e1817b0ace 0x159a0bdc01b0776)) (q (w 0x27b402e81071cb2 0x1b0c2c44347870a 0x17dc0bd834700ae 0x12e420d84370be2) (w 0xf8420a81e3079a 0x146416f8e9309d2 0x19544cf417b879a 0x19244ca41e3932e))) (q (q (w 0x39720f1c1e30c96 0xb7e17b84310972 0x26841a3c531130d 0x13a622e8e94879b) (w 0xe1c4ea42df85be 0x249c4a8897305f6 0x4423e1c963135a 0xa6c35a49d58022)) (q (w 0x329e2bb802c954f 0x25b26b6c19b1279 0x25ca6eec95d0716 0x157a72cc9630716) (w 0x397617b84310972 0x171a749c10b0021 0x3a864ae8d650b66 0x268c4a886551391)))) (q (q (q (w 0x3972751c9631336 0xe5c4a84ea99c6a 0x14ec4ab4eab92c6 0x253a4abc07112c2) (w 0x36ac4394ead872e 0x219451f8ea29d5f 0x26cc4db892a9d47 0x243c299898a9367)) (q (w 0x3ace6ca8ddc9d63 0x26b475188cb0da5 0x232c73489ae9197 0x39a636689569197) (w 0x17a42cd84550a51 0x1646d08c511cd2 0x39a617b84310866 0x16475acc510a51))) (q (q (w 0x10d45668eb78aca 0xc547594eb9805a 0x219451f86f11b16 0x3ace1768e1f0da6) (w 0x3aee3688c391139 0x166c2cf8529054e 0x26b47218eb29d7b 0x390e2c589b11d7a)) (q (w 0x1b4c04982ed01c9 0x26b4751888d18a2 0x2b344d880590aca 0x24e465802d086a) (w 0x26c475186cd1c99 0x179c2fa8e430126 0x5ec734846908ba 0x387a049cea905be))))) (q (q (q (q (w 0x365437844699d56 0x1b4c6ee8865147e 0xb445364d959c3e 0x2b32168cd9505da) (w 0x1b242194e438d92 0x3902734c0931c9b 0x117475a4ea382be 0x10d4566856500b2)) (q (w 0x24c6538e690d92 0x39a61cb89468127 0x35aa759cebb05c9 0xe1c4a84b5996b2) (w 0x3ad626080609ad7 0x184a75dc7170e09 0x3afe17b85fd0cca 0x3a8e2af8ea30ac9))) (q (q (w 0x29ca760ca370da5 0x6ec7024ec394da 0x42c75a805c9d8b 0x3ad47154ec78202) (w 0x3b1c2b08163012e 0x38ae453848d00ce 0xcf275ac21b0c29 0xc1c7604c07980e)) (q (w 0x24646b2892d12b6 0x179c6b2c07112c2 0x2b3417b8ea70d9a 0x106c3098ec1891a) (w 0x1c2764c2df0126 0x2d9474d86cd0bea 0x33ec334801300da 0xb7c0498ec90cd6)))) (q (q (q (w 0x2d9476088a696cb 0x228416f80930836 0x25541c889408127 0x2d962fa8e4c85bf) (w 0x3a5267dc4e11675 0xa5c1ff4e9b98fe 0x370e17688bf1b86 0x26b270ac9b71c29)) (q (w 0x33ec2af4d959b2a 0x7342f14ec18e16 0x16747604ec98d06 0x3ada450c8a11d83) (w 0x3ade21a8acd18fe 0x3aa4765c58b1c39 0x24c0bd841b1142 0x229c10d8d9e9143))) (q (q (w 0x10d4566805b0c36 0x34fa754cb77005a 0x1bec6a0861504da 0x37dc5bb8cdb0b46) (w 0x17ec22e8ea91d12 0x2284049817b0bfe 0x19ec0af89d49d9b 0x39743098da100b2)) (q (w 0x2ddc75482f70862 0x13a42fc4da18bde 0x3b346d080931d53 0x84430a4ecf9142) (w 0x1a347634ed18cfe 0xcac0bc4ed380ce 0x63276ac0e101ca 0x14fc4884ed78342)))))) (q (q (q (q (q (w 0x3b6e71a85f89db3 0x24c4508ecd1b42 0x28fc37889b09dbb 0x26cc3694edf90ca) (w 0x3545d481751dbe 0x22f432281f51d7a 0x162c0bd80631d6a 0x1b3428f859b1ab2)) (q (w 0x3b3c4d685291d72 0x36842fc845d1dba 0x3af604988a11d9a 0x3b864ad88771291) (w 0x192c4a6887712bd 0x28fc4d88ee19dc2 0xffa771c8651dbe 0xbb414b83f90266))) (q (q (w 0x31477186d31caa 0x162c0bd8ebd01a2 0x26b4294859b1ab2 0x117476e8ecf0e42) (w 0x22847668da10bf2 0x3146e14e558126 0x3b5c36980631cfe 0x185432282751dbe)) (q (w 0x14a472a805d0422 0x162c0bd859b1ab2 0x3ae421789ad0e42 0x17e422e8edd1d9e) (w 0x24c4508ecd1b42 0x2402049cedd0b3e 0x178a390c2f50612 0x9c430d48a184da)))) (q (q (q (w 0x329c75b4da18c26 0x24e04986c90126 0x1b4a048c0910071 0x22e443049fb93f6) (w 0x1e540cf48b99a7e 0xff41958b808f2b 0x18c1104b8187f2 0xbaa653c057020a)) (q (w 0x3b4402e41d183a2 0x41600881051b87 0xd0419f825b0415 0x15942d08b3a867f) (w 0x2a4c34643418ac2 0x1582549c6151a8e 0x39560348ed30b3e 0x5123fdc7fb12dd))) (q (q (w 0x86c0c641458926 0x86e10d8a929cff 0x3322149c2930499 0x3b843784cc98926) (w 0x3ae60ad852c9d6f 0x25aa75ec39112a9 0x2592766c95b0716 0x25401c4a1f943e)) (q (w 0x257404d89369d9f 0x257c04d89389da3 0x3b4e32a8ecc92bf 0x3b5e41886d105d1) (w 0x377637a8ed31bb9 0x1954769c5311309 0x36c1754edd868e 0x2ba453940db85c6))))) (q (q (q (q (w 0x24644968649060e 0x391c038895f1da2 0x2d8e0dd8b6295d3 0x391e74a85d51709) (w 0x3a6a380c70112e5 0x10ca768c0930d8a 0x3b8e2f58edf8d8a 0x2c8e6d08cc91645)) (q (w 0x37ec59d80691c81 0x1b1c0494ee59d46 0x24c21985f71c7e 0x1b140494ed19da2) (w 0x192c68b4ed19da2 0x249c4b989511dcf 0x3b42774c99b1352 0x1a32049c0930d86))) (q (q (w 0x228a768c6131b42 0xc345394eeb8cce 0x38ce71980129ddb 0x33dc74a8ecb0abd) (w 0x2b34680841b1022 0x3b2e04986cb18fe 0x1ad24ebc9d7101d 0x4c71988bd04ce)) (q (w 0x25cc32a8eec9ddf 0x3bb64d689271336 0xd341b289b1079a 0x162c2cd80130432) (w 0x33dc74d855f114e 0x340476585f513ae 0x1b2c219817b159a 0xb3c1a643cd8126)))) (q (q (q (w 0x4c0e982191c66 0xf340bd8e46859f 0xd540c585e29c8f 0x1a4033810d0d16) (w 0x14942cd82ce9d37 0x391c4eb8cf71d36 0x2b3468083cd0bce 0x31fc219809302f6)) (q (w 0x25cc3238afe859f 0x249c4cd89a91346 0x394c2e18a71109a 0x1b1c16743cd96a2) (w 0x29cc403402d805a 0xb6366802c859f 0x25224ebc21f06a9 0x25324a4c96b0722))) (q (q (w 0x19244d8494d9b4e 0x18473e4c7f9352 0x268a6d3c06300ca 0x388e493893d1c46) (w 0x2c626b6cd6d124d 0x66c5e1865518d6 0x168445e86889633 0x632723c7070e0a)) (q (w 0x30d44034e9b8426 0x4a765c01d100a 0x166c778ce3303a6 0x162c2ce8ecb1de7) (w 0x3404453855f035e 0x10cc566805b0bde 0x24c016841b086a 0x1bfc2c58eca9deb))))))) (q (q (q (q (q (q (w 0x74c7524ecb8836 0x84c1a682471d36 0x4342ff842f00ba 0x178a752cdfb020e) (w 0x387277bc4e309ce 0x295277cc58b0d92 0x397252acafd0c92 0x3b2c75285ef1df2)) (q (w 0x3bd46fd810f1d82 0x37ee049817b0836 0x16cc0cd830713f9 0x203c3f0880500f6) (w 0x6bc77949fd8836 0x34044fe843100b6 0xbdc453802d0bd2 0x24c6fd85e71cba))) (q (q (w 0x5ec33b8b848863 0x37ee4f9881093fb 0x2eec752c30714e5 0x1f8400e880700f6) (w 0x147c04b4bbb901e 0x34047408acd02c6 0x37ec2c58bbb021e 0x27f40498c8b005a)) (q (w 0x383c539451f8862 0xec01c88070c8a 0x184c2c5880f0fc2 0xbdc72e8d01114e) (w 0x2ddc016851f0bde 0x10c44fe80931916 0x157c2568e128a3f 0x2eec7218d009bf7)))) (q (q (q (w 0x2eec2f78e4c9777 0xb428f8dfb0b16 0x147e21889fd0126 0x27f62f385e91d7d) (w 0x4c5ddc10d06a9 0x322c4fe851f043e 0x24c0bd843116ee 0xbd417488148863)) (q (w 0xba601c803b05da 0x1584256810700b9 0x167437f451f8abe 0x2f6440348158126) (w 0x12dc40282e9102a 0x1334680880f0fc2 0xb40bd86ff0b16 0x3aa240ac4310126))) (q (q (w 0x13a42fe49fd8862 0xa6413c44e98862 0x4c33a8219038a 0x13a42fa82f7139a) (w 0x5ec1a0810d13fa 0x29ca1a0c8150126 0x78c37844e99c2a 0x8642cd801293fb)) (q (w 0x7d40c64bd9869a 0x38ca6fdc1c705c6 0x31640e28ba903ea 0x37ec2cd85290026) (w 0xd2422e85fb02f2 0x17421780b706d6 0x17e44538e8f06e6 0x13342b28107002e))))) (q (q (q (q (w 0x10c440a83411db6 0x37ee049817b005a 0xac707c59b1c65 0x229c6fd834d170e) (w 0xb40bd8edb099a 0x37ee2188093102a 0x29c45a88d6d0b8d 0x384e4d68bf110ce)) (q (w 0x84c1a6837306ce 0x106c72e851f0bea 0x24c40a802d02f6 0x1b3a70acdfb0862) (w 0x41c1b3805d085e 0x106c70984cd0aca 0x2e1c0d38e0e9c87 0x17f472181a7869a))) (q (q (w 0x229c218881502f6 0xb40498e15099a 0x38b40c78eee9c1f 0x191435086f110fe) (w 0x166c00981c504f2 0xd241c182a31362 0x20545a8817b0836 0x41c453858b0862)) (q (w 0x24c70a84cd0aca 0x12cc02d8341005a 0x2f646fd8e0f1d4e 0x1334453881502f6) (w 0x2482707c0931c2a 0x171c0cd891f0caa 0x29c45a88ec31b16 0x266248fcbf110ce)))) (q (q (q (w 0x24ec4d089251632 0x174217849d123e 0x106c1ab837306d6 0x5ec2fe81a70b16) (w 0x10c41a08815005a 0x13342b28107114e 0x2d9470780931c2a 0x28da0d3cdfb1c1e)) (q (w 0x12dc03d8bf10336 0x4a03dc80f0fc2 0x91c03d88d3117a 0x106c1a689f306ce) (w 0x157c249843102f6 0x371410b8561021a 0xd0601681a70126 0x27cc1238e951525))) (q (q (w 0x3a9c1a68217021a 0x124c10b88b50682 0x157c2b08dc5095a 0x69c218809302f6) (w 0x43c6548e808683 0x58c04b48158b46 0x15941a4861a946f 0x201c3228ea49527)) (q (w 0x184c610880f0fc2 0x29ca58ccd01114e 0x7440382e90c96 0x12de40787e1096e) (w 0x4dc25b8a371d01 0xd5410b821d00ba 0x2a4c2ae89d70b16 0x201e2568db6896f)))))) (q (q (q (q (q (w 0x1ea51bc58b1632 0x28dc33388151d76 0x24c016817b0836 0x28de2188341034e) (w 0x3bac4518ab71bb5 0xba43698865147e 0x203c3f0806300ca 0x16c2568d01114e)) (q (w 0x208451b8ea700b2 0x69c049802d02f6 0x3a0251bc3410b16 0xda409b807b1c56) (w 0x85c10e861100ba 0x2ade549855d06aa 0x1ec10b836900b9 0x2adc33388150c2a))) (q (q (w 0x106c54984ad1b7e 0x33dc2ae89d680f7 0x17f4233807a86d3 0xd041b48431005a) (w 0x28dc0bd8093034e 0x191433382ce80f7 0x1f841a482e90c32 0x12b46808565101e)) (q (w 0xb451b807b1d4e 0x69c1a083690b16 0xd3a03dc17b0126 0x24c1a082cf8aba) (w 0x1bac40842e982f6 0x340476886130df6 0xd041b48cc905d2 0x1ec0bd8093034e)))) (q (q (q (w 0x205440842e98862 0x12b46df8369096e 0xd0403d82e91526 0x10c4049802d02f6) (w 0x3404408407b834e 0x24c41082cf034f 0x201c2af42cf82f6 0x24c0bd86c3059e)) (q (w 0x17c476f42cf80f6 0x1b1456642e980f6 0x24c549807b0683 0x13340d342cf859e) (w 0x13344538bd9034f 0x1bfc6dd851e8863 0x24c0bd86c30862 0x2b82218c2cf00f6))) (q (q (w 0x78c378887f1046 0x106c1748b511362 0x1ec1678ee30b16 0x119e3898b5c85d3) (w 0x91c21985f7035d 0x3b8c36a8e470d8a 0xba42d0801308ce 0x1ec016817b034e)) (q (w 0x10c416784cd114e 0xb603d86c30126 0x1ec01683410abd 0x33246d08014805b) (w 0x365c02e407b914e 0x252a0d3c20f04e2 0x195451f896d1542 0x387c53988651292))))) (q (q (q (q (w 0x26c44d689b30da6 0xba66e08e12859f 0xd0626c84e70d69 0x54218c20f0699) (w 0x1b3a25bc29f0682 0x147e02e84cd885a 0x17f4083817b096e 0x37045e882ce896f)) (q (w 0xb3c2168e60859f 0x29cc17681f70086 0xa6435a86451a8e 0x26b42cd80151cce) (w 0x17f474584b71b5a 0x1ec2c5801b02f6 0xb420a8565114e 0xd0411c834c859f))) (q (q (w 0x83c14a824c896f 0x6c0d584b7002a 0x10a42fa805d05d2 0x41c0bd841b059e) (w 0x10542b288a700f6 0x14d44c642cf805a 0x30c44d6842d12fe 0x5414c81a7069a)) (q (w 0xba60bd85fd0b36 0x83c11c83410029 0x10a402e8c31069a 0x41c0bd82cf05d2) (w 0xb420a8565114e 0xba625b8014859f 0xba414a81a70499 0x14d60ec8ef6896f)))) (q (q (q (w 0x1bee35a82670bc5 0x12dc28f46ff8ce2 0x1ad225bc01b0356 0x19c402e82431cce) (w 0x5ec25b859b002a 0x229c2b281070bd2 0x147e167802d082a 0x16c2598aa70705)) (q (w 0x166c00a86710a3e 0x229c083817b096e 0x17a401684150aca 0xba411144b7859e) (w 0x9940d342e98036 0xba61a682e9034f 0xd0600a82a50681 0xdb41b284b30dfe))) (q (q (w 0x17a425b82e91862 0x229c209817b059e 0x105403d8565020e 0x83c73842cf805a) (w 0x55225bc05d05d3 0x10b42fe87230a62 0x26b41a684b70852 0x72c13c451f82f6)) (q (w 0x1c8c2668dc08dff 0x9e40d88e24899b 0x147c1a4859b002a 0x1a84083858b02f6) (w 0xe444b8451f8d5a 0x228411146ad929e 0x5ec1a684b700b6 0x1a8408384130036)))))))) (q (q (q (q (q (q (q (w 0xd9439144b78a3e 0x159416784b7099a 0xb420a807b114e 0xba6174834c859f) (w 0x21ea149c20f0525 0xd964d089a7152e 0x105403d82cf1d1d 0x1bc2167c59d005a)) (q (w 0x24ec32a819b14d6 0x247c4d08999124a 0x1c7421b85f5093a 0x1741b986eb0d92) (w 0x1b2c03d858b0836 0x10542b28107059e 0xe4471844b7805a 0x24dc4d2896d1296))) (q (q (w 0x19544a444cd8e3a 0x219451f8a730dea 0x13345a9851f8da6 0x3abc38e858b1366) (w 0x14bc4c544cd8bfa 0x1334403c97d0fc3 0xb3c365817b0dd6 0x10b4214841500f6)) (q (w 0x397a266c02d096e 0x162c5a989b30a3e 0x13341b588071d5e 0x12dc214842d0bfa) (w 0xb3c365807b02f6 0xd92216c02d082a 0xd964d089a70c42 0x5ec02e837305d1)))) (q (q (q (w 0x159408382cf114e 0x178a174c02d082a 0x12de37586a1156a 0x1336499819b1239) (w 0x178c13386e30d69 0x10b425b8e710ce2 0x229c209801b02f6 0xb3c3648e2900f6)) (q (w 0xb4174805b082a 0x9b413885e2885b 0xd3428fc223096f 0x13a627489e4900f) (w 0x29c451f86f115c5 0xbb4369886710ca 0x178c32284e916da 0x17e42cd8015039a))) (q (q (w 0x13ca274c58b0bfe 0x188440ac5b30c92 0x26844d7897d134e 0x386c403836b09d2) (w 0x16c214842d0bf2 0x6c0bd841b05d2 0x1ec453858b0826 0x105416786c90d96)) (q (w 0x1bc2167c59d005a 0x7cc13c42e99bba 0x3a2a0f9c29707ee 0xfdc176831908d2) (w 0x255a216c5fd0546 0x3a2c1768469062a 0x10b61fd842d0bd2 0x359418a83251195))))) (q (q (q (q (w 0xfec21685e70bea 0x72c74243258b16 0xbb436689b305c6 0x17f44d889ad1b2a) (w 0x399c37d43fb8b16 0x1c8c1a0806b0ce2 0x6c21b83fb0bd2 0xc9402b80590826)) (q (w 0x64672888d0252 0x1054453807b0aca 0x106c0bd802d059e 0xb4616889ac8683) (w 0x179c2fa89b10352 0x6c20d83250682 0x229c6728ea30b16 0x64446812900ae))) (q (q (w 0xb3c20a807b0aca 0x106c70e817b005a 0xb420a807b0b16 0x14c45cc43418b3a) (w 0x127448f8e3c87f7 0x1c3c38e85e70bea 0x166c1f2442d8b16 0x7ce2c285fb03e6)) (q (w 0x17bc24e8ae906c9 0x10b42c5872703e6 0x106c45385651c5e 0x1b2411286cb0b3a) (w 0x339402b81290dd6 0x1594453807b111a 0x640bd82cf0682 0x157c01684150036)))) (q (q (q (w 0x268a0f9c02d082a 0xe0c1a642258b66 0xd067178564859f 0x389a1f2c6c503e5) (w 0x1b6435a8d4705c6 0x1b1c2cd80150536 0xcdc0bd841b0e3e 0xf9445385f31c52)) (q (w 0x7cc2f2802d082a 0x1b1c0d382ce885b 0x10b42cd80150daa 0x229c2b2810702f6) (w 0x10dc02d802d082a 0x1b0c0f985f107ca 0x1644c141a783e6 0x208c75042cf886e))) (q (q (w 0xba6174807110fe 0x17c400c83e5059d 0xb420a81a703e6 0x3704149805c834f) (w 0xd3413283f88527 0x21ec60b8920859f 0x10b443d8936885b 0x25ec2978988885b)) (q (w 0x25fc40a898c88d3 0x394c23484e99346 0x370421484699362 0x39c436a86d9059e) (w 0x1ec0f9817b07ca 0xb420a88a7034e 0x229c73843e58b3a 0x9b417146fb882a)))))) (q (q (q (q (q (w 0xe0c074834d01aa 0x1b643638529016e 0x1c8e21b804900b6 0x106c39185eb0799) (w 0xf3663e84130032 0x394c72b84e91299 0xc8457c44e99362 0x1b141e685f709d2)) (q (w 0x7cc0bd841b0df6 0x229c0d3858b00f6 0xb420a8565020e 0x2fbc4c6407b87ca) (w 0x1ee2ce807a834f 0x521e6c4e70d15 0xd021f2c59b0b3e 0xf943628e6b00ce))) (q (q (w 0x1ec016841503e6 0x7cc361855f0b3a 0xd52016c02d082a 0x31dc6d7407b8426) (w 0x24c25c84350ab2 0xf92049c02d02f6 0x24c01685571b42 0xd0628c802c83e7)) (q (w 0x6a41a7832505a1 0x10dc4d885e70bea 0x162c0bd841b0b3a 0x7cc049801b0ab2) (w 0x4ec09a813900ae 0xb425c83410b12 0x6a42ce8e6c8353 0xd040f9858b0836)))) (q (q (q (w 0xb460a6894e8353 0x399c00a86751b01 0x24c2d085a30e1e 0xc9601681a913da) (w 0x14a220ac3731409 0xff41fc88bf01ba 0x247a21ac71d148a 0x162c20d8b530d96)) (q (w 0x26bc36582e889d3 0x179c2fa843509d2 0x162c25c841b086e 0xa542be83410826) (w 0x27b404983e5082a 0x5ec01685590352 0x26ba049c1f3064a 0x162c70d853106ca))) (q (q (w 0x167404983410836 0x6a6362809383e6 0x10da0f9cdc106a1 0xa560d4802d0972) (w 0xba62c4813b069d 0xba6174841513d9 0x1b4417486c31cc9 0xa5422e85f70a52)) (q (w 0x16742cd859f0352 0xb42ac84b902f6 0x370412640938126 0x85c41081ab0542) (w 0x199c4dd417b9b82 0x6ae6b589628353 0x249214ac893143d 0x236447a899905a2))))) (q (q (q (q (w 0x24c45a852485a3 0x159a016c02d0972 0x2682049c015021a 0xe0a174c99915e2) (w 0x33444cd4325848e 0x2fc44328a3f1346 0xd9602d8d4c8683 0x184a1c1c48f0029)) (q (w 0x335a209c4930cd2 0x18fa20ac0150da2 0x10de72584358cd6 0x149222ece4b1721) (w 0x4460f448f88aa 0x1106220806489d3 0x3a6a005c00b069d 0x2a37dc367170e))) (q (q (w 0x12bc2c4400b98ee 0xd3c2b38daf0276 0x1c8e08789f318ee 0x201e4d18b1f1351) (w 0x17240ac439163d 0x15842af81070912 0x22862218418911b 0x22d621c8b0b05d1)) (q (w 0x124c30a82750d19 0x22fe67b821f031a 0x106430984e51da1 0x43400948cb892a) (w 0x4a13cc35504f2 0x360a48fc3b7076a 0x36bc2b049578b42 0x1ab635689ae9307)))) (q (q (q (w 0x8fe1b3823f0699 0x23fa4f2cdc11bc1 0x2cf2502c3070622 0x21fc19e86f30402) (w 0xbd44a34a378fa6 0xbd44a24a6b9266 0x159a498c53b1262 0x5146aa4945825e)) (q (w 0x34c01c821b0926 0x2bc20a2c52701a2 0x131c267884f1616 0x2a5e06180388437) (w 0x25a2553c83b1101 0xf255ac959165a 0x12045044ab78886 0x1e9c3f5840518ea))) (q (q (w 0x2b8662b85c70c4a 0xe4c3428c87099e 0x22545788d6d066e 0x249c7768e17127a) (w 0x266c4d18e5912e6 0x29c441b89f711f2 0xd045f8886710da 0x1d8a1a0cb510a86)) (q (w 0x3344267815118e6 0x2ba662e85ce95c7 0x2bc258cc7f3084d 0x6ec4fb8a3f15c6) (w 0x381443688650372 0x24f418386d314e6 0x266c4d189271c2e 0xd041e788dd11f2))))))) (q (q (q (q (q (q (w 0x321c0cd8ae08683 0x97c267806f18e6 0x33740e04ae18d0a 0x2b9c3a6879b0146) (w 0x24743ac805f0722 0x1a1457088e31236 0x97c0a884cf0066 0x182c3138c7495c7)) (q (w 0xae400284810c0e 0x1e9c3f58bd70fae 0x2f242de838b15ce 0x2454497893318ae) (w 0x150c5378ae311ca 0x29d45388a6d16a2 0xcc3a08867106e 0x19547618af1099e))) (q (q (w 0x219451f8cd104be 0x2fc443689f7112a 0x3342002c3410d92 0x27dc51f8af115c2) (w 0x219453888370e82 0x29cc702886710da 0xae632a83070da6 0x2f5c240c2ad0fad)) (q (w 0x28c3ef8cdd0742 0x316c02f89bf0672 0x2b9c668815104be 0x29c453a8a3f0d0a) (w 0x2254369886710ca 0x23f212fcaf1099e 0x238418482e70196 0x97c53943a185da)))) (q (q (q (w 0x195444a81b10742 0x247447188b3110e 0x1bc460c88fc84bf 0x21b44408a5b0a72) (w 0xae448e825f13ee 0x1b245fc86550a86 0xd045a88005079e 0x97e3648ed2800b)) (q (w 0x32fa002c341000a 0x54462b8bdb17ae 0x219c53986f3099e 0x173c2e88865147e) (w 0x1b4c43689f70b7a 0x27dc3a089d9060e 0x29c42e3841f10da 0x66c18386d310ce))) (q (q (w 0xe861b083da8573 0x210c3ac87550286 0x50e683862d107e 0x13c6d982b30325) (w 0xc1c3ac883f0c5a 0x64c1ca81428327 0x28fc53a82b90cbe 0x2764438874510ca)) (q (w 0x129443689f70e82 0x29c42e3841f190e 0x66c18386d310ce 0x64439682c68287) (w 0x20fc42187550146 0x1baa0c8c3070c5a 0x27b44ae819386d6 0x1c740c88227179e))))) (q (q (q (q (w 0x261c20f814312da 0x29d42e386c9094a 0x187c369886714e2 0x2484643819b060e) (w 0x234444f8995126e 0x1a441a0800511e2 0x103421f400596a2 0x1b344c64143899e)) (q (w 0xae63668e608323 0x60c3eb43418d96 0x1e6c3fb81c10286 0xe4c0a8805f0eba) (w 0x2bc46688adb099e 0x21b443289f7147e 0x19543698e0510ce 0x161a080048a73))) (q (q (w 0xb2396c4cb1935 0x12fa3efc41b162e 0x27b46e2483f891a 0x2394183806e9087) (w 0xd401985d280df 0x227e25385c2910f 0x6e60dc866116dd 0x3912468c53111d5)) (q (w 0x111c22180d11d6a 0x2412471c5250a4e 0x23962c5894317c2 0x18b2478c2170c29) (w 0x28d442184a5044e 0x24cc2668959190e 0x26fc3f686cb00e2 0x14c447585930b2a)))) (q (q (q (w 0x29c42c586010d22 0x6e42d8888710ce 0x2fe2475c86d13ee 0x1b4a47ec3070d96) (w 0x3b4c60888fd11d6 0x3842475c0051cc2 0x12fa47ecdb71742 0x18bc24684f90af6)) (q (w 0x1bd41c288fc9287 0x28c44328959147e 0x156c1a949d99a36 0x256410b83c51463) (w 0x1b2c375807113da 0x27644b4871d148a 0x27664a1862f0a62 0x2fd256dc4c50b9d))) (q (q (w 0x2f3451a8361094a 0x219c5388a750586 0x16c4643830d1a36 0x18bc01689d895c3) (w 0x142fe8e611822 0x28c430c48eb91d6 0x36ba4eccdaf042e 0x130440848f191e2)) (q (w 0x23c468489f31b8a 0x23ac2c586f30c8a 0x1bbc57448f1800a 0x21b44fb85b111e2) (w 0x2762478c8eb1d12 0x130473c49d99b82 0x27646e282a1042e 0x27666e0858b0d9a)))))) (q (q (q (q (q (w 0x1a8c379838507f1 0x37044ec86450d42 0x1a8c3668d7a8d47 0xbec183831111ca) (w 0x23c468d86d305da 0x281217dc00511d6 0x1b4c3668a5b17c2 0x162c17d887f14d2)) (q (w 0x1b345f842fb91d6 0xbee17d89268623 0x1a8e50d86cd1d19 0x1b4c17684010621) (w 0x4b4351882510da 0x36bc4c181291b8a 0x18cc35386a91746 0x23ac2c582fb0c3e))) (q (q (w 0x15d425f42fb800a 0x18c424684f9085e 0xc4417d899a8623 0xbee2fe800511d6) (w 0x292351cabf0a4d 0x13c1418cd90616 0xacc6db862d06ae 0x321c51a8ae1094a)) (q (w 0x1fb44b1893d1ada 0x18041ca89bf0ed2 0xe1453a8a710b62 0x1bc44389730dea) (w 0x27dc51f874514de 0x197c3308a710e82 0x219c436886510e2 0x1c45f88a6d1d86)))) (q (q (q (w 0x249c2d8850d0d9a 0xa0e6e08db680df 0xe1471f86a98622 0x1bc4328a3f0dea) (w 0x24b2472c6910622 0x296c1838a051986 0x1b3403888e50da6 0x23ac18882fb00de)) (q (w 0x239634885fd000a 0x1aa637a83850d51 0x29a452d83a31b6d 0x24646e086a910fe) (w 0x1bc47286cd00e2 0x14475831105f6 0x1b244cd86910bfa 0x1254450400591d6))) (q (q (w 0xbee6d78dc480df 0x19a427b8447175d 0xe941d384e88d53 0x23ae628852691cb) (w 0x5ea478cc2f129d 0x12346e0417b91ca 0x424ecccf71042 0x29441aa859f043a)) (q (w 0x238a502c10f0e46 0x238e29380d31bf2 0x124c3348e4f0c31 0x28c61db83b509d2) (w 0x32aa52dc0051359 0x13045188353021a 0x85c681880f1042 0x10fa410c84306e6))))) (q (q (q (q (w 0x1d742818a8d0fee 0x1f2433087d713ee 0x2d8c68b82b50f8a 0x253a537c5b10376) (w 0x20844b08a6f11c6 0x23d446c845712e2 0x1bc2ca8593124a 0x2582410c58b005a)) (q (w 0x1c44f6817b82f6 0x1c7452286cb0dd6 0xb44a1898b1042 0x1aa6364858b0d52) (w 0x1f1453a8515058d 0xb440dd82ad19d2 0x262c4cc894f0d5a 0x24945e1819b12e2))) (q (q (w 0xb4451888fc85a3 0x250c365893b066e 0x1452d85fd005a 0xed420984e89043) (w 0x208416888fd02ca 0x250c19b86cb1276 0x17f40028a5b005a 0x2086299890e85a3)) (q (w 0x2964471c6cb1275 0x24944b882d112c2 0x17f44cc8a5b0d52 0x26c0bd42d1800a) (w 0x1bac209893b13da 0xb4438e8a450d96 0x296c0168943000a 0x26e52d86c90bfa)))) (q (q (q (w 0x24944b88d1711e1 0x266404d89a10caa 0x5ee2c580051316 0x2f2417881bb1629) (w 0x37f4293894f0176 0x1bac49d89ed0542 0x5ec38e836b0d96 0x296c49289990b16)) (q (w 0x5ee002809b1342 0x262c29989b9121d 0x253c58582e90872 0x1cfc37881bb10fe) (w 0x268432a892502f6 0x1b2400289990136 0x1b2c038409b94b6 0x26c168c96102f7))) (q (q (w 0x158204dc00514b6 0x142c582d1020e 0x26c31d89ed0c72 0x2c6c47142d194b6) (w 0xb44378887f1046 0x296c31789a10caa 0x2664492809b0c3e 0x6941264005800a)) (q (w 0x26e1b6829f042e 0x159a0d2c9490de5 0x10dc04942d1820e 0x42174c4950826) (w 0x33da1b6c7231afe 0x31429346a9891a 0x125442348f19c8a 0x68410a824c9287))))))))) (q (q (q (q (q (q (q (q (w 0x296608885609463 0x226636988991261 0x310252dc0650931 0x2afe0028a6f8bea) (w 0x85c6818a31101d 0x26e319809a95c3 0x3a1255fcabf1359 0x1b241fd4ae3991a)) (q (w 0x171c252862c95d3 0x291418c800c962b 0x2ba62fa8ae8801b 0x1258bc0eb10ad) (w 0x253a574cabf15d2 0xe2c1cb8971001a 0x1b243f0400d870a 0x142fa87e192fa))) (q (q (w 0x2b72002cae9157e 0x144c3eb4abf98ea 0x1baa289ca7114ea 0x377a31dc63b06f6) (w 0x207a574c62f091a 0xdf44ea4b3d906a 0x15944538a931b42 0x18bc2098ae90dd6)) (q (w 0x2ba615787469527 0x41c5b2c26f069d 0x144c4164b919b1a 0x66c1788bc91733) (w 0x6625d7c2ad0b62 0x5944244bc98a0a 0x171c5218b1c9093 0x2f6610b8352979f)))) (q (q (q (w 0x3812608c0051361 0x1b2424e4c1f8362 0x166088005093b 0x292608c6c916a5) (w 0x2e041a74c21810a 0x26b2617c36b074a 0x28fc4154c319cc2 0x2c94436886513ee)) (q (w 0x25cc32586cd127a 0x26b4618899b1352 0x87c0c6482b800a 0x316e17a8ade98af) (w 0x37b262ec02b03ed 0x192c5204c73838a 0x2a440a187d69483 0x21b43ae89f70fee))) (q (q (w 0x381436981bf10ce 0x164c2ca82f5055a 0x24f44a885b10c96 0x2f8446e88f91336) (w 0x266a63ec4570b16 0xae44d48c7d1482 0x290600285f9135a 0x166c2cf8c8d1ab1)) (q (w 0xbd44a88be10196 0xae449e8a410da6 0x142fd89ad1056 0xae64d889ad1db2) (w 0x27a217dc84705f5 0x2d4236482b8a72 0x14e629c8a729483 0xae263ec9c9129d))))) (q (q (q (q (w 0x2da41f34cab8d96 0x1b4c4328a3f16d3 0x392c17189b3197f 0x13842ad868d06a6) (w 0x91c6d2861b0c8a 0x17ec01581ef03ea 0x18dc2be85771956 0x7be00282b913da)) (q (w 0xe2c1ac82af146d 0x15ec74888fc83eb 0x262247ec9ed0c6e 0xabc5c64a378a62) (w 0x256c181820106b2 0x1fec32587311b4a 0x138434647318c8a 0x12c1488da50c36))) (q (q (w 0x39240a2404b8c6e 0xb4465826d03ba 0xae447e89ed0c6e 0xc7c65f4145800a) (w 0x9340a281f705da 0x28dc398804b1462 0x17ec0228cab11fa 0x18dc2be85770bf2)) (q (w 0x7bc00282b913da 0xa463988a36828b 0x39c15381571545 0x26cc0e3803b0186) (w 0x30e0d880451c0a 0x30c4b58b2d12b5 0xc0c49a47318522 0x29a454586d312d6)))) (q (q (q (w 0x6c4398887f1616 0x1cc651b804503ee 0x219451f829116d1 0x1cc4176831f0da6) (w 0xdcc11e824313b6 0x15f431b81ef028a 0x17e42fd857713da 0x51665582b9000a)) (q (w 0x21342e78b7d0d31 0x286c40f8a71143a 0x29ea0f7c5b10c96 0xa462d8864b0fbe) (w 0x27dc1b9c69909d6 0x219c4368a71165e 0x2e9c6c647318c96 0x363c55147df820e))) (q (q (w 0x26cc5e880cb160e 0x32ac39886d305da 0x142fc85fb008a 0x187c51b8ed30ff7) (w 0x1439386eb0d92 0x28da53dc1450572 0xae40028b698d92 0x1bd452e875a96fb)) (q (w 0x29d43db8a3f165a 0x27ec43388650146 0x256c18182af0da6 0x25ac49a89851d9a) (w 0xa423adc8ef119a 0x219c4368a7113ee 0x23be02282ed0da6 0x90e123824303ed)))))) (q (q (q (q (q (w 0xdfc09981371751 0x192c47780c30486 0x2ff42468dbf0eb6 0xb436488cb1646) (w 0x11465582b90a86 0xd5c0a285f90bf6 0x1ba40028b7d14f6 0xdca061c2b914f6)) (q (w 0x22044118b0b165e 0x9645da414590fe 0x2a44206833d0302 0x1e1c03f87b71516) (w 0x7d4407887d1616 0xe2c1ac82af165a 0x12c46589611462 0x27b42be88fd044e))) (q (q (w 0xae42fd802d0dd6 0x24ec46c88a50c02 0x192c2d889711956 0x12e00289a71332) (w 0x1e1c50d8bc90b85 0xabc596887f1046 0x1b243ef898b12c2 0x187c4e881170afa)) (q (w 0x236415c87270096 0x25c4655893b11ea 0x269c4cc864b0b62 0x203a025c0050186) (w 0x20fc68084610832 0x36fc2bd848d0d52 0x311c58e41f5805a 0x1cdc3cd87ad0382)))) (q (q (q (w 0xcf4046818104b2 0x2a2c548840d1cee 0x1ef458587870f6e 0xabc596887f10fa) (w 0x236445289610716 0x23632585b11276 0xd5c04689eb03e9 0x26644d389710096)) (q (w 0x77c2fc86010186 0x32ac15c80050bf6 0x267c18185388097 0x23544cb896f1272) (w 0xd1a046c1e311e6 0x30e59287310c42 0x30c0fac53112d1 0x115c04680450e32))) (q (q (w 0x1bac2bb8ed303be 0x7d43988b248187 0x1fec113c5770e32 0x115c046804506e7) (w 0x1c9c061861f03be 0xae4655804b16a2 0x30e00285fb0bf2 0x162c51f8be10349)) (q (w 0xc0c3698a7310ca 0x32ac061896b126a 0x30e002804b03c6 0x89c6df862112b9) (w 0x9e444e41a58af6 0x159420c827b0692 0x13d434e8e511a02 0x161414884eb17fa))))) (q (q (q (q (w 0x2a4421c802d03c6 0x20ac022895d1b7e 0xcc0398b2d034a 0x2cbc4fb8a3f0362) (w 0x21b44328e0514e2 0x1c6c592830310ce 0x1140f18457011a 0x18841b941a583be)) (q (w 0x11415c81a512da 0x32ac0258b51011a 0x17ec0ef85f908ae 0x1ba400287270186) (w 0xf6a0d2c0c30572 0x16b43a28be11292 0x28ec53988710b16 0x265418186210da6))) (q (q (w 0xd5c0d2896b126a 0x17ec0ef808d0186 0x2d4465585f908ae 0x236002804b03c6) (w 0x33442c58be10d59 0x17ec022814513d2 0x18844cc81e30bf2 0x2344d3804b1342)) (q (w 0x13d4768404b800a 0x15ec246802d097e 0x2d2046ca4511f6 0x2a44148843916e2) (w 0x219c4368a7113ee 0x2f840b98ae28187 0x14c45358b090196 0x11465580c30da6)))) (q (q (q (w 0x142fd85f90096 0x18dc14e8a3116fa 0x12c2bb857b13da 0x30e00285fb0572) (w 0x2c2406583eb1a09 0x21b4369853114d6 0x11b421c8a9113ee 0x1b243758b2317fa)) (q (w 0x12c0228cab005a 0x142fd85f90572 0x32c20d2c0c316fa 0x2d42b28561159a) (w 0x39c058812b14a2 0x2744095c17501d2 0x11406181a50c6a 0x17e415c804b0656))) (q (q (w 0x12c04680050bf6 0x23600285f90572 0x5144f489c9145d 0x5544c389590c42) (w 0x35c36485310c96 0x12c5be808d008a 0x142fd85f90572 0x3a8c62880e4811b)) (q (w 0x29141be848d0aca 0x15f409540c386d6 0x97a095c63513a2 0x2722046c2b9011a) (w 0x11b44a784391782 0x294400880b5191a 0x3940738b4d02e6 0x2b844078961018a))))))) (q (q (q (q (q (q (w 0x27b4522829d1462 0xcac02285770af6 0x69603789a70c96 0x392c4b08bd118f9) (w 0x27dc274888108ba 0x2ff424682911caa 0xcac0228b231992 0x69403789a70c96)) (q (w 0x12c0468999005a 0x17ec2fc82b91956 0x2c0c5484227800a 0x207c5918a1d17fa) (w 0xb40d280c3044e 0x12c19580451956 0x269c4cc85fb0572 0x4ac00285f9011a))) (q (q (w 0xae4025832b008a 0x30e00285fb0bf2 0x772095cbab177d 0x2f840d2c26d0316) (w 0x63c2c5824d03ee 0x1140a281ef13d2 0x7be01686210c96 0x89e4118b4503ed)) (q (w 0x27b4522829d03dd 0xae4025832b0af6 0x26844cc85fb0bf2 0x1404689a70186) (w 0x11b445a883883df 0x157c23a8bfd19f2 0x1140a289e90b16 0x266432585fb0bf2)))) (q (q (q (w 0x269c06189a10c42 0x7bc0168005011a 0x6c413d822683df 0x27f439f8a5510fe) (w 0xa741fc42278c42 0xa4212fc9ed0dca 0x33e441c88231616 0x97c2af847517fa)) (q (w 0x27241c2896106d6 0x2f840a2894f19a2 0x1884113858b03de 0x269c32580c31342) (w 0x12c195808d1332 0x142fc85fb008a 0x14c45ba40058572 0x1415c86c90097))) (q (q (w 0x170a002c0051d62 0x12046ca1b0332 0x232002c2b90d92 0x2740cc408d8b62) (w 0x26bc60882b88187 0x94c34d4005800a 0x27dc597864f16de 0x7be2ce88f0828b)) (q (w 0x1c0a113c0c50071 0x329c08842538b3a 0xeec469806284bf 0x2fc42fa889884f7) (w 0x216c53789268523 0x29d44b98963127a 0x14387829110ce 0x143878e610d9a))))) (q (q (q (q (w 0x2d7a148c0050b3a 0x331474e82b98b3a 0xa4400283738b3a 0x167452685268523) (w 0xefc382437f9d2a 0x275400a87e888c3 0x24f41568b268a73 0x1b4c43289d312a2)) (q (w 0x37341c286cd1366 0x1c3c1488005170a 0x16b61fd86a1000a 0x18de2af8d110a49) (w 0x1aa61dd8d5b0da1 0x16b44fa8b850a4e 0x167400286a10522 0xa460028373000a))) (q (q (w 0x14148871706e5 0x16b633a8cee8523 0x26b2350c3bf09d1 0x2d8c4a742918522) (w 0x104e5d184128dd3 0xa44002870f06e5 0xbee24982fa8523 0x124c2098945139d)) (q (w 0x1c66257856686e7 0x1c6e0a9812913a9 0x1cc61de872300c1 0x1c2633a83b10e11) (w 0x157a374c6e91331 0x39042904737897a 0xa446ad85f88e7f 0x1e6e0228b028eb7)))) (q (q (q (w 0x1f7e1d882b90da1 0x34ec4a882fd1c09 0xfbc12181b11336 0x684306829d049a) (w 0x39142b38983042a 0x32406780d302b6 0x2e14322867f0da2 0x3a5403784650fbe)) (q (w 0x85628685271c6a 0x1ca2121c29d07ed 0x17ec2fc875b042a 0x1c2a10ac0050522) (w 0x7c451842fd82ba 0x1c2a0c6c1a1031a 0x15d429c81f18762 0x1cfc2b044658af2))) (q (q (w 0x1d6c00284650fbf 0x1ca410a863d005a 0xecc38544658522 0xa44394800508ca) (w 0x314422187e888cb 0x15d43f4c5271d2a 0x1a2403387df0af2 0x1d6c2fc800508ca)) (q (w 0xa4410a863d005a 0x11963688526842b 0x149a3adcde90a4d 0x39823efc56102b6) (w 0x5840734215842a 0x2e9436847fb82ae 0x9dc15c8527141a 0x8543838703101f)))))) (q (q (q (q (q (w 0x124c42f4215800a 0x203e40787069057 0x223a41fc493108d 0x41403148478b72) (w 0x111c74a485f9d6a 0x159c2578560911f 0x2e9244cc095167e 0x19c34448b589ca)) (q (w 0xe1c47448d580d2 0x128c44f48e9902e 0x41475a825e8947 0x273c6c78615091a) (w 0x1b7c55285611a12 0x14381870b0dc2 0x1c443814105842a 0x227e299890084bf))) (q (q (w 0xf6c12881410dcd 0x1b841bf414187b2 0x3412128c215000a 0x1baa373cd8f02b6) (w 0x1b4467282eb0dfa 0x1b9e3738d470022 0x1b42036c7df00d9 0x182477c5270fbe)) (q (w 0x404085805d031a 0x205c4748856831b 0x1b4c43387b711ce 0x6343718706902f) (w 0x26cc03688171b1e 0x123430686110dce 0x1584684855f01d6 0x19f410a86cb04a2)))) (q (q (q (w 0x1b600281050cfe 0x1b4082c71106fd 0xa442fd8215000a 0x6361e0870a80db) (w 0x1c2a15cc2b91709 0x1a41e1437f877e 0xdfc6ae88ee8787 0x1c0c37082910bf2)) (q (w 0x1262308c005042a 0x314402c85250886 0x18441e186e38a4e 0x1c4437085610abe) (w 0x85400287030e16 0x85614885f900da 0x1b8a308c8b50fd1 0x9442b0855f09c2))) (q (q (w 0xa4403682150bf2 0x856270849880db 0x1c2a128c7a9188d 0xe1438546a18d42) (w 0x1b9e03689ac8dc7 0x1b9c00286e10e05 0x6360c686a08fd3 0x170c50d80c30589)) (q (w 0x45c3e28a7114ea 0x2ec628861f05b2 0xae429381ef1d6a 0xd6407a890f0b62) (w 0x23d446c893b136e 0x3424364898b1332 0x6344a78387056a 0x1b9c2b0897112c2))))) (q (q (q (q (w 0x1b400287e9139e 0x1b9c12f86e70d96 0x215c47140c3800a 0x11d4423883d0f1a) (w 0x1fa42b0855f01d6 0x1b8c4d086211332 0x269c0618971135a 0x14148806d12c2)) (q (w 0x30c08289ac8187 0x3d2061c06d000a 0x243c4c5894f070e 0x149c064857701a6) (w 0x24ec03689610fbe 0x19fc33e84e912e2 0x1b9c03680c3000a 0x17e2082c6e70d96))) (q (q (w 0x15ec00280c30c22 0xa4408289ad0afa 0xce4467418d80da 0x238c42b838907a6) (w 0x286c34d8699045e 0x208c3de878d109a 0x20e441e8837049e 0x13844c588470d12)) (q (w 0x157c36480eb08ea 0x2364452818d0ac2 0x188406186451332 0x25844b889ad1342) (w 0x1b41488105134e 0x6363888706820b 0x30c0028711101d 0x1603689ad020a)))) (q (q (q (w 0x1b62af8a770acd 0x13a2061c2f11275 0x19544c741059402 0x344403641ef930e) (w 0x39a44ac424f8a4a 0x93e127852684bf 0x263a15cc0050be2 0x121c4c9810a5e)) (q (w 0x191c4d243d38d8e 0x19452045f183c6 0x18c29c45f9807a 0x38fa308c06100ca) (w 0x12f4321465587a6 0x24f472c80f48d43 0x26344d8891112e6 0x17dc12746e392c6))) (q (q (w 0x26a432589b08dcf 0x1fa64af89aa8fbf 0x195600286e70ca9 0x391436d83bf1871) (w 0x111c2218a4d0da2 0x149c06880d30a4a 0x1b6e32a8005049e 0x1c5449e870112c5)) (q (w 0x17dc2938525149a 0x1432a86db049e 0xa2a15cc3d30572 0x6540a0428b8f62) (w 0x1b44008813087a7 0x1956310884a8263 0x256a36dc62115fd 0x3b9c3f446e780e2)))))))) (q (q (q (q (q (q (w 0x24644a089550dce 0x253448646e780e2 0x2bfc49747019312 0x1b0c15c47e9922a) (w 0xc9c36e4005800a 0x12d435c42b9800a 0x4ec09a8400901f 0x212e00286dc902f)) (q (w 0x1622407c4bd101d 0x24f2407c80f102e 0x224c488897301ea 0xcb41978902902f) (w 0x1b1c00286dd11cf 0xc8440b89b091d3 0x258c4c680710662 0x23a436380050dba))) (q (q (w 0x23a66a98972902f 0x3440698eb3070a 0x224c47448f18a4e 0x2ea44c689b111e2) (w 0x4e409a896300e2 0x110c03684af0b12 0x93c29285271ab6 0x1c7c36386d71ade)) (q (w 0x1c7c15c46d7902e 0x239c38f884a8573 0x1edc58b42b98572 0x254417787cf0ac2) (w 0xabc07a891117c2 0x26c44b98e59127a 0xae436b8963131a 0x31ec23942b98d8e)))) (q (q (q (w 0x93c36bc04516b6 0x263415c8bef000a 0x38fa15cc6c71c7e 0x2962193c327065a) (w 0x355410a8059095e 0x2d8a10ac011002a 0x93a40bc2b518f2 0x1b7215cc2b91ace)) (q (w 0xf0c38546dd8e2a 0x3684670861a9097 0x1dd63ba80fa9127 0x239e35c8b790555) (w 0x25d2474c62109e5 0x23c6489893f01ea 0x38e215cc6c30571 0x26fa32cc659037e))) (q (q (w 0xcac6a548f38c9a 0x240624f8c9a91fb 0x26da486c06b1b39 0x127c39649158576) (w 0x1c2638b87088e5b 0xa5231dc71d0c75 0x24a46844295866e 0x17c62e685f09233)) (q (w 0x2a4a13dc67f04f5 0x141404749298e3a 0x24e61b58db4811f 0x38a49fc59d1509) (w 0x111c03b49419bce 0x251628d8ee480ef 0x279a1b9c5a106e5 0x19c46d460f8c1e))))) (q (q (q (q (w 0x25260ad8e6291b7 0x1e42167c3a5059d 0x9c2fc47918046 0x253614b8c2e8bf3) (w 0x9fa1b6c10f06d9 0x12c424b427f80e6 0x34fc137861d1c96 0x1c0c2d38a7d0bc6)) (q (w 0x19dc1298cdb1506 0x7ae1b781ea92ab 0x23a1b7c6910be1 0x59446d408f8566) (w 0x236e2cf8e848be3 0x286a4aec0451da9 0x1e024afc62b033a 0x191c4c3496f9076))) (q (q (w 0xb140ca8bb692eb 0x20724c0c2ef163a 0x4c400481d8026 0x23a2400c011002a) (w 0x5440e49838c8e 0xcbc652481d8022 0x265e1d88c1a932b 0x1f635b807d0d61)) (q (w 0x16c44cfc2b51715 0x125410f8060934b 0x126400d82229357 0xd4c09c836d1356) (w 0x12bc43483650b12 0x19c08685610ace 0x5e40998b909357 0x37144348b909367)))) (q (q (q (w 0x26de21b86331746 0xb4624982d10825 0x1bc41c2864511a5 0x1a4c04b49e78dea) (w 0x18fa268c4d118ee 0x1a82349c3bb0cfe 0x125430e49eb86ca 0x9ee33f821d04f6)) (q (w 0x1cc44fec4950125 0x4344eb80670b46 0x9ec0878ca88e63 0x28be1de873084f7) (w 0x168c51dc3bd0e0d 0x29be083835494b3 0x1d34017819703d1 0x31dc11141978e92))) (q (q (w 0x29ee13681f894ef 0x190e32186a1140d 0x1cc2350cee91361 0x1cc613d80131a3a) (w 0x26c44938d1712a1 0x26c470b899b12e6 0x2a0e1c28da2940f 0xffc1fc813302ed)) (q (w 0x1c945bf88aa8267 0xb9a542c3310d86 0x1b0c5f74a9394fa 0x247c6604a85950a) (w 0x32c1918bd10b36 0x1a845f78aa597c2 0x236a350ca850d86 0x236e5f08bd1076a)))))) (q (q (q (q (q (w 0x190a542c0cb1561 0x26ac06a424b8496 0x6ba558c5271ab6 0x183c20a4ae18492) (w 0x15842af810d0926 0x91c0d7460f93d6 0x22fe45f845d15c7 0x159a350c6a11729)) (q (w 0x1494293841718b2 0x2b7e1778ade9607 0x2be2584cb0d15e1 0x167c74f4af9876a) (w 0xc845bf4b178b36 0x356c44c8ab0967f 0x35a42b04ab18a4e 0x2dc662c8b458ace))) (q (q (w 0x242c49a80f512b5 0x1574321490b9d9a 0x392c30e81f70492 0xb8c137826904ee) (w 0x72c17380cb0086 0xc8459f8d5908d2 0x1a8415c859f0b36 0x1b0c73286c30e4a)) (q (w 0x2b7c49940438d42 0x242c4b5426f92d2 0x1b0c455898c9217 0x1c9636187249157) (w 0xb7c37b4935953e 0xb1216fcee11122 0x30fc4ac45118a22 0x97c4b489091266)))) (q (q (q (w 0x287c478898e92b7 0x30ac75e48f192ca 0x14a405d889f05b2 0x256c4858a910872) (w 0x1c945bf489f96b2 0x2c2c3a2889f05da 0xb7c43f88850f8e 0x1b1c49a870111e2)) (q (w 0x1a8415c858b1156 0x1b0c4d842df8086 0x1a8436386e68e03 0x10e38082df0086) (w 0x11c423784b30169 0x14f6297853c85bf 0x14f44bb8533120d 0x2c0c2238b708a7b))) (q (q (w 0x236a350c5250a4e 0x1052373c321150a 0x2c5a392c2d11356 0x149c44fc32115f2) (w 0x1b9e373853c91b7 0x2f3a392c9b70e49 0x7e46c6818f06ae 0xa6421b8a7d1746)) (q (w 0x16c42118435043a 0x25cc4a8897f1ab2 0x10dc198853c886f 0x166c2cf898d1336) (w 0x17cc3618d6f0e4a 0x300c5738cce886f 0x6f45388a75033a 0x2b943e785130fae))))) (q (q (w 0x268c1c882ad05de 0x254447c88dd1c2e 0x2d44392c8a912e6 0x10dc6b7898d1336) (w 0x1b1c37380430d86 0x185a21bc6c31362 0x1b4230bc89d01aa 0x236c57c8d5b01a6)) (q (w 0x3522373c321113e 0x4c421a829914fa 0x1f3e022859b0b3e 0x26dc6ad89ab0261) (w 0x1b1c19880450f9e 0x10dc36181a70d86 0x7cf8086 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1049465171914481850),(4,15089733908562725355524),(5,999919526551707802),(6,5132063720828665830416649881641019),(7,188186231035255645813549957124),(8,113261375897747),(9,113261375938718),(10,113262785314974),(14,1080970574069645424),(19,106663500726409),(20,98966449619093),(21,12080996517),(22,129758010237125),(23,145140366901257),(27,1139516821147672730),(28,106663500767378),(29,106663836401810),(30,109414427410578),(33,76775977105068029055238336),(35,11275534473),(36,13423149193),(37,14228324473),(42,15089778950057228369924),(46,13691617436),(47,14942214005766452543494),(48,106663500832914),(49,106664373272722),(50,113812473921682),(54,999919527357005975),(55,1058466322445795523),(56,139650057699387),(57,202317723713553),(58,4169446090902021226537),(59,8523355142587386716296),(60,105563922088088),(61,855786745148760218),(62,77380144857964063674138800),(70,7220805245081456353340006162628614),(71,15975263202939601338387),(72,106663500767381),(73,67103463590368790980288686),(77,8892389092256921264297),(79,11363460092572981239833),(80,17114800358),(82,10182981046451145187346),(90,131955422773452),(91,954862087519248530),(92,954862087519273109),(95,1252017190694215698),(97,9150395774467387613225),(99,869295895434485913),(102,105563922088085),(106,819742003801809042),(109,855784545655660693),(122,3136239260595223175193),(130,631425893744305115621456330872),(140,93090424349583742737989661),(143,3858156880637391879129872562009310750438457350),(147,124522753891449939326877716),(149,38387453497865138430500917),(152,524948843125923952685883793544),(153,77378373754333815150723224),(160,29231214808626033813761762493379106538569716686866),(161,1468225710895726663),(162,1914091971288031279),(164,14647124667723489001476),(166,255036201971791824994812690438),(167,115463853326510728799469599),(170,954869236425367636),(180,71334740848004541286244489),(184,11216124826914795126824),(187,88521290514584),(188,105563922088092),(189,139654956646459),(190,195720317820963),(194,93997598262078939068661795),(198,1148557008100139198),(200,16912916564),(201,9445872506202152771771),(203,4326747475466501712712138131430251301357879300),(204,210470662604424519479910858758),(207,10773132750418941878306),(210,126456052408487),(211,16913170584),(212,9408924974860211888323),(213,1135009372893093951),(214,98967590576290),(215,98967590600869),(220,1612358492499599401),(224,10846928735012546469922),(225,10847144907794660253730),(232,855784546259722390),(234,140203236188214),(236,819750800968704162),(237,1035923583082487970),(238,1035927981531652258),(241,1080992568865448047),(245,869297544702107805),(247,9371999948312939389012),(248,1148548761762930863),(249,7527140881267734954138),(250,116561118437440),(266,591806069130199997516118081694),(269,38387564223372725196677199),(274,16913350755),(275,106663500783767),(282,10920747242002669969446),(287,1067459227311104173),(289,58337681405931763935813792),(290,8855509141296394911912),(293,9298240007367009214618),(295,1035949974784377018),(296,1783483729642348581),(297,140754603065563),(298,6491123774564741343056225133461536),(303,7822257256847622438975),(311,767586904509735764204760522774),(316,4827755765672994872631162500858019),(317,1148547112294113455),(318,14647093112288856678418),(319,61146779990770794055744428843531812868),(320,18776927656597554358921924727409786884),(321,8670956115125022998715),(325,14462535611105562427432),(326,6166585413865649138679527527186440),(327,1148549312122773662),(328,1117025214377279707),(329,71334150498142738969821340),(330,1144019870682701883),(338,864788446912544936),(339,104465954168979),(340,1080969476504428716),(341,114912791199944),(347,1878054926387961875),(348,9187514498682141180090),(359,9445602263834016809135),(360,8892389111500925165755),(367,8855482103757322895496),(372,72846488553452171605598395),(379,13624737989),(381,71939757236704607479652539),(382,1148548761762652315),(389,11806208974138462511129),(392,8892389109851255054537),(402,9298023808193998921884),(403,9372081033452700778681),(412,11363577187812761837597),(413,1769969080590188548),(415,6369414459848786694579663816376346),(416,1482873),(419,128657088520298),(429,130857387499686),(434,138553297895597),(436,71335294331400890976002211),(438,623988883263422019092392083603),(439,1144042955796766823),(441,1148550411903000783),(443,112163139592373),(444,579413671530262612657850040474),(447,1148548761762848943),(448,1135019818724311220),(449,986399931912011934),(452,139652205445246),(463,117572721930475793989894150),(464,96716463925153882997784605),(481,932350688801276086),(482,1062978718233223341),(483,1040435979809480854),(486,9372026984762365960366),(488,31132348864494847419252744),(489,239462111712264469002336358348481760792121526676840466),(496,1053962722549948575),(497,1157531219791372454),(498,122610244935854),(499,116560715784250),(500,71032583247640517277892755),(509,14228717689),(519,99740549559793661095010370),(520,129660910084843282132140099),(521,1085496717511090332),(522,8486502186286790852766),(531,11953868503918762827842),(534,13135135721761327120452),(536,855787295844196525),(537,116561655931074),(538,1085496715564769455),(539,5152348602988403663678048971481257),(543,1468216364308684866),(544,8080606259921722556562),(554,1035941177416278210),(557,11806208973589243666463),(558,1062978717293699247),(560,1153061708312797359),(561,524942193886252037747258876040),(562,122059616534686),(563,1148554810351902895),(564,9372081028507650130120),(576,1878054926186635317),(583,1035949973911961794),(587,119860459299015),(590,139654957301886),(593,195719647174733),(596,126941195970631135958483012),(603,127006881996971),(608,1071986469458256035),(609,12175328514744127152194),(611,1657386792527847503),(614,954862088324022309),(616,41875205319992870280885202004739276947),(628,1117005968963780728),(631,195720318345284),(633,4169459615997574684745),(637,131955422773448),(638,1035941177416278213),(639,106115154305177),(645,14757800629119163580434),(648,93090424430650735255265330),(649,126034132639500296744484900),(655,8634116666873188016290),(666,69823694262946899401441442),(668,4746633558828223189341617905713308),(670,14228717720),(696,14499559723433250127876),(704,138553297944788),(706,1144046262788374758),(726,1153061708514205871),(734,1612349146650714147),(735,1896074272699867186),(741,23891640325),(747,132507124949193),(748,802210535703354209212077121545),(760,1053964920901877919),(764,72543076353791114240868498),(770,90069069184355891866329122),(775,41875550232384337897046472939760320699),(776,4746633558828149357329325988479122),(779,7416410861834467475602),(795,1035949974851641544),(796,139104396091548),(797,1139543211641413805),(798,138554573168874),(799,1071985916682657967),(801,9298240007367009075354),(810,4685981960308353646633),(812,1612347497383387183),(817,93694038668630720082337819),(834,195720250826797),(835,7047480482860056608904),(841,140203504656559),(848,8634076146023360020632),(849,9445732870972056666271),(852,77077212260129877941010583),(853,1622111),(854,9372062987717371166783),(864,237501088940082),(872,113261375897751),(875,5111761501464966807788758194528409),(877,13577312605488443564073),(878,1148554809747972280),(881,76776087659410788810391704),(883,9187464947539220291753),(884,767597786244073872459924201513),(893,7121298999197035692195),(895,71938096854073946102120617),(896,17047691390),(900,1148550411030372527),(902,1148557009912447198),(908,999920628009640090),(909,927843789497966747),(912,819738703185780789),(913,9298158932676165722259),(914,41875428520582557713152411323993858101),(917,14351864145614343290884),(918,1486240109874995269),(919,14499438098204019703812),(920,77078319217912082282799267),(921,14647012050793696116740),(922,14794586003383372529668),(923,1067475172176011466),(924,14794631044877875544068),(925,15089787958356128956422),(926,544994935116857380),(927,8117526766917455691931),(928,3481897),(929,3514709),(930,3547457),(931,227055728476210),(933,3252489),(934,14315015698961427202052),(935,1541621601013594069809542570573828),(936,14610163604140780027908),(937,14794640053176776130566),(938,14942204997467551956996),(939,1062180362358285082164988190740),(940,14351918195407746891782),(941,122059616534681),(942,14610172612439680614406),(943,126033911165968225795260436),(944,124825206662251983023669283),(945,1582186424452580546205703156662278),(946,130869835760325128897200163),(948,3219733),(949,1391682111429992518),(952,3252503),(954,14351972229807048187922),(955,3219739),(958,127243058301481241373081635),(959,126034132481866612198375459),(960,233103042428978),(961,136355146301539),(962,8523395661787611512982),(963,231453774987314),(964,235302065684530),(965,3514715),(966,3547451),(967,3383643),(968,210474893807931214330339803142),(969,3219749),(970,1541591888941272553707278082113540),(972,3252519),(973,7674750865951757115463),(975,3449129),(976,4464607518428148195369),(977,1148539963388158127),(978,3186987),(979,3219755),(981,102266125508775),(987,3416379),(989,544968544220520489),(990,3449141),(992,3547445),(993,76171477256715677839311016),(995,3449143),(997,3547447),(999,5152348604499966798097751511359657),(1000,3416411),(1003,229254751731762),(1006,495455339551440964),(1007,1144052859924242535),(1008,139104865550456),(1009,14899470489),(1012,911181903994965917928767979572),(1013,3219787),(1014,3219821),(1016,3252549),(1019,3252551),(1021,860288694569083016),(1022,3318091),(1024,927851486079336520),(1026,1053948976305422442),(1027,13209003795839235973190),(1028,3416405),(1029,3449173),(1030,4464364296557258113044),(1031,5192920853160968376632733330768048),(1032,138551485546642),(1034,1612398075589779559),(1035,31133455786246055852957737),(1037,3514721),(1038,954876382378442836),(1040,136349643374677),(1041,3449189),(1042,3481957),(1045,76171182144862937220243660),(1047,197370860912702),(1048,113261375971486),(1050,3383659),(1051,3416427),(1053,3481963),(1055,1071985918628978861),(1056,10847144907794861588519),(1057,9335110969269954240684),(1059,13355951675504417628234),(1060,9445737374571684036767),(1061,77077802650524625250238646),(1064,9298082356639026282652),(1065,1058466322244468931),(1067,11584848046354197815322),(1068,130857387548838),(1069,1387144423317872681),(1070,9187311813598091051032),(1071,347127563579462398456408937921504815071387),(1072,1071983717927633042),(1073,9371900854832117121145),(1076,9298154425228381888692),(1077,1071986469458288813),(1081,16644636824),(1082,139651399532569),(1083,1720444882952609847),(1084,38387564232380472663433271),(1085,195720318378052),(1091,196819494387719),(1092,14094177265709348806750),(1094,8191345281054673428652),(1095,140202431078601),(1096,14094177263506634293307),(1097,1062978718233215141),(1098,1612358492768493606),(1100,8634076146023695310995),(1101,23892639749),(1102,13020446866),(1104,111064164892867),(1105,8892402629446632571036),(1107,120960977551519),(1109,16711844040),(1110,8892402629444485013660),(1111,17613853160288775911932482322849480708),(1114,9408915959963302092986),(1116,71939609590682877617750162),(1118,131403384914083),(1119,345766766418777594156549208160799244484771),(1121,89464975092337560468619289),(1123,140754603090127),(1125,628946084214071732561113546947),(1127,279798931323641768027426439172),(1128,14228070417),(1129,1071985916682657955),(1130,1080995317913796767),(1131,1044957722989633672),(1135,11437260581316170539046),(1136,819754099503210553),(1137,139104864895028),(1138,9150512908198867329144),(1139,77380144848956864285180080),(1140,4169459615447818870857),(1141,122058274209947),(1142,11806344084877002375224),(1143,999920078253834414),(1145,970579147049783329211019296774),(1147,93090424327064095132295193),(1149,1139541013624791229),(1150,70125113998057619821199513),(1152,1486237360290619461),(1153,9371900854832117121176),(1158,932356736383549611),(1162,1116998272918429749),(1163,819747495520706613),(1164,8670969634170376544442),(1167,927846539149631651),(1169,74962256307203669542961260),(1172,9335137998014611415233),(1176,900819993112813625),(1180,9408979018052921680028),(1183,1148538315060330682),(1184,7379521876186828554388),(1185,1071985918628880557),(1186,8634062631925674623125),(1188,56221839833642485253595272),(1190,9445872482560438034601),(1193,9371765743541136859193),(1194,140754603040999),(1195,1153061708514418895),(1198,60754758146786543157821588),(1199,1603343596663513133),(1207,199567937781810),(1210,8634031051746929598548),(1216,28134843239763565523267149969287666836177953013764),(1217,4169446102449913503817),(1226,1121528811856863385),(1227,1153061708111552687),(1231,4685914399168258334775),(1234,4685936917166395187255),(1237,5111716931694174626912051605700767),(1241,8080538698229321310366),(1242,864791196093849657),(1244,13289054361),(1245,1071986469458452675),(1246,4464553463685533065266),(1247,14462598659850004201478),(1248,1582191371073917402547305542893572),(1249,2089281327771555914135819929124868),(1250,986402131136774339),(1251,15503966409),(1252,1720444884026351671),(1253,869299194237984922),(1254,1148538865957069002),(1255,1148547112361484495),(1256,139104127639708),(1257,3383607),(1258,7600896323567142273179),(1259,1058450378587398298),(1260,71335294313372198815359139),(1261,1062978719374139562),(1262,115708633757849303062952971453800430747652),(1263,1612350796187099174),(1264,14499483139698522718212),(1265,145655974592827369775372087065332959723524),(1266,918840439406518426),(1267,14094370921041806483550),(1268,1720444883825385566),(1269,1135039063399309524),(1270,139103053766828),(1271,93695551328666912121307177),(1272,869298094726176922),(1273,999920078253678739),(1274,140203705983135),(1275,3481959),(1276,2941239),(1277,4464382312605236477972),(1278,71032583243129772234465454),(1279,1148557009375576286),(1280,1148557009375445199),(1281,1720444883825385563),(1282,9298217479471321538707),(1283,76776087758510871736139944),(1284,1630363545428901930),(1285,1148554810352320734),(1286,131404995747998),(1287,1085496718316355754),(1288,11806208975238779543577),(1289,1630365194897940522),(1290,1071985917487964323),(1291,9187383865151929393302),(1292,1342104578082299938),(1293,195720318345252),(1294,3383655),(1296,12765570287405265018909),(1297,1121523314298765478),(1298,116554340130821),(1299,127007083274406),(1300,4685954936513512489010),(1301,1228871),(1302,15503794326),(1303,77078319217912082282799263),(1304,71335294173751263377039523),(1305,11400367093718708535338),(1306,195719982514212),(1307,131955623403632),(1308,140202431004822),(1309,1153061707239088287),(1310,3088743),(1311,3383679),(1312,72543150154280957008969864),(1313,2924853),(1314,139101912703165),(1315,1058467972921188506),(1316,869299193969549462),(1317,210015244476478),(1318,1153061707239186583),(1319,1400655222199984169),(1320,129207314800794),(1321,169881123831858),(1322,4685981960860928294960),(1323,77380144655278989221634208),(1324,1153061707037761695),(1325,8633995072433504403602),(1326,210015244378174),(1327,9371950397727291392174),(1328,544992184458739750),(1329,25703686200),(1330,572023680512041015),(1331,3137883),(1332,3449209),(1333,7822239241349198676025),(1334,864790095776915513),(1335,986392784549527709),(1336,3416421),(1337,572023680512278584),(1338,3416373),(1339,70729171052472615656767642),(1340,160950945671164982053787009060),(1341,70124486732197370409590948),(1342,113262516822174),(1343,130857454854345),(1344,1153061707843354831),(1345,7047228253789777281062),(1347,1085498367583641769),(1348,869297544769233046),(1349,1612358493171146790),(1350,196819494158374),(1351,196819964190790),(1352,1612358493171146822),(1353,7600918847064515002518),(1354,10921224623562902765576),(1355,873798943896707223),(1356,1720444883556876367),(1357,986392784549527699),(1358,11363446581224343371796),(1360,1720444882952658999),(1361,60755606814114671471345814),(1362,75264118759675707532837017),(1363,3137899),(1364,132506722296015),(1365,1720444884026400823),(1366,130857387474983),(1367,122059683864726),(1368,343043510278419893788726766811353665929368),(1369,70124486727690471777525896),(1370,115460238057477730594570324),(1371,110514274582674),(1372,1148550411634417830),(1373,1148557008100139191),(1374,77380661380308926490812592),(1375,4036884103174352600383045021661798129329340455),(1376,3456766604104390090580079209756419800803966982),(1377,116560447348790),(1378,1040437629546848425),(1379,1085495069048692899),(1380,70126220762173494508462216),(1381,1117025214779031651),(1382,14228742341),(1383,470968576149796767899684002923542193684484),(1384,1252017190694215701),(1385,1071983718397690025),(1386,11363739320698083385380),(1387,11806208973589176557600),(1388,11806208971939909074975),(1389,13208364209366475874383),(1390,7343049350197241128486661276581930),(1391,11437274093764252966934),(1392,130304208863397),(1393,103915929796773),(1394,38387453335714659312222246),(1395,195720251088973),(1396,1860040527677186101),(1397,109963243364404),(1398,1657386792527667248),(1399,11437274092115052650518),(1400,1612358492768493638),(1401,210563725279268),(1402,70730351792736862132076738),(1403,1135009372759720063),(1404,842274297670394025),(1405,1071983718196240547),(1406,1720444884228071518),(1407,13577312605488510672937),(1408,1765453939715137602),(1409,999919526887211160),(1410,1612349146650828835),(1411,824251651280019592),(1412,572015983460925502),(1413,3449191),(1414,1616862092395864126),(1415,1657386792661917765),(1416,38386863053415099488682022),(1417,93090424309049696622772249),(1418,901327947130264165274127532068),(1420,15052921508301967499330),(1421,1603340847884443689),(1422,11363487116369903132708),(1423,1612350796187099206),(1424,126458065084500),(1425,628946084214071732561180844234),(1426,206716306726965),(1427,11437981158905817260082),(1428,70730351788226115544768659),(1429,1603343596931948585),(1430,1720444884026400827),(1431,3481969),(1432,1071984270166532259),(1433,4685981958111276613694),(1434,4685981958111276711986),(1435,1818695),(1436,15385620501941931622450),(1437,128656686538949),(1438,2974053),(1440,631421359313030172756741046430),(1441,13577312604387119996969),(1442,8634076146023695663258),(1443,1148520721598955670),(1444,11363464597822077575204),(1445,77078319276470424458477755),(1446,116560313409685),(1447,4169446102448839639090),(1448,15705358435),(1449,139652204839033),(1450,140754602672287),(1451,140754602614943),(1452,102266796671027),(1453,1135029166586626245),(1454,1153061708514156719),(1455,14899732639),(1456,210563054059570),(1457,11437445232199628939305),(1458,846779546028302490),(1459,544968543952085028),(1460,139104328032368),(1461,11585127268431583174682),(1462,1040435979876753577),(1463,196819964190758),(1465,1058459725174702275),(1467,1062978720179642575),(1468,9445818463007429746864),(1469,140202632265839),(1471,1153058407294894249),(1472,77378373754336014174068891),(1473,7416419872882147139734),(1474,140203706245310),(1475,855787295844130979),(1476,14899814595),(1479,1053958868621434964),(1480,986391685037940893),(1481,1720444884227596335),(1483,136905372475561),(1484,108504708255088173711245348),(1485,210015244214303),(1486,210015244181535),(1487,115463853326510728799469615),(1488,1139539911093215405),(1489,132507057873052),(1492,7416419872882147139732),(1493,1878054926186668085),(1494,1703910586891928834940339568640004),(1495,38387342839913744695730217),(1496,77378373745326615895974041),(1497,15121510078609214046209153087049875460),(1500,136905171460297),(1501,986392784549527711),(1502,83418980899165915859558418),(1505,1116998264529788969),(1506,38365611197765780921311502653806152128594427559940),(1507,15121652085187000624538223610226065412),(1509,11806425149670160670745),(1510,11363487112521276825641),(1511,29621191630519404098658340),(1512,104465954168985),(1513,106115624263833),(1514,1144041864204861641),(1515,14499523693536048365572),(1516,1058449279075852442),(1517,2089281327771039405301756061679620),(1518,1878054926790713394),(1519,1878059874593038386),(1520,14899667097),(1521,13134590733973505613865),(1522,11363577187812560371741),(1523,119860995498074),(1524,1745016),(1525,1818647),(1526,127007083389081),(1527,16912678997),(1528,1693459025088544889),(1529,869295344135118996),(1530,277331515939561721611654660100),(1531,202317723713613),(1532,1474612),(1533,911215751445790194745162973224),(1534,16107839691),(1535,116561655005209),(1536,1878059875398467634),(1537,14351949740946371952644),(1538,1801489334609272867),(1539,14130485216627722174506),(1540,14093884491596093153335),(1541,139102851629146),(1542,1085496718383702214),(1543,132506923622601),(1544,139654956302457),(1545,16913473620),(1546,1720444884228071486),(1547,1603340845535633449),(1548,12282175583),(1550,9150639029325103300719),(1551,752167665607172152),(1552,10182981076687983411221),(1553,1270064574820999191),(1554,8855473099851636269140),(1555,14027415752),(1556,98966248038452),(1557,11437553315291949621270),(1558,118479416146543790858043398),(1560,16913465556),(1561,911215751445790190896872276008),(1562,572019282264440900),(1563,16644743288),(1565,130857723322443),(1566,1035949972367810662),(1568,16913072249),(1569,12282175559),(1570,83419239239165634297397269),(1572,77380144857966262831554733),(1573,12765570287955625025562),(1574,1085496718383702182),(1575,1720444883556851791),(1576,102265051635863),(1577,8560194582591139291289),(1578,11437233557518980341782),(1579,1058448727910678691),(1580,100065961246871),(1581,11437526295343385714710),(1582,55617229322867031479206024),(1583,1468216364308684869),(1584,229253677752355),(1585,837759151493054619),(1586,486442641329258546),(1587,1459212463790161989),(1588,1148521271623344298),(1589,15532464787827211018276),(1590,107605761626473150496022564),(1591,3023205),(1592,4169459615445604016169),(1593,58337459986447837324140680),(1594,1342104577746755623),(1595,104466155413658),(1599,1144052859924242539),(1600,1724175665335251888982071854546948),(1601,89464679908407982143356964),(1602,1751954682080706564),(1603,544994935116832809),(1604,93696436785893249061896230),(1605,1062978720179380399),(1606,869295345141883030),(1607,1697926884815806519),(1608,210015244656719),(1609,1139516821349032106),(1610,1148557006153932970),(1611,72241988691608263229661343),(1612,93090424327065194845323289),(1614,855787295844196515),(1615,7018411948854286449054533474811925),(1616,71939609554645283163668642),(1617,1630372891680661546),(1618,1121528811856863416),(1620,1148547110146531482),(1622,1071985917487964335),(1623,13208364209366475989071),(1625,1058450378587496602),(1626,7084252369969044684936),(1627,792374714829109685930913316909),(1628,1148521271623278762),(1629,11806208974138999431207),(1630,11363464596172608692259),(1632,8486331036854419472534),(1633,106115422937241),(1635,999907981746692263),(1637,1148557009375445182),(1638,1153061708312830135),(1640,1720444883825385534),(1641,140200014823583),(1642,1153061708111470767),(1644,11363487114170745593876),(1646,1387139475112747028),(1647,121506840690840),(1649,127006881923183),(1651,995399983804268701),(1652,11437274093764252966950),(1653,544997684500004920),(1654,76473450484245892672528553),(1656,1148557008704118959),(1657,1153061707239137439),(1658,132506654728361),(1659,1062978718233223331),(1660,1630365194897940554),(1661,131407344656581),(1662,77380144857966264442167465),(1663,107605761446326966176481300),(1665,986391685037899923),(1668,1058467972988494019),(1669,1720444884227645487),(1670,11363464596172743024660),(1671,130857387499689),(1672,126457461932231),(1673,1720444882751332407),(1674,70124486750212318741995656),(1675,4685968447310448222249),(1676,117269973957713831009583108),(1677,206716306726953),(1678,1148531167496462499),(1679,1720444882952658975),(1680,210015244263455),(1681,11216124833512066236456),(1682,11806407135271382786080),(1683,4685981958111276548134),(1684,1720571878760570927),(1685,11437233557519181594646),(1686,1153061708312879291),(1687,15385070979222629425188),(1688,954862087989067925),(1689,855785096552456355),(1690,1071986469458370723),(1691,76473450493255290950525104),(1692,11437553315291949621286),(1694,12214796342),(1695,1071983718733037726),(1696,1148547113099509926),(1697,140202699243687),(1698,14899667103),(1699,131405465313438),(1700,72845197051658138817970329),(1703,140201558532279),(1704,8560329686730864517286),(1706,8191340768108593004690),(1707,8560244123836442230920),(1708,138552290951326),(1709,14899863753),(1711,8855513644349823500479),(1712,140754603040975),(1713,7084410014100092207255),(1718,138550546071589),(1719,2039860),(1720,38387453497865138430525490),(1721,4058770141606411051078),(1722,120407194763411),(1723,70126220762172394527023240),(1724,122607896027295),(1726,9187383865151929393300),(1730,1657386792662171727),(1731,6715425557287482589209),(1732,1603335349118591012),(1736,14899830979),(1737,15503966415),(1740,1148544913472209071),(1741,104465886920851),(1743,8707921659766498492578),(1744,129758144315567),(1745,4685968447312394436646),(1746,1139541563380416668),(1747,76775645036653652596768914),(1748,77380661222659848177696918),(1749,104465886945433),(1750,103915929772194),(1751,121510733455532),(1752,8781695141206715383966),(1753,107605761603952953134563373),(1755,8670956115124821655739),(1756,2089298664070889265111775794298884),(1758,869297544769233062),(1759,139101912670395),(1760,112163139592379),(1761,9408902456310238666908),(1763,1040432681274646678),(1764,76473450484245342916714665),(1765,869297544701878422),(1766,1148548761762881719),(1767,77078319276470424458477760),(1768,1148549312122437783),(1769,1040440927007817886),(1770,1085498917339250839),(1771,122059079737491),(1772,131406606360739),(1777,140203236335790),(1778,8818588629354134683806),(1781,127006948999314),(1783,855784546259771542),(1784,869299193969426585),(1785,127008492601497),(1786,6936804533563641110676),(1787,1148547113099706558),(1791,72846303896839356083912840),(1792,13208350698567593484326),(1793,24093073464),(1794,544996034964029478),(1795,10920765254751643549704),(1796,1724948483452756038),(1797,102815747006615),(1798,986391134141128853),(1803,1135035764393893999),(1804,107602220121856116385284149),(1808,71333744647247422305935524),(1809,9298212954429740490860),(1811,76170812957749643903008826),(1817,7600900822769125843102),(1819,1053968770869780564),(1821,1603420021917040708),(1822,9372062984418702459000),(1823,1144052856300929192),(1824,102265185853589),(1826,122058811130002),(1829,129758144225455),(1833,138554573144173),(1836,1135012671696920639),(1837,11364329362076781150376),(1838,999919527222878402),(1840,16913170553),(1847,1622039),(1849,616566079247609626062098907298),(1850,986394983572717723),(1851,777501304935034428973220593690),(1853,8191178623127234265239),(1854,76775645036653653402173598),(1855,8670897547437199876254),(1857,113261375930526),(1859,14093884488297558556734),(1865,986401579770011795),(1866,17114554566),(1867,631415616325100193510298206354),(1868,206716306726967),(1877,1135009372893601855),(1878,9150404785519160975419),(1880,136353670168696),(1883,115461271246282647860666462),(1884,122059079540891),(1890,4464607518425329623081),(1891,589330793994154389098380648603),(1892,1148544911861473449),(1895,106663500800151),(1896,76775645045663053291045066),(1897,126458065264742),(1899,7600914343464887763102),(1900,16912679033),(1902,8634112170967121731695),(1912,8523323606392395554974),(1915,127008559980710)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2337057 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x227414c81c51a91 0x26ac22180c50da2 0x356c29285270662 0x227e36186c71562) (w 0x9b40628e0d016d 0x26cc6a48a1701d2 0xcc402281310532 0x166c2cf81a70d8e)) (q (w 0x1f3c36186e7113e 0x2fd205bc043086e 0x29d458d8119179a 0x109464487c514e2) (w 0x254471382ad0376 0x24f44b9892711f2 0x4c64c6899b1152 0x12541f2866b1959))) (q (q (w 0x10de5b2835287cb 0x1b0c05b8aa5034d 0x25cc48b81308dcf 0x281c30083370d22) (w 0x35bc36386e71362 0x10e02180b70d86 0x3b5a05bca9317a1 0x32c37141318792)) (q (w 0xc8409881cb05ce 0x10c15c859f0b36 0x2da098c6c30d8e 0x240c05bc0cb0646) (w 0xae42cf859b0262 0xcf2098c6c70086 0x2d2465b885707a6 0x1ef43db87450672)))) (q (q (q (w 0x21fc43e88850a0a 0x16c41ac82ef133e 0x258c4b989511112 0x266c4c689b11cb2) (w 0xbbe5ac85430c02 0x266c4c687251361 0x4c46b782ef16a2 0xae42c586c70d86)) (q (w 0x2f440d340438086 0x10c1d186c3063a 0x149c24a80388263 0xe62c481070ace) (w 0xe9c1d28a510829 0x2044177ca05021e 0x10c31b89eb1196 0x12bc0f9432196b6))) (q (q (w 0x43403080930446 0x203a1e4c06900ce 0x105638f82a30be6 0x16c427945f388d2) (w 0x19144cd89a912fe 0x276c30e84f38c3e 0x8745028811092a 0x2c4a371cd59074a)) (q (w 0x24f44a8891105e6 0x1b9e49e8951055a 0x185424983a50d19 0x183c10f8cf713b2) (w 0x1054190c0430642 0x10c361832d0c6e 0xe9c1d28d58882b 0x149c36b8c590016))))) (q (q (q (q (w 0x4c42fb8d5b194a 0x183e02186c3065a 0x183c31b84150be5 0x105602186c3065a) (w 0xe9431f84f306d1 0x167c2cd8d590dc6 0x1b0c0aa8b9706d3 0x1b9a279c4150086)) (q (w 0x266c4d889a90ed6 0x63c62c85290872 0xfcc5a681f91afa 0x18fc1a683551a8e) (w 0x35641d28297043a 0x13cc2fb8b7f194a 0x1b0c19681550262 0x10542cf859b0086))) (q (q (w 0xfce6d6834c83f3 0xfca279cb9708d1 0x23f40fe802b030e 0x6b453d43f3808a) (w 0x185c0878c7706aa 0x8640e282788be7 0xe9414b83f30be6 0x17dc65285851ab2)) (q (w 0x166c2cf81f909e6 0x1b0c1968131082a 0x18da0e2c6c70086 0x1b0c19040398072) (w 0x1b0c021898d06d2 0x1494174803c83f3 0x123a01cc0390c62 0xbbc01c801b05a2)))) (q (q (q (w 0x28141d280108073 0x10d213cc59f0b36 0x9e444e8013074a 0xb462cd859f07ca) (w 0x1b0c02181f90072 0x28141d2836c8073 0x22f20fcce450122 0x22fc31f823f035e)) (q (w 0x382c3638d59074a 0x111c22181f9043e 0x227211fc5250a4e 0x186c71984bb00de) (w 0x351c02d848d035e 0xe9410e863f0506 0x167c13c86c71ab2 0x714021823f0b36))) (q (q (w 0x35211fc0390d86 0x7e40058017074e 0x149c6ad8b0318b2 0xe411f899505a2) (w 0xe636181310086 0x25420f7c1ef1309 0x26c449389a3175e 0x4c44c68d6f1336)) (q (w 0xe63618039038a 0x11c16f86d50265 0xb8c29181cb04ce 0x4c605b83ab05ca) (w 0x2a44022843905bd 0x21fc58589a917de 0x266c4d88e3f1d6e 0x35640988e3f0bee)))))) (q (q (q (q (q (w 0x1b0c2c58327131a 0x2e5c48141318d8e 0x1b1c4558131132a 0xe415c859b0b3e) (w 0x1a44d540398086 0xe605080388087 0x4c6033806913f9 0x43439189d700c1)) (q (w 0xab464c41318262 0x83c44680628267 0x1720e2c9f30432 0x29bc19241cb8862) (w 0x83e1568b6083f3 0x25cc49386551345 0x182211fc9b11352 0x137423542798b72))) (q (q (w 0x138426e85da8507 0x177c6a385da8573 0x62c5dd8db085a3 0x261a174c5dd03a6) (w 0x1a2c73942ef8c92 0xc9e6f288b88643 0x177c2ed82750d15 0x4c01e832686d3)) (q (w 0x1c8c0988c8b002a 0xfce15c855e87cb 0x3bc220acdeb0a49 0x12347228db7064a) (w 0x4342af89f31a12 0x105221ac561020e 0x7141a683251de2 0x41c08684351cfa)))) (q (q (q (w 0x27cc2b086c70d86 0x4c72243259b26 0x4c46458435802a 0x147c67341318e46) (w 0x37ac20c84af0b12 0x39f2247c3651b4e 0x1b1c4d58869193a 0xc944f58131091e)) (q (w 0xe4361872316b6 0x2712192c0391b26 0x1b541fc448f889e 0x18344698e448977) (w 0x4c44f5855f1a12 0x1052098c7230072 0x13ce01c86c30e46 0xd9c0d78a2708d1))) (q (q (w 0x3bc410c81d3069a 0x13cc005810d1cfa 0xc9436186c70262 0x4c601c8d930072) (w 0x434363886906a1 0x176c3388d470446 0xd9401c85e50bbe 0x41c52343258d86)) (q (w 0xf943328ba310c2 0x105c01e43e58e46 0x157c2b0810d05a2 0xec01e85de89e7) (w 0x12f425a86b28077 0x41c2ee858904ce 0x105c04985670ce2 0xf9401d84f3064a))))) (q (q (q (q (w 0x1b0c39180390bca 0x2e086800a864b 0xc9425ecac70026 0x1f2192c0390bca) (w 0x54222829b0ce2 0x13cc1b283c905a2 0xe42f283e50076 0x12f438f86c30e46)) (q (w 0x4c42f28aa9064a 0x9cc2f141318072 0x9de13b868a864b 0xb4453e8a0d0bb9) (w 0xf2436380428793 0x10e36181310072 0x392c09c836d1c89 0x12bc24a89eb0b12))) (q (q (w 0x1b0c09885670ac2 0x34244f589da86db 0xdb4087834b1c8a 0xc821a5c6c30262) (w 0x12641bc8417064a 0x1584257836510d2 0xd2c13b86c30ace 0xe436381310086)) (q (w 0x29f46f585e28087 0x9dc021810d021e 0x10e01c834b0262 0xe9c1d2834b1cf9) (w 0x10e09880390086 0xe9c190c6c71355 0x1b0c01c834b8792 0x2b84645436d8262)))) (q (q (q (w 0x1b1c19080131de2 0x17b402186c30072 0x2bd21bcc03906da 0x3bc40d7805b06ca) (w 0x6c01c86c70642 0xdb42f6804306f2 0x4a0d7c6c30072 0x10c0d783a7074a)) (q (w 0x1c6459440438262 0x138426e8afa835f 0xdb633c8a148643 0x10e0218d930071) (w 0x340a1b6c49306d9 0xd942c482230276 0xe42f2834a8277 0x4c602186c30262))) (q (q (w 0x4c21a5c05910a1 0xe402185e51552 0x43c0d789f28087 0x25cc1c8823e8263) (w 0x25ec3248978835f 0x26c40d78950847f 0x177413b834c835f 0x18520c4c1870312)) (q (w 0x26221b2c2170c66 0x166c02142ef85de 0x9b413885dc86f3 0x9ac13385dc87cb) (w 0x2a6c24a803c84cf 0xf633d821d0c3a 0x4340b28a7706a9 0xe41bc80431cfa))))))) (q (q (q (q (q (q (w 0xf2454d8dea84d7 0xda4135806707ca 0x1342135c3790072 0xd3a1b4c16302ca) (w 0xec24a88a710d2 0x10c086816506d2 0x12f613580390d8e 0xb441e48a051bd5)) (q (w 0xde401c826b097a 0x12f66f582d084d7 0x10da13bc2770649 0x87430e855d0496) (w 0xd52125cc8b0cf6 0x2a6c03184190aba 0xde402184b704ee 0x39c05c42778072))) (q (q (w 0x1b644d98437026e 0x37ac291810f012e 0xde40218e7d04ee 0x17ac2f680490d8e) (w 0x18f401685f10072 0x214a05cc26b0086 0x27ac309802d0baa 0xda40308495114e)) (q (w 0x2e41258d59021a 0x1b1c1bc804304d6 0x7e40c4402d8072 0x4c77882190496) (w 0x1a2c17440b98792 0x19c086816513ae 0x247c0d740b98172 0x8641258ae3069a)))) (q (q (q (w 0x2e42f680131de2 0x10c1bc86c7005a 0x275c0d741378072 0x4dc08681651af2) (w 0xb405c85ed0db2 0xde402180390d8e 0x139c2ed402d8d86 0x6425e40b989c6)) (q (w 0x2a6a09bc5e50172 0x62601d801107ca 0x179405c83c9026e 0xe4021802d0be2) (w 0xf2401e8db0826f 0x25cc1c88950807b 0x30342cf803c835f 0x179405c81370cca))) (q (q (w 0xf601c8043005a 0xf4563859f0025 0xe401685e50172 0x2a6c25e402d8086) (w 0x2e41e48e7d07ca 0x12fa01ec0390086 0x7f40b4843309f6 0x370431e8ae3065a)) (q (w 0xd541a685590aba 0xf400d8ef103a6 0x99c168802d0d8e 0x2e41e48e7d07ca) (w 0x11a201ec0390086 0x1b0c01c803d0bd6 0x22741258012807b 0xf241688451140a))))) (q (q (q (q (w 0xd2425d41378172 0x91432183a3063a 0x2ddc41f81d90c3a 0x17b477b84df09ce) (w 0x92c6ac86c30496 0xb401e86c3026e 0x4a016c0390086 0xe4125802d06da)) (q (w 0xb601e86c30086 0xb201ec2390445 0x622016c0430b3e 0x2e416884510792) (w 0xe401685e50086 0x4dc5638012826f 0x10c01685e50172 0xb6021859f0072))) (q (q (w 0x176a021c7c715bd 0x5209bc681089e 0xec09b83c91b32 0x176a01dc02d0072) (w 0xe4016868108a6 0x366201dc03b0026 0x1c3409d41698776 0x159c3408493090a)) (q (w 0x5c08789f30022 0x4ee01c802d02d2 0x194247870d16b5 0x19601680390d02) (w 0x20140c4c5b311d1 0x200400e86450cee 0x19400a8d3f103a 0x4ec01c802d02d2)))) (q (q (q (w 0x2a02032c0390bd6 0xec03280130daa 0xb401c81690276 0x347434182e88077) (w 0x167401d40658026 0x19b46d8403b805a 0x1794389846712ae 0xee01680390076)) (q (w 0xec2d183bd0015 0x19ec30e400b805a 0xee33c882a805b 0x4ee3e489f71519) (w 0x9e0088015004d 0x7e62d0867d05f5 0x296a111c61f09dd 0x9166aa83830642))) (q (q (w 0x212a125c66d1415 0x105c73942678d02 0x5745a285670036 0x176a135c0670e16) (w 0x5745a28567082e 0x5b41ed42778e16 0xc760e685e085d3 0x3142049c1370125)) (q (w 0x1b424c8b4500b2 0x397417b8092826f 0x123c00a409382d2 0xc9653a8e5a8643) (w 0x1c0c1d886c90e51 0xcb636286831b32 0xd2638183b10e51 0x32821b4c6831b32)))))) (q (q (q (q (q (w 0x2d142b3801b082e 0xdb6034815d0782 0xde62b0815d0791 0xa741fb81ed0499) (w 0x157c15c837883db 0xae60348276849b 0xde638582670791 0x1584196815d1a7d)) (q (w 0xf966fb8677139e 0xda439483b31a7d 0x1b146d78577107e 0x106633b87031bee) (w 0x1a045a543e587ca 0xe0c72286c90026 0x1b140b489f3021a 0xe0e2ce85610abe))) (q (q (w 0x2e14219c15d0e7d 0x852227c59d0ac2 0x113c34085d51d72 0x158417b8383065a) (w 0x1492196c59d0abe 0x364c69f43838baa 0x94c39483b3089f 0x1b142ce8369170a)) (q (w 0x167419683830aee 0x36c42bb83f2865b 0x5a436289f51696 0x43403243698b3a) (w 0xc9a032c56109e6 0xc863408321051e 0xef4086807b0829 0x4c40328daf0642)))) (q (q (q (w 0x5a404983690d02 0x2e12032c32d0b3a 0x364c2ce82b90792 0x149a03dc32d0b3a) (w 0xc862288093826e 0x1ec2ce86810a4a 0x42c5a2406580ca 0x24f4643892680f7)) (q (w 0x5a44fa844e8217 0xc9e032866d0b3a 0x157c2b082f70865 0xc9c3368b850b3a) (w 0xc842f142f780ca 0xc865c28a7d0b3a 0x114c1338dd70489 0xc84122c59d00d6))) (q (q (w 0xbdc2ba82530e2e 0x94e19380650cda 0x19c15c85e906d9 0x1943368b8504a6) (w 0x27d469f40658b3a 0x19dc2ce816905f6 0x1942ce83e484a7 0x1a9c42f8d3e84cf)) (q (w 0x1584126848d02ba 0x37dc48c86770abe 0x2d7c69f424d86e6 0x9342bc8ba31c96) (w 0x16746fb82530cee 0x1944aa826706e6 0x86468e834c80cb 0x167431b42198026))))) (q (q (q (q (w 0xf8c634424d80ca 0x99e38b870684a7 0x15dc62042b98752 0x15dc31b424d849a) (w 0x9344d6859d00ca 0x235417e40658d8a 0x8541d98266849b 0x186411c86b2842b)) (q (w 0xbde3648dce84cf 0x2e1438183b30e51 0x4045d18ec685f7 0x34242af8561091a) (w 0x7c60f882f68203 0x148217ec2f1129d 0x2e440e543218156 0x11b402285fa8397))) (q (q (w 0x20dc13c432788d6 0x4c013846c865b 0x2542013c169051e 0x22f40c7893d16ce) (w 0x1ca41b3888d00c6 0x1e8c38380db06ae 0x148401386891abe 0x33ec5fe89f300ca)) (q (w 0x2d2c2af84e11a8e 0x158408686c50d92 0xa429040db8b3a 0x2d2c67d80db0053) (w 0x1b142af85610d92 0x1e6c40340db8b3a 0x2d44729810b1336 0xd9c17a8e0286cf)))) (q (q (q (w 0x1ac05a893d12a2 0x19406d85750aee 0x139426d832686cf 0xef40868c76864f) (w 0x1a0405a802686d3 0xc9c1b38688804f 0x2d2c6d78369004e 0x15d428c86c50aee)) (q (w 0x1a84032859d01b6 0x1102193c0650b3a 0x72c63486890426 0x1c8c38387291b82) (w 0xda401383270772 0x15d42bb85191696 0x19436280db1b5e 0x9e3628c370b3a))) (q (q (w 0x32e206dc0150bf1 0xeec21841c5838a 0x9e36680268397 0x16424480610221) (w 0xd9e1958b82864f 0xda62ce89c700c9 0x9c1b4824d0e7d 0x149a126c59d0ac2)) (q (w 0x9c2ce836d80da 0x137420b8b4486e7 0x2ff42ad846b0707 0x1941b4800506e6) (w 0x9e12680270b3a 0x9362af8d5b1675 0x146403280270b3a 0x361c47f4027804e)))))))) (q (q (q (q (q (q (q (w 0xefc6f743698e42 0x24544da893a86e7 0x7c633f81f087cb 0x17e4058873111d5) (w 0x34244e783210a42 0x1b242af8027091a 0x158401480650ac2 0x1c2a190c6cd0b3a)) (q (w 0x1b1433f83498692 0x36a1f9c0270aee 0x1940fc8731145e 0x2a3c4cd40db804e) (w 0x10c643689f7082b 0x10ce03484931aa9 0x10c44d683690da5 0x34c06482fb0c8a))) (q (q (w 0x1bc72285270026 0x10cc05a846b0872 0x15d403280db000a 0xc8420c83f30aee) (w 0x1be36280270b3a 0x1c2c41f83b30021 0x2d601386c505ee 0x2d433e8d750021)) (q (w 0x36bc1f9851d00de 0x1b34013859d0642 0x2d60fc843280df 0x2d428c81f111dd) (w 0x1bc01386c50b3a 0x273c7498560816b 0x2d42ce851903e2 0x9e03780270d8a)))) (q (q (q (w 0x38a037c2990dfd 0x219a05ac95d0666 0x74206dcbf1064a 0x179c14840e3877e) (w 0x1c2c1dd873e83a3 0x9c33a80670ac2 0xeec38541f18b3a 0x7e6013859d0cea)) (q (w 0x28e206dc0db1359 0x1b2406d8c5301aa 0x4441c1837f0e12 0x16740fc8d550af2) (w 0x74433a81f100ce 0x3563628065004e 0x19205ac1790169 0xa4605a81118d42))) (q (q (w 0x6444c8b451c82 0x15e40fc837f01aa 0x19c33a870903e2 0x9c2ce806500d6) (w 0x13dc14140d58d8a 0xa0e1de870a83f3 0x19406a8d5b0869 0x7e42b342998b3a)) (q (w 0x11aa087c131021e 0x159c38383830d4a 0xa6408683bd0506 0x19401381d1021e) (w 0x23aa087c59d0d8a 0x158401485210162 0x159a014c10f0b3a 0x314c5c2815d0706))))) (q (q (q (q (w 0x7443648b4101b6 0x3542ce86c5004e 0x3820fcc065021e 0x1c1c52681570a3a) (w 0x314c02284730d4a 0x7e433980db0a72 0x1b1401381d10d92 0x15e408780d50b3a)) (q (w 0x2f8403280290aea 0x167408841f98b3a 0xa666ad85388223 0x3542ce80650782) (w 0x7e408885750af2 0x14e217bc10f0052 0xbdc38586731a8a 0x3542ce80270222))) (q (q (w 0xa42ba8579021e 0x1ec29c402983f2 0x9c38b870280f7 0x9c339821483f3) (w 0x354087802903f2 0x19412680298b3a 0x1aa45c240d58b3a 0x146c141829100ca)) (q (w 0x16746e680d50af2 0x43e03280290d8a 0x159c098810d0869 0x43c67d86750ce6) (w 0x43e014859d004e 0x2d61e181370169 0x2d4343804501b5 0x1b2438583e102f2)))) (q (q (q (w 0x194215859d0d8a 0x3542bc810f128a 0xf8414c40b58052 0x2d4088837f0e16) (w 0x10bc2ce80d50af2 0x2d608780650052 0xbaa06ac04501c1 0x184406a8111038e)) (q (w 0x275406d807b07c2 0x159c036871b0af2 0x33ec33a86730abe 0x1b140878945016a) (w 0x10ac2ce80270d92 0x1ee0328029085e 0x190205ac2b9004d 0x13dc55e86af0542))) (q (q (w 0x35638b8cfb1676 0x2af44ea83e10e0d 0x159c2bc8daf0542 0x1c5c05a80d50abe) (w 0xa4217807b0e12 0x19401381d10d92 0xa6366859d0d8a 0x37da03dcba31b85)) (q (w 0x2d6033806b0792 0x25442d88359179d 0x266c0c7896312e6 0x2fe404a80631cfe) (w 0x106c5c2852704e6 0x1c2403586c903e2 0x1b1403281d1016a 0x3424013866706fe)))))) (q (q (q (q (q (w 0x9ec033859d0ac2 0x1ea04ac6cd0052 0xa418880950af2 0x3a5a03dc065004e) (w 0x4041f48d090026 0x1ec2ce80270cce 0x99a04ac029139e 0x391206ac4f70926)) (q (w 0x35426089430022 0x199c6d785791746 0x7442ce807b012a 0xa43628065004e) (w 0x184067852680cb 0x13044a1859d00ca 0xa433385791746 0x9e04a8daf004e))) (q (q (w 0x2bb2014c5ef0639 0xd643dd406598de 0x256388899680f7 0x642f184171aa9) (w 0x7140e589ec819f 0x19d44ff40d586e2 0x4061dd818c81b7 0x27dc087cb370b9d)) (q (w 0x2624592864710da 0x261c71b893312d2 0x36c080827b130a 0x9c2ce80d502d2) (w 0x2d4408741118a62 0x19142ce827b02d2 0x3b4a087c3bb170a 0x5e62ce802702d2)))) (q (q (q (w 0x251c0aa87a11239 0x19140b485311c6e 0x5e43838729170a 0x16741dd802704f6) (w 0x9c439482530222 0x16745c287071a8e 0x4441dd806700d6 0x44433a8b848223)) (q (w 0x110c09b41118776 0x9c1fd8e950a4e 0x5e6088806b0b3a 0x3a6443289d3164d) (w 0x25a44a382b505f2 0xe14298802712b2 0x25433f837f170a 0x2562ce811102f2))) (q (q (w 0x1ac09b80e300c5 0x19fc04a8348838b 0x2c9a0e3c59d02f2 0x25444b982b505f2) (w 0x2e141c2870906fe 0x167443289d30cfe 0xf9c0bc81c7012a 0x251a04ac0270222)) (q (w 0x14c4088c9691d32 0x71c38480950397 0x9c0bc867f06fe 0x27dc08740958b3a) (w 0x16740b480951332 0x2c740478198821f 0x149c1ab88330176 0x3ac10c8b1f0fba))))) (q (q (q (q (w 0x14945a280630872 0x18844c1897d1712 0x4c447a88d900ce 0x268432385b900d6) (w 0x262c4d3899904f6 0x4640b4894f004e 0x2454156810f0f7e 0x4044b880db129e)) (q (w 0x262c2ce80d51276 0x2082031c027012a 0x351c03182eb0196 0x19c03583bb0e16) (w 0x2542ce80271316 0x28e4067813680c7 0x3664341844b04e6 0x25f2067c06700d6))) (q (q (w 0x262c06780d58a5e 0x2e2404940cf804e 0x33c4cc898312fa 0x9c4c5806b0b66) (w 0x167406d89a1134e 0x352049c09500c6 0x9cc4c58d410896 0x33e013867f170a)) (q (w 0x16740318093049e 0x6ec09d40d5812a 0x4064cc894f0dd2 0x40449280451041) (w 0x1b45fe8acd08e6 0x9c4c584390a4e 0x258404980cf000a 0x36c04a806312e2)))) (q (q (q (w 0x167429280d50b3a 0x35546c881c4800b 0xefc33f8d471b36 0x19c035800506fe) (w 0x632002c0630b3a 0x26b42ce80050762 0x1b541bc4005812a 0x366438183bf0762)) (q (w 0x167400580670d06 0x1601380050072 0x200440281890039 0x7640e80150026) (w 0x1a6a031c42312f9 0x2dba036c623050a 0x188c34d4093837e 0xa0c2744095850e))) (q (q (w 0x296408240cf8d12 0x36e0c4897e81ab 0x40647e818703b9 0x210c37282170c31) (w 0x19f43818493139a 0xef464b8282820b 0x34fa082c10509d2 0x43e6fb86770782)) (q (w 0x24a098c18b03b1 0xb4c0ea40938c9e 0x4ee01383fa826f 0x119401387e30095) (w 0x251a0b4c59d000a 0x223c09d417984de 0x1b842af413b82d2 0x22d41e18b8482d3))))))) (q (q (q (q (q (q (w 0x914242893e830f 0x2d120c6c06908a6 0x114c22884e9021a 0x260c223897c8333) (w 0x262c0cc8999019e 0x4144d085b3004e 0x352067c525134e 0x142ce80cf0e1e)) (q (w 0x33e09d89ad0276 0x9c4c587e31041 0x4ec2ce800509d2 0x1c0c26e816881ab) (w 0x3d44714105916a 0x41451c80cb121e 0xe143888971030e 0x35445a8b850e06))) (q (q (w 0x2584013898b0b3a 0x4ec4d6813b019e 0x7206ac6c3019f 0xa3c00888311446) (w 0x1c2c38986450d02 0xe4002859d0e0e 0x126200ec0cf004e 0x2d146aa8011064e)) (q (w 0x2a0400a80130022 0x2c01c80050b3a 0x34fa008c0cf004e 0x4438a86fd031a) (w 0x2c01c8005003a 0x9da008c027019e 0x1a4013803904d6 0x268a00ac70b0782)))) (q (q (q (w 0x19144c689a901b6 0x5433680d5138e 0x33c01c859d0022 0x1ef458e4011804e) (w 0x2ddc39b803a802b 0x149a00ec10f0926 0x2c002801d1ac6 0x1c546fb824b01aa)) (q (w 0xe400886770e06 0x16067859d004e 0x3a62005c67508c1 0x2afa008c5cf147a) (w 0x1c1a00ec7a90ffe 0x21ac35840278772 0x323c74c403b8c66 0x18e031898a80d3))) (q (q (w 0x1492067c64919f1 0xfc45d440d5949a 0xddc6fa805c81b7 0x11c423781750966) (w 0x41619580451752 0xa5c0fe8a7d07ed 0x772087c06b00ce 0x43c0fe83f705c2)) (q (w 0x73414b81fc821f 0xddc121805c8277 0x2bc238846f0966 0x5cc0308ba9088a) (w 0x1146bb80c102c2 0x29fa030c5ef0656 0x1b44224847109b6 0x1142f7813b00c2))))) (q (q (q (q (w 0xa7408740618656 0x244214837700ba 0x4c2238d568183 0x6e00d81a31566) (w 0x244060844308dd 0x2cc05780d90036 0x6e030832b008a 0x31422185231c89)) (q (w 0x41414b88fd0346 0x18422386d080c3 0x6e064801b020a 0x6c030c5f71861) (w 0x277c4d0401b8d9a 0x2ea2048c9a71332 0x1b2c00d40af82ea 0x68c63980128037))) (q (q (w 0x2adc00d85288183 0xcac07280a90182 0x6c1b38173008a 0x31403088d6818b) (w 0x11419580e50166 0x2aba030c6cb0036 0x3912059c0610036 0x2cc060852b0886)) (q (w 0xd9c054817300c2 0x6c195804501ca 0x11408081fc8037 0x7240d640618656) (w 0xa8c1958dff11fa 0x7b200dc0450036 0x92411d82470ff6 0x23f441881730036)))) (q (q (q (w 0xcac09d82a31bfe 0xd843a6401b808a 0x318416582b30e56 0x2632054ca750fae) (w 0x1e52059c9930ad6 0x1a6c0be822f03c2 0x10f44e040c19436 0x73c51340c58876)) (q (w 0x4163148d188203 0x2a841c8804310fd 0x26c43ef86f08087 0x4ee14a88de821f) (w 0x5a64d8858f1325 0x61e23e86570c0d 0x28b42eb80c91ba9 0xb1c2da89dc831b))) (q (q (w 0x1e1c1af836117c6 0x29e40d988230f7a 0x2a841568b1110fe 0xbfc144819b0722) (w 0xb440b185288333 0x112c2f585250172 0x148c0b182d08347 0x15c10b8da4835b)) (q (w 0x4e0098e82838b 0x18d42bd89291645 0x292403841c7891a 0x49411b800e8393) (w 0x2d52007c2c70586 0x265c6b080130766 0x75646b82de83a3 0x295a0eec9751311)))))) (q (q (q (q (q (w 0x98c37a41e18656 0x34ac45d41ed8de2 0x4a018c0310066 0x2a8a0f8c5a70b4a) (w 0x2f840658b0702b2 0x4945d641f9808a 0x6540018cdd0586 0x86629d8966842b)) (q (w 0x4a117c31717a1 0x16942d3844b0052 0x8de2f481d88053 0x8ee2258ec91bc5) (w 0x90e338866f0025 0x9160e785e91899 0x269a123c60d0bb5 0xe9c009424b8c92))) (q (q (w 0x19e433d8012849b 0x12c424b8246849f 0x2e605c82d0848f 0x3ac2129c5350025) (w 0x6b4292404b8096 0xec400942638a52 0x16ec5ee42678766 0x19841cc86f284d7)) (q (w 0x9de10f835284df 0x7c2087c10f1335 0xeec009427b8cfe 0x5741e54283877a) (w 0x302142c353069a 0x2862060c95f0c56 0x188452a8a13159e 0x1ccc3d487ff0906)))) (q (q (q (w 0x152c039808b0992 0x1f4441b8b2f1896 0x1bc40c1887d1102 0x192c5488787110e) (w 0x9458585011516 0x1ce2d8841f084a 0x2a82147c3b51965 0x19e442c4291841e)) (q (w 0x1854270861a852b 0x1cbc20e89e0852f 0x193456d86988533 0x107c35f80a88573) (w 0x171c66c82c7094a 0x16c45388a751636 0x3202054c2ff0336 0x337416582b306c2))) (q (q (w 0x4a165ccd9058e 0x2272168c6690cd6 0xa9435940ad815a 0xb86533854e85bf) (w 0x4a0eac1d50a49 0xbde6b08cd516ae 0x4a17dc037129d 0x1cb217fc7070766)) (q (w 0x1eb43fe805f0b32 0x2f42188c4cb0412 0xd5c18588ff10ba 0xe444958289069a) (w 0x24ec4968655070a 0x346c42a874518e2 0x284c100884f14d2 0x188457f884d106e))))) (q (q (q (q (w 0x271c27382628617 0x3a1a131c5eb0896 0x594381431d872e 0x25c44e43218e0a) (w 0x5cc1688d36812f 0x97c4c7432587e2 0x15c2c1863a84bf 0x31c009405780b6)) (q (w 0xc9e1578788818f 0xf32199c47d13c5 0x19fc00943499a86 0x8f442443718cfa) (w 0x194595423d8542 0x176a032c2890c42 0x55c66f437788a2 0x29fa0abc40107f2))) (q (q (w 0x1424510426384c6 0x1cac02a8a190b22 0x1fbc3f987a50eb2 0x37ac29183c686f3) (w 0x2f840b280b686ff 0xdfa05bc9b908a6 0x2f844dc80b7054e 0x1b0c4d440b78646)) (q (w 0xe0e05d8d2a86ff 0xa9e1538d331139 0xec60f88a3b0025 0x43a0d7c1af1361) (w 0x5c089410f82d2 0x6600c8112802f 0x227203fc07f1139 0x29c44e40ab8156)))) (q (q (q (w 0x346068889c814f 0x2272084c1091139 0x19dc30941038206 0xece15d8d6e8227) (w 0x320c3c5b9030d 0xb4c09d400d8d86 0x71e00281c68277 0x30215cc5b10571)) (q (w 0x65414c40c180a6 0xef619d85c50b86 0xefe35d86bf0a25 0xf06159809d058d) (w 0x25820fcc31f03f1 0x1b2436189590a62 0x338c37843c392c6 0x16a21e3c58b0a46))) (q (q (w 0x14a45f084e302ca 0x2dc0658bd10072 0x31b205bc6c50646 0xf2e315835f033a) (w 0x1d620eac44b03a9 0x318212bc4d304ae 0x347a1dfc195077e 0x309c35943cd8b32)) (q (w 0x1eaa1f0c5e90546 0xf9e3328c4d0076 0x1c0c30984df04cd 0x99e38b86670e0a) (w 0xfa617a82ad029d 0x32ba1f9cd5105c5 0x621fbca990cbe 0x5a20bcecf02b6))))))))) (q (q (q (q (q (q (q (q (w 0x272c20bc41702b6 0x7ac18a83a31512 0x1c5c3368d2c83d7 0xeac1d68012862b) (w 0x106625a82aa875b 0x14a429280c90171 0x10a603883c28847 0x10ae3588b790d1d)) (q (w 0x39c07281590199 0x174c13085ce819b 0x98632788f282b3 0x10be4d48ca31345) (w 0x1c0c38283bb03e1 0x10c62f78ac88777 0x1872219c41f0b8d 0x247c5578dd909be))) (q (q (w 0x32c5e88cc1043e 0x11840f88702886b 0x26a432389a28877 0x11062f5843d9336) (w 0x24f21b7c36f1339 0x249c4b9897f00ca 0x25fc2978c12888b 0x110636184410893)) (q (w 0x19145dc852f047d 0x8fe36282ef03c6 0xdba014c029138d 0xdbe11f837f0142) (w 0x249a227c6c31345 0xdfc4bf893d00ca 0x2ee41988329089e 0x1b0c4b9864506de)))) (q (q (q (w 0x29fc43a891280cb 0x110411f836f00ca 0x75422243298c8a 0xdbc1bf8441008e) (w 0x19436183b3089e 0x754014853c83ab 0x1b14032836f0c8a 0x5841e440658652)) (q (w 0x176c22985270e16 0x124066853c82c3 0x5840f881ad039a 0x114c5dc85dd0d8a) (w 0x11041b786450bb6 0x19145dc838900ca 0x1961b786c5047e 0x1b0c11f86dd1361))) (q (q (w 0x14f2066c44100ca 0x334197844104c6 0x196362836f00ca 0x4a066c6c31325) (w 0x5861a683b7076a 0x6e43308393105d 0x185410888a2839b 0x14ec21341d58cd6)) (q (w 0x1324267854a8423 0x12744d8423f887e 0xcbe1ae833e8653 0x33f2198c10d13e1) (w 0x22944e0436f8bd2 0x385c20a437f91b2 0x27c41f343899362 0x291402e86eb025e))))) (q (q (q (q (w 0x135425582a50026 0x1ac4357803b04ca 0x199431786150c26 0x99636188f48077) (w 0xa9647c86c911a1 0x2f841d9c4e30759 0xf260658dab0a52 0x3522081c10300b9)) (q (w 0x9921f3c2a30656 0x37ca132c8f9054a 0x33f401d42a583e2 0x268401dc5e70c5e) (w 0x2b2c2d885b31332 0xea220c71d0d86 0x17d467e403b8e3a 0x2641928bf2888b))) (q (q (w 0x18bc47b82c9121e 0xabc1ab86c91316 0x13e4361836b12c2 0x15ec49442c9948a) (w 0xb0c16482fc864b 0xabc1ab87470f72 0x302c280836b12c2 0x1b244c58a45064a)) (q (w 0xb260cd84410d86 0x33b201dc6650075 0x13e416489250bea 0xb26522862f0d86) (w 0x37a17ec6c30fc1 0x4c4878d310192 0xfb41f885370442 0x121c25586b50536)))) (q (q (q (w 0xdac522837b06fa 0x1c7436586c91316 0x124361861512fa 0x1994317861307c2) (w 0x372c3d540df8076 0x124426a8a971892 0x243c0ec84ff09d2 0x178c29b818b04da)) (q (w 0x25f4364898b092e 0x1b0c01d83e10c2a 0x1c7406f86eb095e 0xa6e31786650c26) (w 0x2ddc4f682ab1891 0x37c37584af0536 0x18bc01d86650c26 0x1a8c009403b8e3a))) (q (q (w 0x104c0ea85570542 0xb2437589ed0afa 0x1b0c365893b05fa 0x15a06fc71d0c5e) (w 0xbec4b041d58d92 0x1e2c3c38327055a 0x4bc2c7854b1026 0x302c28081d500ba)) (q (w 0x1b244c5847501be 0x26bc37585690b62 0x24ec17e82c904ce 0x2664317871d0d96) (w 0x208206fc03b0d86 0xd3c4b041d589fe 0xab46b88385072e 0x4bc2c781d5129e)))))) (q (q (q (q (q (w 0x302c02b850100ba 0x1bac2d886c91316 0x19144cc8267135e 0xb2406f861305a2) (w 0x1b2c49d803b05fa 0x15e38e862f0d86 0x27b4198823d06d9 0x184c30d82d100ae)) (q (w 0xbf416486eb01be 0x18bc36186cb1276 0x75475640578e3a 0x37e4b082af1ae2) (w 0x23941a788a10211 0xb442c780df043e 0x186c28086450cd2 0x12bc25c8c0b0c26))) (q (q (w 0x99c4d78057038e 0xbf42d882c90dd6 0x262c49d803b1332 0x1b0c38e86c90d96) (w 0x122c02e403b8c5e 0x87c10b810901fe 0x37e36188dc80af 0x2982018c031116d)) (q (w 0x236401980350606 0xd4530412f81be 0xce06f88d90066 0x22c445d83c91165) (w 0xcc18482f5060e 0x37c46c812f1182 0x14c436688c88067 0xcc45b80df11b2)))) (q (q (q (w 0x2e00581f08067 0x1c143818e4b03e1 0x17bc2258422806b 0x37c29d88d8825f) (w 0x37c29888d8838f 0x2fb41fd41d59192 0x14ec09788c4847b 0x37c46c8033119a)) (q (w 0xa6e384801284cf 0x23620e3c1c71189 0xc2155c0df0da6 0x14fc45886cd17da) (w 0x2334155886513a6 0x37c46c81d50066 0x2fb44704031838e 0x14fc45886cd04ce))) (q (q (w 0x37c46c8033119a 0xc60ea8031038e 0xcf41a1811d1845 0xd0c11686048067) (w 0x21c3d687d716d6 0x134c560805f0112 0xe5c6158b9f029e 0x1edc15a89c910ee)) (q (w 0xa6a06fc2650062 0x253a0e3c717118e 0x26bc4b08999134a 0x249440b894e83ab) (w 0x16c44cc896112e2 0x9944e1422d9332 0xc41328ace84cf 0xaae1328bda8537))))) (q (q (q (q (w 0x2782164c2650e99 0x9943a842fb84ca 0x156132805485fb 0x1ce2192c2650ea9) (w 0x99402f433184ca 0x9943a9405f8062 0x99439d436d8062 0xc43ac437b8062)) (q (w 0x9943ae43c984ca 0x9944df43e18062 0xc439543ed8062 0x104e018873287e3) (w 0x108e0188265178d 0x110613280311789 0x1cd2227c0310e5d 0xc400444518062))) (q (q (w 0xc41328ac08013 0x119601888ce88c3 0x119e01882651859 0xcea13fc03104fd) (w 0x9942b8433b8062 0x11ae0188c0288d3 0x522237c03117ad 0x99408f41498062)) (q (w 0x9946dc411f8062 0x994018814c88e3 0xc4132839e829b 0x11ce0188c84873f) (w 0x11f601882651765 0x232241c0310f21 0xa02046c2650062 0x65a140c03104ca)))) (q (q (q (w 0x9945fa419784ca 0x1226132874e890b 0x662245c0311301 0x3a0ccc2650062) (w 0x994640400f84ca 0xc4165448f8062 0x99406242cb84ca 0x99405440c58062)) (q (w 0x99410a40a98062 0x9940188298842b 0x41613281048533 0xc42060c2650181) (w 0x1d8a188c03104ca 0x95a24ec03104ca 0xef212bc2650062 0xcca1dec2650062))) (q (q (w 0xde2199c2650062 0x9821bcc03104ca 0xdfa018c03104ca 0xf24164426184ca) (w 0xdfe1f882c884cb 0xb22174c36105d1 0x30c4a744ab8eea 0xbf2061c8e1124a)) (q (w 0x15542a881490ade 0x12c65108332895f 0x65402a80f1089d 0x3c63fc87f512be) (w 0xb9c17281b11505 0x92e12589a08967 0x268449b82f51295 0x196032824a896f))))))) (q (q (q (q (q (q (w 0x20dc2e784c9108d 0x1bc443f887d1616 0x86e2dc864b0436 0xfb2125c16b0501) (w 0x19cc16f44b98fd6 0x80c19942df80d6 0x19bc0d64333840a 0x175c4e38a2d0bce)) (q (w 0x12f65228e208977 0x13061f087990381 0x7f2267c3a705a1 0x319a0fdc1fb0482) (w 0x9e45fb869b06f2 0x39a0fec647108e 0x2032073c15302b6 0x4a404b41538336))) (q (q (w 0xcac05740e181c2 0x4a61838152815f 0xacc2e380091631 0x2e20a9c6bd0562) (w 0x2e64e3844b0b3e 0x2dca0adc0b1015d 0x28c1bf4241889a 0x4b420b4307813a)) (q (w 0x105e3d383ec86f3 0x282268c1f10eb5 0x4c226ac4490bd6 0x98c224413184da) (w 0x113c580426389aa 0x21345478b050572 0x98c05044d5905a 0x98e23985c68143)))) (q (q (q (w 0x2b92239c39f0591 0xfb226dc653036e 0xd3a26fc3cd03da 0x145405441098212) (w 0x2dc0d344e3946a 0x1e1a272c0a10d8a 0x16c4066887f0a02 0x26344cd8039021e)) (q (w 0x254415680a10d8a 0x68c363893d09ca 0x2dc4a8410f8892 0x2840d382ad016f) (w 0x10d20d3cd6f0d8a 0x1bd44ca81af0646 0x28a443f89111346 0x38fc0d387870a66))) (q (q (w 0x16c408784491362 0x263406685011336 0x1b1401c80a102d2 0x24420d3cd6f0576) (w 0x25cc2998291016e 0x26c46b781a7172e 0x14044cd85b1021e 0x2840b4898d019a)) (q (w 0x112201cc6c50072 0xfb201cc0390346 0xd2050c0fb0eee 0x2fc62a40358cce) (w 0x1dbc2c6859107da 0x43e20987fe816f 0x5a61e68c4f0791 0x1b243618edd1839))))) (q (q (q (q (w 0x69e1958bb08347 0x284417e808104f9 0x21944e98cb718b6 0x29d416288710e8a) (w 0x20617c82ad10ce 0x7e00f802303d1 0x9f60df838d05ad 0x300216bca250291)) (q (w 0xec2191c98b0a02 0x1ba2195c8c716ba 0x1e1c220438d949e 0x61c23f81fc8763) (w 0x5642604435908e 0x353a0acc5b1151a 0x5c2220cccb1402 0x46c05044498f5e))) (q (q (w 0x215c12e814b0106 0x1ef43db82c5067a 0xd6415787e70fca 0x1a6c58784888143) (w 0x9361d2824c8297 0x4c243890d0205 0x15e10e821700ae 0x40e0b0837906a9)) (q (w 0x5a1bcc1b119a5 0x8740f84017825a 0x71a1d2cc691b9a 0x7c20e3c71719e6) (w 0x71e38b81c70b5a 0x89a133c2671a55 0x1c440e844899712 0xa541d68ac489cb)))) (q (q (q (w 0x2a0417f4295839e 0xca17fc71119e2 0x48416244e99082 0x13de67881f089e7) (w 0x2f9a27cc2b30825 0x264c06689910d92 0x13ee2238012819b 0x1182019c20b0065)) (q (w 0x297415a80df0006 0x6040038adc81bf 0x22423040078382 0x11863268d848417) (w 0x4a416181250209 0xb2228cc19b190e 0x13840b0451b97ee 0x117430d8615050a))) (q (q (w 0x11fc23c837e82c3 0xdfe38089ae850b 0x373201cc6c30071 0x313c26f447983e2) (w 0x1386595896c89bf 0x87464582470059 0x1476098861c805b 0x122a270c4e11235)) (q (w 0x1eb463a451f855a 0x14d658284348a57 0x181a20bc4170411 0x1542199c6090666) (w 0x92a257c4af0ada 0x14066424b82da 0x14e6284848a8a6f 0x10ec171827503e1)))))) (q (q (q (q (q (w 0xbfa171c3af0e0e 0x3cc14242ff89ee 0x22944b089a101ee 0xed403740f78072) (w 0x29c04b406f843a 0x185402b8612876b 0xbac1768c1e89ef 0xe432289ad05ca)) (q (w 0xd3400b83548a7b 0x26340598c4a802f 0x26b2059c005019a 0x14f44cd454f8072) (w 0xbac0e7853d9b9a 0x40a2aac1f10772 0x146668da904e2 0x40e033806b0772))) (q (q (w 0x32d42c3845f0a41 0x2ac00289b908aa 0xcd41a586cf0032 0xd541f782cd025a) (w 0x38c1b9826d069a 0x1403580670206 0xe41dc82e505d6 0xbac2aa81da8033)) (q (w 0x14f200cc0190772 0x62c1aa801702be 0xee417580050032 0x663368478802f) (w 0xee417581d703e1 0x7ac7114067802e 0x73c72980050e52 0x5c1dc82eb0a9e)))) (q (q (q (w 0x6401c8067004e 0xee4175801703ae 0x26b40658ed8802f 0x153a00bc039002e) (w 0x1c3c4d640198216 0x89c29640278072 0x4c0f8849109ba 0x19e4fa8d35043a)) (q (w 0xd2055c1c712e5 0x2ac01ac62f0e1e 0xb455480128157 0x2dc07c8550805b) (w 0x15b429f849f15b2 0x1de43d982fd02e2 0x9f42848149089e 0x6540ce87d704d6))) (q (q (w 0x274c3e882ad190e 0x1714438874510ca 0x219c53884ef0b62 0x4a071c2f90da6) (w 0x199c4fa82830c7e 0x113450a82268207 0x149429388731a22 0x40c01c85a51ab6)) (q (w 0x27d419586a7005a 0x12a081c667000a 0x3b644d6410b8072 0x14e2096c039006a) (w 0x29d413587d706b2 0x3a643668867127a 0x266c4a885b1056a 0x143406b88a912c6))))) (q (q (q (q (w 0x45e08b8005019a 0x39820e5c3cf0395 0x353c1754117822e 0x4d429041d7888e) (w 0x2c42d2894109fa 0x1eac0eb83fb17c2 0x32c29484970c3a 0x4b44d68005022e)) (q (w 0x18c401a80ab0cce 0xe40818ba30c66 0x31343d58a0e8163 0x2c44aa86a7048e) (w 0x2c600286330206 0xd455c8c411359 0x331c38541038072 0x216c49e411783e2))) (q (q (w 0x4b653a8963124e 0x30342f4811703b1 0x9b40c5805b092e 0x185400281030f56) (w 0x40e05881130cce 0xb46e682371a81 0x322c4fa81f11ba6 0x199c00281031a6a)) (q (w 0x7c4292402d8162 0x1acc11c82de8207 0x137426b85fd0c32 0x2ac1e78667088e) (w 0x44e01c802d0162 0x4a08bc0390459 0x1c2c081811316be 0x392a081c66703e2)))) (q (q (q (w 0x1f0a089c1030162 0x249a09ac039079e 0xe44d6896300f6 0x3b64013407b927a) (w 0x4d403d822f0e0a 0x199c01a80ab005a 0x40c089863f0226 0x1bc0f840278cce)) (q (w 0x1be01386671b9a 0x1ee01c80351359 0xcfc12a816f1889 0xfc43d487b30ece) (w 0x140428481950292 0x9ac3a28db315aa 0x29c453a87b70fae 0x27ec369886710e2))) (q (q (w 0xabc1ac85b10606 0x22a44b1899b127a 0x40e0ef8005019a 0xe402581f907f5) (w 0x40c36683cf0097 0x1b340e541038c02 0x1f5c28081908227 0x16c44b18951056a)) (q (w 0x33408988671336 0x1ec3488103000a 0xd4055802d004e 0xcf413e8250826b) (w 0x1edc3eb89d30292 0x2d9c4338865032a 0x24f41ac85b10da6 0x258c4cd89510356)))))))) (q (q (q (q (q (q (q (w 0x4d45ac83e51152 0x33430086910206 0xd405583cf000a 0xe403d8027005a) (w 0x5b40b7848a8207 0x6540a487b304aa 0x142428082ad16ce 0x12bc56c80f8826b)) (q (w 0x1de43d980b702e2 0x171c0ca8149089e 0x121429f84a1094a 0x9f409a836101c6) (w 0x274c3a28db30a12 0x29d43e887d704d6 0x219c432887114e2 0x24f42d882ad0da6))) (q (q (w 0xf94454899b12a2 0x18043488039079e 0xd40558005019a 0x1ec01381df005a) (w 0xb6081806f066e 0x17403c80ad0279 0x13dc1a2848700ce 0x27d469a86150c26)) (q (w 0xd42c085a50e16 0xb4013809b000a 0x2ac1e780b10206 0x29a408940058cce) (w 0x162c07580b31026 0xa0c009870b1952 0x6a4120402793ea 0x2ac01a8027000a)))) (q (q (q (w 0x2c4081806f00f6 0xb4366802d0cce 0x32341d581c8800b 0xb601c85fc804f) (w 0x266201ac0390bfd 0xe448740678072 0x1e601c893a80df 0x25f203dc0391315)) (q (w 0xe4394409b8072 0x2b601c86ce8157 0x2682058c039134d 0xe439340b38072) (w 0x3e601c8970816f 0x2492081c0391149 0xe456541138072 0x64601c88728317))) (q (q (w 0x38f20d4c0391785 0xe473b41c98072 0x76601c89148397 0x248a0edc0390d59) (w 0xe403141eb8072 0x24601c809080c7 0x752116c0390f05 0xe413041d58072)) (q (w 0x8e601c8328846f 0xf92061c0390185 0xe425b42478072 0x98601c832284a3) (w 0x3072136c0390719 0xd6460340398072 0xa0e11383b484e3 0x19c69e83971665))))) (q (q (q (q (w 0x502166c0b106fe 0xf6404382290302 0x1d140e5833d05d2 0x2c4443e88850f6e) (w 0x34f444883590086 0x91c1e1807901f2 0x13145fd404396b2 0x11bc3d887f5087e)) (q (w 0x1ec0ea852f0a06 0xdfc033864b0206 0x27a45538a12810f 0x78c05880670166) (w 0x32c18f82e68283 0x91c0fc8aea83c7 0x24bc18788ff14da 0x7ec1548b6c85bf))) (q (q (w 0x3320fdc1cf0862 0x7e412342a98ace 0xc0c184890514da 0x158c066430f85be) (w 0xc0c18782188647 0x17bc0fd421985be 0x32c6e341fb808a 0xc3e4a9837e85bf)) (q (w 0x15a194ca6b00f5 0x3b642a74057843e 0xb7e18f82de843f 0x153a19ac2750691) (w 0x94247433f9cc2 0x6e2f7801a868b 0xc1a14cc0250531 0x16c25e43078042)))) (q (q (q (w 0x446088807a8693 0xf2a063c31b018d 0x2e45ea434b8606 0xd561fd807a8173) (w 0xb2a185c6490615 0x172c1de42cb804a 0xe361ce84da86e7 0x65a000c0010429)) (q (w 0x134060401f803e 0x30624680cc809b 0x3320cbc4950199 0x124c06642158b36) (w 0xeae2cf80cc873b 0x3321dac57b0199 0x41c066410d821a 0xee62ac80cc820f))) (q (q (w 0x3321dec55b0199 0x15d406643cb8afa 0xfbe73a80cc87cb 0x332218c5610199) (w 0x159406644478abe 0x4562a18114819b 0x16a222ac5430b05 0xac4000445f8a86)) (q (w 0x136027804c8003 0x380223cc0d31cf5 0x1102243c5b91976 0xcaa005c70f0016) (w 0x374455644418e1e 0xb6e05d80c905b6 0x2c2245cb8f1311 0x4a246c0b30c42)))))) (q (q (q (q (q (w 0x19d4268448f9a8a 0x45a248c70f118e 0x9a455c86b10bea 0x1c1419081f114fa) (w 0x231c04d84910e06 0x14bc00581c70656 0x187c28685010216 0x14dc2a7848d0e1e)) (q (w 0x9a6364807a822f 0x44a08bc54f022e 0x1e40ec81a9150e 0x5b40b582648643) (w 0x2dbc0d881e284cb 0x34f41238d0c8657 0x9a42a7449180f2 0x4560af81148927))) (q (q (w 0x42a0afc78d0685 0x1b2c03c44958a1a 0x12ca24fc2af092f 0xc5e1bf83170196) (w 0xe641cd84b10a95 0x15ac3c38d711026 0x14cc03743998a02 0x26a18bc3170963)) (q (w 0x12de0fc84b38a5e 0xe2c07a84bd80de 0x1e41bf80f900e2 0x3340f18156898b) (w 0xd0c19e80eb06ae 0x34c0bb41578632 0xffc02c8dab05ca 0xa8c38e8385001a)))) (q (q (q (w 0x11d40ab400d8632 0x1edc41b81b10c16 0x1be443f887d0efa 0x81c38e82a3001a) (w 0x16f43b2883282af 0x6540ab8113036a 0x28d20abc5b3040e 0x2f943df88250a1e)) (q (w 0x14cc18941b58336 0x1be443f87bd0672 0xb240da8113001a 0x55c237846b0f9a) (w 0x16cc31383990c4a 0x6d61e782d30206 0x37c41e0830500dd 0x2dbc5f281b1068a))) (q (q (w 0x34089819b146a 0x207c4fb838502ae 0x2ba43c08d710f82 0x1e426281b50d82) (w 0xe41cc8067062e 0xdfc249848d093e 0x2cc2d98627022e 0x1d920abc54f0206)) (q (w 0x16cc1038195037a 0x26c1f38490836b 0x368c54781b1018a 0xcf4076806f040a) (w 0xb241ae8b6b0266 0x44c0da846b060e 0x18940818079175e 0xe5c6b888850c4e))))) (q (q (q (q (w 0x21fc2df8b0b0f7a 0xc7443e82b70f6e 0x55c3658d3d0b66 0x127c1bf80670072) (w 0x153c24681170926 0x4bc04d41578166 0x12ac1a141e38a5e 0x21f43de87b717ca)) (q (w 0x90c37c813f10fe 0x61446f413f8c8a 0x34f408980c30366 0x6ce38e836e830b) (w 0x22241ac801510fd 0x4fc0c281b301f2 0x81c0ca899f0a02 0xcdc2d981030006))) (q (q (w 0x5603c8d3d072e 0xcdc07c82711111 0xb2209fcd3d072e 0xadc1f8833d06ba) (w 0x21fc43e85bf0f6e 0x1f2c3318342830b 0x11ac3c386c10fa6 0x9c617d82c907da)) (q (w 0x9c41ae8a3317c9 0x6cc08980c30336 0x1be4322865b0cba 0x16cc081813f030a) (w 0x5403c8d3d072e 0x70c05f82dc830b 0x2dac09982f101da 0x1f1c3db835d0672)))) (q (q (q (w 0x1dbc3cb82c90f7a 0x11bc235887f10fa 0x180c6b886f90a0a 0x1e400a8185040a) (w 0x187c69e83970d96 0x189c31285b30206 0x2f9200ac5cd06fe 0x202c3de85170b82)) (q (w 0x2fb425940ed8146 0x44a0c2c06f0267 0x3d442d806f05be 0x2f4c25841c381f2) (w 0x9c61c580f9070a 0x35c216ec1330961 0xb7400a42e58b66 0xeac10a8012802b))) (q (q (w 0x127c00a815685e3 0x153c24681170926 0x81c11b40158166 0x1edc282833d040a) (w 0x21fc43e87870b7e 0x3e4596838b06b2 0xbec0ca8be482af 0xc1608183ed046e)) (q (w 0x19c5858b37151d 0xaa2189c37f0072 0xd0c30580eb08ea 0x34f40068070862f) (w 0xc4c43f8cd1072e 0x16cc033803902ae 0x164c2ca858b0166 0x34f2006c07906fe))))))) (q (q (q (w 0x12620abc39704e2 0x8dc1da84031b26 0x3ac07784310552 0xfb417d835d0396) (w 0x2cc0818205040e 0x11ca077c079066e 0x3bc19e831706ba 0x2cc08187d31072)) (q (w 0x141418240ef80f2 0x16cc32e87870b7e 0x65423741cb8f7a 0x11a417d80ed17ca) (w 0x200c56e40ed8f7a 0x6543ea80091076 0x16cc1ae8be5067a 0x20f2004c5030a0a))) (q (q (w 0x1dec56e80fb02be 0x2402a83311006 0x1e1c2d985050a06 0x72c07683ed040a) (w 0x340ab80ef0f7a 0x16542c986cb00f2 0x127c00a858b0b1e 0x189c31285b30206)) (w 0x45c1bf848d0a9e 0x4c4930166 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,762596454446163486473525157912),(2,17114734827),(3,4036884102509738602490587085209888001314062375),(4,128650914406459),(5,140204713058487),(7,51177488808552290063438961192500232196),(8,36574064790963391023292471),(9,13825851550),(11,1148556459149582519),(12,1135006073419038818),(13,72846303955395498699202713),(14,539067419000905798761328439263165797466151),(15,64473561576999749432685049346540142616),(19,9371815284789593948219),(20,1148548762366976169),(21,12080996517),(22,128108541313192),(23,145140366901257),(24,1765473183786131486),(25,3501622659608114601553775306775470912531873815),(26,131957033337000),(27,1139516821147672730),(28,1053968765165699183),(29,1139543212648046712),(30,1053939631262097570),(33,31905244877688840808164786969546276926),(35,11275534473),(36,13423149193),(37,954868686401118329),(38,111234309995293603218694183),(43,1058457525413044379),(46,13691617436),(47,222656339492894),(48,4706088541220902511881684694409369),(49,116561655300165),(50,1080992561953177711),(51,15436021862),(52,572023679438299191),(54,13577312605488443400233),(55,10201530392),(56,139650057699387),(57,8539208914063286591853024137355333),(58,4169446090902021226537),(59,8523355142587386716296),(60,12080578612),(61,14228062292),(62,77380144857964063674138800),(63,13020446739),(64,513165915594122042995390506751328820363268),(67,275393496402706320506505179718338795679821356203311138),(70,107598382906339412232339474),(71,15975263202939601338387),(72,13208949749344904347686),(73,1612350795918270511),(74,13577312605488443564077),(75,873787398487720084),(77,13422755912),(79,11363460092572981239833),(80,53337524913571565908830741389195542581),(82,10182981046451145187346),(83,873787398689071253),(84,1032473125740101481613330907140),(85,141304157569216),(86,16913170612),(87,7416460405278592147604),(88,16107110512),(89,15704457322),(90,9408897951063156179119),(91,141304291786944),(92,139653547876553),(95,1252017190694215698),(96,129206375243866),(97,100067639099449),(98,255037713608641146354984435716),(99,927847638392750233),(102,120959836307546),(103,1630372891680661578),(104,106664910143639),(106,140754602934423),(109,497710233437217295878895902868),(111,567654464948785534241815476311057653547032),(112,58638879703538661072208008),(113,164715276972430485486427891620166578176004),(115,828749753013706888),(120,484616424981911408774748528937828031356932),(122,3136239260595223175193),(123,579412157863798495400436187163),(124,12885884992),(128,127007083389097),(129,983045),(130,1747458785141817348),(131,102814874558554),(132,7158192487895150117023),(133,1736856),(134,102815008776282),(135,1490727762825199620),(136,1693470021010243668),(137,11275272232),(138,1004404981955256411),(139,140203436998765),(140,93090424349583742737989661),(143,57491017589530227767376192838092308498),(147,124522753891449939326877716),(148,544964695325745172),(149,38387453497865138430500917),(150,15385719566846525767745),(151,127007083274393),(152,100067035119783),(153,1040432129505165397),(154,1961824776324393370687917915324921714559871185207748263940),(155,17114652855),(157,93701122830846773298651174),(159,3894673292463243014530906240466986),(160,72544183289001987889938474),(161,1468225710895726663),(162,1914091971288031279),(164,1787979085415464964),(165,500914421684394352461293355971428005150724),(166,3800335555848357453865),(167,115463853326510728799469599),(169,7220745815798841815902688892977156),(170,954869236425367636),(172,886396200846194710691126198302),(173,7859218305039585222809),(176,76775497467183221668536490),(180,117582129842008784969932846),(184,11216124826914795126824),(187,88521290514584),(188,767586904509744824182049849366),(189,139654956646459),(190,195720317820963),(194,1040432127290286104),(195,13355929156956256428111),(196,508967238213738569),(197,132507191148643),(198,132506654941337),(200,1638552),(201,9445872506202152771771),(203,129206240960602),(204,21103786578129172205982937976616067076),(207,10773132750418941878306),(209,1139539364021264495),(210,126456052408487),(211,77378373745322217379700889),(212,105556941905961),(213,1135009372893093951),(214,1044962122109927575),(215,1144052856703598655),(217,76473450493255292494028969),(218,1072088416587109031195374403619),(220,1612358492499599401),(224,10846928735012546469922),(225,6247554144258055726574623563145269),(226,1139541563380555949),(227,17114734785),(228,1144016572014461048),(230,572013781887344681),(232,140754603040961),(234,76775275885572453290459218),(235,9408744810530662039702),(236,105565330546741),(237,1144019870683168831),(238,8855491114249071943764),(240,77380144655278988214927513),(241,1040424432923770965),(245,8855491096660711178348),(246,210015244501039),(247,9371999958215322099796),(248,17114587310),(249,7527140881267734954138),(250,116561118437440),(252,905329090500042905),(253,594281041739521186713465856153),(254,151404599881235030769198111991806663833254538265028754042201063428),(261,421968579704038344891954705137337079365655),(263,1724932538856038453),(264,11954035141503290482754),(266,14966972506),(268,105565196853305),(269,4685981960860928368719),(271,2064536),(273,195728975388740),(274,16913350755),(275,106663500783767),(278,15704457315),(279,104465887043737),(282,10920747242002669969446),(283,36270652577777240387076114),(284,2080894),(285,140203236335785),(286,1040448074437304441),(287,856753038034392524721389887554),(288,129206509404355),(289,132507192058014),(290,1085496718316200105),(291,105565331554361),(293,34155032438498081972166660),(294,113262651236539),(295,131407411994782),(296,1053942380443287609),(297,69823694150352510267965598),(298,6491123774564741343056225133461536),(299,1751961284318208030),(303,9371900854832250650687),(304,126038338654803130382508082),(305,14353170208199186464772),(306,23576857680343740258197508),(307,421967250374600799583454968155656874508292),(308,16979525716),(309,1878057675569782834),(310,69519949783151701194612777),(311,1720444883556589615),(315,1058449279075770522),(316,13355938164705535516714),(317,140203773485279),(318,93695551342177711003418671),(319,7464206541842137946257864849063940),(320,279798025736176287515788148740),(321,873787398689079449),(322,264946674236677399775751061508),(325,14462535611105562427432),(326,6166585413865649138679527527186440),(327,1058448729051619482),(328,38387010757986372681130037),(329,71334150498142738969821340),(330,1058472918978584745),(331,129758144356522),(332,14499451614501533876242),(333,7017978670445036409790575547867140),(338,140203236114585),(339,873802793664045225),(340,122059347935322),(341,255039224581425708654999519236),(347,1878054926387961875),(348,13578415989046484197455),(356,1747438439814627332),(357,762596756419404507145402875924),(358,628946083992472052414819123259),(359,9445602263834016809135),(360,132507192090782),(363,1788045606406217762),(365,6288178396374825057895630147870770),(366,127005874913365),(367,127005875314841),(368,14130629349410131820570),(369,1153061705292906679),(370,38387453538397535076859954),(372,11806208975238511108125),(375,8855491114250145751124),(376,14966702170),(379,140754603040951),(381,1769956437951479812),(382,1783467236833591300),(383,140204712976577),(386,3434478110234467685609614438051392757489188882),(387,25692477869176789232009237),(389,54406347864618621215391785),(391,1144014372990861369),(392,2576101250941131395784070798860322),(394,1148550411634352315),(398,115457101728133599696740407),(400,72846562322397572642046009),(401,999920077112557658),(402,1823999633479925764),(403,1927594522087743541),(404,954863188640956473),(405,13208693008426848862311),(406,15385080012813586194474),(407,52178243255080958149180773441946755098),(408,1805985234970443780),(409,60149798141751235799932432834730622980),(410,1080995317913739431),(412,11363577187812761837597),(413,216060678782980),(415,2064596),(416,1482873),(418,3136257265096450080786),(419,128657088520298),(420,76473265823117933456728228),(421,107605761685049083313954861),(426,14228717652),(429,130857387499686),(434,1085498367852109997),(435,7416460405278793474198),(436,819754098429468729),(438,220457316237342),(439,77380144857966264375058601),(440,140203773485214),(441,118790096345335697382801426),(443,130857454854339),(444,140200014766119),(445,224855362748446),(447,17046683768),(448,1135019818724311220),(449,11437661400033671946278),(452,13209012809635561521222),(454,38387563989156953713926185),(462,129206509461594),(463,1751970081485447198),(464,96716463925153882997784605),(466,9408911463508419764407),(469,14966579290),(470,113262651236535),(472,145657137991884338798340874955976585134084),(473,1004412131264159927),(474,139103053652058),(476,122610378825818),(477,140754603065531),(478,121509659238490),(479,1878047777616207907),(480,11363577186163292930067),(481,1523770),(482,1062978718233223341),(483,14094352926434707824767),(484,213860246470686),(485,139103053258842),(486,1720444882751332383),(488,31132348864494847419252744),(489,239462111712264469002336358348481760792121526676840466),(496,217708537167902),(497,1157531219791372454),(498,121510330736730),(499,8892235973167320187033),(500,115463853326546462927396895),(502,215509513912350),(503,873801142919979098),(504,1751936541212688388),(505,1044962119492493478),(507,14094924830806597451855),(509,14228717689),(519,99740549559793661095010370),(520,129660910084843282132140099),(521,1787965338231652356),(522,1612427220499677254),(523,23576193511987594215571486),(524,121510062309576),(529,225330175238654026754770034692),(531,11953868503918762827842),(532,139650460450984),(533,5192925804921273150664215358734510),(534,13135135721761327120452),(535,13356577748428912582698),(536,122060555894874),(537,1603335349118459940),(538,2256104348320290904778213977691630479967569563546630242308),(539,103366643802266),(541,140754603065527),(542,1135039063198056559),(543,1468216364308684866),(544,140204713058491),(546,77380144857966262361792681),(547,122060556288090),(548,14315177831297999798312),(551,1769950939722170372),(552,1805979736741134340),(554,995412079572910171),(557,11806208973589243666463),(558,1062978717293699247),(559,1144036914724323419),(560,1657386792527913039),(561,524942193886252037747258876040),(562,34155142983842989261160452),(563,1765480878152605755),(564,1769965786551910404),(565,1751946989861617668),(567,1769961388371099652),(568,255041340828965974745089818628),(572,999899734268461207),(574,225328059175747842285173432324),(576,1878054926186635317),(577,25692736060538478311809058),(578,33853944816841030470172676),(579,886461786141968585435367538735),(580,999909629067731095),(581,1080992567657341012),(582,131957099790445),(583,122059616608430),(584,93094372479804847201681428),(585,983124),(586,1245269),(587,16979525684),(590,23576414949485369715179550),(593,195719647174733),(596,126941195970631135958483012),(599,856682920299884805994901094404),(600,10201530453),(601,13422755925),(603,7084373975955277807701),(604,181974409265182),(605,16175128777),(606,7084373975953062928408),(608,23576045938032805247467550),(609,12175328514744127152194),(611,1657386792527847503),(614,954862088324022309),(615,8892407133044515266747),(618,69122147965480291470022703284410793988),(623,118488824206719757052502081),(624,107603031886711987634700341),(625,8458646249163693851874079424151556),(626,140204713009345),(628,3501617215090162736899945286100056214966951959),(631,195720318345284),(633,93089501971846011145166877),(636,14647012061241271402500),(637,110514274680990),(639,106115154305177),(645,14757800629119163580434),(648,93090424430650735255265330),(649,126034132639500296744484900),(652,64473805077341989827605427143385096196),(653,117279381815224514161901572),(654,8781708636061068230823),(655,419241834279351912785577028520047546613764),(661,1819486138248028199),(666,151404599954969168486840524179548485603948552883699051198075469828),(667,2089050),(679,2064504),(734,1612349146650714147),(747,132507124949193),(748,802210535703354209212077121545),(796,139104396091548),(798,138554573168874),(799,1071985916682657967),(810,4685981960308353646633),(812,1612347497383387183),(834,195720250826797),(841,140203504656559),(853,1622111),(864,237501088940082),(877,13577312605488443564073),(893,7121298999197035692195),(918,1486240109874995269),(926,544994935116857380),(928,3481897),(929,3514709),(930,3547457),(931,227055728476210),(933,3252489),(939,1062180362358285082164988190740),(943,126033911165968225795260436),(944,124825206662251983023669283),(948,3219733),(952,3252503),(955,3219739),(959,126034132481866612198375459),(960,233103042428978),(962,8523395661787611512982),(963,231453774987314),(964,235302065684530),(965,3514715),(967,3383643),(969,3219749),(972,3252519),(975,3449129),(976,4464607518428148195369),(979,3219755),(987,3416379),(989,544968544220520489),(990,3449141),(992,3547445),(995,3449143),(1000,3416411),(1003,229254751731762),(1007,1144052859924242535),(1009,14899470489),(1012,911181903994965917928767979572),(1013,3219787),(1014,3219821),(1016,3252549),(1019,3252551),(1021,860288694569083016),(1028,3416405),(1029,3449173),(1034,1612398075589779559),(1037,3514721),(1041,3449189),(1050,3383659),(1051,3416427),(1053,3481963),(1059,13355951675504417628234),(1067,11584848046354197815322),(1073,9371900854832117121145),(1083,1720444882952609847),(1084,38387564232380472663433271),(1085,195720318378052),(1097,1062978718233215141),(1098,1612358492768493606),(1101,23892639749),(1110,8892402629444485013660),(1111,17613853160288775911932482322849480708),(1121,89464975092337560468619289),(1139,77380144848956864285180080),(1142,11806344084877002375224),(1149,1139541013624791229),(1152,1486237360290619461),(1176,900819993112813625),(1180,9408979018052921680028),(1188,56221839833642485253595272),(1190,9445872482560438034601),(1199,1603343596663513133),(1207,199567937781810),(1244,13289054361),(1245,1071986469458452675),(1246,4464553463685533065266),(1251,15503966409),(1252,1720444884026351671),(1256,139104127639708),(1257,3383607),(1263,1612350796187099174),(1266,918840439406518426),(1267,14094370921041806483550),(1268,1720444883825385566),(1271,93695551328666912121307177),(1275,3481959),(1276,2941239),(1277,4464382312605236477972),(1281,1720444883825385563),(1284,1630363545428901930),(1289,1630365194897940522),(1293,195720318345252),(1294,3383655),(1300,4685954936513512489010),(1301,1228871),(1302,15503794326),(1304,71335294173751263377039523),(1306,195719982514212),(1307,131955623403632),(1311,3383679),(1312,72543150154280957008969864),(1313,2924853),(1314,139101912703165),(1317,210015244476478),(1321,169881123831858),(1322,4685981960860928294960),(1326,210015244378174),(1327,9371950397727291392174),(1329,25703686200),(1330,572023680512041015),(1332,3449209),(1334,864790095776915513),(1336,3416421),(1337,572023680512278584),(1338,3416373),(1348,869297544769233046),(1349,1612358493171146790),(1351,196819964190790),(1352,1612358493171146822),(1354,10921224623562902765576),(1358,11363446581224343371796),(1360,1720444882952658999),(1365,1720444884026400823),(1370,115460238057477730594570324),(1373,1148557008100139191),(1377,116560447348790),(1382,14228742341),(1384,1252017190694215701),(1385,1071983718397690025),(1386,11363739320698083385380),(1387,11806208973589176557600),(1388,11806208971939909074975),(1390,7343049350197241128486661276581930),(1391,11437274093764252966934),(1394,38387453335714659312222246),(1395,195720251088973),(1396,1860040527677186101),(1399,11437274092115052650518),(1400,1612358492768493638),(1401,210563725279268),(1403,1135009372759720063),(1404,842274297670394025),(1405,1071983718196240547),(1406,1720444884228071518),(1407,13577312605488510672937),(1410,1612349146650828835),(1412,572015983460925502),(1413,3449191),(1414,1616862092395864126),(1418,901327947130264165274127532068),(1421,1603340847884443689),(1422,11363487116369903132708),(1423,1612350796187099206),(1424,126458065084500),(1429,1603343596931948585),(1430,1720444884026400827),(1431,3481969),(1432,1071984270166532259),(1434,4685981958111276711986),(1435,1818695),(1436,15385620501941931622450),(1438,2974053),(1441,13577312604387119996969),(1443,1148520721598955670),(1446,116560313409685),(1447,4169446102448839639090),(1448,15705358435),(1449,139652204839033),(1452,102266796671027),(1456,210563054059570),(1457,11437445232199628939305),(1459,544968543952085028),(1460,139104328032368),(1461,11585127268431583174682),(1463,196819964190758),(1469,140202632265839),(1472,77378373754336014174068891),(1475,855787295844130979),(1476,14899814595),(1479,1053958868621434964),(1481,1720444884227596335),(1484,108504708255088173711245348),(1485,210015244214303),(1486,210015244181535),(1488,1139539911093215405),(1489,132507057873052),(1492,7416419872882147139732),(1493,1878054926186668085),(1495,38387342839913744695730217),(1502,83418980899165915859558418),(1509,11806425149670160670745),(1510,11363487112521276825641),(1512,104465954168985),(1513,106115624263833),(1516,1058449279075852442),(1519,1878059874593038386),(1520,14899667097),(1521,13134590733973505613865),(1524,1745016),(1525,1818647),(1526,127007083389081),(1528,1693459025088544889),(1531,202317723713613),(1532,1474612),(1534,16107839691),(1535,116561655005209),(1538,1801489334609272867),(1540,14093884491596093153335),(1543,132506923622601),(1544,139654956302457),(1546,1720444884228071486),(1547,1603340845535633449),(1548,12282175583),(1552,10182981076687983411221),(1554,8855473099851636269140),(1555,14027415752),(1556,98966248038452),(1557,11437553315291949621270),(1561,911215751445790190896872276008),(1562,572019282264440900),(1565,130857723322443),(1566,1035949972367810662),(1568,16913072249),(1569,12282175559),(1575,1720444883556851791),(1579,1058448727910678691),(1581,11437526295343385714710),(1582,55617229322867031479206024),(1583,1468216364308684869),(1584,229253677752355),(1585,837759151493054619),(1586,486442641329258546),(1589,15532464787827211018276),(1594,1342104577746755623),(1599,1144052859924242539),(1601,89464679908407982143356964),(1603,544994935116832809),(1605,1062978720179380399),(1606,869295345141883030),(1608,210015244656719),(1609,1139516821349032106),(1610,1148557006153932970),(1615,7018411948854286449054533474811925),(1627,792374714829109685930913316909),(1630,11363464596172608692259),(1633,106115422937241),(1640,1720444883825385534),(1642,1153061708111470767),(1644,11363487114170745593876),(1646,1387139475112747028),(1652,11437274093764252966950),(1653,544997684500004920),(1658,132506654728361),(1663,107605761446326966176481300),(1669,1720444884227645487),(1671,130857387499689),(1673,1720444882751332407),(1674,70124486750212318741995656),(1675,4685968447310448222249),(1677,206716306726953),(1680,210015244263455),(1681,11216124833512066236456),(1682,11806407135271382786080),(1683,4685981958111276548134),(1684,1720571878760570927),(1687,15385070979222629425188),(1688,954862087989067925),(1689,855785096552456355),(1690,1071986469458370723),(1692,11437553315291949621286),(1694,12214796342),(1696,1148547113099509926),(1718,138550546071589),(1721,4058770141606411051078),(1732,1603335349118591012),(1743,8707921659766498492578),(1744,129758144315567),(1745,4685968447312394436646),(1749,104465886945433),(1753,107605761603952953134563373),(1758,869297544769233062),(1759,139101912670395),(1760,112163139592379),(1764,76473450484245342916714665),(1784,869299193969426585),(1794,544996034964029478),(1795,10920765254751643549704),(1796,1724948483452756038),(1803,1135035764393893999),(1804,107602220121856116385284149),(1821,1603420021917040708),(1823,1144052856300929192),(1829,129758144225455),(1833,138554573144173),(1847,1622039),(1868,206716306726967),(1877,1135009372893601855),(1890,4464607518425329623081),(1896,76775645045663053291045066)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2337057 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x42c297818d0135 0x19bc20c400d8a1a 0xdac0d98dc90dd6 0x1c740c940158e3a) (w 0x3b6086834e80ab 0x3be690839f0de5 0x99416483210741 0x297407786450cba)) (q (w 0x3e403c81030de6 0x1234006849281f7 0x163c2808a2882af 0xfbc5c4802c82bf) (w 0xa84109842b1702 0xed4015805d0526 0x154649834f0796 0x57c38e86cb06d6))) (q (q (w 0xb6059837f00ce 0x282456e840b15e1 0x64e1f687eb0b66 0x64c10481811129) (w 0x3e41c983ed0f4e 0x20e40af8385005a 0x16cc3eb882d0f0e 0x28a42c985950b16)) (q (w 0x2cc1e180670072 0x1e1c43f8cd106fe 0x123431385b30c3e 0x153c00484930166) (w 0x45c1bf815700ce 0x11c45868894805b 0x16546d141818206 0x6f4209801c8367)))) (q (q (q (w 0x1be443e88370366 0x189c08181810b2a 0x140c28285b302be 0x28242648af0803b) (w 0x6f420987a918ea 0xe403380b30206 0x368c1bf85030a0a 0x21fc43e8b0b106e)) (q (w 0x189c00e85930df2 0xe403380090166 0xb408b837f02ae 0x1254249401d8926) (w 0x55c01c80670656 0x2b720c0c11706fe 0x1ffc63a8a090992 0x2dbc54784130f52))) (q (q (w 0x20dc0c081130b7a 0x334443f887d1616 0xe40af86270206 0xdfc004815700ce) (w 0x141405985b3022e 0x34f4249802d0a06 0x374296401d803a 0xfe41fe844d02ee)) (q (w 0x1bec150801307de 0x4341dc805d0526 0xd3c1e583b50056 0x1b2c1b580551926) (w 0x2e645b7402b8e3a 0x1e417681b10336 0x8bc5e882eb0226 0x76c08580cb1b56))))) (q (q (q (q (w 0x57c00e83850056 0x187c0ab80670072 0x45c1bf848d0b66 0xf0c249850d0166) (w 0x282200ec54f0012 0x1eb41f8820908f6 0x19a016c3250592 0x107c017813307a2)) (q (w 0x35c1e482370e92 0xb2c28b40dd8336 0xb4099c5730146 0x21f440587bd106e) (w 0x196c2c986f110fe 0xbb40d8819b01ba 0x36ac5e882eb0226 0xac4159852f0196))) (q (q (w 0xe4c1c286bf0206 0x125424b80f9072a 0xb61bf80b303b6 0x3766908a5d07d9) (w 0x3720abc3b500b9 0x153a06ec6f30cba 0x1d7c3f24181892e 0x3ec051836101fa)) (q (w 0x163c164877708d2 0x374033865d04ca 0x348452e86f501de 0x3e40818cd10de6) (w 0x2a408940dd8576 0x26c00681f900ce 0x1434081810b0a5e 0xd1463540a981f2)))) (q (q (q (w 0xafc16082bd0146 0x37443f887d0152 0xab415882b31a7a 0x189c312802d0302) (w 0x45c1bf848d0a9e 0x7400484930166 0xfe45c3803c805b 0xe8c1a68dbd059e)) (q (w 0xf418d84b0807b 0xdac03c82ad1a7a 0x74016871d0d96 0x123424980090786) (w 0xb8437840098a9e 0x149a00ec6bf0b1e 0xf2c0ab402d8912 0x37612d84168153))) (q (q (w 0xebc21d83351be1 0x1ba077c7111576 0xfbc21840fb85e6 0x254400b896281fb) (w 0x55e08380cc822f 0x60669e85310651 0x90a04bc115012d 0x19bc00d411582e6)) (q (w 0x17d4151827500c2 0x2ff4236401b87ce 0x3a45a680cd159a 0x2544364818080c3) (w 0x39c1d581668303 0x39e06481730ff6 0x111a0b3c52f0651 0x41c21841b38182)))))) (q (q (q (q (q (w 0x8161ce86128397 0xd9a0d3c37d034d 0x65c06642138192 0x41c13b813d014e) (w 0x14c43648328814f 0x4f60c082f5127a 0x2524117c5230861 0x114053836700c2)) (q (w 0x19a053c15b02ea 0x14042c78b35025e 0xf2c0534271855a 0x23ec0ad832904e2) (w 0x2c403c82ed13a2 0x60409e830f0a9e 0xc42053c2470186 0x18240678b93032a))) (q (q (w 0x2bf44e485c50d0a 0x21f440f883b0d36 0x1d1c3c08c65109a 0x24020adc2ad0fae) (w 0x17140678195021e 0x1354538883709de 0x140c09780670436 0x43e22b81030a0a)) (q (w 0x14d2138c61f04d2 0x20dc59781450452 0x19c0a08b0b0fa2 0x4bc43f887d1102) (w 0x163c61a8afd14aa 0x8b40ad82710a02 0x153c053825100ca 0x40c30f81810186)))) (q (q (q (w 0x115c09e80b100f2 0x4f42a740a7861e 0x50612380a709ca 0xb54078808f089d) (w 0x24458285c50fea 0x1e2c212841f047e 0x31945a7882d103e 0x9843a387890d82)) (q (w 0x40c28685010ad6 0x2c40338647055a 0x8b417f8269011f 0x14dc0a082510c7a) (w 0x6041238457014e 0x24609e80790c3e 0x59a053c69303e1 0x3c609e809b17d2))) (q (q (w 0x3ec03c40918122 0x7fa07dc18106d2 0x1142fa8d150492 0x18e438e81a68283) (w 0x2442a781678546 0x69e12380c301f6 0xbb415181411261 0x30c12380fb0122)) (q (w 0x6c2224091834e 0x69e060805c8283 0x184a0f8c61306ca 0x19e410241a7834e) (w 0x4c6e0810883ff 0xe740cb80c1049a 0x4266458d350c26 0x17442e781bf0189))))) (q (q (q (q (w 0x4a062c595160a 0x322c33c824d01da 0x7ca076c36b0212 0x85c1e2824d077a) (w 0x30c09780f08213 0x34c407441f381f6 0x16c02c80451b3e 0x14da074c6eb06d6)) (q (w 0xf0c43c837f011e 0x191c00486eb06d6 0x94403385b90162 0xca40f980e9011f) (w 0x115c03c818105da 0x2445fe84eb027a 0x3c412380c301f6 0x1e4047818081d3))) (q (q (w 0x91c04880f108ae 0x5cc0098da1027a 0x1b2419481f301d2 0x3c42758bfd09ea) (w 0x23e12380fb0122 0x152c2c784e506fd 0x15ac2d883270f16 0x3a623a80c10a02)) (q (w 0x20e4585881508d9 0x3a41288009108e 0x114058807900ce 0xf0c06180fb01e2) (w 0x4f412386eb06d6 0x23c25f84750652 0x3ec078812f0122 0x4bc07d408f8186)))) (q (q (q (w 0x29c426a40e98186 0x319427785050a06 0x40c12880090c8e 0x2c40c08079055a) (w 0x16c40788457027a 0x34c406d81f683e7 0x224c30d8d9f034a 0x12b4074806703e6)) (q (w 0xbb4194808f0836 0x3ec0788045027a 0xdac02d80590186 0x1b2412380910dd6) (w 0x16ac1ae812680b7 0x3dc18385910666 0xf0c10382030536 0x2430485010206))) (q (q (w 0x57c187408f88fe 0x20e4423808f1272 0x16e43c387471026 0x91c12880090c8e) (w 0x60403c82ad0122 0x14042b4849b00b2 0x19c2bf8329076a 0x163c59a40db827a)) (q (w 0x1e41568939061e 0x91c04880b10302 0x163c0ea40f7827a 0x3dc272813d061e) (w 0x91c058806701b6 0xed42808059027a 0x4bc02d857f0652 0x16e06180fb01e2))))))) (q (q (q (q (q (q (w 0x163c0748b3500cd 0x15fc1da83290a02 0x2c40c08079055a 0x1c44187813d01e2) (w 0xd9a06dc24700b6 0xb32074c04508c6 0xd3c29483c30872 0x317206ccb4d01b2)) (q (w 0x6f404340f7834a 0x22046938b2f037e 0xf0c43b8397059a 0xfac1fa80f71926) (w 0x77c1e786c901d2 0x1c4402c80450162 0x3c40c082ed00ce 0x1c4418780fb0186))) (q (q (w 0x16609e824700b6 0x8b421c810f169d 0x30423682510012 0xca42238bfd095a) (w 0x1642c5858f0d92 0x1e415680670c96 0x3c402280b10302 0xc3c09e80c301f6)) (q (w 0x36c123805b0e22 0x8b4032815a80b3 0x1e40c082510012 0x2bf202dc13d0162) (w 0xab4128822d16c2 0x21e0c0813d00f2 0x3c4061812f00b1 0x4e45d4405981f6)))) (q (q (q (w 0x42206dc45502ea 0x49e1e5805d00d6 0x4a084c2970211 0x21c0ea8127052e) (w 0x24412386ed027a 0x21fc4118d88810f 0x192c07380870de2 0x4f403385b10162)) (q (w 0x4bc07b8349031e 0x3ec0788045053a 0x174048824705da 0x21e06180590796) (w 0x684043858b0059 0xa7409780f70692 0xbb406d83cb00ba 0x3ec04880f1008a))) (q (q (w 0xca412380590186 0x36e06d8536810f 0xbb406d8087061d 0x91c06180fb01e2) (w 0x43a043c6c900b2 0x19402d80b10a02 0x6041288009045a 0x3ec078813d00f2)) (q (w 0x1bac388830f0186 0x24402c8a45010e 0x16e3648329048e 0x4c057845d18c5) (w 0x39c1ce8b4d005a 0x162c2c784470862 0x65c113402d808a 0x28c406c861b01ca))))) (q (q (q (q (w 0x3a414e83eb01ee 0x366097804500ba 0xd9c0308b4d045d 0x11406c8175015e) (w 0x2be2808b3480c3 0x2c4097806700c2 0x1b24194805b005a 0x21c3758711061e)) (q (w 0x91c1768059148a 0x60403c82ad0122 0x3ec06180f1027a 0x84a016c13d0a9e) (w 0x1c742a7405982e6 0x3ec00d844500b7 0x91c016813d0122 0x854292401b8186))) (q (q (w 0x35cc126815f0872 0xdac36483f90652 0xab4176854f0e3a 0x30c151818100f2) (w 0x91c004801b0136 0x19c1878039005a 0xc72030c251027a 0x207c51f8a1d018a)) (q (w 0x18c632887b0a0a 0xab408186c90652 0x2404d818100f2 0x19c2dc830f0072) (w 0xf0c09e854f04a2 0xb92030c01b00c2 0xc8c194858f0a02 0x12d40b2815d0d92)))) (q (q (q (w 0x19141218c270702 0x1ae447381e10802 0xa8c03c82ad06de 0x1842f482510036) (w 0x30c07d8091005a 0xf0c1cb82ed048e 0x4540c0830f027a 0x18409e805b06de)) (q (w 0x30c07d8091005a 0x542a7405b848e 0x30c123806100b6 0x6c016813d0122) (w 0x6e0cb8612802b 0xb400a803b0a9d 0xb40e3813d048e 0x22b41f74015848e))) (q (q (w 0x1852016c1070036 0xe74223405b8316 0x2f441d989b880c3 0x16f411b406397c2) (w 0x81c196882c810f 0x18040048237010e 0x1d141748080810f 0xfb2040c30310e2)) (q (w 0x163c53940918b22 0x31606a85268187 0x7ea06ac0dd1425 0x43416840d9863e) (w 0x304066802d805a 0x1ae035845e819b 0x1da06dc1250585 0x2b4c22f80d1008e)))))) (q (q (q (q (q (w 0x112c5f680d315f6 0x412023ca2d138e 0x65421a407786c2 0x24c4fc827c81a3) (w 0x1ea419782fc81bb 0x396157814908fa 0x14fc228876d1841 0xcf428480f302fe)) (q (w 0x1f5c56a82c510ae 0xabc53a87b704d6 0xac427c40e786b2 0x3c61c380e681d3) (w 0x3ce157835d09e5 0x1924263815101a9 0x28fc06acafd182a 0x6740ca8837165e))) (q (q (w 0x1cf4433886d10ca 0x24cc2d982190da6 0x27440d340f7971e 0xa04082869a81f7) (w 0xbbc5328946822b 0x3de07b8986824f 0x138414383bf01a9 0x29c432487e90d36)) (q (w 0xc1c16340d5906e 0x2f8c20f86bd0b6e 0x10b41a58c870336 0x3544b689371242) (w 0x29c453a8b2f147e 0x3dc433886d10ca 0x44a06acbf114da 0x35407c80b30616)))) (q (q (q (w 0x320a09cc1eb01ab 0x32f209ec91d099a 0x1464260817d00ee 0x219c53a8a710792) (w 0x60c0e040778da6 0xcec219823682bb 0x29c453a8c610782 0x364089415f8206)) (q (w 0x41421284ee81b3 0x5961f683c905f6 0x7640d480d900dd 0xfca06cc0f90602) (w 0xf6a0b9c5ef039e 0x138a0bac3dd1a46 0x13242a5417d8336 0x2fac0bc41818b2e))) (q (q (w 0x2ad20bcc86513a6 0x6860f7821914c6 0x69653a85110fad 0xcdc29880f71311) (w 0x3de36486cb0472 0x19540d3c04b1239 0x25a409389590716 0x1b2429889871312)) (q (w 0x1bca07bc0f70472 0x1b2c09c412783b6 0x26c00483370202 0x49c364807b0312) (w 0x2c411c80b300ca 0x3d424b413981ee 0xf0c1c58bed00de 0x26c07c81270272))))) (q (q (q (q (w 0x2cc11c80650312 0x3dc05886c900f6 0x6fe097810a8273 0x44c03d81890136) (w 0x4e44408b2f0db6 0x19436480b101f2 0x4e611c80f70166 0x1b2c06a81f90215)) (q (w 0x26c0048127165a 0x1ec05980650312 0x8e407b80f90162 0xd843ab40d58d92) (w 0x67c63a89010146 0x1e9c3f582fb08d2 0x317c12587f50f26 0x1b6c34d809502fe))) (q (q (w 0x2c7c4ef8279108e 0x2cbc43d8ae70b8a 0x220c4118b0b106e 0x35443f887d1102) (w 0x3e408181890436 0x24364807b0162 0x19c2dc823900ca 0x35607b80b30272)) (q (w 0x6c407bc6cb0279 0x1b24225835b15a6 0x3a64436874107f6 0x4e6364864505f2) (w 0x24740d8830d01ed 0x1d041fd810106b6 0x247207bc64510da 0xfec68d81018202)))) (q (q (q (w 0x2da409c894701ee 0x4041aa40f78d92 0xbc4247410195fe 0x40430f8c8b03fe) (w 0x1b4c061886d165e 0x2aac4a386cb0432 0x8e436480f7156a 0x3de2988b6901aa)) (q (w 0x840118cff1115 0x5cc4a34021804a 0x346c74c82ed123a 0x29a41fd85310da6) (w 0x8e36480f710fe 0x41c218843705e1 0x71407d83cb06ea 0x1b2401181f4804b))) (q (q (w 0x19ec33c848e8047 0x8c2988c2481ef 0x29ca07dc6c90472 0x261454884390d56) (w 0x864369886d13ee 0x1b2c07d8a370a62 0x8e36482390046 0xf0c1ac80a111d9)) (q (w 0x19142c786ef004a 0x28603c80b10ca2 0x941e180f50309 0x8c03d80f901aa) (w 0xb7469e40fb8d92 0x1b2403d80f91542 0x2c411c864b00ce 0x8c07c80a10046)))))))) (q (q (q (q (q (q (q (w 0x12ca080c23901aa 0x4e603c806701b2 0x8e407d80250085 0x8c03c80d50c02) (w 0x2b4c5f6851c81f7 0x1bc23a844b06b6 0x14bc299854b0136 0x1ec07d856b0a02)) (q (w 0x35401180670d92 0x3ec16e81da81f7 0x284080887d0fa2 0x192c03386cb0272) (w 0x3e406a82390c8a 0x8c364807b0162 0x1bc16f81c88143 0x3ee03c83c301ea))) (q (q (w 0xe2c1e180f70049 0x162c07c80d503b6 0x3de01182390b1e 0x1bc405082390de6) (w 0xf4a080c0a10472 0x32dc161833d013a 0xabc1ac88570922 0x9417483c301f6)) (q (w 0x3e406a86010272 0x1e42e686c900f6 0x1edc43f87bd0d96 0x404442874510fa) (w 0x8c11c858f01ee 0x162c25887e3049e 0x8c06a86c900f6 0xe2c0e1804281ef)))) (q (q (q (w 0x1e407c82390786 0xbc43f184b081f7 0x3ec012867b049e 0x1b2403d80d50c02) (w 0x21fc3de80230d96 0x34f207dc0f70202 0x4bc089819917da 0x14bc299809b00de)) (q (w 0x40c11c80fb0a02 0x1b2403d80b101f2 0x3dc01186cb00f2 0x2fdc12c830481ef) (w 0x14144af8a8b067a 0x2c2c3db8b2f0a06 0x22043c388230f7a 0xabc1ac887f10fa))) (q (q (w 0x3ee2d8838b165a 0x582080c3b50365 0x3544e8805d042e 0xf2c0e541399b7e) (w 0x3ec1e181010272 0x164c2ca86cb00f2 0x35411c858b0b1e 0x1b2403d80b101f2)) (q (w 0x3dc01180670142 0x40410a8ed081f7 0x1baa09ec6350182 0x4e41e581570c1a) (w 0x2dc012813d1b7e 0x10a05bc0f701aa 0x7241c580f5097a 0x1b2c03c80b70786))))) (q (q (q (q (w 0x3e406a86010472 0x3ec01186c900f6 0x46c20588ae8087 0x2fdc02681830302) (w 0x2a2c54885170a96 0x2c2c03987d1165e 0x7404588231016 0x2cd443f887d1102)) (q (w 0x10c2b585010de2 0x354300823901f6 0x1b2403d80b10206 0x8c07b80670142) (w 0x10e5f0810a8047 0x2ffa039cb371611 0x5e45f089090bae 0x14c410c86450da6))) (q (q (w 0x8c36486ef0d96 0x10c4a3408b8b16 0x219451f86f30722 0x14c410c86c90da6) (w 0x7d42c5808b0d96 0x1ed40ba40438d92 0x30f2045c05f04ca 0x14ac0c9407380e6)) (q (w 0x27dc1c9868500be 0x21b40398a71106e 0x2994369894710ce 0x6844998e05066e) (w 0x8644c3898503de 0x162c2c985950a62 0x7d436480430d96 0x8f408540438d92)))) (q (q (q (w 0x10e2c7804280e7 0x24244bb812f1239 0x29a429f853b1a36 0x251a050caa110fe) (w 0x29cc532830d034e 0x1cc4a340b783de 0x27a455086c9130a 0xd1c2988865147e)) (q (w 0x1b240fa80430d92 0x284025894680e7 0x14c468d80b7123a 0x7d403986c90086) (w 0x10e3648b530d92 0x10c03d800d0045 0x83c09340738d92 0x1b2c03c837f1a7a))) (q (q (w 0x10e470489e88143 0x42c5f089b90b16 0x2fc22d8c74816f 0x1ea40ec8adf19d2) (w 0x11bc20984830ede 0x172413c817f0456 0x208c3e388370e8a 0x221428185050a1e)) (q (w 0x28468b887f10fa 0x2dc0ed8d3d024e 0x1cc03380390a66 0x2403d80f90206) (w 0xdfc059822d0d92 0x1ebc0ba40438086 0x7bc061407382de 0x37c1e480728143)))))) (q (q (q (q (q (w 0x2d8c1378b9b09a6 0x1d144ac8ab510ee 0x21944388a3f13a6 0x4441c882f910ce) (w 0x1ce4b48947130a 0x22e2c985950115 0xd3c52f83cb01f9 0x322c69a81f11b7e)) (q (w 0x184c060801b005a 0x10c011862f0cca 0x9dc0cb807e816f 0x1dcc6df80bf0552) (w 0x22c1b6849b0a7e 0x1d142c585930b2a 0xa0c0f8408b90e2 0x1bdc322801b1a6a))) (q (q (w 0xb644f78db30116 0x29d451f89d304fa 0x219c43282ad14e2 0x251c4c281111266) (w 0x2d4c0858691112e 0xb436483fb181e 0x10c36582190c5e 0x2d4c1c885310046)) (q (w 0x1ca00dc6c91586 0x303c0fa801b0a62 0x1a4436483fb16a6 0x17200dc0430046) (w 0x1ce08084310796 0x1741ce83cb02ad 0xd4c1db82170026 0x22e1478dbf069e)))) (q (q (q (w 0x22c05fc3b50199 0x5ea045c62f005a 0x12c0bd40c1848a 0x6c04586c912b2) (w 0x6e29880230086 0x1f1c3c384710275 0x37e2c5810081ab 0x2cc4359829f0441)) (q (w 0x309c03885e919ea 0x303c30a86130786 0x10c3178665016e 0x2f6403940b78046) (w 0x1ce317802d1b7e 0x97411482570891 0x21fc19e83d9165a 0xd6406a87d30fce))) (q (q (w 0x16c403983c304da 0x165406f80b700ce 0x8c348858b0b26 0xdfc07c81030086) (w 0x540ed86c900f6 0x34f43658079055a 0x36fc1a740b78036 0x3547258a5e81ab)) (q (w 0x8c317802d00e6 0x10c31780bf0086 0xadc1e940738046 0x2c7408c8cb716d6) (w 0x1ef43db874500b6 0x21fc43e88850402 0xf0c1ac86f5027e 0x5415680b700e6))))) (q (q (q (q (w 0x76c69e86cb00f2 0x8c021862f0c02 0x1b2403d837f01f2 0x3041e1405b8036) (w 0x306403740738116 0x1ec365807901ea 0x22c1e1838b0d92 0x3e4011804300b6)) (q (w 0x21f205bc01b06fe 0x19c37a85b1034a 0xabc1bf838b00e6 0x1ce04583c306b2) (w 0x1cc0d484b70225 0x1e407a806f016e 0x22c1e1838b0d96 0x3e41bf807b00b6))) (q (q (w 0x10c01186c90036 0x2b0c03481f48037 0x152a02dcb530b1e 0xa443e8818b1876) (w 0x163c2b5850110fa 0x1ec69e80791a26 0x1b2c02d80f906fe 0x8c021862f0d92)) (q (w 0xbc703405b8036 0xf84175874b0362 0x24cc48e89850cbe 0x14c406181ed070a) (w 0x28fc1e6858f1496 0x2fc443688650e82 0x12c0fa853f0432 0x42c06583fb08ae)))) (q (q (q (w 0x1b241fd8b53181e 0x16c00d80230086 0xbc54a40698d96 0x57c3a482eb0f3a) (w 0x313c26f8169070a 0x73428083cd0dea 0x208c27140738336 0x66c039887f10fa)) (q (w 0x19c08981a90206 0x32c04d8c0f03f2 0x163c299806f0a5e 0x3e41bf807b00f2) (w 0x6c02d86cb00d2 0x6e36480230086 0x274c57780bb1459 0xbe448e8d1b10ca))) (q (q (w 0x25421a4023825e 0x13bc0a281dd160a 0x1f444c2848b1312 0x21b44fb8b2f106e) (w 0x3a644338a711136 0x16e2c680908087 0x1a60ce835f1639 0xf0c64384410915)) (q (w 0x2fe4011891d0b66 0x6c1a381f50d96 0x1b2408583fb025e 0x1ce1ac83c28047) (w 0x1b2456185310045 0x8c5a889bc8047 0x1b2456182ad03ea 0xf0a045c6cb17f2))))))) (q (q (q (q (q (q (w 0x444220886701e2 0x140444b89850086 0xfec56184570116 0x8c5a8834703ea) (w 0x6c5fc85370d92 0x202011c6cb0432 0x14a2021c3d507ae 0x1a72040c44b05b6)) (q (w 0x16c01885af0086 0x206c4368b2f05f6 0x2902021c46510de 0x315c03f84430482) (w 0x1fdc21f85d30362 0x106c20e8373008a 0xc40c784cd07c2 0x2fdc39e82b909de))) (q (q (w 0x115c021849b0c52 0x21b44fb8b2f112e 0x29d44c48a710696 0x274c156827d10ce) (w 0x42018ce9910ca 0x2b7c34a80bb1456 0x5ac1c78ad90b5e 0x21944e985370b22)) (q (w 0x21c43a2886f1036 0x13b42d740119d32 0x20459c88668087 0x2fe4156810b07f6) (w 0x3a6443289d30432 0x4257404583ea 0x15142a485470946 0xc4039851e8117)))) (q (q (q (w 0x225c29f83fb0216 0xc674c886714ea 0x113c1f0805b0085 0x1440b6800105ae) (w 0x141c04580110062 0x261413e80450a12 0x206c1a580811642 0x29c453a87d113a6)) (q (w 0x3a64433886510de 0x86429b88971312 0xfec0fa810b000a 0x14c45fc82ad0a7e) (w 0x6c36480231586 0x6c45a340118d96 0x262456a8c830786 0x1d0429884cd123a))) (q (q (w 0x1b4c433886d14ea 0x7d4025800b0196 0x1b2410c80110216 0x4600d86cb17f2) (w 0x8e0de820d0efd 0xc64af8a4300d1 0x19c69e82ad04c1 0xb2428a82628087)) (q (w 0x4cc5e682c70782 0x29c44048a7517c6 0x13b45a140458336 0x35043a480090792) (w 0x2b640d881b7005e 0x1f9442681e503d2 0x66c14480450f3a 0x112c69e8113055a))))) (q (q (q (q (w 0x40c09b80d9025e 0x14cc29b850101f2 0xbe058852f0136 0x14dc28084811a79) (w 0x19c5fc85b100f6 0x7e40be8112808b 0x40c5fc8a71008a 0x14bc04d810b01f2)) (q (w 0x99a022c06700f6 0x145c23b809d15a2 0x1dc43a184250952 0x209c41182fb020a) (w 0x11941f683c907c2 0x12e2b5850102ca 0x102c40f878f0a99 0x2f454784d5011a))) (q (q (w 0xb6434a8697028e 0x5ac1c78ad90b5e 0x1f142b585010b22 0xab441688190fca) (w 0x10e473782d880d3 0x16bc547869d07aa 0x1194025858d0c9a 0x14dc2b5810300d2)) (q (w 0x213441688190f8a 0xc601882ad01ba 0xab40188a530231 0x14045fc8d3d002a) (w 0xc603385b10a6e 0x7940d881d70a51 0x44c0d4819b0512 0x1e7401881f90196)))) (q (q (q (w 0x2fe4058802f008a 0x26c299810b01f2 0x2b5a017c07b0a5e 0x10c1d887e50b56) (w 0x2d641c38359031a 0x2cc1168d3d0786 0xbc002800b0882 0x15ac085852f0136)) (q (w 0x40c07c807b0a02 0x2fe429b86c90022 0xe0a008c01b0d96 0x25bc304401b8362) (w 0xd3c07f89d0805f 0x441b583a70dd6 0x24cc0aa8e188063 0x17bc05c4043930e))) (q (q (w 0xc41278024808b 0x12e00880ed0dbe 0x274402e82170211 0x1a600883cb076a) (w 0xc40ab839d0025 0x4436f89d1129a 0x434009403180d2 0x117417880610862)) (q (w 0x13a2018c0690062 0x34e461582b5072e 0x1b2408540619812 0x441b5803080d3) (w 0x14c436481548063 0xd0400a40738022 0x305c22c801e8103 0x41402981e90d3e)))))) (q (q (q (q (q (w 0x4943ec83630462 0x66c09483c916ce 0x441e782ad07d2 0x1d04597886714e2) (w 0x28fc68589d310da 0x247449986d310ca 0x219c53a8a710042 0x3b4008401f8da6)) (q (w 0x14c400f402193a2 0x1b4c4328a3f1922 0x1cc19b80d70d92 0x1b24561401f80d2) (w 0x2da404086cb003e 0x292c298825e803f 0xf0a029c865147e 0xf843bb879900c2))) (q (q (w 0x3244685814f07da 0x21944e98a3f0f6e 0x14c0ef86d310ce 0x543698b590d92) (w 0x2b0c00f8429003e 0x7e5b486cb0d92 0x17430984e70201 0x434083801313a2)) (q (w 0x2e84649821d00ae 0x14e00883a3006e 0x1a41e18cc30021 0x323427d4057803e) (w 0x16606589b900b2 0x1b2402b807107f6 0x7e034801f0022 0x15e00883a31925)))) (q (q (q (w 0x130200fc6cb003d 0x7c608405d980a 0x18623081fc803f 0x1ce00f82ff0021) (w 0x42030c1b500c1 0x1964030408189ca 0x122c5ef8ceb0d0a 0xab40218959130a)) (q (w 0x2b0c298853b068e 0x2cbc4fb889b0102 0x21c453887d1106e 0x14dc369886710da) (w 0x5400f801117f2 0x10e5b486c900e6 0x44388831905c5 0x10c38882f680c3))) (q (q (w 0x1a2039c011003e 0x4400f804301de 0x10e365801f80e6 0x10c03d81e30215) (w 0x163c05740738d92 0xce4235851a8103 0x1ef43c38b2f12be 0x21fc44081bd1046)) (q (w 0xf0c1cb8c0915ca 0x40c2d880810062 0xdfc033864b055a 0x34f403980430162) (w 0x1b2403d8079002a 0x3ac01b40318086 0x204095801d0786 0x442c785010ad6))))) (q (q (q (q (w 0x16c402180b10c96 0x9c1788be0803b 0x14c1e180690196 0x4414a8067003a) (w 0xc403c86c900f6 0x12a00ec04306fe 0x79a010c0210796 0x11b4409803f0f3e)) (q (w 0x11d45fe8acd0a96 0xd6c0d881310c3a 0x32429440278896 0x26c2258027049e) (w 0x14bc280856b0962 0x44c0cd80210b1e 0x1b2403d801500f2 0x10c1bf801d0392))) (q (q (w 0x16c45cc8a8a8043 0x1ec01080670376 0x5469e82ad0d92 0x44c0cd837f0162) (w 0x860218079003a 0x440e48cc30961 0x84364807b0086 0x12c200ec01d0086)) (q (w 0x19c040815b021e 0x1e469e82ad037e 0x62404d822d0012 0x19405986c900f6) (w 0x10c058837f003a 0x8402c810a8043 0x1ec0c4809b0022 0x7403280b30d92)))) (q (q (q (w 0x8602180b106fe 0x10944238c95011d 0x319410088131072 0x15ac01787870e8e) (w 0x24364807b0a02 0x1e40308d3d055a 0x2cc32385370b72 0xbfc033871103a2)) (q (w 0x10c05880110042 0x9e259807a8043 0x1ea010c6cb0041 0xdac01e402f8962) (w 0x71c00840318022 0xfe02c8140807b 0x8438e8167004e 0xfc1fd810b0022))) (q (q (w 0x8438e810b02ce 0x170a010c6c90022 0x9e2d8804d0296 0x2cc5958b3d1425) (w 0x15c100801d00ca 0x44c05880790392 0x1b2c021837f0042 0x1b24063802e807f)) (q (w 0xebc38284e719aa 0x12e0088abb0e22 0x3bc017c6c9005d 0x10c008803f0096) (w 0xff415080a8807f 0xc6c31c817700aa 0xdc0188107021a 0x4438e836b0746))))))))) (q (q (q (q (q (q (q (w 0x119c2ca86f88063 0x140c23784c90556 0x16f42e886070a0a 0x287441a8747151e) (w 0xe458d881f147e 0xabc059810300ce 0xeb410a8784806f 0x13fc18d8bd305ce)) (q (w 0xdc299806f0196 0x1b2403d80310786 0xec00480210226 0x21a018c03f0022) (w 0x61c28485070736 0x20d43a386f90372 0x2c6c40f8a3f143a 0xabc05980670072))) (q (q (w 0x1b2416e807a806f 0x240108113006e 0xde2c780110076 0xdc1e18cc3005d) (w 0xbe01f80110062 0x8b4017800b06fd 0x4401f803b00f2 0xbc0108862805f)) (q (w 0x2e01f86c90016 0x440058cc300d1 0xa1402d84ae8017 0x141c284844f0846) (w 0x2e365800a805f 0xc65a985310141 0x1d0411a81250909 0x4a44368b67094a)))) (q (q (q (w 0x321c26681bb029a 0x261415680710da6 0x225c499891d1642 0xc430085311586) (w 0x1a4400580150042 0xfea018c01f007a 0x7c018810b031a 0xd3c08386388063)) (q (w 0x133c008836b0056 0x2612012c011004a 0x68c298891d1d8a 0x94214402b8042) (w 0xfec561818d0056 0x540108b530216 0x7c01885370016 0x28c13f401f8d92))) (q (q (w 0x8dc3e0806d19ba 0x140c414884d0b26 0x144c5ce86f10a0a 0xe3403a8b2b15e6) (w 0xab408180b100ca 0x8b400481130336 0x19a004c37f0166 0x2cc0048baf001a)) (q (w 0x44c0058d3d002a 0xdfc03d80790042 0xec00e4009803e 0x2600f80110012) (w 0x140405880750165 0x14dc388803d03a2 0x8408980110012 0x1e40058d3d055a))))) (q (q (q (q (w 0x1b2c364801f00f6 0x41c5d1802c8013 0x1adc26c87028017 0x19b438b82a300fa) (w 0x2419f400d8bd2 0x7600480ac8023 0x104a00fccc3043d 0x327c2a987790106)) (q (w 0x33fc35d85b70b6a 0x129425384a10b8e 0x8cc146402180a2 0x330c48880411186) (w 0xab407489510f66 0x9600488a9079e 0x310200fc01f12a1 0x244d484bb0012))) (q (q (w 0x58c03582528057 0x31044e38a2d008e 0x242c78af713ce 0xb46878c40805b) (w 0x191463f8a3f1346 0x7436980c310ca 0xb6004802b0d22 0x132c39681510971)) (q (w 0x33c57e8c1504b6 0x1a444d18e3b085e 0x9cc31f40318012 0x28b417883c70cf6) (w 0x219451f8031138e 0x1b4c4338a71106e 0x240158af7005a 0x3102015c0091882)))) (q (q (q (w 0x8e4004802b008a 0x2f7c2ec8c208057 0xa341578ae90252 0x74286812d12c6) (w 0x21b43a088650a6e 0x1b4c4338a710b8e 0x1ed45fc8d6d124e 0x1fc4198876d064a)) (q (w 0x64312862705fa 0x26a400289a3044a 0x109a016c0091152 0x2f7c3a38c210a82) (w 0x5c4a882ad153a 0xbf43b687f1005a 0x14dc00e850d0662 0x6431386251152))) (q (q (w 0x171c53a88651346 0x35b4369886714e2 0x2fe44d48005044a 0xd743dd402d8012) (w 0x25441b08b668063 0x258c18a801712e6 0x249c6b6802d0062 0xac4d4800517f2)) (q (w 0x1c5c1b7402d8012 0x4dc4a840318cda 0x2ba41ac8bdf026a 0x77c4548537055e) (w 0x25cc00289a30c4e 0x21944d4861f0062 0x21c43a2886714ea 0x201bc0090da6)))))) (q (q (q (q (q (w 0xd8417e81490a7e 0xab45ef87d7026a 0xdc4b1801712a2 0x219c4388a750e8a) (w 0x77c45485370da6 0x144d186270c4a 0x26a430f803112e6 0x952018c50d0012)) (q (w 0x10841ac82fd01e6 0xa4006897f12e6 0x14dc57481490f66 0x77c4d4866d1152) (w 0x10844bf400d8012 0x4d41b0802905fa 0xab45ef87d70292 0xc5400b897312a2))) (q (q (w 0x1a140ca800d12c6 0x29d43a285c30b8a 0x219c432887114e2 0x19b445485370da6) (w 0x77c4d480051346 0x45a006c0090062 0x21943eb8ae9055a 0x34016402990ce)) (q (w 0x744d48005044a 0x36004802b17f2 0xd2014c0090051 0x4dc09885dd06b6) (w 0x19dc348861f0c2a 0x2fe44938b2b1346 0xd6a016c00914e2 0x25a00dca2d0036)))) (q (q (q (w 0x74c34981ad01c2 0x176c1528453016a 0xd40c885dd06ee 0x4dc4a8801b0092) (w 0x6435e81290132 0x2cac4d18677005a 0xac5fc8537124e 0x29c443289d30d22)) (q (w 0x2400686d310ce 0x3411d8c40801b 0x2a72006c0090056 0x3a00dc2ad01b6) (w 0xf3c45480250042 0x54a010c00912c6 0x27dc1c48405004a 0x189451a88a90e82))) (q (q (w 0x244d1899b1636 0xae0a487b2804b 0x5240ca8b151435 0x211407487d71b66) (w 0x16c4454837b07c2 0xb60048a7514e2 0x47c203802102a5 0xacc35f858f1496)) (q (w 0x22a41e784a5001e 0xf9406640218012 0x94010800b13ca 0x129400782ad12a2) (w 0x1c471f8a350c3e 0x14344938d6d0032 0x22a41e78691003a 0x1f4453a8a71127a))))) (q (q (q (q (w 0x16c41fb874110ce 0x27dc4328a3f1a52 0x344cd86d310da 0x26ea007c0091362) (w 0x385c120841b0446 0x34c70280130c8a 0x2be46de8a890362 0x254418c83a3054e)) (q (w 0x2eac3eb8963055a 0x1b4c4338a710b62 0x2252009c0091336 0x268c70b8a03000e) (w 0xf843cc837b1006 0x1e004899b07ee 0x87a00cc5070059 0x30140ac84391372))) (q (q (w 0xb4c00386010032 0x77c41b86910a1a 0x2e6c1b688670026 0x21b44fb83f71a52) (w 0x1b4c4328a3f0b62 0xca003c0091336 0x30ac6688a4b037a 0x1c4a88eab1a72)) (q (w 0xdb402f877b0f5a 0x274c3db89631736 0x28fc69485b107ee 0x36cc43689f710ca) (w 0x29c453a80130d7e 0x244cd86d310ce 0x645ce801e800f 0x34a42d883f71406)))) (q (q (q (w 0x21b44fb8865147e 0x6600486d310ce 0x2a2469982f108f1 0x7e18c83a315f2) (w 0x385c1c4840d15b9 0x8600489b11346 0xd8c162853f1841 0x29d46d9862d00a2)) (q (w 0x1f6c3b6886714e2 0x53c1bd884506da 0xfdc69489d30d7e 0x28fc2d8886d13ee) (w 0xaa2012c6d310ca 0x1fc10e819705e2 0xd5c1c2827706a2 0x21404489fb18b6))) (q (q (w 0x9427784090a16 0x82401086010016 0x17c60288030f5a 0x25440a7836d06f6) (w 0x1c19b8019003e 0x3c00986bf1b66 0x28fc4e983f71a52 0x29c453a883713ee)) (q (w 0x1b4c433886d10ca 0x24f44cd89b10b62 0x1a44006801d0a1a 0x1042003c009079e) (w 0xa644dc84a10872 0xacc074895106e6 0xbec53887d7055a 0x310c0ac400b8012))))))) (q (q (q (q (q (q (w 0x316a007c00912a2 0x3c1c886f30416 0x2c35f8c210252 0x274c43788670a1a) (w 0xfdc1f6876907c2 0x21b44fb8d290b62 0x24443698865147e 0x29466e400b8012)) (q (w 0x143429f800b0006 0xfb43b4886714ea 0x34a42d883f71a42 0x219451f886d13ee) (w 0x2ef469240038da6 0x36cc66c8d2f0566 0x1434001835f033a 0x1d144338a7514e2))) (q (q (w 0x34841f6876910e2 0x27dc69485b107ee 0x1b4c4328a3f10da 0x3a42028af08007) (w 0x2c6c51a82c30c5a 0xd840b682550336 0x29d4538804f00a2 0xf84438874510ce)) (q (w 0xf243d783ed0fda 0x34a42d883f71a42 0x219451f886d13ee 0x1a444b980030da6) (w 0x26c4004893d0012 0x1b4c4338a711136 0x24003800d003a 0xc004899a8007)))) (q (q (q (w 0xe5c02e4003801a 0x38fc4b181df0026 0xdb406185d10de6 0x24f43ef8a730b2a) (w 0xfdc694801d0a1a 0x219451f82390b62 0xc369886d13ee 0x50a003c009001a)) (q (w 0xab43d087d71866 0x1fe40038337093a 0x16541e4837b0f5e 0x26a453986f3082a) (w 0x219c49e83cf0fbe 0x34a42d883f7165e 0x219451f886d13ee 0xc11c800d0da6))) (q (q (w 0x2f2c48840078012 0x1dc1b08be102ba 0x4542c581af0722 0x29cc5fb86f30ba2) (w 0xf843cc87df1352 0x1c4b98d210792 0x8e42d883f71a52 0x21b44fb8b2f127a)) (q (w 0x21c43a28865147e 0x1b4c4338a711136 0x266c004800d0006 0x71c001c009001a) (w 0x61c31282fc800f 0x121c0ca802f0292 0x1d82005c35915aa 0x6540de8b050c06))))) (q (q (q (q (w 0x38c31282fd0292 0x2c4b1801712a2 0x1f4453a88650d22 0x1d1443689f7106e) (w 0x29c44d1868510e2 0x1401486bf10ce 0x2429b86d30b62 0x65401581708017)) (q (w 0x121c16183df0336 0x25cc005836102da 0xa434286bf000e 0x27dc3a2889b1346) (w 0x21b44388a7114ea 0x14dc00686d310ce 0x1434885b117f2 0x2dba002c0090006))) (q (q (w 0xe94322837106f2 0x17440538b7a800f 0x16c400383e30362 0x8a003c1d10752) (w 0xc940a487ad032a 0x2e15685b105fa 0x321c1b9828b0d3d 0x2c2788629001f)) (q (w 0xab404987d70a12 0x14dc300800712a2 0xf3c538895f0b62 0x1742005c00912c6) (w 0x10f40a28c87004e 0x27dc59785b11ca6 0x4e00489a91136 0x1fc40ca82110b8d)))) (q (q (q (w 0x257c3db82fd01ca 0x9ac2d887d714e2 0x5e3698867055e 0x13c43148145001d) (w 0xabc3eb8509002e 0x143400986010016 0x27dc59785b10a6e 0x26a44af889b10da)) (q (w 0xf3c369886714e2 0x103c257400b8012 0x144090811b0b5e 0x130c2d7400f8ade) (w 0x27ec08e8123095e 0x113c3ff805b001e 0x9ac0ca85090292 0xab4049801b0fae))) (q (q (w 0x16c4300800712a2 0x21b44fb87d114ea 0x29c44af886f1036 0x15bc02886d310ce) (w 0x342003c0090a6e 0x268c0a2873d0a76 0x1f442d88e531c76 0x226c4368b2f106e)) (q (w 0x219c53889a912be 0x392007c0090da6 0x27c3eb826b0002 0x1440038963055e) (w 0x1edc53a85b10016 0x29c44d4895f1136 0x3c30086d310ce 0x74004850d0a6e)))))) (q (q (w 0x14006800317f2 0x258c0d580e68003 0xbdc062827b0776 0x25cc00485370a1a) (w 0x226c00780010156 0x14369886714e2 0x3400e850d0b62 0x240018bf90a6e)) (q (w 0x6004800d1336 0x153a001c0091221 0x600080058012 0x86400a82ed00c5) (w 0xc2400140078002 0x1c61480070002 0x886cd000a 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1313 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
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
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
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
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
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
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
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
  intro h44 h48 h50 h52 h58 h59 h61 h62 h64 h107 h112 h114 h122 h123 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2337057 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3668,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1004,Z1639,Z2700⟩,⟨⟨(R u1 Z370 1),Z3884,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1172,(R Z1874 u5 5),Z2849⟩,⟨⟨Z610,Z4017,Z610,Z610⟩,Z1387,(R u57 Z2070 57),Z3257⟩,⟨⟨(R u1 Z804 1),Z4112,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1532,(R Z2376 u112 112),Z3456⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3776,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R Z1051 u69 69),(R u50 Z1705 50),(R u50 Z2754 50)⟩,⟨⟨Z437,Z3930,Z437,Z437⟩,Z1204,(R u6 Z1915 6),Z2890⟩,⟨⟨(R u6 Z644 6),Z4043,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1410,(R (R Z2165 u105 105) u108 108),(R Z3311 u112 112)⟩,⟨⟨Z872,Z4159,Z872,Z872⟩,Z1555,Z2422,Z3512⟩⟩,⟨⟨⟨Z161,Z3811,Z161,Z161⟩,(R u70 Z1095 70),Z1773,(R Z2804 u114 114)⟩,⟨⟨Z501,Z3953,Z501,Z501⟩,Z1277,Z1958,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u7 Z688 7),Z4063,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1453 u61 61),(R u44 Z2243 44),Z3335⟩,⟨Z919,Z1579,(R u50 Z2560 50),Z3570⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3841,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u7 Z1129 7),Z1831,Z2824⟩,⟨⟨(R Z575 u108 108),Z3978,(R Z575 u108 108),(R Z575 u108 108)⟩,Z1365,(R u71 Z2000 71),(R u122 Z3196 122)⟩,⟨⟨(R u71 Z729 71),Z4087,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1493,(R (R Z2325 u105 105) u125 125),Z3388⟩,⟨Z952,Z1614,(R Z2645 u123 123),Z3613⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3708,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1025 u5 5),(R u1 Z1649 1),(R Z2722 u61 61)⟩,⟨⟨(R u1 Z383 1),Z3906,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1181,Z1883,Z2855⟩,⟨⟨Z618,Z4021,Z618,Z618⟩,Z1391,(R u57 Z2083 57),(R Z3262 u123 123)⟩,⟨⟨(R u65 Z824 65),Z4119,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1537,(R Z2381 u112 112),Z3479⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3783,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u6 Z1060 6),Z1720,(R u50 Z2765 50)⟩,⟨⟨Z450,(R Z3935 u62 62),Z450,Z450⟩,Z1213,Z1926,Z2898⟩,⟨⟨(R u70 Z661 70),Z4047,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1417,(R (R (R u107 (R Z2220 u105 105) 107) u108 108) u123 123),(R Z3316 u112 112)⟩,⟨⟨(R Z894 u114 114),(R Z4163 u62 62),(R Z894 u114 114),(R Z894 u114 114)⟩,Z1564,(R Z2432 u112 112),Z3521⟩⟩,⟨⟨⟨Z189,Z3824,Z189,Z189⟩,(R u70 Z1102 70),Z1778,Z2808⟩,⟨⟨(R u107 Z507 107),Z3957,(R u107 Z507 107),(R u107 Z507 107)⟩,(R Z1294 u58 58),(R u7 Z1971 7),(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨(R u7 Z700 7),Z4071,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1462,Z2283,Z3351⟩,⟨Z928,Z1584,(R (R u50 Z2566 50) u58 58),Z3577⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3860,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1144 71),Z1841,Z2835⟩,⟨⟨(R Z579 u108 108),Z3986,(R Z579 u108 108),(R Z579 u108 108)⟩,(R Z1373 u123 123),Z2005,(R u122 Z3202 122)⟩,⟨⟨Z739,Z4091,Z739,Z739⟩,Z1510,Z2329,Z3413⟩,⟨(R Z977 u52 52),Z1622,Z2680,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3735,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1034,Z1661,Z2742⟩,⟨⟨(R u65 Z396 65),Z3912,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1190,Z1890,Z2859⟩,⟨⟨(R Z627 u69 69),(R Z4030 u62 62),(R Z627 u69 69),(R Z627 u69 69)⟩,Z1395,(R u44 Z2121 44),Z3294⟩,⟨⟨Z847,Z4137,Z847,Z847⟩,Z1541,(R u48 Z2386 48),Z3488⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3789,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u6 Z1071 6),(R Z1742 u114 114),Z2782⟩,⟨⟨Z460,Z3943,Z460,Z460⟩,(R u57 Z1225 57),(R u70 Z1941 70),Z2907⟩,⟨⟨(R u70 Z670 70),Z4051,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1421,(R u48 (R u44 Z2235 44) 48),Z3320⟩,⟨⟨Z898,(R Z4167 u62 62),Z898,Z898⟩,Z1569,(R u57 (R u50 Z2490 50) 57),Z3546⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3829,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u7 Z1113 7),(R u107 Z1786 107),Z2814⟩,⟨⟨(R u107 Z516 107),Z3969,(R u107 Z516 107),(R u107 Z516 107)⟩,(R Z1316 u89 89),(R u7 Z1977 7),Z3052⟩,⟨⟨(R u7 Z706 7),(R Z4075 u62 62),(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1478 u125 125),(R Z2300 u61 61),Z3375⟩,⟨Z935,Z1589,(R (R Z2616 u52 52) u59 59),Z3591⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3864,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u71 Z1152 71),(R Z1850 u108 108),Z2839⟩,⟨⟨Z587,Z4005,Z587,Z587⟩,Z1377,(R u48 Z2025 48),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z760,Z4099,Z760,Z760⟩,Z1514,(R u48 Z2340 48),Z3425⟩,⟨Z984,Z1627,Z2690,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3759,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1041,(R (R Z1687 u105 105) u113 113),(R Z2750 u125 125)⟩,⟨⟨Z421,Z3918,Z421,Z421⟩,Z1196,(R Z1901 u69 69),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u6 Z635 6),Z4034,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1406,(R u122 Z2160 122),Z3301⟩,⟨⟨(R u50 Z858 50),Z4155,(R u50 Z858 50),(R u50 Z858 50)⟩,Z1549,Z2398,Z3501⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3805,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u70 Z1086 70),Z1746,Z2793⟩,⟨⟨Z473,Z3948,Z473,Z473⟩,Z1237,(R u70 Z1949 70),Z2911⟩,⟨⟨(R u70 Z677 70),Z4059,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1430,(R u44 Z2239 44),Z3327⟩,⟨Z905,Z1573,(R u57 Z2499 57),Z3563⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3835,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1122 7),Z1812,Z2819⟩,⟨⟨Z554,Z3973,Z554,Z554⟩,(R Z1345 u59 59),(R u71 Z1993 71),(R u122 Z3093 122)⟩,⟨⟨(R u71 Z721 71),Z4079,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1482,Z2306,Z3382⟩,⟨Z945,(R Z1609 u64 64),Z2639,Z3598⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3880,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1158,Z1860,Z2844⟩,⟨⟨(R Z601 u5 5),(R Z4011 u62 62),(R Z601 u5 5),(R Z601 u5 5)⟩,Z1382,Z2049,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R Z789 u112 112),Z4108,(R Z789 u112 112),(R Z789 u112 112)⟩,Z1519,Z2362,Z3445⟩,⟨Z999,Z1635,(R Z2694 u114 114),Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3670,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1013,Z1640,Z2704⟩,⟨⟨(R u1 Z373 1),Z3885,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1174,(R Z1875 u5 5),Z2850⟩,⟨⟨Z612,Z4018,Z612,Z612⟩,Z1388,(R u57 Z2072 57),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u1 Z806 1),Z4114,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1533,(R Z2377 u112 112),Z3469⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3778,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R Z1053 u69 69),(R u50 Z1707 50),Z2757⟩,⟨⟨Z440,Z3932,Z440,Z440⟩,Z1207,(R u6 Z1923 6),Z2892⟩,⟨⟨(R u6 Z647 6),Z4044,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1411,(R u107 Z2214 107),(R Z3313 u112 112)⟩,⟨⟨Z873,(R Z4160 u62 62),Z873,Z873⟩,Z1561,Z2424,Z3515⟩⟩,⟨⟨⟨Z163,Z3816,Z163,Z163⟩,(R u70 Z1097 70),(R u107 Z1774 107),(R Z2805 u114 114)⟩,⟨⟨Z503,Z3954,Z503,Z503⟩,(R Z1291 u58 58),(R u7 Z1962 7),(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨(R u7 Z694 7),Z4064,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1454 u61 61),Z2276,Z3337⟩,⟨Z921,Z1581,(R (R (R u50 Z2562 50) u52 52) u58 58),Z3572⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3854,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u7 Z1130 7),Z1832,Z2829⟩,⟨⟨(R Z576 u108 108),Z3981,(R Z576 u108 108),(R Z576 u108 108)⟩,(R (R Z1370 u89 89) u123 123),(R u71 Z2002 71),(R u122 Z3197 122)⟩,⟨⟨(R u71 Z730 71),(R Z4088 u62 62),(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1505 u62 62),(R Z2326 u125 125),Z3390⟩,⟨Z953,Z1617,(R (R Z2646 u113 113) u123 123),Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3710,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1027 u5 5),(R u1 Z1653 1),(R Z2726 u61 61)⟩,⟨⟨(R u1 Z385 1),Z3907,(R u1 Z385 1),(R u1 Z385 1)⟩,Z1184,Z1884,Z2856⟩,⟨⟨Z619,Z4026,Z619,Z619⟩,Z1392,(R Z2086 u43 43),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u65 Z830 65),Z4120,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1538,Z2382,Z3481⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3784,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u6 Z1063 6),Z1721,(R u50 Z2766 50)⟩,⟨⟨Z451,(R Z3936 u62 62),Z451,Z451⟩,Z1214,(R u70 Z1935 70),Z2899⟩,⟨⟨(R u70 Z664 70),Z4048,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1418,(R (R (R u107 Z2221 107) u108 108) u123 123),Z3317⟩,⟨⟨(R Z895 u114 114),Z4164,(R Z895 u114 114),(R Z895 u114 114)⟩,Z1565,(R u48 (R u44 Z2442 44) 48),Z3522⟩⟩,⟨⟨⟨Z190,Z3826,Z190,Z190⟩,(R u70 Z1103 70),(R u107 Z1780 107),Z2811⟩,⟨⟨(R u107 Z510 107),Z3958,(R u107 Z510 107),(R u107 Z510 107)⟩,(R Z1295 u58 58),(R u7 Z1973 7),(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨(R u7 Z701 7),Z4072,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1468,(R Z2297 u61 61),Z3353⟩,⟨Z929,Z1585,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3579⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3861,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1146 71),(R Z1846 u108 108),Z2836⟩,⟨⟨Z580,Z3993,Z580,Z580⟩,(R (R Z1374 u89 89) u123 123),Z2011,(R Z3208 u125 125)⟩,⟨⟨(R u48 Z749 48),Z4096,(R u48 Z749 48),(R u48 Z749 48)⟩,Z1511,(R u48 Z2330 48),Z3415⟩,⟨Z978,Z1623,Z2681,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3737,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1035,(R u65 Z1670 65),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u65 Z399 65),Z3914,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1191,Z1892,Z2863⟩,⟨⟨(R Z628 u69 69),Z4031,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1400,Z2126,Z3295⟩,⟨⟨(R u50 Z849 50),(R Z4138 u62 62),(R u50 Z849 50),(R u50 Z849 50)⟩,Z1543,(R u48 Z2390 48),Z3489⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3792,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u6 Z1073 6),(R Z1743 u114 114),Z2783⟩,⟨⟨Z463,Z3945,Z463,Z463⟩,(R u57 Z1226 57),(R u70 Z1944 70),Z2908⟩,⟨⟨(R u70 Z673 70),Z4052,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1423,(R u48 (R u44 Z2236 44) 48),Z3321⟩,⟨Z900,Z1570,(R u57 (R u50 Z2493 50) 57),Z3547⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3830,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u7 Z1116 7),(R u107 Z1789 107),Z2815⟩,⟨⟨(R u107 Z519 107),Z3970,(R u107 Z519 107),(R u107 Z519 107)⟩,Z1322,(R u7 Z1978 7),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z714 71),Z4076,(R u71 Z714 71),(R u71 Z714 71)⟩,(R (R Z1479 u89 89) u125 125),(R Z2301 u61 61),Z3376⟩,⟨Z937,Z1592,(R (R Z2618 u52 52) u59 59),Z3593⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3866,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u71 Z1153 71),(R Z1851 u108 108),Z2840⟩,⟨⟨Z590,Z4007,Z590,Z590⟩,Z1378,(R u48 Z2028 48),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z771,(R Z4100 u62 62),Z771,Z771⟩,Z1516,(R u48 Z2342 48),Z3427⟩,⟨Z986,Z1629,Z2691,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3762,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1043,Z1693,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z424,Z3927,Z424,Z424⟩,Z1198,Z1905,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u6 Z638 6),Z4035,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1407,Z2161,Z3303⟩,⟨⟨(R u50 Z860 50),(R Z4156 u62 62),(R u50 Z860 50),(R u50 Z860 50)⟩,Z1550,(R u107 Z2419 107),Z3505⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3806,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u70 Z1089 70),Z1749,Z2794⟩,⟨⟨Z474,Z3949,Z474,Z474⟩,Z1269,(R u70 Z1950 70),(R u57 Z2926 57)⟩,⟨⟨(R u70 Z679 70),Z4060,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1431,(R u48 (R u44 Z2240 44) 48),Z3328⟩,⟨Z907,Z1575,(R u57 Z2502 57),Z3564⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3837,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1124 7),(R Z1822 u52 52),Z2820⟩,⟨⟨Z556,Z3974,Z556,Z556⟩,(R Z1346 u59 59),(R u71 Z1994 71),Z3096⟩,⟨⟨(R u71 Z723 71),Z4084,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1486,Z2311,Z3384⟩,⟨Z947,(R Z1610 u64 64),(R (R Z2641 u113 113) u123 123),Z3602⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3881,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1163,Z1864,Z2845⟩,⟨⟨(R Z602 u5 5),(R Z4012 u62 62),(R Z602 u5 5),(R Z602 u5 5)⟩,Z1384,(R Z2059 u112 112),Z3245⟩,⟨⟨(R Z790 u112 112),Z4109,(R Z790 u112 112),(R Z790 u112 112)⟩,Z1522,Z2363,Z3446⟩,⟨Z1001,Z1636,(R Z2695 u114 114),Z3656⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3674,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1019,(R u1 Z1644 1),Z2713⟩,⟨⟨(R u1 Z377 1),Z3886,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1176,Z1880,Z2853⟩,⟨⟨Z613,Z4019,Z613,Z613⟩,Z1389,(R u57 Z2074 57),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z814,Z4117,Z814,Z814⟩,Z1534,(R Z2378 u112 112),Z3470⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3780,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R Z1055 u69 69),(R u50 Z1710 50),(R u50 Z2759 50)⟩,⟨⟨Z443,Z3933,Z443,Z443⟩,Z1210,(R u6 Z1924 6),Z2893⟩,⟨⟨(R u6 Z650 6),Z4045,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1413,(R (R (R u107 (R Z2217 u105 105) 107) u108 108) u123 123),(R Z3314 u112 112)⟩,⟨⟨Z882,Z4161,Z882,Z882⟩,Z1562,(R u107 Z2425 107),Z3517⟩⟩,⟨⟨⟨Z187,Z3817,Z187,Z187⟩,(R u70 Z1099 70),Z1775,Z2806⟩,⟨⟨(R u107 Z504 107),Z3955,(R u107 Z504 107),(R u107 Z504 107)⟩,(R Z1292 u58 58),(R u7 Z1965 7),(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨(R u7 Z695 7),Z4065,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1456,Z2277,Z3339⟩,⟨Z925,Z1582,(R (R (R u50 Z2563 50) u52 52) u58 58),Z3574⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3858,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1139 71),Z1835,Z2833⟩,⟨⟨(R Z577 u108 108),Z3983,(R Z577 u108 108),(R Z577 u108 108)⟩,(R (R Z1371 u89 89) u123 123),(R u71 Z2003 71),Z3198⟩,⟨⟨(R u71 Z732 71),Z4089,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1508,(R (R Z2327 u105 105) u125 125),Z3410⟩,⟨(R Z973 u52 52),Z1618,Z2678,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3713,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1028 u5 5),(R u1 Z1655 1),Z2729⟩,⟨⟨(R u1 Z386 1),Z3908,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1186,Z1886,Z2857⟩,⟨⟨Z622,Z4028,Z622,Z622⟩,Z1393,Z2117,Z3291⟩,⟨⟨(R (R Z840 u89 89) u113 113),(R Z4121 u62 62),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1539,(R u48 Z2384 48),Z3483⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3786,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u6 Z1065 6),Z1724,(R Z2777 u62 62)⟩,⟨⟨Z453,Z3938,Z453,Z453⟩,(R u57 Z1220 57),(R u70 Z1938 70),Z2903⟩,⟨⟨(R u70 Z667 70),Z4049,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1419,(R (R u107 (R Z2222 u105 105) 107) u123 123),Z3318⟩,⟨⟨(R Z896 u114 114),(R Z4165 u62 62),(R Z896 u114 114),(R Z896 u114 114)⟩,Z1566,(R u48 Z2444 48),Z3524⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3827,(R u6 Z259 6),(R u6 Z259 6)⟩,Z1105,(R u107 Z1783 107),Z2812⟩,⟨⟨Z512,Z3967,Z512,Z512⟩,(R u122 Z1308 122),(R u7 Z1974 7),(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨(R u7 Z703 7),Z4073,(R u7 Z703 7),(R u7 Z703 7)⟩,(R (R Z1476 u89 89) u125 125),Z2298,Z3372⟩,⟨Z931,Z1586,Z2594,Z3582⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3862,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u71 Z1148 71),(R Z1847 u108 108),Z2837⟩,⟨⟨Z583,Z3994,Z583,Z583⟩,Z1375,(R u48 Z2019 48),Z3211⟩,⟨⟨(R u48 Z755 48),Z4097,(R u48 Z755 48),(R u48 Z755 48)⟩,Z1512,(R u48 Z2331 48),Z3417⟩,⟨Z979,Z1624,Z2682,Z3629⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3739,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1037,(R u65 Z1673 65),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u65 Z405 65),Z3916,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1193,Z1895,Z2869⟩,⟨⟨(R Z630 u69 69),Z4032,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1402,(R u44 Z2132 44),Z3297⟩,⟨⟨(R u50 Z854 50),Z4153,(R u50 Z854 50),(R u50 Z854 50)⟩,Z1544,(R u48 Z2392 48),Z3491⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3801,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u6 Z1074 6),(R Z1744 u114 114),Z2787⟩,⟨⟨Z468,Z3946,Z468,Z468⟩,(R u57 Z1229 57),(R u70 Z1946 70),Z2909⟩,⟨⟨(R u70 Z674 70),Z4057,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1427,(R u44 Z2237 44),Z3323⟩,⟨Z902,Z1571,(R u57 (R u50 Z2496 50) 57),Z3550⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3832,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u7 Z1118 7),Z1795,Z2817⟩,⟨⟨Z521,Z3971,Z521,Z521⟩,Z1330,(R u71 Z1988 71),(R u122 Z3089 122)⟩,⟨⟨(R u71 Z717 71),Z4077,(R u71 Z717 71),(R u71 Z717 71)⟩,(R (R Z1480 u89 89) u125 125),(R Z2302 u61 61),Z3378⟩,⟨Z939,Z1595,Z2626,Z3594⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3868,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u71 Z1155 71),Z1852,Z2841⟩,⟨⟨Z596,Z4009,Z596,Z596⟩,Z1379,Z2038,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z777,Z4101,Z777,Z777⟩,Z1517,Z2360,Z3441⟩,⟨Z992,Z1633,Z2692,Z3644⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3763,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1045,(R u50 Z1699 50),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z431,Z3928,Z431,Z431⟩,Z1200,(R u6 Z1909 6),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u6 Z641 6),Z4037,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1408,(R u122 Z2162 122),Z3305⟩,⟨⟨(R u50 Z863 50),Z4157,(R u50 Z863 50),(R u50 Z863 50)⟩,Z1552,(R u107 Z2420 107),Z3509⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3809,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u70 Z1091 70),Z1752,(R Z2800 u114 114)⟩,⟨⟨Z486,Z3950,Z486,Z486⟩,Z1272,(R u70 Z1951 70),(R u57 Z2927 57)⟩,⟨⟨Z682,(R Z4061 u62 62),Z682,Z682⟩,(R Z1450 u61 61),(R u48 (R u44 Z2241 44) 48),Z3331⟩,⟨Z913,Z1576,(R u57 Z2503 57),Z3566⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3839,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u7 Z1126 7),Z1828,Z2821⟩,⟨⟨Z559,(R Z3975 u62 62),Z559,Z559⟩,(R Z1348 u59 59),(R u71 Z1997 71),(R (R Z3103 u108 108) u123 123)⟩,⟨⟨(R u71 Z726 71),Z4085,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1487,Z2317,Z3385⟩,⟨Z950,(R Z1612 u64 64),(R (R Z2642 u113 113) u123 123),Z3610⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3882,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1168,Z1866,Z2846⟩,⟨⟨(R Z606 u5 5),Z4015,(R Z606 u5 5),(R Z606 u5 5)⟩,Z1385,(R Z2061 u112 112),Z3246⟩,⟨⟨(R u1 Z795 1),Z4110,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1523,Z2365,Z3451⟩,⟨Z1002,Z1637,(R Z2697 u114 114),Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3703,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1022,(R u1 Z1647 1),(R Z2721 u61 61)⟩,⟨⟨(R u1 Z379 1),Z3905,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1178,Z1881,Z2854⟩,⟨⟨Z616,Z4020,Z616,Z616⟩,Z1390,(R u57 Z2081 57),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u65 Z821 65),Z4118,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1535,(R Z2379 u112 112),Z3477⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3782,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1057,Z1715,(R u50 Z2760 50)⟩,⟨⟨Z448,Z3934,Z448,Z448⟩,Z1212,(R u6 Z1925 6),Z2896⟩,⟨⟨Z656,(R Z4046 u62 62),Z656,Z656⟩,Z1414,(R (R (R u107 (R Z2219 u105 105) 107) u108 108) u123 123),(R Z3315 u112 112)⟩,⟨⟨Z892,Z4162,Z892,Z892⟩,Z1563,(R u107 Z2427 107),Z3519⟩⟩,⟨⟨⟨Z188,Z3823,Z188,Z188⟩,(R u70 Z1100 70),(R u107 Z1777 107),Z2807⟩,⟨⟨Z506,Z3956,Z506,Z506⟩,(R Z1293 u58 58),(R u7 Z1967 7),(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨(R u7 Z697 7),Z4066,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1457,Z2281,Z3341⟩,⟨Z926,Z1583,(R (R (R u50 Z2565 50) u52 52) u58 58),Z3575⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3859,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1142 71),Z1837,Z2834⟩,⟨⟨(R Z578 u108 108),Z3984,(R Z578 u108 108),(R Z578 u108 108)⟩,(R (R Z1372 u89 89) u123 123),(R u71 Z2004 71),(R u122 Z3201 122)⟩,⟨⟨Z735,Z4090,Z735,Z735⟩,Z1509,(R (R Z2328 u105 105) u125 125),Z3412⟩,⟨(R Z975 u52 52),Z1620,Z2679,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3733,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1032,(R u1 Z1659 1),Z2736⟩,⟨⟨Z391,Z3910,Z391,Z391⟩,Z1187,Z1889,Z2858⟩,⟨⟨Z625,Z4029,Z625,Z625⟩,Z1394,(R u44 Z2119 44),Z3292⟩,⟨⟨Z845,Z4122,Z845,Z845⟩,Z1540,(R u48 Z2385 48),Z3486⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3787,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u6 Z1069 6),Z1730,Z2781⟩,⟨⟨Z459,Z3939,Z459,Z459⟩,(R u57 Z1223 57),(R u70 Z1940 70),Z2906⟩,⟨⟨(R u70 Z668 70),Z4050,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1420,(R u48 (R u44 Z2234 44) 48),Z3319⟩,⟨⟨(R Z897 u114 114),Z4166,(R Z897 u114 114),(R Z897 u114 114)⟩,Z1567,(R (R u48 Z2459 48) u64 64),Z3545⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3828,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1110,Z1784,Z2813⟩,⟨⟨(R u107 Z513 107),Z3968,(R u107 Z513 107),(R u107 Z513 107)⟩,(R u122 Z1313 122),(R u7 Z1976 7),(R u122 (R Z2998 u114 114) 122)⟩,⟨⟨(R u7 Z704 7),Z4074,(R u7 Z704 7),(R u7 Z704 7)⟩,(R (R Z1477 u89 89) u125 125),(R Z2299 u61 61),Z3373⟩,⟨Z933,Z1587,(R (R Z2615 u52 52) u59 59),Z3589⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3863,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u71 Z1150 71),(R Z1849 u108 108),Z2838⟩,⟨⟨Z586,Z4003,Z586,Z586⟩,Z1376,(R u48 Z2022 48),Z3231⟩,⟨⟨(R u48 Z758 48),Z4098,(R u48 Z758 48),(R u48 Z758 48)⟩,Z1513,(R u48 Z2333 48),Z3424⟩,⟨Z981,Z1626,Z2683,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3756,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1039,(R u65 Z1679 65),(R Z2749 u113 113)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3917,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1194,(R Z1900 u69 69),Z2875⟩,⟨⟨Z633,Z4033,Z633,Z633⟩,Z1404,(R Z2142 u58 58),Z3299⟩,⟨⟨Z856,Z4154,Z856,Z856⟩,Z1547,Z2396,Z3500⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3803,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u6 Z1077 6),(R Z1745 u114 114),Z2788⟩,⟨⟨Z472,Z3947,Z472,Z472⟩,(R u57 Z1232 57),(R u70 Z1947 70),Z2910⟩,⟨⟨(R u70 Z676 70),Z4058,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1428,(R u44 Z2238 44),Z3325⟩,⟨Z903,Z1572,(R u57 (R u50 Z2497 50) 57),Z3555⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3833,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1120 7),Z1799,Z2818⟩,⟨⟨Z527,Z3972,Z527,Z527⟩,(R Z1344 u59 59),(R u71 Z1991 71),(R u122 Z3091 122)⟩,⟨⟨(R u71 Z720 71),Z4078,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1481,Z2304,Z3380⟩,⟨Z942,Z1601,Z2630,Z3596⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3875,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u71 Z1156 71),Z1857,Z2843⟩,⟨⟨Z599,Z4010,Z599,Z599⟩,Z1380,Z2043,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R Z787 u112 112),Z4102,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1518,Z2361,Z3443⟩,⟨Z998,Z1634,Z2693,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3775,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1048,(R u50 Z1701 50),Z2753⟩,⟨⟨Z433,Z3929,Z433,Z433⟩,Z1202,(R u6 Z1912 6),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u6 Z642 6),Z4042,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1409,(R u122 Z2163 122),Z3308⟩,⟨⟨Z866,Z4158,Z866,Z866⟩,Z1553,(R u107 Z2421 107),Z3510⟩⟩,⟨⟨⟨Z141,Z3810,Z141,Z141⟩,(R u70 Z1093 70),(R Z1768 u43 43),(R Z2801 u114 114)⟩,⟨⟨(R Z496 u43 43),Z3952,(R Z496 u43 43),(R Z496 u43 43)⟩,Z1275,Z1952,(R u57 Z2928 57)⟩,⟨⟨Z686,Z4062,Z686,Z686⟩,(R Z1451 u61 61),(R u48 (R u44 Z2242 44) 48),Z3333⟩,⟨Z916,Z1578,(R u57 Z2505 57),Z3568⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3840,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u7 Z1127 7),Z1829,Z2823⟩,⟨⟨Z574,(R Z3976 u62 62),Z574,Z574⟩,Z1354,(R u71 Z1999 71),(R u122 Z3195 122)⟩,⟨⟨(R u71 Z727 71),Z4086,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1492,(R (R Z2323 u105 105) u125 125),Z3386⟩,⟨Z951,(R Z1613 u64 64),(R (R Z2644 u113 113) u123 123),Z3611⟩⟩,⟨⟨⟨Z368,Z3883,Z368,Z368⟩,Z1170,Z1869,Z2847⟩,⟨⟨Z609,Z4016,Z609,Z609⟩,Z1386,(R Z2062 u112 112),Z3247⟩,⟨⟨(R u1 Z798 1),(R Z4111 u62 62),(R u1 Z798 1),(R u1 Z798 1)⟩,Z1528,Z2372,Z3452⟩,⟨Z1003,Z1638,(R Z2699 u114 114),Z3665⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
