import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s2473926 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3424615) (lf 155653) (lf 155653)) (lf 837765199746654370) (lf 6241755211) (lf 7584194637)) (node (node (lf 1695919) (lf 14228168788) (lf 1695919) (lf 1695919)) (lf 3959840787) (lf 5704933397) (lf 9445818464106941382832)) (node (node (lf 837756402579759250) (lf 15436226662) (lf 837756402579759250) (lf 837756402579759250)) (lf 11584834534455804051482) (lf 68725987057741) (lf 3547567)) (node (node (lf 3020234789) (lf 117661971955796) (lf 3020234789) (lf 3020234789)) (lf 4765294659) (lf 1153045214564941984) (lf 3211577))) (node (node (node (lf 1089541) (lf 3457393) (lf 1089541) (lf 1089541)) (lf 15906250925) (lf 8707854109071898132676) (lf 1080994218401956012)) (node (node (lf 5570224147) (lf 16912523388) (lf 5570224147) (lf 5570224147)) (lf 103366442524820) (lf 6376054855) (lf 2072763)) (node (node (lf 10805813397) (lf 15033171992) (lf 10805813397) (lf 10805813397)) (lf 12685107373) (lf 123709890928797) (lf 3391763)) (node (node (lf 56628540153895) (lf 126458467762266) (lf 56628540153895) (lf 56628540153895)) (lf 11953868503918561476612) (lf 195719646969892) (lf 3178821))) (node (node (node (lf 1630343) (lf 3219847) (lf 1630343) (lf 1630343)) (lf 11879702699) (lf 14966972619) (lf 7449927727)) (node (node (lf 99516339626131) (lf 14630469639) (lf 99516339626131) (lf 99516339626131)) (lf 104465886920854) (lf 8120885273) (lf 1153060608667254972)) (node (node (lf 12819112095) (lf 136350717116456) (lf 12819112095) (lf 12819112095)) (lf 4228309023) (lf 6376087639) (lf 3522851)) (node (node (lf 127005875364007) (lf 138554169589866) (lf 127005875364007) (lf 127005875364007)) (lf 118211393151171) (lf 16175145191) (lf 3342673))) (node (node (node (lf 1679533) (lf 1105925) (lf 1679533) (lf 1679533)) (lf 11216124826914660876304) (lf 16174948557) (lf 13577312605488510795824)) (node (node (lf 118209782145171) (lf 11275477032) (lf 118209782145171) (lf 118209782145171)) (lf 12416639145) (lf 12765561280206010400794) (lf 17248952545)) (node (node (lf 2617548835) (lf 119858981978166) (lf 2617548835) (lf 2617548835)) (lf 17248542897) (lf 1843297) (lf 3309867)) (node (lf 128104984289417) (lf 58829979623499) (lf 13355938164705535475786) (lf 3195229)))) (node (node (node (node (lf 548899) (lf 3359083) (lf 548899) (lf 548899)) (lf 3288703019) (lf 6241755205) (lf 8389501005)) (node (node (lf 270353) (lf 14630821978) (lf 270353) (lf 270353)) (lf 29140480991253) (lf 6241820741) (lf 679987)) (node (node (lf 2214830107) (lf 16107315312) (lf 2214830107) (lf 2214830107)) (lf 855787295844155546) (lf 105180088500219139439820828) (lf 3178765)) (node (node (lf 99517145063587) (lf 128657088397396) (lf 99517145063587) (lf 99517145063587)) (lf 5033746499) (lf 843875) (lf 3473723))) (node (node (node (lf 565253) (lf 3424627) (lf 565253) (lf 565253)) (lf 8707709976289488486564) (lf 7449747535) (lf 62129856929895)) (node (node (lf 10134659219) (lf 196615) (lf 10134659219) (lf 10134659219)) (lf 1499191) (lf 12617996332616565440534) (lf 138554170359994)) (node (node (lf 14832345237) (lf 16643981336) (lf 14832345237) (lf 14832345237)) (lf 103916399665309) (lf 139103053717661) (lf 3277077)) (node (node (lf 88858040197222780681601030) (lf 138553095848026) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 14295867589) (lf 1612349146651181126) (lf 3342661))) (node (node (node (lf 237585) (lf 3441021) (lf 237585) (lf 237585)) (lf 11745452199) (lf 16040845519) (lf 132507192090799)) (node (node (lf 810733704834072708) (lf 15436144742) (lf 810733704834072708) (lf 810733704834072708)) (lf 66524279136309) (lf 8120967193) (lf 25636356158)) (node (node (lf 12819095703) (lf 116560312827956) (lf 12819095703) (lf 12819095703)) (lf 12819325087) (lf 6376054815) (lf 3227943)) (node (lf 1384489) (lf 14027382981) (lf 15638257833) (lf 3424597))) (node (node (node (lf 647185) (lf 1089553) (lf 647185) (lf 647185)) (lf 132503030833321) (lf 5839167571) (lf 132507192107217)) (node (node (lf 1677910037) (lf 12215001142) (lf 1677910037) (lf 1677910037)) (lf 16711622837) (lf 14967070923) (lf 3195139)) (node (node (lf 3422871587) (lf 131953610063926) (lf 3422871587) (lf 3422871587)) (lf 12685025441) (lf 6510321697) (lf 3309873)) (node (lf 1400875) (lf 12175256455500821782594) (lf 13355938164155175485482) (lf 3342687)))) (node (node (node (node (lf 1597573) (lf 3506539) (lf 1597573) (lf 1597573)) (lf 4094042157) (lf 13758980293) (lf 132507057873101)) (node (node (lf 1319057) (lf 15436128358) (lf 1319057) (lf 1319057)) (lf 11363464596172608782356) (lf 121510330671253) (lf 141303956185273)) (node (node (lf 2214830101) (lf 16912621692) (lf 2214830101) (lf 2214830101)) (lf 68723570860085) (lf 123709890977997) (lf 3293453)) (node (node (lf 810740302977712260) (lf 119861129461846) (lf 810740302977712260) (lf 810740302977712260)) (lf 13356277955) (lf 7181492323) (lf 3195197))) (node (node (node (lf 1613957) (lf 3375481) (lf 1613957) (lf 1613957)) (lf 4228259887) (lf 6375989319) (lf 7584211023)) (node (node (lf 1220629) (lf 12080021511) (lf 1220629) (lf 1220629)) (lf 11437233557518980268054) (lf 14430027926) (lf 208915598770236)) (node (node (lf 2080595991) (lf 102265856147496) (lf 2080595991) (lf 2080595991)) (lf 16980091053) (lf 9298167940976408625308) (lf 3195163)) (node (node (lf 100616656707747) (lf 136354475212896) (lf 100616656707747) (lf 100616656707747)) (lf 56630687948871) (lf 131407277777063) (lf 3342663))) (node (node (node (lf 630813) (lf 3359103) (lf 630813) (lf 630813)) (lf 16040452263) (lf 62128917192781) (lf 131407411994799)) (node (node (lf 30238247673875) (lf 16107233392) (lf 30238247673875) (lf 30238247673875)) (lf 31339638497305) (lf 52233044189211) (lf 141304224751841)) (node (node (lf 53328528793625) (lf 126455917625396) (lf 53328528793625) (lf 53328528793625)) (lf 860289795624386718) (lf 123710025195679) (lf 3424553)) (node (lf 10920688686960707141640) (lf 15637979273) (lf 16712016041) (lf 3490135))) (node (node (node (lf 1302673) (lf 11275378728) (lf 1302673) (lf 1302673)) (lf 3691421747) (lf 6107619411) (lf 141303419347177)) (node (node (lf 3825410069) (lf 14228267092) (lf 3825410069) (lf 3825410069)) (lf 34638710399019) (lf 53332555817045) (lf 3260675)) (node (node (lf 11476967587) (lf 117660227125306) (lf 11476967587) (lf 11476967587)) (lf 17248428193) (lf 123710025212065) (lf 3473717)) (node (lf 58827831861283) (lf 129206509478091) (lf 7584194667) (lf 3375461)))) (node (node (node (node (lf 1335443) (lf 3342703) (lf 1335443) (lf 1335443)) (lf 7315365933) (lf 15906513101) (lf 139104396091597)) (node (node (lf 1812111379) (lf 16107217008) (lf 1812111379) (lf 1812111379)) (lf 103916265447589) (lf 14295793812) (lf 16712007864)) (node (node (lf 6241624093) (lf 12482723864) (lf 6241624093) (lf 6241624093)) (lf 68723570810909) (lf 139103053766869) (lf 3244303)) (node (node (lf 30239321546787) (lf 131955757547606) (lf 30239321546787) (lf 30239321546787)) (lf 1613893) (lf 7315677253) (lf 3277119))) (node (node (node (lf 581639) (lf 3473785) (lf 581639) (lf 581639)) (lf 7449468971) (lf 14027448519) (lf 61030076833839)) (node (node (lf 29139004497941) (lf 14227767303) (lf 29139004497941) (lf 29139004497941)) (lf 104465954168998) (lf 8120885333) (lf 17249050845)) (node (node (lf 6375596055) (lf 123156577386536) (lf 6375596055) (lf 6375596055)) (lf 4228341815) (lf 53332690034719) (lf 3277089)) (node (node (lf 127005875314855) (lf 136354877866086) (lf 127005875314855) (lf 127005875314855)) (lf 15503777987) (lf 127558852591782) (lf 3293515))) (node (node (node (lf 1417361) (lf 3473791) (lf 1417361) (lf 1417361)) (lf 62125695688745) (lf 15101206735) (lf 1076488969238724782)) (node (node (lf 84023517438318590189256710) (lf 16912539772) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 11511308765289616048152) (lf 50033349713947) (lf 17249050849)) (node (node (lf 15100813471) (lf 138550545711156) (lf 15100813471) (lf 15100813471)) (lf 12819308721) (lf 122610245099679) (lf 3162411)) (node (lf 97318121824421) (lf 127557309087880) (lf 61030211084331) (lf 3440987))) (node (node (node (lf 1433735) (lf 12214902838) (lf 1433735) (lf 1433735)) (lf 3959873587) (lf 6107586579) (lf 9445818464107210014928)) (node (node (lf 50031738707987) (lf 14630920282) (lf 50031738707987) (lf 50031738707987)) (lf 34638576115755) (lf 68725718605909) (lf 3416479)) (node (node (lf 29139809902627) (lf 128655343566906) (lf 29139809902627) (lf 29139809902627)) (lf 1153025970829394080) (lf 141302345474257) (lf 3408183)) (node (lf 96218878664867) (lf 1053962173398212802) (lf 7315742765) (lf 3506533))))) (node (node (node (node (node (lf 286727) (lf 3457383) (lf 286727) (lf 286727)) (lf 1053937981860438178) (lf 7315497035) (lf 7584194605)) (node (node (lf 927837191354318982) (lf 14362001413) (lf 927837191354318982) (lf 927837191354318982)) (lf 1482805) (lf 51132995625029) (lf 9445818463007429755056)) (node (node (lf 981871590655615122) (lf 15704342545) (lf 981871590655615122) (lf 981871590655615122)) (lf 11584834534455803985946) (lf 68725987057693) (lf 3383707)) (node (node (lf 3557105701) (lf 119860995244116) (lf 3557105701) (lf 3557105701)) (lf 5033730115) (lf 9445746397716005126304) (lf 3359035))) (node (node (node (lf 73733) (lf 3482023) (lf 73733) (lf 73733)) (lf 12684992677) (lf 1695823) (lf 1135037413930401964)) (node (node (lf 3422773267) (lf 139271) (lf 3422773267) (lf 3422773267)) (lf 101167217803412) (lf 6376054807) (lf 1925339)) (node (node (lf 12684894365) (lf 15435874328) (lf 12684894365) (lf 12684894365)) (lf 12685107357) (lf 139103322218701) (lf 3178773)) (node (node (lf 56628003266595) (lf 128657491050586) (lf 56628003266595) (lf 56628003266595)) (lf 13758931139) (lf 1603340847549022244) (lf 3195205))) (node (node (node (lf 1122313) (lf 3375485) (lf 1122313) (lf 1122313)) (lf 11879702695) (lf 16040714443) (lf 110620845065368920025317422)) (node (node (lf 117108525670547) (lf 15033171975) (lf 117108525670547) (lf 117108525670547)) (lf 1515577) (lf 8120967253) (lf 7449862207)) (node (node (lf 14966595743) (lf 138549740404776) (lf 14966595743) (lf 14966595743)) (lf 11732412989545260630046) (lf 6376087631) (lf 3195173)) (node (node (lf 6715398561535624495238) (lf 136355548954736) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 127008023044291) (lf 132506789404841) (lf 3227987))) (node (node (node (lf 918828892453732484) (lf 1089543) (lf 918828892453732484) (lf 918828892453732484)) (lf 11879702697) (lf 132506252353741) (lf 13577312605488510795824)) (node (node (lf 118209782210711) (lf 12080021521) (lf 118209782210711) (lf 118209782210711)) (lf 16711622839) (lf 12765570287405265141786) (lf 1157563659344281824)) (node (node (lf 2885984291) (lf 123157516910646) (lf 2885984291) (lf 2885984291)) (lf 17248542881) (lf 6510338141) (lf 3178801)) (node (lf 6789194545579406164104) (lf 58829174300739) (lf 13355938164705535475754) (lf 3277149)))) (node (node (node (node (lf 9518817198302440767492) (lf 3391851) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3020251173) (lf 7315497029) (lf 8389500973)) (node (node (lf 401425) (lf 15033171973) (lf 401425) (lf 401425)) (lf 33538930286629) (lf 6241820693) (lf 203416228479026)) (node (node (lf 1946378261) (lf 16643981329) (lf 1946378261) (lf 1946378261)) (lf 1548349) (lf 105181121517887267174711324) (lf 3195149)) (node (node (lf 99517413499043) (lf 131955623329876) (lf 99517413499043) (lf 99517413499043)) (lf 5570617411) (lf 876643) (lf 3506491))) (node (node (node (lf 1122437) (lf 3473779) (lf 1122437) (lf 1122437)) (lf 1433647) (lf 5302214727) (lf 7584211051)) (node (node (lf 10403094675) (lf 1105944) (lf 10403094675) (lf 10403094675)) (lf 34638307581975) (lf 122609976533143) (lf 2072701)) (node (node (lf 14832607389) (lf 16912449560) (lf 14832607389) (lf 14832607389)) (lf 12685058221) (lf 8265136760400524181660) (lf 3227927)) (node (node (lf 88859811084653856798556166) (lf 126458870415456) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 954875284410613892) (lf 1612349146651181094) (lf 3162439))) (node (node (node (lf 368657) (lf 3473789) (lf 368657) (lf 368657)) (lf 12819226795) (lf 8781650092566125297862) (lf 132507192058063)) (node (node (lf 954848892909928580) (lf 15704342535) (lf 954848892909928580) (lf 954848892909928580)) (lf 31339772715033) (lf 1549304248285167640) (lf 210014103650366)) (node (node (lf 14966579351) (lf 117659824472116) (lf 14966579351) (lf 14966579351)) (lf 12819292335) (lf 105784551419033653416149022) (lf 3309863)) (node (lf 26940786663461) (lf 15637995717) (lf 16712081641) (lf 3490133))) (node (node (node (lf 385055) (lf 196613) (lf 385055) (lf 385055)) (lf 16174686381) (lf 6107603027) (lf 132507192107185)) (node (node (lf 3825410071) (lf 12482723857) (lf 3825410071) (lf 3825410071)) (lf 136901614280873) (lf 14967070875) (lf 3219847)) (node (node (lf 6644129827) (lf 136351656640566) (lf 6644129827) (lf 6644129827)) (lf 17248526497) (lf 12986944728738600452128) (lf 3375413)) (node (lf 32438613270563) (lf 12175328513094859710530) (lf 131407411765419) (lf 3440993)))) (node (node (node (node (lf 1204359) (lf 3342701) (lf 1204359) (lf 1204359)) (lf 7315267629) (lf 14832738507) (lf 132507057873069)) (node (node (lf 1450129) (lf 15704342533) (lf 1450129) (lf 1450129)) (lf 11363446580124630417428) (lf 14765695172) (lf 17181909224)) (node (node (lf 4093911069) (lf 11274616856) (lf 4093911069) (lf 4093911069)) (lf 68723570860077) (lf 139103322218715) (lf 3326221)) (node (node (lf 810742502000967812) (lf 123159664394326) (lf 810742502000967812) (lf 810742502000967812)) (lf 13624713411) (lf 6913024067) (lf 3277117))) (node (node (node (lf 73735) (lf 3408249) (lf 73735) (lf 73735)) (lf 7449485359) (lf 7449731143) (lf 7584210991)) (node (node (lf 29138736029715) (lf 12080701492) (lf 29138736029715) (lf 29138736029715)) (lf 11437260579666835849238) (lf 122060220711062) (lf 208915598639164)) (node (node (lf 4228112411) (lf 116559507521576) (lf 4228112411) (lf 4228112411)) (lf 16980091037) (lf 1826911) (lf 3244315)) (node (node (lf 127004935774371) (lf 138553498501216) (lf 127004935774371) (lf 127004935774371)) (lf 12027664488512300269574) (lf 128108608413863) (lf 3162443))) (node (node (node (lf 630829) (lf 3383707) (lf 630829) (lf 630829)) (lf 16040583343) (lf 12396644407632502292496) (lf 1080995317913796814)) (node (node (lf 30238650343447) (lf 16643981319) (lf 30238650343447) (lf 30238650343447)) (lf 66524279119913) (lf 51133398278219) (lf 17249050873)) (node (node (lf 53328528777241) (lf 128654940913716) (lf 53328528777241) (lf 53328528777241)) (lf 12819341497) (lf 123710025162959) (lf 3457321)) (node (lf 10920724715757726105608) (lf 127557309087940) (lf 1117024664621465768) (lf 3277145))) (node (node (node (lf 1433745) (lf 12080021509) (lf 1433745) (lf 1433745)) (lf 3959857203) (lf 5839151171) (lf 132507057660081)) (node (node (lf 84626873552489231146975240) (lf 14362001425) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 34638710399003) (lf 53332555817037) (lf 3293443)) (node (node (lf 11476983971) (lf 119859250413626) (lf 11476983971) (lf 11476983971)) (lf 855787295642878112) (lf 141302345490641) (lf 3506485)) (node (lf 10994520702001000833058) (lf 129206509461699) (lf 68727060930667) (lf 3391845)))) (node (node (node (node (lf 1597587) (lf 3375473) (lf 1597587) (lf 1597587)) (lf 11611234469) (lf 14832738501) (lf 139104396091565)) (node (node (lf 3422724115) (lf 16643981317) (lf 3422724115) (lf 3422724115)) (lf 101716973625493) (lf 120960574849172) (lf 140754200363192)) (node (node (lf 10805813403) (lf 14227767320) (lf 10805813403) (lf 10805813403)) (lf 11658617006051033448476) (lf 121510733455517) (lf 3260687)) (node (node (lf 56627600613411) (lf 136353804124246) (lf 56627600613411) (lf 56627600613411)) (lf 5167947843) (lf 7315677221) (lf 3309887))) (node (node (node (lf 1122439) (lf 3506553) (lf 1122439) (lf 1122439)) (lf 4228243495) (lf 14966989007) (lf 7449960527)) (node (node (lf 46732801155093) (lf 14228185172) (lf 46732801155093) (lf 46732801155093)) (lf 104465954168982) (lf 5839167513) (lf 16980484317)) (node (node (lf 6375858207) (lf 126455112319016) (lf 6375858207) (lf 6375858207)) (lf 4228341807) (lf 6510338135) (lf 3359011)) (node (node (lf 100617059360931) (lf 138553901154406) (lf 100617059360931) (lf 100617059360931)) (lf 14430101703) (lf 1071984270166769830) (lf 3342667))) (node (node (node (lf 1679505) (lf 3506559) (lf 1679505) (lf 1679505)) (lf 62125695672361) (lf 16174948559) (lf 1974385)) (node (node (lf 84023517546408279781031942) (lf 196625) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 12416639157) (lf 12765570287955625001034) (lf 141303956250849)) (node (node (lf 15100813469) (lf 102266795671606) (lf 15100813469) (lf 15100813469)) (lf 12819308705) (lf 1008928926708908190) (lf 3195179)) (node (lf 97318121824393) (lf 127557309071496) (lf 59930565173291) (lf 3490139))) (node (node (node (lf 1695879) (lf 12482723845) (lf 1695879) (lf 1695879)) (lf 3691405347) (lf 102157552558725185994768402) (lf 9445818464107210014896)) (node (node (lf 10404224882845128286226) (lf 15033171985) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 34638576115739) (lf 68725718605901) (lf 3449251)) (node (node (lf 2751766563) (lf 131953878499386) (lf 2751766563) (lf 2751766563)) (lf 1153025970560958624) (lf 123709890896033) (lf 3424567)) (node (lf 129204361732267) (lf 1679437) (lf 68726792478797) (lf 3539301))))) (node (node (node (node (node (lf 548871) (lf 3506535) (lf 548871) (lf 548871)) (lf 1053944579064422562) (lf 5436448837) (lf 68727060930637)) (node (node (lf 1187857) (lf 14362386518) (lf 1187857) (lf 1187857)) (lf 33538661834789) (lf 51132995624981) (lf 811091)) (node (node (lf 981886983952629915) (lf 15704662122) (lf 981886983952629915) (lf 981886983952629915)) (lf 11584825526706189451290) (lf 68725718556749) (lf 3211529)) (node (node (lf 3557138469) (lf 123159530176596) (lf 3557138469) (lf 3557138469)) (lf 5570601027) (lf 1153045214564843680) (lf 3391803))) (node (node (node (lf 172037) (lf 3359091) (lf 172037) (lf 172037)) (lf 15906218149) (lf 5436465227) (lf 1135039063399170220)) (node (node (lf 5570256915) (lf 1187847) (lf 5570256915) (lf 5570256915)) (lf 103366241058964) (lf 52232641470535) (lf 1925307)) (node (node (lf 14832378013) (lf 15704342552) (lf 14832378013) (lf 14832378013)) (lf 16980091067) (lf 139103322218653) (lf 3195157)) (node (node (lf 56628540137507) (lf 131956025983066) (lf 56628540137507) (lf 56628540137507)) (lf 14295802051) (lf 195720318058532) (lf 3227973))) (node (node (node (lf 9739988966106397196292) (lf 3391869) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 12819243183) (lf 14966972615) (lf 132507192090855)) (node (node (lf 117110136283283) (lf 15033491552) (lf 117110136283283) (lf 117110136283283)) (lf 31339772813353) (lf 6510256153) (lf 25636487262)) (node (node (lf 10671579287) (lf 100067638165556) (lf 10671579287) (lf 10671579287)) (lf 12819325111) (lf 6376087583) (lf 3227941)) (node (node (lf 8486285992611741450374) (lf 138554572243056) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 127008023109831) (lf 16712016103) (lf 3277139))) (node (node (node (lf 253969) (lf 139269) (lf 253969) (lf 253969)) (lf 16174686383) (lf 16175079633) (lf 1657386792661942320)) (node (node (lf 819742003734659206) (lf 12080783412) (lf 819742003734659206) (lf 819742003734659206)) (lf 136901614297257) (lf 14967087323) (lf 3162371)) (node (node (lf 3422855203) (lf 126456051843126) (lf 3422855203) (lf 3422855203)) (lf 12685090977) (lf 53332690051153) (lf 3211569)) (node (lf 8560118009301034123428) (lf 58829979639883) (lf 13355938164705535279146) (lf 3342685)))) (node (node (node (node (lf 1204357) (lf 3441003) (lf 1204357) (lf 1204357)) (lf 4094009387) (lf 7315628109) (lf 110016824881924623630434348)) (node (node (lf 663569) (lf 15033475168) (lf 663569) (lf 663569)) (lf 33538661720085) (lf 5704818709) (lf 2039929)) (node (node (lf 4093878299) (lf 16644186232) (lf 4093878299) (lf 4093878299)) (lf 33539064504365) (lf 105181121531399715324264476) (lf 3244301)) (node (node (lf 99517413531813) (lf 136353669906516) (lf 99517413531813) (lf 99517413531813)) (lf 5570650179) (lf 811075) (lf 3522875))) (node (node (node (lf 1220741) (lf 3539315) (lf 1220741) (lf 1220741)) (lf 3288719403) (lf 6375989323) (lf 7584211047)) (node (node (lf 10403111059) (lf 11274616839) (lf 10403111059) (lf 10403111059)) (lf 11437260579666835947558) (lf 14899929286) (lf 68726792364093)) (node (node (lf 1302559) (lf 98967321215016) (lf 1302559) (lf 1302559)) (lf 12685058205) (lf 9298167940976811278492) (lf 3490073)) (node (node (lf 88859811120685952352403462) (lf 128657893703776) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1630279) (lf 1612345298024710182) (lf 3211591))) (node (node (node (lf 630801) (lf 3506557) (lf 630801) (lf 630801)) (lf 16040452267) (lf 1712209) (lf 132507192058031)) (node (node (lf 7822230220957683957892) (lf 15704580202) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 66524279136297) (lf 1794139) (lf 210014103650366)) (node (node (lf 14966841503) (lf 119858847760436) (lf 14966841503) (lf 14966841503)) (lf 12819292319) (lf 123710025195735) (lf 3375401)) (node (lf 31338833174565) (lf 15638077639) (lf 136905372803241) (lf 3359063))) (node (node (node (lf 647199) (lf 1089560) (lf 647199) (lf 647199)) (lf 16174686377) (lf 5704933443) (lf 141303419363561)) (node (node (lf 2214797333) (lf 12483436602) (lf 2214797333) (lf 2214797333)) (lf 16711622825) (lf 999920078253801626) (lf 3227907)) (node (node (lf 87650737709102135901454371) (lf 138550679928886) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 12416589985) (lf 123710025212113) (lf 3391797)) (node (lf 58827831877675) (lf 113813212455107) (lf 1071986469458493610) (lf 3490145)))) (node (node (node (node (lf 1335431) (lf 3285391) (lf 1335431) (lf 1335431)) (lf 4094009381) (lf 14027432133) (lf 139104127639757)) (node (node (lf 1712273) (lf 15704563818) (lf 1712273) (lf 1712273)) (lf 11363464594523139899412) (lf 120960574849172) (lf 140754200363192)) (node (node (lf 4093878293) (lf 12080021528) (lf 4093878293) (lf 4093878293)) (lf 68723570860061) (lf 123709890977949) (lf 3162383)) (node (node (lf 810742502202318980) (lf 126458199326806) (lf 810742502202318980) (lf 810742502202318980)) (lf 13624729795) (lf 6913024035) (lf 3309885))) (node (node (node (lf 188423) (lf 3424633) (lf 188423) (lf 188423)) (lf 3154468903) (lf 7449862223) (lf 7449960551)) (node (node (lf 29139004465171) (lf 12214255623) (lf 29139004465171) (lf 29139004465171)) (lf 11437260579116744491030) (lf 122060220711062) (lf 1711436585126035516)) (node (node (lf 6375596059) (lf 117659019165736) (lf 6375596059) (lf 6375596059)) (lf 9298010295745849426076) (lf 53332690034767) (lf 3277083)) (node (node (lf 100617059377319) (lf 128658296356966) (lf 100617059377319) (lf 100617059377319)) (lf 13893165251) (lf 130857454854342) (lf 3195211))) (node (node (node (lf 9887797121271134814212) (lf 3408255) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 8781505959783715651750) (lf 12396716465226540220432) (lf 1080995317913796782)) (node (node (lf 47832447000599) (lf 16644104312) (lf 47832447000599) (lf 47832447000599)) (lf 66524279119897) (lf 51133398278171) (lf 141304224686305)) (node (node (lf 10625473221738958618640) (lf 131953475846196) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 12819341473) (lf 123710025162911) (lf 3506473)) (node (lf 10920724719606218145800) (lf 114362498449544) (lf 1925227) (lf 3359067))) (node (node (node (lf 1695889) (lf 12080685108) (lf 1695889) (lf 1695889)) (lf 3557187619) (lf 5839151123) (lf 141303419314353)) (node (node (lf 50031738724379) (lf 14362484822) (lf 50031738724379) (lf 50031738724379)) (lf 33539064487979) (lf 68725987057755) (lf 3326211)) (node (node (lf 93469629776035) (lf 123157785346106) (lf 93469629776035) (lf 93469629776035)) (lf 1153025970829459632) (lf 123710025113761) (lf 3522869)) (node (lf 10994736874783114616866) (lf 981897982156300482) (lf 8389501035) (lf 3424613)))) (node (node (node (node (lf 1597603) (lf 3408241) (lf 1597603) (lf 1597603)) (lf 15906218155) (lf 15906480325) (lf 1135039063399416012)) (node (node (lf 5570207763) (lf 16644087928) (lf 5570207763) (lf 5570207763)) (lf 103915996881045) (lf 120960574849172) (lf 2072811)) (node (node (lf 10537361557) (lf 14362001432) (lf 10537361557) (lf 10537361557)) (lf 11658900734477227884572) (lf 123709890928845) (lf 3293455)) (node (node (lf 30239724216359) (lf 138552827412566) (lf 30239724216359) (lf 30239724216359)) (lf 5704818755) (lf 195720318304324) (lf 3350935))) (node (node (node (lf 1237127) (lf 3539321) (lf 1237127) (lf 1237127)) (lf 7449468967) (lf 16040730831) (lf 7449960495)) (node (node (lf 46732801187861) (lf 14362001415) (lf 46732801187861) (lf 46732801187861)) (lf 101167352037526) (lf 8120967255) (lf 16980484285)) (node (node (lf 10805829787) (lf 128654135607336) (lf 10805829787) (lf 10805829787)) (lf 4228341791) (lf 6510338127) (lf 3391779)) (node (node (lf 127005338427555) (lf 131957099724906) (lf 127005338427555) (lf 127005338427555)) (lf 15503843527) (lf 130857387475110) (lf 3178833))) (node (node (node (lf 1417373) (lf 3539327) (lf 1417373) (lf 1417373)) (lf 11215841098488869093392) (lf 132506252353743) (lf 1657386792662171728)) (node (node (lf 100615985488019) (lf 1187864) (lf 100615985488019) (lf 100615985488019)) (lf 101717107974313) (lf 12765570287955625000986) (lf 17249018097)) (node (node (lf 1008894837821505680) (lf 116560447045686) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 17248542905) (lf 1008928926440472734) (lf 3244331)) (node (lf 128105521160359) (lf 1663051) (lf 59930564976683) (lf 3539291))) (node (node (node (lf 1433759) (lf 12483338298) (lf 1433759) (lf 1433759)) (lf 3691405331) (lf 1744981) (lf 8892402629997261095088)) (node (node (lf 10404368998033204142098) (lf 15033573472) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 34638576050203) (lf 68725718605853) (lf 3482023)) (node (node (lf 3557072931) (lf 136351925076026) (lf 3557072931) (lf 3557072931)) (lf 1153024871049330848) (lf 1153045214564942032) (lf 3473719)) (node (lf 102815948431523) (lf 5436448843) (lf 68726792478765) (lf 3359079))))) (node (node (node (node (node (lf 286739) (lf 3539303) (lf 286739) (lf 286739)) (lf 1417261) (lf 6241787981) (lf 68727060930605)) (node (node (lf 139273) (lf 14630469637) (lf 139273) (lf 139273)) (lf 33538661834773) (lf 46734814781461) (lf 811059)) (node (node (lf 1286173) (lf 16107044881) (lf 1286173) (lf 1286173)) (lf 11584834533905444192282) (lf 68725718556701) (lf 3227913)) (node (node (lf 88253503491431971867082756) (lf 126458065109076) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 6644342851) (lf 1153045214430625952) (lf 3440955))) (node (node (node (lf 303109) (lf 3391859) (lf 303109) (lf 303109)) (lf 15906349229) (lf 6376005711) (lf 1957999)) (node (node (lf 82814444134824463330082835) (lf 1187975) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 846777897163456660) (lf 52232641470487) (lf 1794235)) (node (node (lf 12684861589) (lf 16107044888) (lf 12684861589) (lf 12684861589)) (lf 103916399665325) (lf 139103053717709) (lf 3227925)) (node (node (lf 56628540203047) (lf 136354072559706) (lf 56628540203047) (lf 56628540203047)) (lf 117111747289283) (lf 1892455) (lf 3293509))) (node (node (node (lf 756683911430455428) (lf 3416479) (lf 756683911430455428) (lf 756683911430455428)) (lf 16040468655) (lf 16040714439) (lf 132507192090831)) (node (node (lf 117110136348821) (lf 15435874311) (lf 117110136348821) (lf 117110136348821)) (lf 31339772813337) (lf 8120868889) (lf 25636487230)) (node (node (lf 12819095707) (lf 102266661453876) (lf 12819095707) (lf 12819095707)) (lf 12819325103) (lf 6376054863) (lf 3211559)) (node (node (lf 8486322024707295297670) (lf 138555109113976) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 8486466157489704943750) (lf 136904835915945) (lf 3375445))) (node (node (node (lf 385041) (lf 1187845) (lf 385041) (lf 385041)) (lf 11879686313) (lf 8855446076609906966672) (lf 1657386792527724592)) (node (node (lf 963857191810515078) (lf 12214255633) (lf 963857191810515078) (lf 963857191810515078)) (lf 12416622761) (lf 14832853195) (lf 3187075)) (node (node (lf 2886000675) (lf 128655075131446) (lf 2886000675) (lf 2886000675)) (lf 17248526521) (lf 6510338129) (lf 3244337)) (node (lf 8560118009301034123400) (lf 58829979607107) (lf 13355929156955920744490) (lf 3318163)))) (node (node (node (node (lf 1335429) (lf 3457387) (lf 1335429) (lf 1335429)) (lf 7315234859) (lf 14027432139) (lf 139104396091627)) (node (node (lf 1187977) (lf 15435874309) (lf 1187977) (lf 1187977)) (lf 11363464596172608782372) (lf 12544200348022960848916) (lf 25233924152)) (node (node (lf 6241361947) (lf 16912449553) (lf 6241361947) (lf 6241361947)) (lf 33539064504349) (lf 123709890978005) (lf 3260685)) (node (node (lf 774711505958748292) (lf 138552693194836) (lf 774711505958748292) (lf 774711505958748292)) (lf 6644392003) (lf 811043) (lf 3178813))) (node (node (node (lf 1351813) (lf 3252619) (lf 1351813) (lf 1351813)) (lf 3288719399) (lf 7449731147) (lf 62129856897071)) (node (node (lf 84672462880915) (lf 11275395112) (lf 84672462880915) (lf 84672462880915)) (lf 11437260579666835947542) (lf 14899929238) (lf 208915598770268)) (node (node (lf 4228128799) (lf 100066832859176) (lf 4228128799) (lf 4228128799)) (lf 16980091061) (lf 9298154428528259072156) (lf 3162395)) (node (node (lf 96218610196643) (lf 131956428636256) (lf 96218610196643) (lf 96218610196643)) (lf 56630687883331) (lf 1612349146650951718) (lf 3227975))) (node (node (node (lf 368669) (lf 3539325) (lf 368669) (lf 368669)) (lf 12819226791) (lf 62128917192783) (lf 131407411994831)) (node (node (lf 1237015) (lf 16107044871) (lf 1237015) (lf 1237015)) (lf 66524279136281) (lf 52233044189259) (lf 141304224751857)) (node (node (lf 1318945) (lf 123157382692916) (lf 1318945) (lf 1318945)) (lf 105015911309471) (lf 123710025195727) (lf 3408169)) (node (lf 10920724719606218145828) (lf 15638077637) (lf 16175145129) (lf 3424599))) (node (node (node (lf 9961593105864873607174) (lf 11274616837) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 8855234388183685070992) (lf 5704933395) (lf 132507191877809)) (node (node (lf 1677893641) (lf 14227767313) (lf 1677893641) (lf 1677893641)) (lf 1531963) (lf 1810525) (lf 3252619)) (node (node (lf 11208532131) (lf 116560715481146) (lf 11208532131) (lf 11208532131)) (lf 17248493729) (lf 141302345490653) (lf 3424565)) (node (lf 58827831894059) (lf 120410416455883) (lf 1941613) (lf 3514795)))) (node (node (node (node (lf 1597575) (lf 3309935) (lf 1597575) (lf 1597575)) (lf 7315234853) (lf 14832771277) (lf 139104127639725)) (node (node (lf 1543675923) (lf 16107044869) (lf 1543675923) (lf 1543675923)) (lf 11363464596172608667668) (lf 14765695124) (lf 17181909176)) (node (node (lf 6241361941) (lf 12214255640) (lf 6241361941) (lf 6241361941)) (lf 68723570810925) (lf 121510733455565) (lf 3211535)) (node (node (lf 1368103) (lf 128657222615126) (lf 1368103) (lf 1368103)) (lf 111063963566275) (lf 7181459523) (lf 3244351))) (node (node (node (lf 319495) (lf 3449251) (lf 319495) (lf 319495)) (lf 4228243499) (lf 14027448523) (lf 61030076833871)) (node (node (lf 46732801122323) (lf 12214919222) (lf 46732801122323) (lf 46732801122323)) (lf 105015642742935) (lf 6510272597) (lf 17249050861)) (node (node (lf 4228112407) (lf 119858042454056) (lf 4228112407) (lf 4228112407)) (lf 1564735) (lf 6510338139) (lf 3211553)) (node (node (lf 127005338443943) (lf 131956831289446) (lf 127005338443943) (lf 127005338443943)) (lf 14430036163) (lf 130857454854310) (lf 3244363))) (node (node (node (lf 1286289) (lf 3441023) (lf 1286289) (lf 1286289)) (lf 1450033) (lf 123709085573325) (lf 1080995317913600174)) (node (node (lf 47832446984211) (lf 16912449543) (lf 47832446984211) (lf 47832446984211)) (lf 66524279021593) (lf 52232909905995) (lf 17249050865)) (node (node (lf 10805829789) (lf 136351522422836) (lf 10805829789) (lf 10805829789)) (lf 17248542909) (lf 122610245099727) (lf 3522857)) (node (lf 10920724719606218129416) (lf 127556637982856) (lf 61030211084363) (lf 3391835))) (node (node (node (lf 1302663) (lf 12214255621) (lf 1302663) (lf 1302663)) (lf 3557187603) (lf 6107586627) (lf 132506789224625)) (node (node (lf 50031738740763) (lf 14630469649) (lf 50031738740763) (lf 50031738740763)) (lf 33539064487963) (lf 53332555816989) (lf 3350935)) (node (node (lf 1351717) (lf 126456320278586) (lf 1351717) (lf 1351717)) (lf 1153025970829459616) (lf 141302345490593) (lf 3359031)) (node (lf 10994736881380318609451) (lf 1053955576194228418) (lf 7315742797) (lf 3457381)))) (node (node (node (node (lf 873787397950718084) (lf 3441009) (lf 873787397950718084) (lf 873787397950718084)) (lf 11879686309) (lf 15906611405) (lf 1135039063399415980)) (node (node (lf 1812127763) (lf 16912449541) (lf 1812127763) (lf 1812127763)) (lf 103366442524836) (lf 1761367) (lf 2072795)) (node (node (lf 12684861595) (lf 14630469656) (lf 12684861595) (lf 12684861595)) (lf 12685107381) (lf 139103322218709) (lf 3326223)) (node (node (lf 56628003282983) (lf 123159932829786) (lf 56628003282983) (lf 56628003282983)) (lf 5704884293) (lf 195720318304292) (lf 3547567))) (node (node (node (lf 1368199) (lf 3187075) (lf 1368199) (lf 1368199)) (lf 7449600047) (lf 13893198023) (lf 7449927759)) (node (node (lf 83418980732527781374738436) (lf 14362402902) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 855785096552431766) (lf 6510272537) (lf 16980353213)) (node (node (lf 10805829783) (lf 131952670539816) (lf 10805829783) (lf 10805829783)) (lf 4228309039) (lf 6510338079) (lf 3457315)) (node (node (lf 127005875298467) (lf 136355146301546) (lf 127005875298467) (lf 127005875298467)) (lf 15503909063) (lf 136905372803303) (lf 3211601))) (node (node (node (lf 1679517) (lf 57349) (lf 1679517) (lf 1679517)) (lf 11216124826914795126800) (lf 15101206733) (lf 1657386792662171696)) (node (node (lf 118208171532435) (lf 11274616849) (lf 118208171532435) (lf 118208171532435)) (lf 136901614297269) (lf 12765570287955624935450) (lf 17249018081)) (node (node (lf 1335331) (lf 117659958689846) (lf 1335331) (lf 1335331)) (lf 12819243169) (lf 1004422578034032798) (lf 3260715)) (node (lf 128104984289445) (lf 58829040083011) (lf 61030076801067) (lf 3178845))) (node (node (node (lf 1695903) (lf 14227767301) (lf 1695903) (lf 1695903)) (lf 3959840803) (lf 5704933445) (lf 9445818464107209818288)) (node (node (lf 10404369013426501156891) (lf 15435874321) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 11584834534455804051498) (lf 68725987057749) (lf 3514795)) (node (node (lf 29140078370853) (lf 138550948364346) (lf 29140078370853) (lf 29140078370853)) (lf 1597507) (lf 1013431976714698912) (lf 3522871)) (node (lf 129205167055019) (lf 5167996997) (lf 8389533805) (lf 3408231))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26344cd84b71361 0x130c25c89929393 0x260425e89849397 0x21224e4c9c91396) (w 0x273635789cb8df6 0x1c5a4e7c71700dd 0x2c03786e91082 0x274e0d281a713a3)) (q (w 0x1b1a4eac3bf0959 0x185403149d78672 0x20fc3de46158c2e 0x1c524ecc7b30c2f) (w 0x185e03784530c2e 0x20c43bbc8530eed 0x20fc38449db855a 0x2c4eec0550dca))) (q (q (w 0x1b96372800a93bf 0x16aa4f0c6e7016e 0x1bac38549e38c52 0x1c5c4f3c05513cb) (w 0x2c0c289dc93d3 0x27ae374800a93bb 0xab24f6c4ad1391 0x35415749ef8342)) (q (w 0x1fde37e87f693e3 0xa4a4f9c8390b3a 0x208c40149f58162 0x16ac4fcc77d13ef) (w 0x211c41949fb855a 0x16824ffc7f313fb 0x162c2f44a018732 0x281612980829407)))) (q (q (q (w 0x1782503c8531011 0x20a504c58b0bea 0x17c42f14a0b8c96 0x111c5024a0d8b16) (w 0x1ecc41f87a0940b 0x284611681f2941f 0x1bac374858d0015 0x285619580629427)) (q (w 0x167a50bc0c5092d 0x214c3fe4a198b12 0xa3a50ec76b1437 0x1d7a50fc2730622) (w 0x17142dc475f902a 0x1b6c3494a21877e 0x2896197837c9447 0x1db2513c46b10fd))) (q (q (w 0x20bc3d749fd93fa 0x28a61df85b88f5f 0x1a52515c5550b09 0x215a516c2e90dba) (w 0x1a142d04a2f906e 0xba414988729463 0x28d61df84b09467 0xa4a51bc2e30d2d)) (q (w 0x9cc51cc027004a 0xd341a580829477 0x219c43082e3057e 0x1e0e3818782947b) (w 0xb8c34a4a3f85fe 0x1d22521c6d31483 0x208c41c4749905e 0x291e2c485a0948b))))) (q (q (q (q (w 0x292641986f90fe6 0x207a525c4f50d65 0x20c2526c835106e 0x214c4284a4f9436) (w 0x1b1c529c83114a3 0x295e28f849294ab 0x168452cc7f70ee1 0x1a6252dc5890526)) (q (w 0x1b4c34b4a5d85d6 0x1bfe37f87ca94bf 0x20cc423876d0525 0x298619880628f97) (w 0xdf23bac7010ee9 0x29143a94a6384da 0x299616d82ba948b 0x1ffa533c5370d91))) (q (q (w 0x14cc3644a698df2 0x29b636f869294d7 0x80a537c8471089 0x74c4374a7182e2) (w 0x29d61d3849294e7 0x1a2c3b588531049 0x29e637e875294ef 0x16aa53dc2df0575)) (q (w 0x197a53ec83913ee 0x29fe42887031036 0xdda540c26d06f5 0x1b22541c32f05b6) (w 0x1b12542c70310a2 0x294c3644a878c62 0x2a2e1f683969513 0x2a361498a850ed5)))) (q (q (q (w 0x1cc2547c5ff1431 0x3f438b87319082 0x10d43634a9180de 0x132444d4a938d92) (w 0x29762e88a5c952b 0x2a5e37d88350d1d 0x223c2e881a110dd 0x2a6e418868e9533)) (q (w 0x1b1c54ec8510e06 0x1cbe41f872e953f 0x14cc550ca9d0d91 0x1bec41a4aa3895e) (w 0x65c5108a98954b 0x2a9e1d484929533 0xefc2594aa98a3a 0x2ab62e586929557))) (q (q (w 0x2952517ca2f0d8d 0x1cb252ac68f0c5a 0xbb434c472d8fde 0x6844378a99155f) (w 0x2a6625883bf111e 0x1fca558c61b00c5 0x2a344394ab3908e 0x12bc299869705d2)) (q (w 0x226a546c027004a 0x1a5a546ca8d1546 0x15342574a339466 0x2ade54e86c4956b) (w 0x211c3b64ab98a66 0x1f2e3e5868e9577 0x28ce01380251465 0x29ca55ec2e90d2d)))))) (q (q (q (q (q (w 0x2afe01380230ba2 0x8c34b82ed14e5 0x10a43624a73804e 0x2b0e16f86969583) (w 0x2b162a1863b0d99 0x20a563c5bf0d25 0xefc2da4ac9849e 0x2b3636f8a369597)) (q (w 0x130425f889b1116 0x1b22567c0d510ee 0x6e42db4ad18a76 0x2b561a282ba95a7) (w 0x162456bc62d0b55 0x2b6e2ff85a495b3 0x16a256ec5890b59 0x2b863168adf8b12))) (q (q (w 0x2ac2571c9cb0edd 0x18643414ab18c32 0xa40138a4695cb 0x2ba657186b295cf) (w 0x1d42575ca510fe1 0x18fc3624751906e 0x1a640cb8abe95db 0x16ba51ec2e3147a)) (q (w 0x200451e88771532 0x215c38186fb0e9a 0x14cc31686c510a2 0xeec257888f075a) (w 0x1b7444b8a350962 0x21cc1388a8c947b 0x33c0758a3d157a 0x1be43b68a32951b)))) (q (q (q (w 0x2a341558a730e9e 0x21cc51b887704e2 0x3ac0678a3d157a 0x1c043ab4a339106) (w 0x33c0758aa28e03 0x1c0c3fe8adc8eaf 0xaae1558a3d9536 0xd0c34789fd1475)) (q (w 0x1cac43986ef0f2e 0xaac43b80db14ca 0x4dc19b800110be 0x8ac1df888f075a) (w 0x12c422285550106 0x21840678883095e 0x1324445875710ce 0x220c0758a331136))) (q (q (w 0x9c41494001959e 0xaae2ff86ae81b7 0x2b9c44746ef9092 0x1e5e57586c48eaf) (w 0x2b4242fc3110601 0x1bdc38f4861866e 0x1c7e3f486f780de 0x298a3f4c31f053d)) (q (w 0xb9c5404a3385ce 0x29ce2138ac094c7 0x1e42540c5ff0d61 0x20543cc47919082) (w 0x1e6603783430e36 0x1fc2546c00110d5 0x214c3e64a999436 0x1f3e41b87ce8f9b))))) (q (q (q (q (w 0x1a62551ca511085 0x2a8c3574abf8586 0x2b3e16186969583 0x18b438188510d99) (w 0x20cc3474aef8fe2 0x224a579c6f915e3 0xce45684af58bea 0x1db6579876c95ef)) (q (w 0x2bce2a983bb0965 0x91e34182470cf1 0x1a3a57cc26d06e9 0x1bf63a986fd1072) (w 0x15f23a9c64d1415 0xcbc1504a0b8aa6 0x178426b868a95f7 0x20263818809104a))) (q (q (w 0x2bf609f814906f1 0x2bfe34f8537134d 0x188a580c41b0755 0x2c0e20f80630a4a) (w 0x2c160ad85250b01 0x2982583c2e10571 0x6e40f34a618666 0xc2c1be4b0985c2)) (q (w 0x1c0c42889d69617 0xeaa586c6b31086 0x1eca587c3930822 0x1d4c2da47b3907e) (w 0x29642cf4b118b82 0xf9c1f089de9627 0x137426d80f501f2 0x205a58ac1ed03e2)))) (q (q (q (w 0x1bc321871d0fce 0x2c5e4e687f4902f 0x2ec1484b198b3a 0x2c762fa86ae9637) (w 0x2c7e19b830b06f1 0x2382372c6e70dc9 0x23a2373c5c905ae 0x20d2590c1e70372)) (q (w 0x1c2402a49cd939a 0x2c8e2e485b48e13 0xfa2592c0b90521 0x2c9e2f485e30806) (w 0x1ba594c271055d 0xe744f549e993d2 0x210437446eb8dd6 0x27ae2f8859c8dd3))) (q (q (w 0x28bc3bd4b2b8b16 0x17d43584b2d855a 0x17dc1cf859c965f 0x6842d64b318b16) (w 0x2cd627f86ae9667 0x2cde152830b165d 0x16aa59cc3e709c5 0xb6c1be4b3b8c4e)) (q (w 0x2cfe31a85aa967b 0xce41bc832511d9 0xb7c14f4b41866e 0x272e4e587f49687) (w 0x1b125a2c1cb0cbd 0x1fd42cf4b478a76 0x18ac5a34b498df6 0x2d2e31a85a8968f))))))) (q (q (q (q (q (q (w 0x1c0c5a6c7f10b3d 0x162c2cf4b4f90a2 0x1be43f9859e96a3 0x2d3c3624b539066) (w 0x6fc2dc4b558c56 0x2d660df85bc96af 0x23c16182cf1641 0xbac34a4b218126)) (q (w 0x2d7617188e896b7 0x2d525afc6590cfd 0x1b125aac58b0be2 0x12ec46e4b618c56) (w 0x2d9647888f516c7 0xa4a5b3c4b711f9 0xeb41ea4b698306 0x291a5b6c39916d7))) (q (q (w 0x2dc61cc8b6f8306 0x209638188250d15 0x2dce2c481a50b55 0x23c45bac4c711b9) (w 0xa4c24685a096ef 0x2dee2e2869296f3 0x215c5bec8371001 0x2e0641b877a96ff)) (q (w 0x2e161568b8390ae 0x20042478b6d0b51 0x215c38186fb0f8e 0x237405d86c510a2) (w 0x1f1e3168095011e 0x1a2c2d58a69104d 0x16243e34a698342 0x172c48447c79202)))) (q (q (q (w 0x2dec55e88e50f8e 0x11ac5bb890d0d26 0x13bc2b7854d11f2 0x1f1e5b288f10a66) (w 0x16245b2c1a10b55 0xa4a5b6c5d111c2 0x1a3c4864b778176 0xefc2e283d8970f)) (q (w 0x16725c4c095011e 0x215c3624b8b8bde 0x14aa5c6c8010df6 0x1f1c02d805709ca) (w 0x2e3e0c18a188f8f 0x2e4605883990931 0x16a25c9c4c911b9 0x156a5cac6290b22))) (q (q (w 0x1d403885190a3e 0x1a944824b978f8e 0x13942ad4b9996c2 0x1a5c5cec56f1737) (w 0x2e7e03a807105c6 0x2e6e03a80711735 0x2144364833706f5 0x24415588430e06)) (q (w 0xc444764ba18126 0x214442286b31732 0x20c441987030df2 0xb0c16d88e50d1e) (w 0x2e8e54b88489733 0x2e645d04ba58d66 0x14cc2778b9b0ade 0x2e5c4888b9f121a))))) (q (q (q (q (w 0x2e6e4e6868e9733 0x189c2f78b9d0cfd 0x214442286c50d5e 0x20c441987030df2) (w 0x254049807500e2 0x2e5c488853309de 0x23f25cccb991212 0x24342b78b939726)) (q (w 0x2a8c362456f973e 0x2e1a5d3c6af1743 0x1aca5c3cb99173e 0xc2c3648b999546) (w 0x2441bd837d066e 0x2e1c161856f0126 0x2e5c488853309de 0x2e1e16788dc8adf))) (q (q (w 0x21445cfc8531035 0x1c45ce4ba98cba 0x2a40724b9d80ea 0x210a5d5c071114e) (w 0x18b43578b6d1436 0x2e2448489010bfe 0x2eb634988e90b96 0x238448085891665)) (q (w 0x17fc48485cd0b7e 0x1bec42188010d5e 0x1bee42888570e06 0x2cce34785ff1399) (w 0x1abc31385ef0cfd 0x1be442888450d8a 0x1a3c41888330e06 0x2422428c0950126)))) (q (q (q (w 0x2434428c8511666 0x14cc27782c3175a 0x2e742b78b971222 0x13bc5c38850975b) (w 0x23a45cb89110a66 0x24322b7cb9d0ade 0x2e745d6856f0d2e 0x1574287855e8adf)) (q (w 0x15bc3e3807500e2 0x1be442286ae8adf 0x1f1e26088dc8df3 0x1aba428c4bd11f9) (w 0x1c0e3fe87031086 0x23d25cbc3110d65 0x21243594b9d8f8e 0x2ba6574828e975b))) (q (q (w 0x23f45d7c4bf11b9 0x2ece25e88f49763 0x1fb25dac5f30d5d 0x2c8447047ed8fde) (w 0x1c640374b2185ae 0x2441748a248e33 0x17c45a84a258126 0x2ee64118820976f)) (q (w 0x24225ddc3370571 0x16145998bbd8dc2 0x244427780950122 0x15bc02b805b0a5a) (w 0x2f060d985b6977f 0x2efc5e1c6df1219 0x15c02d852d0b0a 0x2efe2b780950122)))))) (q (q (q (q (q (w 0x238448085c91611 0x23741d682d715c2 0x23d45c388e9095a 0x2004049808f0f8e) (w 0x17fc3578849106e 0x13bc5df86e11212 0x15c02d852d0b0a 0x24442b780950122)) (q (w 0x16c29685851786 0x15bc04a809100ae 0x2d02584c6b90f8f 0xdea5a0c0930122) (w 0x24419b8b4116ba 0x2b1c5af4b418126 0x254049807300ea 0x12b423888f496bb))) (q (q (w 0x2b842f183ad162a 0x211c40087d71016 0x2d8442b8855106e 0x162c452808510ce) (w 0x2402042c62b0be2 0x2d7448480850b8a 0x1aec34988ed120a 0x13bc29b86a10d3a)) (q (w 0x147c47e88f90ade 0x2412042cb090f8e 0x189c31a867f0c1e 0x23d2433c0950126) (w 0x16a41d684bd095a 0x1b1442b88371002 0x15bc29b886716bb 0x1f1c28f88fd11f2)))) (q (q (q (w 0x21448689010b12 0xe941e348679612 0x229c03a83d907b6 0x2142453c095011e) (w 0x21448687c70a3e 0x21444ea88f490a3 0x2eca428c56f10ce 0x18b45ae486793aa)) (q (w 0x14dc43389010b12 0x21448688511212 0x23e43e3851f11fa 0x1ae42c240858ade) (w 0x16c042852b0a5e 0x15bc04a809100ae 0x14ae19b86c6810b 0x23f235cc6a31209))) (q (q (w 0x1f1e042850f0992 0x23743e384c711e1 0x214658f86c68f8f 0x1dfa433c5ff0cb9) (w 0x1a9c476477f8f3e 0x189c56f48f98672 0x17fc3818ae09613 0x24241d689010e07)) (q (w 0xb8c34b86dd1712 0x24342b784ef095a 0x2c7e48888f50f8e 0x2d76484862b0d71) (w 0x1b1c17486fb0d31 0x1bee48883ad16ba 0x1bec5aec6dd1579 0x23a447c84ad11d2))))) (q (q (q (q (w 0x15bc47a8b1f09de 0x1bee04287c7121a 0x240447cc6dd158d 0x2c3431586351212) (w 0x1a9c48288ed0622 0x13bc37d88e50d46 0x24443e3890d010a 0x21237dcb1f11d2)) (q (w 0x1bee37d87c78d3e 0x14c2476c8370fe9 0x16c02b847d0dbe 0x2b045b04b1f8f8e) (w 0x244448485f30a76 0x2c7c478850f11fa 0x1f1c37d808509de 0x1b6c5d847c7920a))) (q (q (w 0x171437d86930f8e 0x197437c881c8f8f 0x1f1c35180848df3 0x1f2641b87c88f8f) (w 0x2c7e04a80910b09 0x20dc1cc87f50b39 0x1abc1d6884907aa 0x24242c485ff0e06)) (q (w 0x25404784ef0db6 0x1ae25afc7c71202 0x2d7c2c246b98c52 0x24402b805b0a62) (w 0x15e488856f012a 0x14c627782ab1221 0x2d7e04a808f16d5 0x1ffc42388450a61)))) (q (q (q (w 0x1f1c48085890b52 0x2d7c1cc8b188a63 0x24442c485ff0a62 0x1ae427787c71202) (w 0x14c604287c71202 0x1bec24f85cb114d 0x14c448480570f8e 0x1bec2898b6680af)) (q (w 0x21402b851911e2 0x14c64fc82ac80af 0x126a35cc273051d 0x167237dc02d0062) (w 0x2a662d487c79532 0xa3a5afc39307ed 0x20fc38a4a5994b2 0x16242c589b48e2b))) (q (q (w 0x60c52c8b8e96cf 0x1f1e3e385aa94b3 0x2dae139827112b5 0x2e1e01680310931) (w 0x27ea564c03f1591 0x2ec60d089fb8b22 0x2d6a5d9c8270d15 0x49c0654b5b8b9a)) (q (w 0xae25dfc2a3053e 0x18a5e2c36706ae 0x18a5e3c5230a4a 0xa3a5e4c5290a4e) (w 0x2ea44eb4bcb93fa 0xd042a486c89753 0x17c02e8620979b 0x9e419c8300979f)))))))) (q (q (q (q (q (q (q (w 0x2f4e34e898897a3 0x6e415c4bd5931e 0x16942c683a097af 0x20fc3d54bd98b3e) (w 0x1874030861e8f57 0x1ac4537881c8c3b 0x16242d5461f8cbe 0x17bc230867c97b7)) (q (w 0xc844c786b100c6 0xdcc36b830b0646 0x2f76478888106f6 0x2f7e37084650d01) (w 0x262a5f0c4711305 0xfcc1cb4be38bfe 0x26142a984ac87e7 0x20c00f84c90782))) (q (q (w 0x220407180e11236 0x246a5f2c8bb11e2 0x2f945f3c9810982 0xae40d881b515aa) (w 0x17fc3e34be585c2 0xe644c5898f0c5a 0x1a6c1e986dd0da6 0x12b421d85d10b12)) (q (w 0x384041801f0782 0x22ec478888101c6 0x174434d47c785c2 0x12fc4c286df17d3) (w 0x1f1c4c0891b17d7 0x261c0d881b5032e 0x1f1e17082b90372 0x26323fecb9f0ff9)))) (q (q (q (w 0xb8456a8be50f8e 0x2e7e2e886988f8f 0x12b25f2c6a1131d 0x2fbe3628bed8a66) (w 0x13244c24bf1875a 0x2fd64c586e117e7 0x1ac412b830b06e9 0xf525fbc5ff0cbe)) (q (w 0x215c5f74bf98832 0xb3c3478835106e 0x263448d87c712ba 0x262c3168ae1075a) (w 0x20e441188030b9e 0x257448d82cf0d1e 0x26225fdc98d0f8e 0x167c2f88bfd8d4a))) (q (q (w 0x2fca5ffc1e502ee 0x17fc4c78c018db2 0x65c5ff82570cbe 0x1fcc2c4862d15b2) (w 0x200c4108833108e 0xb3c34788391046 0x1fce3e3895d1236 0x1b125facbf51235)) (q (w 0x300e29b8bff8c6a 0x26345fd87f317e9 0x2f923f9c981173e 0x208c422882117ee) (w 0x1a3c4198839108e 0x1f1c4ae82cf0c5a 0x17bc3414be59236 0x263c03184610d62))))) (q (q (q (q (w 0xc2c19283230642 0x173c4238375108a 0x1a3c4c5883304da 0x2fa44c682cf17ca) (w 0x23c4440891b0fe6 0x1a623f9c7c712ba 0x15dc2564be58b92 0x17fc358830b06e6)) (q (w 0x2fd632d898f0dc6 0x26225fdc13f1621 0xdcc322830b165e 0x2fd44c58bfb17ba) (w 0x263c4198847108a 0x263416786a10d1e 0x25742e483bf17ca 0x1fcc4c3891b0f8e))) (q (q (w 0x2fd647888bb1302 0x12cc185857706e5 0x263c37185ff0d62 0x300448d44b38cb6) (w 0x2c440a184b497f7 0x2622588c3bf06e6 0xdac5978bdd0c8a 0x12cc4c58b110616)) (q (w 0x263c4198847108a 0x26341678bfb0d1e 0x23c448d8bf50d32 0xefc3e3895d1176) (w 0x26043f989870b92 0x16ec0ed83d88967 0x197c3338627089a 0x17241df898f0bfe)))) (q (q (q (w 0x2084350898b04ae 0xb3c34788391046 0x25745f2898d1236 0x26043f989870f8e) (w 0x20a0edc4b304da 0x12b40f28553036e 0x3940ae80190326 0xc7c1918321027e)) (q (w 0xefc2e4837506f6 0x2c4631385b48967 0x208c422882117ee 0x1a3c4198839108e) (w 0x246c35082cf131e 0x2204259826d1316 0x17243e3895d077e 0x23c445d87f3130e))) (q (q (w 0x26040ed8be9131a 0x1fcc4c383bf0962 0x2a8c35841db9302 0x1f1e27a86ae8967) (w 0x76a3f9c4c11319 0x76c48d87f317d6 0x1e8e42087a283b7 0x1c343d2c82f0f49)) (q (w 0xeca3f9c0550742 0x16242d4868b0716 0x200c4198847104e 0x1d92413c8391046) (w 0x279612e805513ca 0x1da41d087e70f4d 0x197c32e825d080a 0x1ba6374800a8f4f)))))) (q (q (q (q (q (w 0x9b42e78bdf17e5 0x2f76313862d1316 0x261c5f4c3bf1645 0x263448d862717ba) (w 0x1e9a5f5c1db05da 0x2fc456f47a78702 0x20dc401885717eb 0x1a3c41c88351046)) (q (w 0x2fde0ad83789007 0xb0c17688031319 0x200e4c08beb03b6 0x2fba5f9cbf31235) (w 0x200c4c383bf17d6 0x20d441b88571302 0xb0c176898d0d1e 0x263448d84c103b6))) (q (q (w 0x2ff20edc1db05da 0x171c34d48038c56 0x2d845518bb497d7 0x262429b84f517f7) (w 0x2ff635386a51306 0x1a6a600c2ed0d2d 0x10643404c058b9a 0x13d44c14c078cf6)) (q (w 0x302e2f986b09813 0x303642388451501 0x1c4602a87e70e21 0x1a3c607c2cf1235) (w 0x45c1484835906a 0x2e418c82909823 0x305629f86c89827 0x8f41564c178682)))) (q (q (q (w 0x140402a4c19847e 0x1ac43578319062e 0x307618c86b29837 0x182c02a4c1f8a06) (w 0x3086420870b0c12 0x18a38ac71500dd 0x160a611c6110c26 0x17ec02a4c2588c6)) (q (w 0x21043858c1b0bfa 0x307c31d806f0e2e 0x1c2e423880a8bfb 0x20dc3b747179066) (w 0x202e411880e8edf 0x167435882150f4d 0x17fc50c8ae1034e 0x1e9e3168ad90b12))) (q (q (w 0x1e9a407c2c713e1 0x1fd440088451042 0x216441b88471046 0x18b4363885710aa) (w 0x1b74369898b131e 0xcdc0e488ef10fe 0x261c0ed834512ba 0x1fd651788348f4f)) (q (w 0x20061a2895d066e 0x262c31687a7131a 0x246a410c98703b6 0x261441ac98d0992) (w 0x1e9e3d388210dc2 0x262c3698bfd131d 0x208636f89850dba 0xef42e48b110fe9))))) (q (q (q (q (w 0xd240418337131a 0x257445d88f1068e 0x20840ed87a7068a 0x2086203865c8f4f) (w 0x3002422c3bd1621 0x18b44004b118f4e 0x26344c3898b03b6 0x10f434148019622)) (q (w 0x10ec340443d8cf6 0x1e9c6024b118892 0x20d25fec8351002 0x301241acbfd05da) (w 0x56c1be4bfd85da 0x308c4c44c1b8646 0x220431386350cfe 0x303c4ae4c2791e2))) (q (q (w 0x30a60ed8345181f 0xcdc60d8c27153d 0xd24041845d04da 0x22ec47881db068e) (w 0x2f744c34c1b9852 0x309e2a9858497bb 0x1dec15780d51302 0x25241388bdd145e)) (q (w 0x306c1ad82e71236 0x11745fe898d1852 0x20c19b8835130a 0x22ec47883470692) (w 0x1e9c0ed834512ba 0x2faa3bdc801130e 0x1fd2400c77b0f4e 0xd144ae83371006)))) (q (q (q (w 0x16f23fac98d03b6 0x20043fa4803878a 0x11142c247f59316 0x21140ee85bd0872) (w 0x13244c28a9f0c4e 0xbb41ad898d1236 0x20c19b87f50586 0x22ec47883470692)) (q (w 0x1fd63bd87a703b6 0x170c34084390b69 0x1dec3fa826d0ea6 0xd1c1a480830f4e) (w 0x76e0ed88bb11e2 0x2d7a3a9c031161d 0xbc0c8477b8822 0x63e017818e8323))) (q (q (w 0xeaa0c9c02f0325 0xfc0e243ab8062 0x71e01f81c6838b 0x70a0cac02f0329) (w 0xf407341c3807e 0x39601e80e481cf 0x5723d3c0411409 0x824508415d8122)) (q (w 0x11e01d80468feb 0x332137c09304dd 0xb406540cd805a 0x32601680c88197) (w 0xf1a233c09508cd 0xc458043c78082 0x20d63698a249003 0x1152422c2e90fd1))))))) (q (q (q (q (q (q (w 0x8c0224455811a 0x114e0468452808b 0xeca1d0c0290741 0xdc0d643b38072) (w 0x6a601b81a8835b 0x61a0d5c0370355 0x22c12e4187804e 0x2fe01280be84bb)) (q (w 0x9820aac08902a9 0x22c12f42618116 0x36601a80d884bf 0x274a502c6d91609) (w 0x162454c49d3806e 0x1bb6376800a9423 0x2a378c6f10015 0x1bd400546f38de6))) (q (q (w 0x1bd638780548017 0x152386c70d00a9 0x1c6c03740558e26 0x1be38e806e8e1f) (w 0x5b2053c721014d 0x1d040b647138e76 0x1c7639e816c8e37 0x11ea0b6c73f02d9)) (q (w 0x1f1423d47218f86 0x1cee415868a88f7 0x1a2a39ec8290d15 0x208c0b6468b905a) (w 0x1cfe3f787d082db 0x1e323a0c7ef0fb5 0x1e7c38d478d8f3e 0x1e7e42987d48e37)))) (q (q (q (w 0x1e12389c8530e25 0x211c3eb4785908e 0x29e42380a68f87 0x2eca38ec8470e39) (w 0x20dc39e47c5908e 0x1d6641f87588e7b 0x1d0a392c8410e49 0x21043ad47439082)) (q (w 0x1ed642087b48eb7 0x1c1a3e8c8410fc1 0x20bc3934707905e 0x1cae417872a8e4f) (w 0x1bb23a2c82f0e89 0x20bc39046ed905e 0x1bc640a86f08e43 0x1c3a37ac8150de9))) (q (q (w 0x1f9c3dc470f902a 0x1bce3f386f28f73 0x2a037c7e700dd 0x1e7402a400b8f3a) (w 0xf601e801e80ab 0x7a03dc07b003d 0xfc00f403b8076 0x106020801e807f)) (q (w 0x7a03bc077003d 0x22bc00f407980f2 0x1f56464801e8f3b 0x7a3ebc8ab003d) (w 0x233400f47db9166 0x1f9e46a801e8fc3 0x7a3f7c8c5003d 0x22dc00f481591b2))))) (q (q (q (q (w 0x20a645d801e9047 0x7a415c8bf003d 0x4c041401f91a2 0x5600a80828027) (w 0x11200bc0170105 0x11a022c0870066 0xac01d40478056 0x20e438879c8077)) (q (w 0x1f5a3cec8910fa9 0x21d43ed47d590da 0x1f6e44a87e08faf 0x1fba3f0c89d0fcd) (w 0x228440a47e7911a 0x205643c88228fdf 0x20aa411c8811051 0x226400f4829910a))) (q (q (w 0x20ae0c08a18803f 0x20b64ba84f512e5 0x1aba417c5c50d31 0x88c0c7482d905a) (w 0x31441bc2a30542 0x21060c18a1e907f 0x211e020803f0b79 0x1ac2429c05f0201)) (q (w 0x17fc420887195c6 0x12fc49448958622 0x20fa44cc9b11336 0x132448e483f8032) (w 0x13d44a648a1897a 0x22ae3588311129e 0x38415d48af8556 0x20b445586ae9167)))) (q (q (q (w 0x264c2608920905b 0x3544b048a19142 0x17fc45748ab923e 0x25f444a8956915f) (w 0x228444c48b79282 0x22ee1d283d49133 0x39a45fc3a907a9 0x1dc2ae48c58296)) (q (w 0xce436448c980f6 0x17fc2fa89bc919b 0x23562c5859c91a3 0x2d9c46cc5f50b39) (w 0x28be31485e0944b 0x23344b48b6112cd 0x2a7e2c88b3e9533 0xfe2580c445078d))) (q (q (w 0x233448b43f98882 0x12c2587c919160b 0xe5a59fc041007a 0x26fa220c4450882) (w 0x6f42de4b5f965e 0x9341288174837b 0x2f760a1815c9767 0x244a5fec5f512cd)) (q (w 0x245a60dc2cf059a 0x306e60d892f05ae 0x30a6063832d0541 0x113e228844f13d1) (w 0x30ae21d844507b1 0x30b64d884f5134d 0x26c2617c2790559 0x14ec4c84aff95fe)))))) (q (q (q (q (q (w 0x15044c94c318a6e 0x24ba618cc31133e 0x2512619c92d0592 0x30ce61982cd05a6) (w 0x163c4e84c358d1e 0x30e639889ce986f 0x30da61dc0bb16d1 0x16244c34c378b1a)) (q (w 0x29a261fc7c5187b 0x1f1442a4c418b12 0x1624622c8cd1887 0x12ec25b8920988f) (w 0x264c262891c9893 0x1cac38c4c4b9892 0x260425f891a8e57 0x3ea626cc4b130a))) (q (q (w 0x12dc4ce4c399872 0x1f12627c98f1366 0x27c2714c5184e6 0xce434e896698a7) (w 0x315e34e892498ab 0x277a62cc69d1279 0x16fc4a84c5b81f2 0x1b145b0863512aa)) (q (w 0x315e2c58c5698bb 0x18d44d78ac71355 0x1f1442a86c516c2 0x9cc34e89ad0b16) (w 0x215c62b873c98bf 0x12fc1398a37160a 0x2452582c47118be 0x2c144a78c57897e)))) (q (q (q (w 0x25b462389ba960b 0x25641398a3716f6 0x1a52582c471160a 0xb8c4d08c478b7e) (w 0x2d844b08635134a 0x1ca262fc8cd0d8a 0x35418780bf0de2 0xabc35c82930332)) (q (w 0x258419c82c5055a 0x1cf42398475146e 0x317c42b876f1702 0x9cc34e89a30b16) (w 0x24dc4a689a90306 0x11f458288871182 0xb8c62389948de3 0x2d844af86351332))) (q (q (w 0x2fa582c8cd0d8a 0xc3c372872301d2 0xabc35c82930332 0x257c19c82c5055a) (w 0x1cf423c8477146e 0x2c1442b876f1702 0x9cc34e89970b16 0x22f44c8894b0306)) (q (w 0x1bc44ce89351106 0x26fa378c47d1862 0xb4c34747238d3a 0xcf419d89e89107) (w 0x17dc2fc830f160b 0x317e36486c50c76 0x167c4e785f713cd 0x318e25e899c98c3))))) (q (q (q (q (w 0x1bc662686f11131 0x26f2632c69d1369 0x21543624c678d3a 0x31ae19c82ae98d3) (w 0xb140d08b83185d 0x25b4636c8cd0672 0x2334520894498df 0x1f6458a82fe98e3)) (q (w 0x1ecc3844c738f0e 0x11dc07b89d098eb 0x68454f4c7788f2 0xc340bf828e98f3) (w 0x11240a5855a98f7 0x31f64ea8a351596 0x31fe0cf819b13a1 0x1bb40f8817902d9))) (q (q (w 0x31fc2d586390e32 0x16443e2847908ee 0x1f120b6c9f704e6 0x320e2cb8c8188ee) (w 0x2aec2d08b910525 0x1a3c4198b919566 0x321e2e08c7c990b 0x162c644c1831721)) (q (w 0xb4c139868f1066 0x32360ae83789917 0x60c2c582731721 0xb4434b8928991f) (w 0x322c64782c31923 0x324e12f81d6991f 0x325647f88c713d1 0x321e4e18c871371)))) (q (q (q (w 0x321c5bd8aad136d 0x323c42a86c50c6a 0x321e645818316aa 0x1ffc5a589d51341) (w 0x1a5c1d682c31722 0x269c2c58183095a 0x322c64385330a6e 0x317c35c4c8784e6)) (q (w 0x2acc55d8a510b3e 0xb4c34788331062 0x31ba62fc1830b16 0x2b1c34b89bb05c6) (w 0x2d544e28c5f138e 0x60c44f890f11ae 0x321e64386f098df 0x1b22645c4c91225))) (q (q (w 0x294c4664c8f867a 0xb8c4974c978d1e 0xeb425880cf18d6 0x215c5c08b7d0b52) (w 0x162c13986350d8a 0x2dec49d4c998586 0x322c4a086971932 0x1bc464389370a6e)) (q (w 0x321c62c8942990f 0x1b241718c549933 0x1a5c1618b9110aa 0x1c8c2c4818304e6) (w 0x326e51b896c98ab 0x31566368c55138e 0x31963918b7b18c9 0x271c64ecb7b1375))))))))) (q (q (q (q (q (q (q (q (w 0x268a632cc5518ca 0x14dc4d48c9f8d3a 0x204a632cc651943 0x2e42306c60d00aa) (w 0x327a409c1830b12 0x2e44277868509ba 0xa4c05887c3092e 0x328e0c182d31576)) (q (w 0x2e44277868509b9 0xa4c05887c3092e 0x102c4f34ca59576 0x2e3c57685a1139e) (w 0x26a2653c1830b12 0x1b241798ca3194a 0x2aec147883114a2 0xb4c139868f1066))) (q (q (w 0x32646328ca10306 0xefc4a84c65990e 0x30bc06781a10962 0x251413c8339055e) (w 0xb0c42b8b8105c6 0x14dc34b869318ba 0x321e23c86ec98bb 0x1bb264ccc830f8a)) (q (w 0x1a2414082fb1672 0xe8259cc7c31932 0x5ec2cf85a10bee 0x1c643d28b390012) (w 0x1b1419e833b0c76 0x20c45598a510d92 0x22c4439847d1066 0x245259cc58b11c6)))) (q (q (q (w 0x2ce43478c9985ae 0x14dc4968c5d12ae 0x2ce434e89529673 0x1bc46328959129a) (w 0x14cc06784ae9673 0x233419c82af18bb 0x1de442a82e312c6 0x24e40c1858b1722)) (q (w 0x26b2632c2c304e6 0x1a5c6328ca18d3a 0x26b42c58b9098cb 0xb4c34788330d3a) (w 0x60c1398c651362 0x2ce44d98939129e 0x2ec4894b398de2 0x24cc262891298cb))) (q (q (w 0x32a626189409947 0x262c63685bf130d 0x1a5c1718b5512ba 0x1f1423581830d26) (w 0x32ae42a82730b16 0x21543e2846b17a5 0x32be5bd8986995b 0x32bc05d8b7b1245)) (q (w 0x215c3b782730526 0x60c1398cad0b12 0x247a655ccab159e 0x11bc3724cad898a) (w 0x32b44c14caf88da 0x32b2655ccab195b 0x32ae6558cad8a6e 0x15ac1fe842507d5))))) (q (q (q (q (w 0x2c39b87bb02aa 0xe3c2c5858f0dd2 0x136c07a80f901ee 0x1cf41c7c4c509ba) (w 0x269c23584f10a6e 0x32ac4c6889b11a6 0x21543e1885704e6 0x25721fec85b0fda)) (q (w 0x2c3a655c8cd146e 0xbbc65584c5146e 0x32ae2628928961f 0x32b45878cb1931a) (w 0x1fb41c743fd87fa 0x215442d873d0f86 0x227c46b827310ae 0xe3e29b84f108d6))) (q (q (w 0x14dc1c788cd1935 0xff44c789a9138e 0x21fc62f8bd2871f 0x328c4c788b911de) (w 0x1a1424385a087fb 0xff2587c293090f 0x9cc63d43fd8986 0x260a63dc2d317a7)) (q (w 0xe3c1fe85370986 0x24821c7cb391946 0x2b3c13982930176 0x2dec4d543fd8306) (w 0xff43b588250b12 0x275a1fec93904e6 0x11ac1fe4cad8c56 0x2ce41c78985133e)))) (q (q (q (w 0x32ce32285b487fb 0x26bc65ac3bf0b82 0x1c241cf85a50c02 0x2dc4d589ad0dca) (w 0x163c2c4858b017a 0x1f1463d82930b1a 0x1a3c4198ab31576 0x222c46182730306)) (q (w 0x26c4169846b11f6 0x261449c899f07fa 0xe3e59c86f1071e 0xfaa1fec4c51229) (w 0xff44a446f18b1a 0xe3e59c838f129e 0x32721fec2391521 0x2ce63468c6f18aa))) (q (q (w 0x142e02a87e50a15 0x1f964a18b39131d 0x25b259cc2c51935 0x215c5c082e318d6) (w 0x18cc4e24c5584e6 0x1ba44dd89cf0b7e 0x16342c785890166 0x1de455d8b910526)) (q (w 0x25b419c89d7055e 0x9cc0c182e31256 0x2ce444f890f11ae 0x1a5c0678c550d2e) (w 0x14ec4ce8693095e 0x1f94299853f0a7a 0x1a7c4c789431672 0x2c424b47e5871e)))))) (q (q (q (q (q (w 0x2e463b782911673 0x1ae262ac1830b49 0x3182637c1830eda 0x178a630c58b0c7a) (w 0x32de2c58c9b8bee 0x32e630084510cb9 0x317c65dc6a31381 0x271c44f890f11ae)) (q (w 0xc1404c80fc98bf 0x32f6398875b03ea 0x26ea62fcc5f1285 0x1ec44138cbf93aa) (w 0x235c363833b0dee 0x26744188a51121e 0x209c6308cba904f 0x9cc0c18c6f061e))) (q (q (w 0x2acc44f890f11ae 0x1a3c4198abb18f6 0x14cc4a189c705a6 0x209e29d853d0a7e) (w 0x3306148810b0601 0xfa413c82718bd 0xde262fc0170026 0x1a7c41341438286)) (q (w 0xa423f2c38f0fca 0x209e139830f017a 0x244a661c4690e79 0x165c39e4cc581aa) (w 0x9642274cc788da 0x245a664c65f0cba 0x13144364ccb85c6 0x331e66381f4999b)))) (q (q (q (w 0xabc60c872b01b1 0xe1e1c387c481b3 0x8ce119823d039d 0x26fa395c1ad039d) (w 0x22c0eb4ccf8b16 0xdc0e94cd1810e 0x20945a64cd38066 0xa4c2c58a7699ab)) (q (w 0x336634f838e99af 0x21541578c5d0d91 0x5cc1004cdb8ef2 0x11b423786e899bb) (w 0x3386262892a99bf 0x26b23f2c7e519b2 0x26b266cc9af0c56 0x2e4442b4ce38c6a))) (q (q (w 0x1f9434f89b29723 0x163c50947e5871e 0x168413f86ea9427 0x16f2375ca13104a) (w 0x1ed44e74ce5877e 0x33a62e08aca99cf 0x2512675c4870dd5 0x162c4a94ced946e)) (q (w 0x33c634f895899df 0x24a21c7c38f0fca 0xa4405d87e58986 0x21243b782730622) (w 0x24a2679c4ff172e 0x33de1698cf585a2 0x7d41824cf399e6 0x1cbc3ac859701fa))))) (q (q (q (q (w 0x1c2438686ed104a 0x10340bc80b7090a 0x31ec35c88270522 0x2aec3c28b970d62) (w 0xc44419883114de 0xb4c34782d304e6 0x230c44588fb1362 0xcec19e84cd19e6)) (q (w 0x33cc654893899e7 0x33ce3b788409953 0x33ee5cb8cf99092 0x2b6c4934cfd89fe) (w 0x1a6c14a85cb091a 0x23b413983110306 0x13fc5cb88490ede 0x2b6e67e82d10586))) (q (q (w 0xce456d8a37125d 0x33f64fb873a95b7 0x32a456d8a3712c5 0x3f256dc38f0672) (w 0x9cc4138291016e 0x32ae2618caa9953 0x60c67fc0bd0529 0x340e2ef81f49a03)) (q (w 0x60c14a80b719d5 0x236c454886b139e 0x23b442182730622 0x33ae11c88490ede) (w 0x1a6c31685cb127d 0x32a41df82c31276 0x24d43878735095a 0x131467588df115a)))) (q (q (q (w 0x14cc29f853d1956 0x1b1c3648ad10472 0x1e0c528830105fe 0x2e5c42488430ede) (w 0x1334139831109fe 0x34161698c6e99d7 0x1dbc3c18ca90601 0x341e13988491086)) (q (w 0x2f4c1078a3f0ed5 0x14142838709147f 0x1cd46838b970d62 0x9cc188870f0e2a) (w 0x32a439787089a0f 0x2f4c5cb83010a0a 0x1dbc5378785104e 0x2a4c654c85710aa))) (q (q (w 0x341e13983111a0e 0x3f4684c0b70529 0x177c0fa804f02fe 0x1e0c18082ff02d6) (w 0x2124421876f0e7a 0x182c3844d0b84e6 0x343e16889209a1b 0x222c46184cd1a0e)) (q (w 0x1e1a683c93911f6 0x8e417f8d1199e6 0x1b1a689c2730622 0x9cc1888d131952) (w 0x341c68788fb1116 0xc02654c939099a 0x9cc18881351a22 0x344667988569a0f))))))) (q (q (q (q (q (q (w 0x343c6838d158d92 0x2b6c67589391952 0x29e40e74adb871e 0x2f4c10981ad0ee2) (w 0x1bd40048aed02fe 0x1cd43a487210e1e 0xcf405280fd0e66 0x11ea052c33b0672)) (q (w 0x7d4109c0070012 0x83c38886f50ec2 0x1b142fe80a5060a 0xcec19e82730ac6) (w 0x140418886b1183e 0x29642b8787172e 0x3f223dc60b13cd 0xa4437a80990e6a))) (q (q (w 0x1caa654c27317a6 0x3f412f80070306 0x273c39a8aed0c62 0x279c37a87470eca) (w 0x32a43b88a790c16 0xcec19c833d0622 0x29dc420472b8d8a 0x1c443b081f502d6)) (q (w 0x17f43958305041e 0x9cc05285630d8a 0x307c19d833d099a 0x2e5c28083110d62) (w 0x226a052c8570f0e 0x31bc469472b98de 0x296188872b014a 0x1c143b280451925)))) (q (q (q (w 0x182c3b889e714f2 0x12f445b81831082 0x1ac460f833b05de 0x1cae5cb85010622) (w 0x29439584bd1135 0x7d42fe86c4814b 0xc144e787610a7a 0x32a40bc89e70e22)) (q (w 0x9cc18886b917a6 0x140460f833b067a 0x17f642b8787172e 0x273c5768ce91371) (w 0x22dc30589c313ce 0x158c44c86c50c4e 0xbbc28086b10992 0x2e5c60f833b067a))) (q (q (w 0x1cae05288570622 0x29439584c911a5 0x242a052c0a5152a 0x292395c31118de) (w 0xc12052c72b19e6 0x27404c873d0bbe 0x273c3948cbd017e 0x33e4052472b8e1e)) (q (w 0x2c424b88b8814b 0x9cc51c82910bfa 0x21245cb84ef0622 0x1ac460f847a8bfb) (w 0x273c5cb85010622 0x7d223dc33b067a 0x165c2f045db8bb6 0x279c65e83df0bf6))))) (q (q (q (q (w 0x1b0c38c89cf0dda 0xcf413983110a7a 0x2b1c4b243df8676 0x2bb43188a3712d2) (w 0x22a4362847b88f6 0x11ea2fdc86b0672 0x3ca23dc6c50672 0x601280230002)) (q (w 0xcc45c8b3901e5 0x17ec000847b006a 0x13bc2b185690e5a 0x215c2fe8b970ee6) (w 0x29467984cd1092 0x451b88e68003 0xa52000c339014a 0x18d44dc402382fe))) (q (q (w 0x15a6135868288f7 0x1cac3948007017d 0x60c14a45fb8e1e 0x60c59c82948bfb) (w 0x22de16989288e57 0xe3c56d8cf70001 0xe3c00082c30d2e 0x28dc4a0400195b6)) (q (w 0x44978c8b152b 0x9cc51f40018672 0x1e146548300947f 0x1b1c42b88550ede) (w 0x28fc4f389cf1a26 0xc445cb86b10a02 0x2ce629e853f04e6 0xbfc36380b307f9)))) (q (q (q (w 0x1e0c52882910602 0x2ce442488430ede 0x14f429f82730622 0x307c5718c129927) (w 0x1b2448d8c9319d7 0x21fc26682731a22 0x3302683c8b911de 0x2124421876f0f06)) (q (w 0xb4448d4cc1983e 0x2e5a683cd071a23 0x345668a8d178ac6 0x1464984c91215) (w 0x7d42ef873d0e42 0x1cd4393875f017e 0x8e429f80fd0e66 0x1b1c36481790132))) (q (q (w 0xa4418082ff15a2 0x294451c86b917a6 0x2124421876f0f06 0x133413983111a2a) (w 0x9cc1888cc0800b 0x345c5c886c88bbf 0x9cc1888b9709de 0x1f82390cd0719f2)) (q (w 0xb4c6484733802a 0xff2390c7210586 0xc0417f86c70132 0x1dbc3c18a510522) (w 0x14f468b88491086 0x237c13983110a7e 0x7d21fec5df115a 0x3f4597875f80d6)))))) (q (q (q (q (q (w 0x1c4437a87610e6a 0x82c0b180990a02 0xa445cb830105fe 0x1dbc53787850d72) (w 0xff4364885710aa 0x237c13983110bbe 0x1a5c4a043fd90de 0x324616a89129723)) (q (w 0xff41618b919722 0x13341c780010e42 0xc44637400195b6 0x142437a87e287fb) (w 0xff451b89b08e43 0x343c660c33912c6 0xa443b787869a0f 0x43c08b83011a2b))) (q (q (w 0x1ac42068a3f0e42 0x345e1398311172e 0x26468981351521 0x1b1c3648a930216) (w 0x1e0c52882910602 0x345c42488430ede 0x222c46182730622 0x24e46838d0f11f6)) (q (w 0x2b6c266838f0002 0x2a460998ca88003 0x2b6e098809f01f9 0x2a683cc6f1319) (w 0xfac3dd80551146 0x346627a8cfa9a27 0x2e5c68dcaa30d91 0x269a68ec4f50a6e)))) (q (q (q (w 0x258268ccd1907fa 0x213c5cb84f5146e 0xce468c88410eea 0x213c59c86c89a33) (w 0x21043b5877514a2 0x347444388c111ee 0x41c78d190bbe 0xc0426886c89673)) (q (w 0x20cc418878514a2 0x1b242688b969a33 0x1e0c528884f0602 0x3304420876b0eea) (w 0xe3c1888b39133e 0x24e259cc00104e6 0xce44978a951916 0x2ce449c89371a3a))) (q (q (w 0x3022000c001071e 0x33dc0004a9589fe 0x2e4400082c30d2e 0x279a000c0010586) (w 0x251259cc9cf0c12 0x1a8c4a94b91985e 0x22c44398b390c7a 0x253c29e853f11c6)) (q (w 0x5c00a87d69673 0x2ce2604c8e50026 0x1acc3578313062a 0x10bc61b873c9673) (w 0x137426d80f905f6 0x30de42488430f3e 0x276e0d089db0d1d 0xc4c660c60b0d61))))) (q (q (q (q (w 0x253c26489149a3f 0x4691c9571a43 0x2ce44eb8cec9a4b 0x16fc57689509673) (w 0xaac4f38955139e 0x31c419e833b0c12 0xc4c18a8b390d92 0x22c443986b30d5e)) (q (w 0x9e46354b3991c6 0xb0c171894518d7 0x252c2578697019e 0x20aa638c5330a76) (w 0x23346764d278c16 0x21245c08c7119db 0x33b259cc94f1672 0x34944a78b390ac6))) (q (q (w 0x255259cc001071e 0x6844a88ac70556 0xb8c4a28339185e 0x31c653786970586) (w 0x34a619e833b139d 0xc4c358820f05fd 0x18ec1f185e09a57 0x273c35681f50b2e)) (q (w 0x67418083070dca 0x34c0688adb0332 0x245416582af185e 0x279c384872f0eb2) (w 0x251413c83391a56 0x31c42808503146e 0x2e0453787850e16 0x349459c885710aa)))) (q (q (q (w 0x21cc4a7892d099a 0x41c788e31162 0x253429b8cec833b 0x2e0463843e3929e) (w 0x348c1f1885710aa 0x253c0ce894d09ea 0x61c78001125a 0x67649586d7124d)) (q (w 0x246a1c7c0b116d1 0xc3c59243e38fca 0x13244c647e584e6 0x5e41494b25898a) (w 0xf8e59283e29673 0x3042592c1f5060d 0x30ec4904c71861e 0xb4c34788331576))) (q (q (w 0xf8c49c89b1130a 0x60c63043e384e6 0x31c61398c7098c3 0x247a1c7c38f092d) (w 0x1a7c49b4ced8d3e 0x24ac29b8cec9a47 0x2aec66d4ced8992 0x34b657f89c69a4b)) (q (w 0x2ac0644ced99da 0x6ec15c4d2f823a 0x554279856a9a63 0x74a699c44f13ce) (w 0x34d601980370306 0x1ce269bc1c10b79 0x67269cc1550e1e 0xe3a0cec0010992)))))))) (q (q (q (q (q (q (q (w 0x2aec69dc2730a32 0x34f6169868f1066 0x1c3c39c8d33123d 0x236c19d833d1a52) (w 0x34f44548d05061e 0x2aec3f68a3b18f6 0x18c434788331076 0x1b1416984c9033a)) (q (w 0x6761f18ced0d92 0x1b5c49f8b6118b1 0x6766768001033a 0x24aa1f1c63b18c1) (w 0x6760ce87398992 0x1c8a51dc3eb09c5 0x271c36b89c316c2 0x6760008ced033a))) (q (q (w 0x316626e840109c5 0x3282630c0f509b9 0x436b89af16c2 0x20e40b68ca099db) (w 0x27544d5868f1066 0xb4c47d888b1186 0x267c2a285431362 0x1a7c61885330d3e)) (q (w 0x6744d9893919da 0x67619c89f082db 0x124a285c40d0a15 0x271a5b8c9b916e2) (w 0x220c4894ca19106 0x5b442b8aa50992 0x60c5aa89be99db 0x13dc6304b558d3a)))) (q (q (q (w 0x25045aa89c298c3 0x33b44e380010dae 0x2d546768d2c96ab 0x24e444189b096ab) (w 0x5b442b8aa516aa 0x11f4052800482db 0x1623e80a50bbe 0x29664583fd02d9)) (q (w 0xff616a82d31225 0x341449c40a5814a 0x2960b68311014a 0x25040028c2d19f5) (w 0x164d88cb11362 0x122efc2730e55 0x2944a0816d19ea 0x263465589b0800b))) (q (q (w 0xb8c369896c814b 0x27145b08cba82db 0xfda395c6dd0da6 0x17c35183f7887e) (w 0x34bc064839109da 0x126221fc4970926 0x146c0648b558796 0x10fe34c80e1087e)) (q (w 0x2674616c4af095a 0x14ec369816d12da 0xce43958c8b8a66 0x18b441789ba8e57) (w 0xdcc18582909957 0x142c2b5814f01da 0x32ac3328cc904ae 0xcdc23e87e5089e))))) (q (q (q (q (w 0x9cc51c833b067a 0x24ac48788d717a6 0x5b44e28c8b099a 0x1dbc19c8d3b0dba) (w 0x1fb442c8bb910ae 0x4002872b10b6 0x9cc186802281db 0xb4434f892a8047)) (q (w 0x18b465f40ed81da 0x53c36e89c4829f 0x267436485330d8e 0x204c4dd414f95a2) (w 0xb8c227c2d1105e 0x267451a89ba8a17 0x33c06a81a10e57 0x142c4b682af055a))) (q (q (w 0x2e04495827305a2 0x1a7c0a7885710aa 0x3b6002800101da 0x120a7c43908cd) (w 0x279a285c0010da6 0x204e16887e517a6 0x2334362816d1955 0x2b4636e89c50a6e)) (q (w 0x1caa0b6c16d089d 0xabc63680cf01aa 0xb44139816d0672 0x2b4442b88551702) (w 0x14000892b0a6e 0x3b6076850b1352 0xeca0b6c27316d1 0x37415d444f8f5a)))) (q (q (q (w 0x171456540dd98be 0x1b4c670898e8a17 0x3b6002800101da 0x400286d31285) (w 0x308469440ed81da 0x241c4db8aed14b2 0x233c1888273112e 0x1cae171882f112a)) (q (w 0x9cc1688ceb12d2 0xb4444a88cd0d92 0x1407680010dba 0x2da6277849695a3) (w 0x29bc1488b970162 0x2b4442b88550ede 0x3b4188827305a2 0x1ac42808d0c95a3))) (q (q (w 0x30861888b97183e 0x14c028858f1979 0x1e0c5ec859f052a 0x212442188ed0ede) (w 0x1e8c0c185ff1842 0x223c47f8d290e2a 0x11f41888273105e 0x18b4266833b067a)) (q (w 0x1b245b086c50c62 0x233466586dd124e 0x2a061888a8080a3 0x21ac058802313cd) (w 0x30862778501092e 0x322e182817903e9 0x9cc0888109052a 0x22a40284109809e)))))) (q (q (q (q (q (w 0x2e5c27785de80a3 0x215c42a876f14de 0x3b41888ad100a2 0x1caa028c0050002) (w 0xce4421896914a2 0x269427a8d1d172e 0x44613982d119d6 0x177e42a8a6f115d)) (q (w 0x1b7416888950221 0x44436e89268223 0x400280ed00a2 0x221c47b8b048e57) (w 0x20b428084f50c0e 0x20b61778b97183e 0x15aa457c4f5123d 0x136a568c08d0112))) (q (q (w 0x132c238873d0de2 0x34e2228c56b08a2 0x1d6c3da84510212 0x4263878d290fa6) (w 0x1fb4457891f15a2 0x21343b787830f3e 0x9cc41688491086 0x44423e83110d1a)) (q (w 0x1407680510002 0x1b2419d833d16c2 0x22a439586c50c62 0x1407680510222) (w 0x14439585df0002 0xb8c21f405181da 0x12b4257833912d2 0x225c48389991926)))) (q (q (q (w 0x14ec29b8533119e 0x44613982d119d6 0x10fe059817907bd 0x181c3b88bb90cc5) (w 0x2c14409845184b6 0xb4444a44cb9a52 0x44636e81110bbf 0x34a458284511841)) (q (w 0x140446d86c30a7a 0x114643585650a06 0x1bc601280270529 0x1cae12d86070cbd) (w 0x20bc1d687031245 0x14ec299891d095a 0x332c49388a908a2 0x8c0fa44518672))) (q (q (w 0xa523e9c0070132 0x13c08581f502f2 0x1d8439a87d301fa 0x18cc315806f0e1e) (w 0x294418082ff0d8e 0x2124421876f0f06 0x236c4548563172e 0x14fc29b831104e6)) (q (w 0x44422889270a7a 0x181466441118dba 0x1dbc5dc881317a6 0x20b469488491096) (w 0xb446758c930d86 0x221c29e853f04e6 0x247c29b88f71182 0x14429b8111134a))))) (q (q (q (q (w 0x1407680010dba 0xb442778cfa80a3 0x287c5488c8a8223 0x215c42a876f0f0a) (w 0x1c4431887610d8a 0x262c2f98607160a 0x13d443f88ef1172 0x2e5c358850109fe)) (q (w 0xb44675833b0622 0x11461688cf904e6 0x2e5c35884ff17c5 0x262a416c3110fa7) (w 0x140427f8b050c62 0x23bc27f8ad0915f 0x22be28188ae9523 0x34a40aa84290ad5))) (q (q (w 0x120439e8a130e6e 0xcf40c18295016e 0x9cc188876f0de2 0x22bc48d8d010d8a) (w 0xc44424876f0de2 0x210c52886c504e6 0x20b442687ed1522 0x1cde27f891a82ab)) (q (w 0x742457c631124d 0x18b412d81eb035a 0x3f40228455060a 0x1f0438387490ad6) (w 0x1bdc38c8d390e62 0x246c05b88af1a52 0x14c0bf80230e6e 0xc441398155009e)))) (q (q (q (w 0x1d4419d8339067a 0x1b143c188490ede 0x1fb4548884314a2 0x3152011c82d109a) (w 0x17fc0c18295091a 0x23b401188b9119e 0x9cc18888490ede 0x18c40844023905a)) (q (w 0xcf4139898b16c2 0x13e362876f0676 0x1a34027846b186d 0x1e7c3c1833b067a) (w 0x1dbc378884d0fda 0x294436282731092 0x142c45e404f9086 0x2b8423588c70952))) (q (q (w 0xe401a88b9119e 0x2a4401184f5009e 0x29443f686c50c4e 0x210c42687cf16fa) (w 0xc44228882d1092 0x21fc265898a8047 0x14f428084ff0aca 0x9cc1688ceb0d86)) (q (w 0xa445e9843e809f 0x202c3c186f1143e 0x212442588430ede 0x14dc188804f172e) (w 0x13e13982d119d6 0xa42084c4c511dd 0x2ec5cb815595c6 0x42402788b909fe))))))) (q (q (q (q (q (w 0x13e188827305a2 0xf7c0b584810e79 0x1dbc378884b1016 0x2dc07e83051092) (w 0x14f469487310a6e 0x1e0c188833d017a 0x5fe1398b971086 0x181c12d85670cc5)) (q (w 0x2ee436185fd02fe 0x2e5c424876f1096 0x22a449382730622 0x13c39b891b11b6) (w 0x2c6a011c6dd0046 0x1d843af404f85a2 0x14042f987111952 0xc0417f898b02f2))) (q (q (w 0x287c5e98b970d62 0x29bc3c286f1009e 0xc4442b88550ede 0xb44084827319d6) (w 0x21fc45c8c9282ff 0x4241398ceb1a3a 0x2b8c5cb410985a2 0x42427f804f03d7)) (q (w 0xc44139817f0d92 0x29bc3e941099a3a 0x5fe18886c910aa 0x33fa1efc1091235) (w 0x11bc66f80fd02f2 0x273c3b087351a16 0x1dbc378806f0e1e 0xbfc11c83011092)))) (q (q (q (w 0x236c13988430f06 0x210c52886c71152 0x14f41ef84ff172e 0xc44084817f0a7e) (w 0x14401186dd1a3a 0x8e07680050002 0x2d84028c6a31279 0x303442a4109927e)) (q (w 0x13d449b810902ff 0x20bc49d4109927e 0x210c52886c50c5a 0xb8c1888109172e) (w 0x42649f8339125e 0x14ec49b8c2d1269 0x3b408485330a6e 0x1b7419c892f05c6))) (q (q (w 0x42601180050002 0x1421efc31102fd 0x24dc1ef86c70c56 0x1b7449f40519a3a) (w 0x14000810900a2 0x8c651802301da 0x60c6848a128047 0x24e42ef892080a3)) (q (w 0x8c36989af1366 0x1b22011c001000a 0x42618880ed82fe 0x125c18080b11a29) (w 0x5fe13984ef09a2 0x8a21fc16b0bb5 0x1600080050dba 0x3412011c0b10935))))) (q (q (q (q (w 0x1fb42b544518622 0x279c0c08bd88903 0x13244a744cb8f46 0x1448a800512ae) (w 0x16540cd85aa8a17 0x215c5be8ae08acf 0x1b4c28545db8d8e 0x177e002800112b2)) (q (w 0xee41de80dd007d 0x16dc2da81bf0382 0x189c31689510b8a 0x332206ec8e510ea) (w 0x1cac15585030bfe 0x215442c8a6f1772 0x251417180dd0d8a 0x21cc19b833d0672))) (q (q (w 0x2e4206ec8e31162 0x20bc155c2c305c6 0x25442e285b7032e 0x28622fec6270c5a) (w 0x1c1e56c85ff168a 0xb8c417872b92a2 0x21645dc8b7d11da 0x1b2442b8b810bfa)) (q (w 0x28844a5473781ba 0xabc48a819701aa 0x9e441782c30556 0x17f439b89450e56) (w 0x23b45c08b7d1772 0x374364885710b2 0xaae30386b081bb 0x3744aa45fd8626)))) (q (q (q (w 0x24b44a785df0a16 0x34c43eb40dd800a 0xb8c07180e11812 0x176c19b8339128a) (w 0xeec1db89510c5a 0x12b425783ad077e 0x177e18a86b28bb7 0x176c4a546078a06)) (q (w 0x255406e85330a76 0x3762858005129e 0x3722edc5bf0d31 0x6000850b0dba) (w 0xa4c2cf80b31425 0x204c06ec1830c02 0x243c46b82730a17 0x2aec55982d3113e))) (w 0x34a4419872b9256 0x271416986310d1e 0x1b6446b890f138e 0x7378d8a)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,123157383282747),(2,1008905283852263477),(5,15089733908562725355524),(9,927837191354343568),(10,927837191689978000),(11,927848737300267152),(15,1080970574069645424),(17,120960574849045),(29,106663500726409),(30,873787398286360708),(31,873790147803627652),(32,896322989347455108),(34,17716936713),(35,11275468937),(39,93090424327064095132295193),(40,65304572520229736636910210005596160004),(42,15089778950057228369924),(43,16711917713),(55,14942214005766452543494),(59,873787398823231620),(60,873794545850138756),(61,932351786366419076),(65,873790697559441448),(66,14832844945),(82,136354475966584),(83,126033542186047456325828627),(95,10182981046451145187346),(100,98966516703378),(101,116558702747794),(102,954862087519248530),(108,28317832031714857941190544562782150670487830790150),(109,11363446581224343371796),(110,4382581044779332804347907198574105213205004292),(114,100066162565266),(115,117658348609682),(118,563012082137022524),(132,4612194976866488508469),(136,8154023862972193251353),(161,9445737372922416595103),(167,1080987069898653895),(170,14056689230934203318292),(174,123156108132508),(182,11363460092572981338132),(191,4320388482296152915270705013522485),(195,10773132750418941878306),(199,94569275629730),(200,98967322140834),(201,98967590576290),(202,98967590600869),(206,93694961019345754533543961),(212,10846928735012546469922),(213,10847144907794660253730),(214,10847144912193109418018),(222,1071983718196175011),(225,819750800968704162),(226,1035923583082487970),(227,1035927981531652258),(237,116560783286356),(245,1391681010508718133),(265,14757800630218742456355),(281,10920972421984172711972),(291,9445818463007429755055),(302,1369121227842879528),(303,1369155862660497452),(304,1369155862660481064),(311,1080961229026328744),(341,1711436585461317677),(451,1878046129221296178),(455,93095405637016389167759401),(464,1459212463857246274),(469,116561924366530),(473,1468220762757849154),(483,1035945575865442498),(495,1724947384343420981),(497,484580535704206950214171750875642680360964),(505,1058459725174702275),(507,1053954476615459010),(508,1053964922982588610),(510,92367097372725),(542,9445818463007429746864),(543,10994750414719189090347),(544,122609439637699),(551,1765458338164301890),(552,563016477834649641),(553,1513262256791076940),(554,1513271052884099148),(563,1080987069898670284),(573,1117019159479050347),(576,15827743316089871400992),(579,1603328202158407701),(601,210564866211900),(613,7971868420187174192262482401296388),(645,35902103918832293968134682904989002275525543116804),(661,25637150830),(664,13245041498890372005926),(691,1612349146650714147),(692,9445818463007429755053),(695,14967087249),(749,136905372786872),(751,1711436584052023325),(765,173205123418111601092545529812324290759693258857489891861448491014),(766,1711436585461309485),(771,1711436584387567645),(774,2515296122368746694291070814126084),(778,9335119983611806351492),(779,237708971168674583382570696710),(782,138554573168874),(783,4612194985665668546608),(837,237501088940082),(860,11363464597822077575204),(882,14351864145614343290884),(883,8597223149585287290905),(884,14499438098204019703812),(885,68629367150809517715524977613665779716),(886,14647012050793696116740),(887,230905831366748),(888,1387141674136125445),(889,14942159955973048942596),(890,14794631044877875544068),(891,15089787958356128956422),(892,4612194985665668808784),(893,14765695109),(894,19932323896),(895,3514709),(896,3547433),(897,563012082741248070),(899,911232080909540184201303482409),(900,14315015698961427202052),(901,3416427),(902,14610163604140780027908),(903,14794640053176776130566),(904,14942204997467551956996),(905,124825206662251983023669283),(906,14351918195407746891782),(907,3088747),(908,14610172612439680614406),(909,130869835760325128897200163),(910,126034132481866612198375459),(911,12949965645805820968966),(912,1947341606001797778061369811271684),(913,139104864895082),(914,3219733),(915,3252501),(917,8458737901760526848931673751855145),(918,3514649),(919,3186971),(920,3219739),(921,614080526323379183558149144696),(923,519994163135190423525577251854597826715689),(924,138546787590241),(925,233103042428978),(926,231453774987314),(927,3514711),(928,3514715),(929,3219749),(930,3252517),(932,3252519),(936,3449129),(937,14228742341),(939,23892639749),(940,3186987),(941,3219755),(950,20737630264),(951,3449141),(954,3547445),(955,3383607),(957,128656686538949),(959,3547447),(961,3383611),(962,3416379),(966,3547451),(968,3219773),(971,23958765662),(972,193137688850243785514731831302),(974,1035934577795940454),(975,3383643),(977,3219781),(978,3252549),(979,1076469725167599760),(981,3187015),(983,3252551),(985,3187019),(986,3219787),(988,3318091),(993,3416411),(994,229254751731762),(995,1711436585126076507),(996,3449173),(997,4464364296557258113044),(998,3383639),(1000,3219805),(1002,106663500726296),(1003,873797294629208116),(1005,1053948976305422442),(1008,1116999371088609400),(1010,11363460092572981239833),(1011,1008912980031717472),(1012,102816686710948),(1014,3514721),(1015,1135013769598091388),(1017,207996898736464508075831853060),(1018,1342104578082299938),(1019,3481957),(1022,3023207),(1024,121510263562434),(1025,1071983719337287846),(1028,1022571721894742168332818669618),(1029,3481963),(1031,93694961032856003525623833),(1034,873798394140835894),(1035,2271904730338006148787891343589382),(1040,13577312605488510902349),(1041,954869784503271508),(1042,227055728476210),(1043,11363577187812761837597),(1044,963876983758012502),(1045,1603340847884378153),(1047,16711999672),(1050,139104932503697),(1051,828761848514101396),(1055,959367887847751827),(1056,11363757331797856657449),(1058,136901748498596),(1059,8781690617263169880196),(1064,14094465490586465845309),(1065,923340188796805266),(1071,94905288805022433649508378),(1072,210019539492951),(1075,1657393389933281360),(1080,169882935984188),(1089,206716306628649),(1098,4612194957624632320041),(1100,16644833494),(1104,15034138745),(1107,1044961571750191249),(1109,981884780365406231),(1113,968378385838825619),(1115,1116924047226380312),(1117,959381083128357000),(1119,959381083598143624),(1122,122609909031058),(1124,67708074110153092001579140),(1126,210013029621815),(1128,131957099831405),(1130,195720318378052),(1132,1603350194002083908),(1142,3449189),(1148,16712081639),(1252,136354475983060),(1253,3121509),(1254,207266331328604),(1255,14462598659850004201478),(1256,1582191371073917402547305542893572),(1257,2089281327771555914135819929124868),(1258,15503966423),(1259,210014103363639),(1260,2761035),(1261,36573806351875683616440361),(1262,12629004730223369785420599748915675140),(1263,1541626551262151142884897198227460),(1264,963143042672901591944499609604),(1265,13208377722364716924966),(1266,188181697009966716149051817988),(1267,14499483139698522718212),(1268,1582216129875072045039775274549252),(1269,1603343596932317252),(1270,1117015867790098630),(1271,93695551328666912121307177),(1272,93694961032856553415655449),(1273,207265190395972),(1274,11363865416539444756516),(1275,3481959),(1276,2941239),(1277,272379151208766884959312298022),(1278,3088693),(1279,3088741),(1280,195726290993188),(1281,1630363545428901930),(1282,139103322226845),(1283,3383659),(1284,1630371791967707210),(1285,9445746396616157954255),(1286,1630365194897940522),(1287,2711877),(1288,495455339551440964),(1289,1769969080590188548),(1290,7527122861919342559364),(1291,120960574726291),(1292,195720318345252),(1293,3383655),(1294,2941237),(1295,11363757331797856657444),(1296,136904701567142),(1297,136905372795105),(1298,13135135749246232125508),(1299,116554340130821),(1300,127558852731046),(1301,9445746393866908729503),(1302,136905372795061),(1303,109411956125732189210689610),(1304,195718640336932),(1305,9445818436615727816864),(1306,15503909014),(1307,17181909175),(1308,1387139475112869893),(1309,57495804275338517997267879484906291226),(1310,544992184458739750),(1311,269889669128291958693260795945),(1312,140754200363191),(1313,139104932921527),(1314,3088681),(1315,195719982514212),(1316,207264854605860),(1317,1711436584387829820),(1318,3088753),(1319,3088743),(1320,3383679),(1321,3137913),(1322,544997684231520312),(1323,139103322153156),(1324,32644797429120939409686569),(1325,31132348864501445294325780),(1326,16711590057),(1327,16980582584),(1328,1139522868595523716),(1329,9445818437715239444640),(1330,104465887043734),(1331,210013231210558),(1332,33249260510079333622497321),(1333,25637412926),(1334,16712007905),(1335,3416445),(1336,1053937981860438181),(1337,25636249679),(1338,120960574922947),(1339,169881123831858),(1340,3481897),(1341,1121500773102297238),(1342,1697917539571220518),(1343,1724940787072729136),(1344,1711436585461309493),(1345,9445872480910902206624),(1346,27716730942),(1347,210014304976975),(1348,25300811838),(1349,932357836096700611),(1350,188421),(1351,1603350194404778020),(1353,25636233278),(1354,981901275388715101),(1355,28253823032),(1356,14094393464879741386811),(1357,27649843256),(1358,25703686200),(1359,196819762864166),(1360,66526762221624),(1361,3137917),(1362,3449209),(1363,14765695181),(1364,15101239501),(1365,127008492937366),(1366,17181909233),(1367,16712007849),(1368,9335137999109827461252),(1369,3416421),(1370,123709756727446),(1371,66527836225592),(1372,122603667570744),(1373,3416373),(1374,17181909173),(1375,16712007737),(1376,210564866211932),(1377,140754199961781),(1378,1720433887635169342),(1379,140754200436967),(1380,927846537807249552),(1381,130857454854359),(1382,16711950519),(1383,17181909049),(1385,1071984270166646953),(1386,102816686727318),(1387,1612350795918622758),(1388,196820165517350),(1389,1270064574820999191),(1390,196819494158374),(1391,196819964190790),(1392,196820165517382),(1394,77380587593332631719747760),(1395,23891599365),(1396,37782326334113491792052260),(1397,3137893),(1398,210013633888335),(1399,1607847196291219518),(1400,27918278712),(1401,123709488226454),(1402,128651249950725),(1403,1720428389808431159),(1404,9445818437715709329577),(1405,139100570427540),(1406,1153024870512320663),(1407,1139547060199948383),(1408,1035950524204638402),(1409,71637488901824698408632452),(1410,1582216135013560243774555336785924),(1411,104465886945446),(1412,196828621234246),(1413,1153022671489073213),(1414,4612181464967960551479),(1415,881506398395621404264207106084),(1416,9445818460807802511536),(1417,169881795051556),(1418,470968576149796767899684002923542193684484),(1419,196271215050844),(1420,563009333626634308),(1422,208915598762076),(1423,140752589668497),(1424,8560329661437868187673),(1425,130857387475113),(1426,52178243255081865064906414398525161498),(1427,7343049350197241128486661276581930),(1428,11437260579666835972118),(1429,195720653922372),(1430,4058562950183015301158),(1431,208915598762044),(1432,195720251088973),(1433,563016481458847800),(1434,1711436585126076501),(1435,14020340737721699901547),(1436,93089354384380972715237396),(1437,1612420065151172646),(1438,9445579743086698168480),(1439,968380583385383044),(1440,1153060609539055679),(1441,1121499673590669476),(1443,1720437187243941975),(1444,231454446207012),(1445,1612347497383739462),(1446,226506643882020),(1447,210563725279268),(1448,195720318378020),(1449,207265190395940),(1450,128107400454292),(1451,1044962120432017571),(1452,1071983718196240547),(1453,1153058409979224233),(1454,16712081589),(1455,14020642517378097152060),(1456,210014305083486),(1457,9731498069),(1458,13208364209366475661353),(1459,15705358435),(1460,14295400541),(1461,102266795630643),(1462,108208048383476453646065719),(1463,1603338096756564009),(1464,881488269858500045667465338921),(1465,1612349146650828835),(1466,9731776597),(1467,93090424309049696622772249),(1468,881506398875245757379910189092),(1469,17181909223),(1470,3449191),(1471,3137895),(1472,3449143),(1473,3137847),(1474,14130485214428430483494),(1475,1745029),(1476,136904701567121),(1477,195728975347780),(1478,24092983390),(1479,1603340847884443689),(1481,15033573497),(1482,1612350796187099206),(1483,1711436584052023349),(1484,210564866080828),(1485,563016481123303480),(1486,14362484857),(1487,16711614633),(1488,25569378398),(1489,25569468472),(1490,563016480049299512),(1491,563010433809367132),(1492,4169459615996366512183),(1493,100065692786833),(1494,230905831194684),(1495,9731579991),(1496,272379151208766884959312298025),(1497,131403384914083),(1498,1711436585461702748),(1499,195720653922340),(1500,3481969),(1501,101167352037439),(1502,141302344851568),(1503,7822248249101095420036),(1504,1071984270166532259),(1505,141302344851576),(1506,141299929243814),(1507,9335065932720770252932),(1508,9335047913924214259844),(1509,13909115278344526905380),(1510,210012559826975),(1511,131957302050973),(1512,1414163272303042586),(1513,11363460092572981370921),(1514,116556554911828),(1515,1040435979876753577),(1516,107606351922296704683245572),(1517,196819964190758),(1518,123160268906652),(1519,1085498367651094704),(1520,981901272838471763),(1522,136904701313193),(1523,117661972242516),(1524,130857387614377),(1525,1153058409308160169),(1526,14430027871),(1527,210021150933102),(1528,210021150212167),(1529,123159530381396),(1530,1720571884666208359),(1531,9445746380121671336093),(1532,1067465824917815432),(1533,563012083009699932),(1534,1053942376752324662),(1535,210013902397534),(1536,17181909161),(1537,1720433888440623195),(1538,1153058409979248809),(1539,9445818464106941358256),(1540,927840490963058740),(1541,1711436585461702716),(1543,954863184681533497),(1544,93090719474970923953963037),(1545,93091900048575593386844185),(1546,210013230972959),(1547,210013230915615),(1548,11437481256048577101871),(1549,100066833408057),(1550,1711436584051974173),(1551,1711436584387518493),(1553,8892398125842777112708),(1554,77380144799411771899748512),(1555,9445746393866909114528),(1556,117110337872029),(1557,127558315794568),(1559,11437260581316170539046),(1560,123159933796447),(1561,819754099503210553),(1562,1693453527530406009),(1563,34803245558262102119436304247691260422625706426372),(1564,1582171564033141253508066162376710),(1565,93090424309049696622813209),(1566,126458065084500),(1567,15385620501941931622450),(1568,4058747612061388652585),(1569,210563054059570),(1570,3615985221895981555762),(1571,1153058409979633848),(1572,15033098325),(1573,15034138709),(1574,15034138836),(1575,1135030265762709628),(1576,1878054926186668085),(1577,104575551794423932041486355),(1578,1603340845535633449),(1579,98962556772404),(1580,12765570287405265166362),(1581,123875410563966681466545386598760192196612),(1582,14429184023),(1583,62266099929281262238433412),(1584,104575662488404121520398365),(1585,1135024762164027489),(1586,756651470199521301),(1587,139104327958634),(1588,27918188638),(1589,1396148323836420118),(1590,3800452649988424900649),(1591,4464382314254705270825),(1592,11363613216609780801565),(1593,38365611197765780921311502653806152128594427559940),(1594,12212086874558538317828),(1595,15121652085187000624538223610226065412),(1596,1612347497383387177),(1597,11363739317399145783337),(1598,1044962122177134807),(1599,17115392637100354808231985657279463428),(1600,1878054926790713394),(1601,1878059874593038386),(1602,64379764447928394629660708),(1603,119989245278008415965200388),(1604,126038375449184045097173033),(1606,77379517452468584166178972),(1607,210013029621791),(1608,756671261677363240),(1610,4665206772184756009858194104090628),(1611,544987235918217271),(1612,810714457205801001),(1613,13355938164155175510058),(1614,1153060059783069798),(1615,139102851514458),(1616,13873086586883443957801),(1618,8458292195592596459379031103799322),(1619,34897321264132600298490901224220317850323451428868),(1622,1720437187243630647),(1623,14351949740946371952644),(1625,1085496718383702214),(1626,132506923622615),(1627,1630363545428926506),(1628,1657386792662081613),(1632,208915598377005),(1633,1896069325031907378),(1634,756652569845366807),(1635,8539632281092913090847652800978978),(1636,4103490942438558604681512558470662736918396932),(1638,8926273621),(1639,136355146301539),(1640,1333096278779002897),(1641,1333096278779002887),(1642,486442641329111076),(1643,32341791192950138336477204),(1644,1080992568462663776),(1645,15348659377334850609202),(1646,837765199746654375),(1648,138546787393621),(1649,1053965465556934752),(1650,130857387614374),(1651,12212095882857438904326),(1652,132507124949207),(1655,128654940856372),(1656,120408603852852),(1657,15532721492456215322665),(1659,136343267483689),(1660,14056981966559451193385),(1662,197368914526258),(1663,93090424327064095132254237),(1665,90069069184355891866329122),(1666,544968544220520489),(1667,614082335653311444496423493673),(1671,1008859096914763817),(1672,954809304316551209),(1673,17613853160288775911932482322849480708),(1675,4237311744856840440399504411406688898152267780),(1676,113944690002938164670849074),(1677,25569247294),(1678,4612122917623183138869),(1679,208915598368813),(1680,123157382897716),(1681,139099495940136),(1682,11401056145561006563378),(1683,1603350193733214249),(1684,14462598669197799194630),(1685,114859537981652103437107245),(1688,855785096552505507),(1690,1333096279584350215),(1691,1071983718196240559)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2473926,get4 s2473926 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2473926 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x215c55286d91941 0x1b2239bc7370ebf 0x267239bc7370ebe 0x14cc2a3875f93aa) (w 0x34a406e8b048f9f 0x235c13987cf01bb 0x1f9463d889f121e 0x10c457047cf85a6)) (q (w 0x1f943e789bb01ba 0x227c48788d704e6 0x31ec4fb8ab305a6 0x273a3e7c92b1576) (w 0x235c13985490a16 0x1d7c169889f121e 0x1a8c4d4450b8a66 0x24aa3e9c9c10a82))) (q (q (w 0x18b431989bb0a16 0x29443e78a930d8e 0x20e44188ab31576 0x271c4e28ca11066) (w 0x142e00087370db2 0x11c439bc69f1349 0x233c1f18c669027 0x2f4c19e8907112e)) (q (w 0x2acc55b82d30fca 0xb4c578482d85a6 0x22bc55d882c915f 0x27141698aa1124e) (w 0x147c1c7482d9386 0x22e406e438f84e6 0x60c66882930176 0x1f941398a3917a6)))) (q (q (q (w 0x1b14318838f05a2 0x2aec53c8a510d92 0x20cc41c88311566 0x1c8a06ec2d10d1e) (w 0xe6459548af8c56 0x147c249872311cb 0x2a4461d898c9523 0x1b1442b88ed0ede)) (q (w 0x3741688273115e 0x1bac69440dd8002 0xa4c24380b719a6 0xe3c48d818319a2) (w 0x28e436486c50c62 0x2acc55d8a7914a2 0x1a3c41988391062 0x31521c7c27305a6))) (q (q (w 0x1c22457c39f0c02 0x2f4c413829313c2 0xc3c67f49e184e6 0xe3c4944aa184e6) (w 0x273a06ec00101ba 0xcf419d86310e56 0x20c452886c90d8a 0x243c4e38ca11066)) (q (w 0x37641680dd11ae 0x1cda1c7c4b91315 0x2dbc4db472b8a82 0x147c24989d50732) (w 0x20b62c887c48e6f 0x75c0e9822f04bd 0x1c143b2804503af 0x20e441886eb14f2))))) (q (q (q (q (w 0x1a3c05d8487016e 0x1cdc4c581830526 0x9cc5598abb18f6 0x2bc41698897119e) (w 0x2714169872b1332 0x260a395c5331386 0x18ac36347378d3e 0x2b8e28f849695a3)) (q (w 0x2b8c34e8bb71311 0x9cc0c182930162 0x1a3c4198abb1566 0x1a7c4444b1b85a6) (w 0x74c01b89e09113 0x1f14022858d0b1e 0x279c05d84870e0a 0x60c4578cd10526))) (q (q (w 0x2acc0008b1b104e 0x9cc51c883914f2 0x1a3c4198abb18f6 0x1f4c3af404585a6) (w 0x1b1c315862d1376 0x20c452880450f9e 0xb4c34788331072 0x207432e40458a66)) (q (w 0x18ac2f88ab3089a 0x147c3918a910afa 0x162c2f88cd48e0b 0x2634235869d137e) (w 0x60c34f89a70e0a 0x14cc3958045138e 0x142c139800101ba 0x2542b78586808b)))) (q (q (q (w 0x147c24e40dd8122 0x127601680311102 0x334206ec0dd163d 0x18cc363450b8306) (w 0x1992382c33b0adf 0x322391c08d0116 0x281457184af01c2 0x1f3e3fb873a8e57)) (q (w 0x24ca3e9c58b0e79 0x2bac5b048818972 0x24f4502cb2b13c3 0x147c249869d0732) (w 0x15542a98c5e9523 0x23b423f8b2a9637 0x162c42b88550f8a 0x24cc34e893d16c2))) (q (q (w 0x24fc13980011522 0x250c2a08d229523 0x2ea4395892e963f 0x24f4226862b0be2) (w 0x1b6428f869d0afa 0x1c1459886168e57 0x207442a87f10cba 0x162c2f887c5104a)) (q (w 0x11ac34e893d0c56 0x150c2a2872b1266 0x2c7c49a869f126e 0x9cc2b08a910a66) (w 0x449f88ad11be 0x25a2022c0451286 0x2dec4db8c6d146e 0x28dc54c46178dbe)))))) (q (q (q (q (q (w 0x60c5db472b8dbe 0x2ec57189889523 0x60c16282930162 0x1b7c51b8967124a) (w 0x1a741398a91163f 0x1cac42b88ed0ede 0x31b464e472b8d3a 0x1cac36f8a3712da)) (q (w 0x185e02280010c2e 0x2c405d8ae31315 0x2662395c2730526 0x2aec412881319b6) (w 0x9cc493872b0ed6 0x1b7c51b89690672 0x25a416281830b16 0x1b7c34e89bd146e))) (q (q (w 0x204e34f89608e57 0x2d1634e869f1345 0x129c06b8a131049 0x18ac5a240d7939e) (w 0x2d125b7c54113ae 0xabc253873d0b16 0xce45b788571702 0x129e13985411026)) (q (w 0x17c454888090fe1 0x1a744b3862b0b16 0x1c7c2a548099026 0x1c7e34e8b1e8a97) (w 0x33c34e84af132d 0x1c7c3b58777055e 0x129c29989d70c56 0x1b7c51b88090672)))) (q (q (q (w 0x2a4438f44a784e6 0x129c42b88ed0ede 0x28dc40482c504e6 0x2832253c6df04e6) (w 0x1c7e3f882f1140e 0x1caa404c8ed1521 0x143c24b44a7894e 0x263c05d892a8e57)) (q (w 0x9cc14980b10e56 0x1c1406b48138306 0x1dac3bb8a51055e 0x25b419c82c51026) (w 0x243c46b8273146e 0x151c2a486df113e 0x12b206bc5411352 0x2c405d898f16aa))) (q (q (w 0x204c69282929027 0x25b449582c30672 0x9cc51b8a6d0d2e 0x35c4ce86df0a66) (w 0x185c25389c50306 0x24ba06bc0450002 0x129e3688a37198a 0x129c30bcacf055d)) (q (w 0x24f45b088571702 0x1b4451b892f0d3a 0x147c4728492894f 0x24cc23587d29027) (w 0x33c55a89371026 0x24d434b82c3055e 0x28dc4978339094e 0x215c5c088ed04e6))))) (q (q (q (q (w 0x1b4434e893d16c2 0x12bc49a44a7927e 0x24bc29980cf198a 0x2e0430b86d1146e) (w 0x18ac19c86c710ae 0x1a7451b893d125e 0x24fc25386d104e6 0x402280d71286)) (q (w 0x35e22889c2808b 0x129e07c80f5017d 0x185e421879f09b5 0x1f4e27d84fd1609) (w 0x11406b8cf71129 0x125c2778b9681af 0x1764363481394de 0x217438248e585fe))) (q (q (w 0xc044f3878d139e 0x17f426884fb09fa 0x150c1888273172e 0x2b344b444d18a8a) (w 0xb44493485d8672 0x1b2442b8cf3156b 0x14c1d04acf90ba 0x1e8c50980b50bf6)) (q (w 0x9cc14a86f1139e 0x167c2c68c550ede 0x28ea2fdc8ed0306 0x1ed461b84a70812) (w 0x1e0c4e785fb0e4a 0xa5437888430f3e 0x1a1462a876f04e6 0x23b40c1859f0b1a)))) (q (q (q (w 0x22c33345fb9092 0x17fc45485fb011a 0xb4419d833d0622 0x2d844258bb9112a) (w 0x210c52886c50c62 0x17fc028859e8bf7 0xcec19e89cf0306 0x21243b786f111da)) (q (w 0x1b1431882730622 0x2a042fd884314a2 0x2b3c44a82d11152 0x22c2ff866680a3) (w 0x212c5dc8051011a 0x2b3c0768acf1502 0x5fc68b40518622 0x241c44b8311172e))) (q (q (w 0x2ad42b08cf91316 0x1e1c42b88e481db 0x4d411c89ce82ff 0xbfc18086c71526) (w 0x21043b5878314a2 0x14142838a3f13ce 0xc441398b970d62 0x1bb43b08cc68bf7)) (q (w 0x4d411c871900de 0x1b1c5498179016e 0xa445e982ff0602 0x1dbc3c18a51143e) (w 0x9cc2fd88491086 0x233c0768ab50622 0x14442e8907112e 0x17ee566896081db))))))) (q (q (q (q (q (q (w 0x15f242ec89501d9 0x2d450948e58dbe 0x29cc2028d2913ce 0x315437882950cba) (w 0x1dbc5dc8a510b3e 0x212c421825b11da 0x17fc358861f1092 0x1b0c18882730306)) (q (w 0xb4446d82d11152 0x2d6076805110ba 0xc04302810f0e41 0x2e5c35885fd09a2) (w 0xc441398a6f0f0a 0x4d404c89d089a3 0xbfc180816b0b1a 0x1dbc3c1859f052a))) (q (q (w 0x1ac4424884311da 0x1c1454981830bfe 0x9cc2b084d110aa 0x21ac46d88a90622) (w 0x1694246829482d7 0x1ac442488ed0ede 0xc4413981830bfe 0x2d444a82d102d6)) (q (w 0x406b805101da 0x2e8c5404051808a 0x2b344a0893f1922 0x1a3a05ac339125e) (w 0x1b2426888331922 0x21bc46f856107be 0x82c0fa40d7915a 0x1b7c34b40ed82c6)))) (q (q (q (w 0x3b450f82c302d7 0xc0409a806f0ec2 0x210c3b7878305fe 0x2a4c3158a811092) (w 0x134442a87050d8e 0x158406b89410212 0x21bc46f831104e6 0x27f414840d7915a)) (q (w 0x11ac509873c8213 0xa5455080b701fa 0x273c39a876101da 0xc0409a870f00de) (w 0x210c3b7878305fe 0x2a4c3158a811092 0xf7c36487050d8e 0x237c188827301ae))) (q (q (w 0x24fc05a88ad10de 0x116000804500a2 0x2d628f850f1351 0x1a1406bca010929) (w 0x6b412f81ce87bf 0x163c3a3876509a3 0x2d41ef87c51426 0x29e44198ab30cb6)) (q (w 0x1cdc4c743df9072 0x5b6169816c8c3f 0xf7a378c8331576 0x2c4059828d194e) (w 0xcf4139861f0de2 0xc3c169833b0672 0xf7e4198ab3061a 0x2c414680d717a9))))) (q (q (q (q (w 0x137c34284ef02da 0xbcc31d842f09c6 0x5b642b86c50fb2 0xf842f3840d09bd) (w 0x5e43898c7f0c86 0x1a1423c84770dd2 0x2c1437b881918b2 0x2aec1ef816d1a52)) (q (w 0x9cc41988311566 0xc3c19d833d0cb6 0x1f6417882f3061a 0x1a3c42b86c5101a) (w 0x2d14495416d85a6 0x190a146c6c50c76 0x2acc362865b194e 0xf8c37b88191066))) (q (q (w 0x20cc55988570d8a 0xc3419d833d061e 0xa360b68857051a 0x60c14980b101ad) (w 0x138c26f868509de 0x1ba206bc2d3085e 0x11e423b80bf1672 0x34a4582872518b2)) (q (w 0x2acc55d828d01ae 0xc3c16982731066 0x1b143ec82f3061a 0x1a3c0b6891b10ae) (w 0x19cc2c340d785a6 0x125c0b6c12106f2 0x1b5428f86c11562 0x218c45288d71172)))) (q (q (q (w 0xb4c3b68a38851b 0xf7c54b80d687bf 0xcdc139830b051a 0x9ac33f40d785a6) (w 0x406b8c6e87c7 0x2bc206bc2d3008a 0x9cc1798183194a 0x1a7c47b8c6f05a6)) (q (w 0xb4c06b890f11de 0x187e232857c81af 0x284c2cf840b0b41 0x2d42a18d29160a) (w 0x24ac37080b30c3e 0xa4c66880b115c6 0x20e45598abb14f2 0xf7c0c1868f1066))) (q (q (w 0xc2c187830d051a 0x14cc169833704e6 0x2c12146c2d318de 0x260c4c48543196e) (w 0x23bc361869f0d3a 0x20cc385887f1172 0xc3c18682f10d1e 0xa34637898f05a6)) (q (w 0x11400082d301ae 0x1b040b68ab081af 0x2a4064416d8daa 0x161c1b282bb051b) (w 0x5b4530833308c6 0x25ac36a851f092e 0x227448689c7131a 0xcdc022800101ae)))))) (q (q (q (q (q (w 0x11ac26e40d78672 0x163c2c484d082db 0x1bac3e287470eca 0xa4c69a80b7090e) (w 0x2acc55d8a791472 0x1a3c41988391062 0xc3416982730306 0x31bc19d83390cb6)) (q (w 0x118c2c343df85a6 0x11ac0c18cd689a3 0x1a7c34e89a7137e 0x271c49480bb05a2) (w 0x11413980d707be 0x8e1cc802281af 0x2ab21efc5430d89 0xe6424946eb8db6))) (q (q (w 0x437580d68de3 0x117450540d7808a 0x1cde16888408e4b 0x19e42e0868f16e1) (w 0x1b1435886270bde 0x1fdc528884f107a 0x1cdc3b8876b0eea 0x1b84188857d0a66)) (q (w 0x341c088846505a2 0x11406b831105a2 0x31bc49441118002 0xc440888737916e) (w 0x19142db411181ae 0x1db635189a68ecb 0x213c5cb8b5f09f2 0x9cc263804f0eea)))) (q (q (q (w 0x35c18887370622 0x150c57640d78222 0x5400b803c8223 0x13bc299857c8e6f) (w 0x213e2c889e2907b 0xa4242ecc291429 0x273a452c0b304ee 0x278e21888b78276)) (q (w 0x197a4fec14501c9 0x8ec1188ad90ffa 0x124a3fec62d0bfe 0x28061cc88ef09de) (w 0x2792505c9e713c5 0x854204822f0232 0x1abc35887230cbe 0x16745738ad90e0e))) (q (q (w 0x2df45378bb91432 0x215c42a885911da 0x1c1e31685890bfe 0x10141d9853b08a5) (w 0x114a4f2c4310702 0x212c35784070aca 0x1ec44f2859d0fee 0x197438a86f70f7a)) (q (w 0x4ec2c485ff0e46 0x10c401c86c70ffa 0x1ff631687070d8a 0xae24f2c0391415) (w 0x12241d04a0b85be 0xeca50ac4090f46 0xe0450a87ad0942 0x23b4537859d0d5e))))) (q (q (q (q (w 0x10c43fe881f103a 0x1c1c36285890bfe 0x1f0422947fd8c5a 0x85402a8a730aca) (w 0x1ac4391865d0232 0x2acc537881f1432 0x1ffc5be80290812 0x1ff42d48a110e06)) (q (w 0x162431687070d8a 0x9d43e245658bfe 0xc5c66047038b1e 0x1f060cb8bba8e0f) (w 0x5f44ee47fd8d8e 0x163c13a873c93bb 0x5400987e6942b 0x1f3c2ce47e791fa))) (q (q (w 0x28fe1ff83a09477 0x167c55ac687051d 0x2c7e476876f159f 0x132e22984cb0f7d) (w 0x1f3e2c587cf1521 0x197459cca4d0d1d 0x1fc450d8ad6968b 0x2b5e2c48b8f0342)) (q (w 0x16725aac7c50ef1 0xe441e34b5f91da 0x2dbe23283d8878f 0x2dc61d783b113a1) (w 0x2d425c8c5cb07b5 0x89414f4b51830a 0x2ede41288429747 0x2f561cf839d13bd)))) (q (q (q (w 0x53e1eb814f07b5 0x2af25f1c5650f39 0x21243584c0d8dbe 0x21c643882909843) (w 0x296a616cbe3003d 0x163c3724c378306 0x2e1c4114c3b8b1a 0x2d4e5a9868e970f)) (q (w 0x11941ed4c598306 0x208a636c88d18cf 0x306436346fb8df6 0xb3c4364c6f867e) (w 0x6d41a582be9917 0x6dc13182549927 0x18c429e86c4993b 0x305619e8c149943))) (q (q (w 0x328e314859114d1 0x2232652c2e90545 0xcbc1524ca7893a 0x32ae016802f1953) (w 0x6841668a7d0d1d 0xb40178ca494fb 0x1bd43c9831a994b 0x32de1c183e89963)) (q (w 0xd4e15183530549 0x1bea65dc2c710d9 0x3c00684ef0916 0x128c06c46fb8022) (w 0xc0404b80e90262 0x1e0c15788cd1526 0x21244218b8114a2 0x218c37d8b97161a)))))))) (q (q (q (q (q (q (q (w 0xc4419c827910d2 0x10340878708812f 0x2e5c35881390e2a 0xabc60c83011a56) (w 0x212436388cd1526 0x1dbc52887770f06 0x32ec04b82910ed6 0x21a443180210622)) (q (w 0x20a2010c33904f2 0x14cc25180cf095e 0x29443bb88cd055e 0x9e4008800f001a) (w 0x21e46458a9b0672 0x25c652889c812f 0x21f443c802110ea 0x127423588888043))) (q (q (w 0x16245bd8890812f 0x6843ce40e98da6 0x1a5c17680831442 0xab406a81971052) (w 0x3a43e28779055e 0x1f5c65d86d30faa 0x3c00680111956 0x21f419c8279012e)) (q (w 0x21b42628b86812f 0x1fbc43c8097111a 0x3400780110042 0x3426387e0812f) (w 0x329a074c011001e 0x1f843f780e90992 0x3a6008800f001a 0x3c0068011170d)))) (q (q (q (w 0x25c074886c8263 0x1b5c57c40218042 0xc7437a8792812f 0x127635087ee81d3) (w 0x84006800f0022 0xac2648c6c8947 0xac63347d78062 0x1f5c3ea48638062)) (q (w 0x44007800d0b9e 0x20a41df8be28faf 0x3c00683d70982 0x21a6018802b0022) (w 0x1f5443485c917c5 0x3c00687d7003e 0x34c15747d78022 0xc5c15548698682))) (q (q (w 0x128e3eb84a28557 0x20cc55d86fb0525 0xb240c182710d1e 0x17d435287da8df7) (w 0x1abc008800f001a 0xb24347883314de 0x3ee04c80fa8faf 0x1aba37dc6fb0fad)) (q (w 0x182462a87d78812 0xabc09c86c890fb 0x10bc27148898682 0x3437d849c9123) (w 0x1c5237dc011001e 0x1bec0414a218c76 0x44007800d0946 0x16f2041c02110f2))))) (q (q (q (q (w 0x18ac50644a38386 0x21d418f82a48df7 0x84016802f0106 0x1b742e5869a805b) (w 0x172c2e28c2c805f 0x20e008800f001a 0xf5c43183bf1859 0x1f54262888d0106)) (q (w 0x3400780310056 0x12ec436402b8022 0xb444e802b110a 0x3c0068011170e) (w 0xb658982928057 0x3c008802b0939 0x152a010c021001a 0x15f2015c6c91526))) (q (q (w 0x6aa018c533089a 0x10c42d440838e92 0x218e36d8ac6893b 0x1f1243ac4f90d65) (w 0x1aba43cc27d08de 0x93c0e2488589de 0x1a563698694913b 0x19e254dc5410d91)) (q (w 0x18d43634af988ba 0xdcc33a86e29627 0x159400f467586ee 0x2f8e2a38aec970f) (w 0x30b618c80b9052d 0x2962636c5450d91 0x170c5694c8b84e6 0x32962a08b6095a7)))) (q (q (q (w 0x287a653c14501cd 0xb8c01041eb83d6 0x4c4666888d02d6 0x1f84263886c8043) (w 0x3c00681310042 0xb94602400d8022 0x4607182ba801f 0xa4a010c2e1057d)) (q (w 0x2f5a098c17d04ea 0x277a0b5c2e1068a 0x8cc2d547e182f6 0x20ac3f0486d833e) (w 0xe744ee47e19432 0xbac0c7488d873e 0x22da4eec2a1054a 0x2f2c34748b7884e))) (q (q (w 0xa824efc2c904e2 0x4940ae4bcb8242 0x32ee35083509957 0x2f2a65ec12106f1) (w 0xdca5e5c32f06b6 0x86c1004cbf8242 0x47e08f81009983 0x1b12208c41107e9)) (q (w 0x13fc3f94cc58a82 0x1abc60f83850a02 0x18523f9ca6f0f8a 0x340314615801a) (w 0x29860068a6080c7 0x2c0a558c00d1561 0x345df4b03801a 0x308e0068c22977f)))))) (q (q (q (q (q (w 0x2f225e3c00d178d 0x344234bc9801a 0x1060068040908f 0xfa59fc00d167d) (w 0x3403d403f801a 0xf6006803c80f7 0x232203bc00d00ed 0x3403c48c9801a)) (q (w 0x317e0068c5e80f3 0x2c6a39bc00d0e6d 0x3442e4b1b801a 0x5c00987d4801b) (w 0x2caa3eac8dd002a 0x1c4242ec68f13fe 0x1692663c86b11b6 0x161a665c029004e))) (q (q (w 0x1a0a666c4650dc2 0x392669c6d704da 0x335e4ea8a350296 0x5400980171029) (w 0x6dc2db481591d2 0x1dbc55a85a099bf 0x43c61c4ab591da 0x43e27184db0266)) (q (w 0x154c40a864d19d1 0x205651a89d50296 0x1a9c09e811b0201 0x11dc643411b89da) (w 0x107c09580629873 0x321e3a0885a8257 0x1c22675c59b0f89 0x1abc3598605062a)))) (q (q (q (w 0x15be118856e8c0b 0xaea676c01b0195 0x25e2679c2bd113a 0x178267ac95b18f2) (w 0x9b433d4cf78be2 0x33ee16d82a099f3 0x1a941208a71053d 0x474090830906e6)) (q (w 0xd1416d805d19f6 0x24442b289088483 0xf6a538c6d90dc2 0xa4a1e3c3d9078e) (w 0x2a6a67fc5a10d0e 0x79a621c4711886 0x68447082ed0b9a 0x79e049808f032e))) (q (q (w 0x17363e2877913e1 0x24424f8c2c514b1 0x1aba680c6d10aca 0x2c5c5124d0789f2) (w 0x17fc58c4b178bea 0x342e3df84549a13 0x167a686c6090d5d 0x77415d4d158bea)) (q (w 0x2a45df41dd8582 0x15345ce4d178546 0x2e7604a80910afe 0x1972691c6d901b9) (w 0x2402692c427086a 0x1b6c4848d011712 0x23d45ba890d01ba 0x34061708bd696eb))))) (q (q (q (q (w 0x34ae319833f0d8d 0x1aca5b1cb6316e9 0x143c0424b758a0e 0x279a042cb6311e2) (w 0x3372696c4fd09f6 0x189c2f685bd0d4a 0x2d8436283f5120a 0x20c41df8a511176)) (q (w 0x159434786251202 0x1cc02c805b0cb6 0x348c4888533011e 0x1d40388b9d0abe) (w 0x21404880950afe 0x3745de8b6311e2 0x23743738b2080b3 0x37402c8a711202))) (q (q (w 0x23d202cc0dd1786 0x180c384405b896e 0x23e0b7818e810b 0x167c1858177053d) (w 0x3762fa858b165e 0x189648680591725 0x242436e85cb0d01 0x25404986270c5a)) (q (w 0xc2c5cc86c6812b 0x2441bd837d066e 0x28745ed46e78126 0x60c0f3890596ee) (w 0x23a447088dd04e2 0xba417182ed1812 0x242436e86e70586 0x1c403a856509fe)))) (q (q (q (w 0x25402c88fd00e6 0xc9451b835083cf 0x24c048837b06fa 0x1c40f389110da6) (w 0x60c482409180e6 0x238446e81a104e2 0xb0c17182ed11d2 0x244441a8c090122)) (q (w 0x1c403a809503ce 0x2e2402d407180e6 0x16447e80711202 0x2e245d788f480b7) (w 0x2ab2038c05911fa 0x2dfc36540738dba 0x23d4453853b16da 0x166480805911fa))) (q (q (w 0x124c5d583cb0961 0x23a402c8693092e 0x24443698b41146e 0x1cc48485650c5a) (w 0x23c402b80711202 0x6c064405780b6 0x16e138880e80b3 0x2f6a038cab30b39)) (q (w 0x1d632086c70476 0x167a02bc0570c49 0x30ba048c58f02c2 0xac2049c76b0eee) (w 0xe94249409584e2 0x79e00e83aa82c3 0x189600c816f177d 0x1672373c2eb0d2d))))))) (q (q (q (q (q (q (w 0x2b5a407c5890de2 0x2aec56748358bfe 0x6c415c48a79566 0x23860b8818e91bb) (w 0x2bb2474c3110d61 0xb1c14848f18a7a 0xc4443848f58176 0x345c00c8cf290e3)) (q (w 0x6406448fd977e 0x241619c8c2e9203 0x2b22484c01518bd 0x54423490d80ae) (w 0x244602b8013002e 0x1e7250ec0ad194d 0x15c00a8013002e 0xf5c21c83da8f3b))) (q (q (w 0x10e605689fc87b7 0x33720b8c1711981 0x83c21f49fd8492 0x10fe1c18a3e841f) (w 0x278a51fc2e11925 0x23445b49e38072 0x29c62c88b4a916f 0x3252564c58b19ed)) (q (w 0xb4c62c4acf911e 0x2c8601b8c7e95af 0x2dc2022c2830089 0x9c4464b418072) (w 0x35e0e480d6911b 0x1952265c08d0995 0x2d42329c6530102 0x175451246558bf2)))) (q (q (q (w 0x161418004944b 0x35a028c1c900a1 0x15c48440d78506 0x2d2e07184ae9213) (w 0x1e9a5a8c2511211 0x4c3f74b638292 0x1fbe02b8015002e 0xae25b6c4bb1255)) (q (w 0x33f45ca4b71836a 0x10dc20784669713 0x261427c899e9727 0x16242ce4a95952a) (w 0x15c0098736973b 0x2ebe05681009757 0x256a5dec1831261 0x25ec4988977106a))) (q (q (w 0x2ede5db86ae906b 0x2f0e4a382791289 0x205a46cc58b11b1 0x1b1426d823f085e) (w 0x3026528879f0d92 0x152436481370951 0x31665d08b1c826f 0x317e3e288550d99)) (q (w 0x42c6894c7f8672 0x32560da8b069927 0x15d40ad8c230cfd 0x15944aa4ca780ae) (w 0x337600089469983 0x33de19c82790569 0x275a32ec44d0cb9 0x37c03b4cfd90aa))))) (q (q (q (q (w 0x2f1c53086c081bf 0x19ec33c826b08c6 0x131c48a4d1380ae 0x34be2e786829a47) (w 0x138426d813501f5 0x4d63ac870881f7 0x2512270c6e119f1 0x15944ac4d33859e)) (q (w 0x34ee31a89529a73 0x154c69ec3bb0959 0x350650289529a7f 0xb025d7c145175d) (w 0x17245144d4381c2 0xbb436e8c049453 0x1a5c3698d38980b 0x2f944a88c0512aa))) (q (q (w 0x92c1004d3985da 0x35165bf8bda8403 0x14840314d478d96 0x3926a4c0570a3a) (w 0x2d8c2db4d4b8152 0x2d8e02b82bd0b72 0xabe5ca89f9055d 0x35364b181a11355)) (q (w 0x353e222844916b1 0x1cce02b80170e65 0x64a6a8c2250549 0x162c68a42238446) (w 0x146c28b80629a2b 0x11bc4e9451b80ae 0x864658446d88da 0x185602b86149aa7)))) (q (q (q (w 0x1e9a031c05700c5 0x15c02347a780ae 0x298602b8a60808f 0x2c0a558c0571561) (w 0x15c6114b0380ae 0x2f1e02b8bc69847 0x5a5e4c0571791 0x15c009401780ae)) (q (w 0x5602b80148027 0x2c6a39bc0570e6d 0x15c0064b1b80ae 0x15e02b812a801b) (w 0x4ae16182a31865 0x205e3638a93102d 0x27a26aac3450571 0xc840314d5787c2))) (q (q (w 0x34b43024d598646 0x2a4c2a28715139e 0x20cc53785fd0d92 0x34b64188a510e0a) (w 0x17f43e987150c09 0x18c41ef47d3867a 0x29443828d2d0fa6 0xf7e419883114de)) (q (w 0x1c2c39e82f50bc5 0xa7a3e9c85710aa 0x14846114d2d8312 0x18d45c68a9e9ab7) (w 0x1a562e28694971b 0xfa6aec1c10571 0xb9434c4d5f8362 0xcac0314d618ba2)))))) (q (q (q (q (q (w 0x6e415e432d865a 0x288631e8a209ac7 0x9ba6b2c5c90b75 0x29bc3e3426f843e) (w 0x32c02e818e9acf 0xb745b84bbf977e 0x112c20a839696e3 0xb746b143ed87da)) (q (w 0x4c00a88289ac7 0x4c0204829802e 0x2f5a6b4c3c3078a 0x1d143864d6b85ba) (w 0x19443278baa8e8b 0x35be00a8d689adb 0xb6c1a58bab0579 0x22ea6b8c34d121a))) (q (q (w 0x34026b9c9d50876 0xb842e18d7596c6 0xd2c6b74d778372 0x248a6b7c3c5069a) (w 0x2acc5484d798992 0xefc6b24d7b9066 0x316e07a8c5a9acb 0xdea6bec2811049)) (q (w 0x16445c44d7f8696 0x134637084d09713 0x36060cf86390b55 0x293e5ed8a4f0d1d) (w 0x360e02f80610669 0x36164dd84f91341 0x143c6c3c6e10c3d 0x266459589969b13)))) (q (q (q (w 0x2624502898a9b17 0x271450289c09b1b 0x12de25b89ae9b1f 0x36462ab854f1391) (w 0x26aa6c9c8d10b49 0x2bac2ce4d958aca 0x162c6ccc6c91b2f 0x23b42d24d9b937a)) (q (w 0x14ec4d84d9d90ae 0x2e344dd4d9f9336 0x2bac5a34da19382 0x26cc2f8859d1b47) (w 0x36964e2899d1382 0x369e4db8b8d1379 0x36a64cc853b135d 0x36ae4d5853b1329))) (q (q (w 0x23b42d04dad8aca 0x11ee23d89be9b5f 0x271c5898aeb1449 0x2b5a6d8c9bf1372) (w 0xd6433f4db38bea 0x23644e3435986ba 0x60c49e4db5937e 0x36de2d08a2512a6)) (q (w 0x36ba6dcc8570d91 0x13b26dccdb916ce 0xeac02f81011b22 0x1fc3a98019003a) (w 0x23446cc4dbb8d4e 0x1b7c29985571b4a 0x1a7c51b84ed16ce 0x172c2e28dbd8d46))))) (q (q (q (q (w 0x17c08083511b76 0xcdc1cc83ab0ea6 0x20403f801d0032 0xf2c2564dbb8d4e) (w 0x25c4234896e9b7f 0x370e16d829e9b83 0x2e344c34dc5865a 0x35366a689389b8f)) (q (w 0x3726314859114f9 0x372e4c584691331 0x15fa6e6c5910b55 0x27021b1c57d06c6) (w 0x9cc42f4dcf9656 0x3746468859c90bf 0x37446e7cdcf1389 0x374e000897e9ba3))) (q (q (w 0x13b208ec11d0201 0x353e5ac8d4f0886 0x3714063818b00c5 0x25c425e89749bab) (w 0x375e34f8db10002 0xaf26ecc5cf1b0e 0x640d882e101ce 0x37666ec85d28363)) (q (w 0x25dc6edc56512f5 0x374e6e98ddd8002 0x6c46ec85cb159a 0x125c6ea869f095a) (w 0x375c2e58dd29bb3 0x37642ab854f0362 0x125c08e8d4f1baa 0x6c603f80190d3e)))) (q (q (q (w 0x25fc4988db312f1 0xcdc0d84d4f800a 0x1a8c03f808106a2 0x1a9c6dd83cb0752) (w 0x92c0ba41b18732 0x13b26ddc015121a 0x36ec6ecc14d028e 0x2a1654287f09b77)) (q (w 0xcdc6dc4ddf8b42 0x377a6dcc53302ee 0x37860bb8ddf8a66 0x1b8433f4de396ce) (w 0x379e5b38dde9bcb 0xcdc00a81bd1bc5 0x13b4351801504a6 0x17c6dd80190202))) (q (q (w 0xe641d587531bb2 0x36ee0d883cb003a 0x24626ecc05112ad 0x36aa6f1c96f098e) (w 0x1b243638da90c5a 0x461a897c9bd3 0x37b65bf8c789bd7 0x37be4cd84bb1251)) (q (w 0x23444e085f11389 0x215c4768dd09be3 0x37ce5b386c91ba3 0x1a9c6dd4df58a66) (w 0x94c1e581bc9b77 0x13b408e84969bef 0x37dc1cc8db89bf3 0x640d8877b1bf2))))))))) (q (q (q (q (q (q (q (q (w 0x1f4127824b02ea 0x1dea125c6a31b76 0x5340a384ed0d46 0x36e412580149b73) (w 0x62c11441b18362 0x6c635381b08497 0x19fa6ddc11b0afd 0x94c1968357082a)) (q (w 0x37944e44df7848a 0x94c1e583cf095a 0x378414f4df9848a 0xcdc1cc83cf06b2) (w 0x93c12985bd16ce 0x37866fc8df70796 0xe642e784ad1bad 0x173c6f54df78796))) (q (q (w 0x14cc3648857154a 0x37841a58de51bee 0x16f412283cf066e 0x37861e5824f04a6) (w 0x379c25683631391 0x15944e14de7866e 0x37a45f686c89bd7 0x1a3c2c3883114a2)) (q (w 0x78c161835d06b6 0xf446d88de702ee 0xcdc1cc8de10ba6 0x94c2de8245079e) (w 0x378634f83cb049e 0x37826f3c4c51231 0x23443584df78b96 0x27044f589c49bf7)))) (q (q (q (w 0x36946d68da89bfb 0x37cc4728dad96ce 0xf3c1e58399095a 0x161a472c3991bea) (w 0x37dc4724df586b6 0xcdc34f85bd1bc2 0x239612782530796 0x328a6f0c0ad01cd)) (q (w 0x4726fbc27908d2 0xd746fa411d8156 0x26fc4f589c286bb 0x215c4768d8b0972) (w 0x1b5c33f49eb8d92 0x17042e78dd69beb 0xd7459f89eb1baf 0x208c3ed82bd0b16))) (q (q (w 0x4c4868bab1ae2 0xcdc1cc8d91002e 0x5341a88533079e 0x27042c58da49bff) (w 0x380e000896e9c03 0x17446798dbd1755 0x37fc17185cb0b8a 0xe64276814d06a2)) (q (w 0x23943a981b1066e 0x19641ac82bc9b7b 0xb6c41b43599756 0x19b42be8dd71bff) (w 0x173c44e83590896 0x12b41a883370b82 0x4c42983aa86b3 0xd744e4466d802e))))) (q (q (q (q (w 0x214c6f082bc90a7 0x4741ac86530b62 0x13ac256814706a2 0x172c2e2865286b3) (w 0x13ac336844b06b2 0x6c41cc8dbd028e 0x23941e783cb0ea6 0x2a943478db486b3)) (q (w 0x13ae54286c910ae 0x7a336c1a1109d 0x5c00987db140a 0x7e009801e90a7) (w 0x2322251c5c70945 0x644114489d967e 0x23962ab89c88323 0x25ea1acc6a706b1))) (q (q (w 0x2a164bc897d10ba 0x36d64e086351375 0x36f6276811d092d 0xd64040807d0ef6) (w 0x36e603f8db89c0b 0x2eac07083c10081 0xd2c703c4af095a 0x1ec0628dd69c13)) (q (w 0x474276877b0726 0xcdc70484970732 0x1b7451b4dd79b72 0x2cfa6ebcdd71c13) (w 0x155c705c0170026 0x383470488989c1b 0x36e40d8834b1bae 0x2a403c4dd786b2)))) (q (q (q (w 0x125c1e583a50962 0x383e1a880810aba 0x375c1a88e051b72 0x375e1ac8db90362) (w 0x17d46cc4e119b0e 0x4c3f787db0b16 0x3844299854f002e 0x6c419b83990696)) (q (w 0x19fa3edcdd71b72 0x375c12286e1079e 0x36e43ed835104a6 0x34ee69d89508fb7) (w 0x36661a58db91c0d 0xb0c16d80011509 0x25ec29d8a049baf 0x38464bc897112ea))) (q (q (w 0x17246eb883f0001 0xe643bd839300f6 0x17141cc8e111b7a 0x37a26cccdb91b32) (w 0x33ca6e8cb671ba2 0x381c6e84de98152 0x36e419b83991b32 0x10dc1b14d998696)) (q (w 0x36646dc8dbd0ef6 0x10de1a58e0c86c7 0x45decbbd128d 0x23b42d28177053e) (w 0xcdc2e386c910ae 0x37a44644d999be2 0xd5c6cc83a50ba2 0x22641718497146e)))))) (q (q (q (q (q (w 0x36e421b85330732 0x153c429443786c6 0xd2c1b18533086e 0x383c1b1cdb90732) (w 0xa2c6a044379b72 0x23b42758d931bf6 0x1b2442a8a6f10ae 0xe9403c8a171b1e)) (q (w 0x14cc6f883991b36 0x1a5c1e7835c90a7 0x381421b88530dbe 0xcdc3ed836306a2) (w 0x1a7c1ac8db90362 0xd6631a86cc8363 0x24620d8c6a70361 0xa921aec9710982))) (q (q (w 0x19b449c4363865a 0x26bc4d589ad12c6 0x250c0288958886f 0x37644a047db92fe) (w 0x195c488485392fa 0x25dc67a89309193 0x24b46fb8950942f 0x251c4a289531292)) (q (w 0x328c4bd4cf592aa 0x37044ad89771262 0x35065b5804512f2 0x33d66a08cf51295) (w 0x25b44dd8c791285 0x5fc4744d419382 0x2c4c4bb82730622 0x271c6f589b882ff)))) (q (q (q (w 0x6c635181b09b27 0x2acc53786af1bf9 0x37e46f88b189b33 0x16f45b3839909de) (w 0x6c412983cb049e 0x267425c89c69b37 0x12b46cd8db9931e 0x2d9c58c4d9b8796)) (q (w 0x35026e0cdf11633 0x37f43f88a1b0696 0x366c2e585d11b82 0x94c12785bd16ce) (w 0x6c41e5839909de 0x376625c89969b37 0x36c458c85f51312 0x70a6f4c5c1066e))) (q (q (w 0x112c2de8017069a 0x172452886c70c4e 0x37c43578b191086 0x36e400e83371bd2) (w 0x16126dcc4ad09de 0x369400b81410dbe 0x2d9c3298dc10896 0x366c6dc85cb0b8a)) (q (w 0xf3c40084ef095a 0xe640d887530796 0x173c1a58c1a9b37 0x2c646d884eb11a2) (w 0x14cc27783370b7a 0x377a58cc24f04a6 0x250c5c684eb039a 0x162c2e085cf1376))))) (q (q (q (q (w 0xcdc58c89c11b1e 0x2bbc4dd4b198a66 0x2d9c6e089c51bfa 0xcdc58c85cb0b8a) (w 0x3802577c53309de 0x155c2e585c51b82 0x2bbc00b8d910a9e 0x13bc1cc8d9b029a)) (q (w 0x2bbe0d888010796 0x28da58cc26b1be9 0x1a7c5774d9b8da6 0x271c68489c295df) (w 0x36666f88d989b4b 0x212c3578c631365 0x37c46d2859d0fee 0xd4604083509b4b))) (q (q (w 0xf2c256850f1131 0x25fa6dccaef0362 0x2c5e0008979162e 0x2c5c174832d0541) (w 0xe646dc85d10b8a 0x1244287841b09de 0x13940d88aef0a32 0x2bc03b41b18362)) (q (w 0x6c20a3c149028e 0x37bc4c641b18d46 0x2bbe13c8ca28a33 0x2c5e26384b91239) (w 0xd426dcc2dd0545 0x1144a4435180fe 0x94c2de4dc192de 0x37a628a80629bbf)))) (q (q (q (w 0x255a6f5c2cd13b5 0x24e26f7c97d172e 0xba41504df58986 0x6c635381b09bef) (w 0x37e64db86351379 0x37e4316862b1369 0x37f628788009bf3 0x2562702c0130201)) (q (w 0xce46d84e0d8306 0x22626d8c97d12d6 0x4f46de4e0f9b7e 0x272209ec4ed0afe) (w 0x31401e4dbd9b7e 0x2ff446a4e139baa 0x23644bc4e1592ce 0x25b431a89d691b3))) (q (q (w 0x385e4bf89bb1382 0x1b8470cc3cf0af9 0x37f47074e1b9c1e 0xce446c4e1b9c36) (w 0xce44b648d99c2a 0x23643644e1d92fe 0x20c45598a511c2e 0xb6c69d4e1f9066)) (q (w 0x1a3c4188a510d8a 0x2941618b671a9e 0x38439b803d1a62 0x14cc2ab85590962) (w 0x7e40314e219132 0x5dc69d8175018e 0x2acc52885a10d8a 0x353c34788331062))))))) (q (q (q (q (q (q (w 0x20fccb670732 0xb0c0fc897d1baa 0x1cdc01e8d310376 0x155c2ac84b101c2) (w 0x38841d484971132 0x1a3a0fcc4e50a66 0x36c470f8d4f9836 0x388619c89669c3f)) (q (w 0x17042e781f91c3d 0x14cc0d883990796 0x34c459f41f99c36 0x156425888b31756) (w 0x24241604e238aae 0x2362484c0130e6e 0x1a3c70e88331566 0x389e60d8e2589d6))) (q (q (w 0x2334714caeb11a9 0x26fc4e3896b0bea 0x389e7138e2b92fa 0xdb41328bab0575) (w 0x215c1618a969c5b 0x189c5a886c50572 0x1b846668e2d0cfe 0x37f42a8854f0a66)) (q (w 0x289431a8796952f 0x2a5c4df89c71372 0x173c70f83990a66 0x14cc0fc83cf0b82) (w 0x7e60d883991c36 0x7e23cbc33912b9 0x6ec5d541f98d3e 0x6ee15d82b9007a)))) (q (q (q (w 0x1a3a54bcb6b1785 0xce44ed4a499492 0x12c40548b3e93b7 0x2f0e188830496d7) (w 0x251c4bb82d31491 0x44be8931177a 0x18c12580769493 0x92e06380c5065a)) (q (w 0x7e270dc1591999 0x239427641f98d46 0x4040de88e5802a 0x23b446c4e2d908e) (w 0x363c27586b11092 0x37fc4e48dbf0a66 0x20dc15282c30616 0x1846f88399031e))) (q (q (w 0x27242ac8dbe89d7 0x13ac00c8e2d1c5f 0xeac02f87531002 0x2392716c5d30796) (w 0x211c0de8e2f023a 0x23961e587531002 0x239400c8b6b1391 0x23961e585d31c5a)) (q (w 0xa941b383650b0d 0x153c00a42a38546 0x211c0de8dbb0aa2 0x70458b8e2a86cf) (w 0x15442a78d8d1192 0x2ac5b584ed0a66 0x239415183670032 0x1d4c40083cf0732))))) (q (q (q (q (w 0x174c1e585bd011e 0x2a12151c3ab00c2 0x6fc42980010256 0x3842066c847019a) (w 0x2dac09548e58002 0x14cc07088531c4a 0x644728dbf0962 0x23c02f8399019a)) (q (w 0x1842e983cb0b7a 0x2c5c6e040cd8756 0x38ae6df812b90a6 0x7044298c331c49) (w 0x14cc2a8854f1222 0x16f415180cd1c56 0x3361e585d30732 0x5d40bb8d9d0d89))) (q (q (w 0xe642998df1113a 0x6405484ea8547 0x9342ae84b10546 0x36f4224865700fa) (w 0x16c431383ab0796 0x20da151c5d3019a 0x36ec1b780190156 0xf3c70c84ed0afe)) (q (w 0x26fc2c587d289d7 0x37ec23484b912fa 0x21544768a6f1b16 0x363c6c686c510ae) (w 0xa8c27585330a9a 0x1d4c4008df10732 0x389a151c0cd0c4e 0x23245d9803d1a86)))) (q (q (q (w 0x12c42ac85570a66 0x16c41e583991b7e 0xa8c0ca812b0ba6 0x3361d58061019a) (w 0x2262095cb59108d 0xa6c5d942a399ae 0xb0415c8657007a 0xa8c09585b10892)) (q (w 0x383c2728497018a 0x4ae06683cb0ba6 0x15fc1b7836b053d 0xd9c0c584e91c32) (w 0xa6e1e783cb108e 0x5d2151c4430ef5 0x195c12680790316 0x16c4151813d0a9e))) (q (q (w 0x31c06280630536 0x174c0958dfd0e56 0x4ae06683a9079e 0x2ecc0ca805d0191) (w 0x125c0548b6b037a 0x15642ab84e51756 0xe644728dbf0962 0x4ac06683cb0ba6)) (q (w 0x2a415d81c2832b 0xdbc04080c90032 0x38642bf877b02b6 0x389a0dec3cf027a) (w 0x15442a788c90382 0x174c1cc81bd0a66 0xb0405488c4837b 0x4f4299854d1c4e)))))) (q (q (q (q (q (w 0x1cac0de85bd0546 0xe6409581951bfa 0x3341e783cb0ba6 0x26ba066c1f90362) (w 0x36c4261812b9b2a 0x6562998d8d1b1e 0x6541708e231391 0x15944c341bd93da)) (q (w 0x28ea14dcb171316 0xa6c4ce898f08d2 0x28fc1508a971b62 0xdac7028baf0156) (w 0x13b46dd815906de 0x38642bf84ad0896 0x1d4c1e78df10732 0x17243298b670796))) (q (q (w 0x37e46cb86c48157 0x6f4055829b8a66 0x17c1e58df10732 0x2ae2e48b670756) (w 0x357a0decaeb11b1 0xa8e0ee8b070152 0x38741b3c56512d1 0x384419c82a312ca)) (q (w 0x2c1c6a544439ba2 0x2dac0548737035e 0x12b425885590aae 0xf2c2e484970886) (w 0x12b20d7c0ab0732 0x63414f44438a9a 0x1b1c710897889d3 0x36bc40688570bc2)))) (q (q (q (w 0x640e381e302ee 0x18c27480c91bf2 0xdbc1b583710102 0x15fc1ee877b02b6) (w 0x37c41cc813d1c32 0x2d9c1d483cf07a2 0x2d9c151829b0b92 0xe640d785c9092e)) (q (w 0x2fba055c0ab1be2 0x37e46d28d9910aa 0x37f41e585c916ce 0xe6406680ab09de) (w 0xb02055c1f90362 0x23a2064c1b51bc2 0x32448440cd9396 0x4f639c89b28193))) (q (q (w 0x25a44aa82c90521 0x1e7400a8b86835f 0x25920e3c0130fde 0x25ea0f1c977119a) (w 0x78c3168969119a 0xb2416a891683f3 0x252c26089148537 0x2ae35180aa8547)) (q (w 0xdbe4b38a0512d1 0xce44bc8a0512f5 0xf21b8c9eb06de 0x42434743cb8152) (w 0xf4613c896a8213 0x61a055c69f0155 0x49c65e43dd8e8a 0x13ae1e7857e824f))))) (q (q (q (q (w 0xc14180823703e9 0x146458b8be68abb 0x16c616e829e8a33 0x8601e803f0041) (w 0x1cde13c82cd13b5 0x1b1239ccb6112f5 0x51427641f983f2 0x13fc4b747458296)) (q (w 0xf23a9c97f12ea 0x1144a9403d815a 0x1144aa40ad92f2 0xb0c55b479d92f6) (w 0x6d427682b90a66 0x3263bd8bab0192 0xa923f7c54d1b7d 0x1ce44bc48478162))) (q (q (w 0x17cc32f47399532 0x24f439b8966913b 0x2dfc70b473792f2 0x220449a48c59a82) (w 0x20d641a89469103 0x275a464c4bf1255 0x18b41658339170a 0x24b448a89450342)) (q (w 0x2366022895512a2 0x18b44eb82c51709 0x25644b68e1d0342 0x25fc4dd89c51286) (w 0x303405548e5952e 0x282c04788fc9213 0x275c50b491185d2 0x23b45be8a511c2a)))) (q (q (q (w 0x2c124edc8491086 0x21dc47388b50a7a 0x275c54c86c7086e 0x16743f88a511436) (w 0x1abc3a981190626 0x23146fc89db1bf6 0x24443518df116ce 0x24241cc83fb00c2)) (q (w 0x17442e583ab0362 0x20d23a9c0ab0b8a 0x20d654b88e511b2 0x17442e588e5959a) (w 0x374c3a980ab0b8a 0x172c2e885c50ea6 0x242447247538156 0x2ac2e580ab0ba2))) (q (q (w 0x1ce471480ac91cb 0x2ac2e288e49213 0xdcc125815c91cb 0x18c14f821b043e) (w 0x23940d88497018e 0xea419680ab05d2 0x1dc0e3424b8ea6 0x62c4edc07900f6)) (q (w 0x92c248851b054e 0x1744174832d107e 0x374c3a983a90156 0x172c47280ab0ba2) (w 0x1d14073424b8156 0x2ac2e2824a8e8b 0x1d44f440ab8d3e 0x1d4e5378dfa8497)))))))) (q (q (q (q (q (q (q (w 0x2aa472c4ff1311 0x18ac4e249eb8d4e 0x28fe706894293db 0x24ba54ccdf91741) (w 0x2bae13889691522 0x16f258bc4c71249 0x29fa5c2c4450892 0x1b125c3cb610c56)) (q (w 0x112433f4baf9bf2 0x278446a4bb38876 0x270c2f889bf1386 0x60c4994be7937e) (w 0x99400b4bef9292 0x30ce370854f06f2 0x173c52482db1c3d 0x14cc61986750b82))) (q (q (w 0x39c1608e1e8ceb 0x1b84132867f16a2 0x15442a6854f0a66 0x5c1e785c10b9e) (w 0x6c41cc854f0aa2 0x27ac35386a30036 0x32f62998e1e9867 0x32f46ff812117b9)) (q (w 0xcb44e485590cea 0xe941d1801d0362 0x1a8c2e085cf1492 0x1a9c4f58c330732) (w 0x7043a282c08ceb 0xdc406481dc8583 0x2f9c5b385d31bf2 0x2202064c3990d46)))) (q (q (q (w 0x2f9c1b78e25059a 0x363406485c90582 0x15342a88017074a 0xe4c00d83990a9e) (w 0x174a064c6a30a66 0x6563518195192a 0xdbc71282cd1be9 0x375c6ae41dd97ce)) (q (w 0x17242998d8d03ba 0x27242ac8017032a 0x19d406483a51b22 0x27ac0d883990d46) (w 0x25e2064c69f0d4e 0xe946de41958bea 0x46e08d84ea83bb 0x2702160c01b0726))) (q (q (w 0xb040ee436f8b16 0x172c064c9eb0192 0x235462a893c83bb 0xb0446a89528583) (w 0x266425d89268583 0x2d9c2ce43719316 0x215c4768df109d7 0x742518399175e)) (q (w 0x23944d643918722 0x19d667089b28947 0x37723a2c4490cad 0xe442e281c51416) (w 0xe461cc8e01003a 0x28dc6068df11211 0xe642e885330dbe 0x23140de8bae9103))))) (q (q (q (q (w 0x32c41b41bd9be6 0x374c171891100ba 0x22042e885c5037a 0x6c0d88399074a) (w 0x27ac35180c9003a 0x6f635381dd0a66 0x47408f805d13b9 0x1f41c841018202)) (q (w 0x194c6e98dad0202 0x46c2e885c51b7e 0x6f427686a70b96 0xe4c06486a30d3e) (w 0xe644f5801b003a 0x40627280c98362 0x26dc4b481a11b4d 0x3564114411b927e))) (q (q (w 0xe94055411f84d6 0x15ec1bc40ab8d4e 0x257c0d08dcc8363 0x6f649a8995132e) (w 0x2ac0808dbf0a31 0x2b346068cf483bb 0x366442a8baf1b5a 0x1a9c35184ef16ce)) (q (w 0x36fc2e885cb0732 0x40405580c903ba 0x17140ee40ab8d3e 0x29c44df40c98156) (w 0x66c38941019372 0x97a0bcc17904ea 0x124a0eec7150ec6 0x14446f443918a1e)))) (q (q (q (w 0x1cce00987328e27 0xdae2be836b0afd 0x1b1a2bfca6f1815 0x99412a48819582) (w 0x23966fc86c684ab 0x24ba484c0d702fd 0x18d40bf89d701ae 0x24244da417f8e6e)) (q (w 0x24b20bfc17f1276 0x254c4a8894518f2 0x27dc5288a1702fe 0x20e44188aa514de) (w 0x1b320bfcc351066 0xb4c64c47378a92 0xc4413982fe9213 0x207c5be8a709223))) (q (q (w 0x26624e4cd250862 0x1414384438f871e 0x202c42c49dd8a0e 0x29266b882ba93d7) (w 0x15fe42a87d30afd 0x2df452887fd1b99 0x1f4e31a88491086 0x5fa3fec1831a29)) (q (w 0x120c416417f8d4e 0x178c5f78bbd05ea 0x36dc68a8b1d165e 0x2acc537870b0bea) (w 0x65c1618bba85eb 0x215454f868f1626 0xbd4560c7ff1066 0x5fc5b386350d4e)))))) (q (q (q (q (q (w 0x24ec6d9895082ff 0x5fe5b3817f05eb 0x10c409d84c30a95 0x27dc55b85a90d8e) (w 0x1a3c4188a511072 0xf8c389857c9777 0x1c4e37084650a9a 0x127c38986271775)) (q (w 0x130c4d68dd9099a 0x20e453c89f710da 0x2b5c0c1868f0bde 0x254c49e898905a6) (w 0x5fc48188cb136a 0x35c3cc417f96ce 0x1c4e58984310276 0x29c25ddc3ad17d9))) (q (q (w 0x18d43ff885517e2 0x1540348cb697cf 0x10fc3d087a90f66 0x282420482150232) (w 0x34545738b1d165e 0x2acc537870b1b6e 0x24d456b894a97db 0x2f9c53886c50942)) (q (w 0x17d45f687ff10aa 0x11f45b384cd0c6a 0x187a17acb6705ea 0x1ea41d04bed8a1e) (w 0x2104353897897e3 0xb4c34788331576 0x5fc17a8953127a 0x29443898a7082ff)))) (q (q (q (w 0x20c40cf81a113ee 0x1a3c55b8a4f1072 0x250c6da895905a6 0x235c48789bb1382) (w 0x1b5430f417f82fe 0x1c4e36a86c085eb 0x1b020bfc69f02fd 0xe245014c33864a)) (q (w 0x2c8614082f91642 0xeca61ac2db0571 0x10c4252838b8716 0x326459087c49933) (w 0x1c643cd87af0686 0x6840cf803700de 0x2c8609d84310e16 0x239c48782db01b9))) (q (q (w 0x293c0d08ab71642 0x2acc5738a6f0c6a 0x20e44fb8a711066 0x1a3c4188a511626) (w 0x32f635088ea9643 0x372590c69f1641 0x2b0406ecab314de 0x335e68a892a9583)) (q (w 0x338616b8a9f039a 0x1cec1c482f90bd1 0x1ebc1a18c990766 0x4ec03787190f36) (w 0x1eb21a1c4310072 0xe241d983e90f6a 0xd0c11b8a031936 0x1c821a1c4310942))))) (q (q (q (q (w 0x10242b184890232 0x28946938b1d165e 0x2acc5378ae71256 0xd0a2b1c2d7099a) (w 0x33843f887f7140e 0x1ffc42a8a711626 0x18d45b384cd0ac6 0x23b466b4343859a)) (q (w 0x1b145c68857039a 0x243a0e6c2d70c6a 0x7341a188e71582 0x2c8434f82cd0586) (w 0x4644f241cd96ce 0x1d458982150812 0x289458e8b2f14e2 0x29bc4fb8a511a2a))) (q (q (w 0x20cc41c88311566 0x128425689348687 0x3743ff8a71075a 0x250c1a1868f0586) (w 0x1a7c29988df10de 0x10ac63a8cb68687 0x282420482150232 0x316468a8a25165e)) (q (w 0x1c2c537885711da 0x250a250c6c510aa 0x2df453884a10d3e 0x237c1a186c510ae) (w 0x133431a81cd10de 0x10b465b41cd82fe 0x14fc6c389aa8687 0x1eec1a18a091442)))) (q (q (q (w 0x102408c80550e12 0x2c74597821509de 0x29bc3858d15144a 0x223c46388ff1566) (w 0xb5c49145638a66 0x1a7c4dd479b8d1e 0x1e6c419856313cb 0x2c1418d4563899a)) (q (w 0x1e4c36286c90c76 0x2a943cd47938dea 0x102408c879310ae 0x289458e8b2f0302) (w 0xa0c5598a6f1a2a 0x1e4e44788c711fe 0x27923cdc8330f35 0x24ec2b1879b0f26))) (q (q (w 0x16720bfc17f039a 0x26220e6c39f0c12 0xb5c4924563962e 0x23823c9c93d0d1e) (w 0x2e2c055479b8436 0x140468640ab8732 0xe4426489ac91c3 0x20cc55980ab124a)) (q (w 0x2d9c0bf85630f26 0x5fe18c8b748157 0x1e4e01c80370b59 0x2acc30487d71739) (w 0x184c1f147d794de 0x2b06263892a93cb 0x2f6a573c40d0b39 0x2aa58bc19f0c82))))))) (q (q (q (q (w 0x22cc0dd40ab8d46 0xb6c1dd83b71ae2 0x73a590c4ad0377 0x8cc36382310476) (w 0x1ef63de845496eb 0x1b225c5c6071609 0x108263acaed160a 0x44ba4c9988c2)) (q (w 0x335e26489189937 0x25d2670c4c911b5 0x1a944bb4cf599ae 0x18fc1d885a89a1b) (w 0x357e0ac85849a87 0x2c741ce85070fc1 0x29bc43c8a25039a 0x162463c87ff1566))) (q (q (w 0x1f0458941cd8bea 0x3743ff8855153e 0x26fc0e6896b05b6 0x226c469890b1372) (w 0x255c0668b8e8f83 0x26e4353897d0f82 0x271c4df85f51282 0x2dfc08040cd931a)) (q (w 0x242c44d84a10d8a 0x4064dc89bf0c6a 0x13bc58e8a6f17cd 0x26fc6c48d9f0926) (w 0x40406684a18a66 0x26e426689c70d46 0x1f0634f80c90156 0x1282097c12f0ad5)))) (q (q (q (w 0x3345f68d9f1b7e 0x271c35181010a66 0x19c405589b9099a 0xa9a055c69f0f82) (w 0x1b8451940cd8252 0x4a638387088203 0x1c1a153c32709d1 0x2aa193c6551396)) (q (w 0xcb41ba40ab8b9e 0x128613682e70dc2 0x1572338cd1f1715 0xb8404b47c182fa) (w 0x9cc4a7409794c2 0x9cc4a547e192ea 0x22cc010487992e2 0x22ce170802191ba))) (q (q (w 0xcdc19c809712d5 0x272e00c80ca812f 0x2acc55d8b0f0f89 0x1f9e00b87e6961f) (w 0xcc630d83310d81 0x2e2e1328649194d 0x50a5f6c2731049 0x35f43724143829a)) (q (w 0x27405f4ca7995e 0x26642b2899c995f 0x262c2b2898e9afb 0x48409182a09b0f) (w 0x363626489269b13 0x4f42b289af0aca 0x1b1f 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,123157383282747),(2,123156577083445),(5,15089733908562725355524),(6,959378883501031605),(7,1153058409979240617),(8,968378385838825631),(9,113261375897747),(10,113261375938718),(11,113262785314974),(15,72543150109230114912059504),(16,7932973754488771240105),(17,120960573808661),(21,7748118180286484955518932774682630),(22,32644612943664154335805460),(23,16712081592),(24,1153045214429700177),(29,106663500726409),(30,106663500800151),(31,106663836401810),(32,109414427410578),(34,131952670105653),(35,1376393),(39,93090424327064095132295193),(40,1080962870575276073),(42,15089778950057228369924),(43,130306960498860),(44,107214464581781),(45,11437373172956055117849),(49,13691617436),(55,14942214005766452543494),(56,229255422951492),(57,2040049),(58,210030746722351),(59,106663500832914),(60,106664373272722),(61,113812473921682),(65,14647174186978827886626),(66,117269973957713831009583108),(71,94569275646117),(72,195720317820963),(73,11400367093168751435814),(74,11437233557519181594646),(75,626472622171467996876562227259),(82,136354475966584),(83,126033542186047456325828627),(85,1117025214377279707),(86,8855491099960051826794),(90,1013431426488434778),(95,10182981046451145187346),(100,129758010237125),(101,116558702747794),(102,8154307658476785270941),(107,1116927346164015145),(108,28317832031714857941190544562782150670487830790150),(109,11363446581224343371796),(110,1878102211830980715),(111,968380583385489559),(114,100066162565266),(115,117658348609682),(116,307032101584110996091390001156),(118,1342130966160039973),(125,7018411948854286449054533474811925),(128,8892344056810403340448),(132,4464382312605236477972),(135,3858156880637391879129872562009310750438457350),(136,210013633863759),(141,72544183289032227681075294),(142,102265185853589),(143,72846488413821338616414372),(147,1153025970023932053),(148,960756323050346804231322861572),(149,1080990369439522912),(151,106389051217826614904086559),(152,1387139475112747028),(154,11031495253841127014404),(155,14094852751220917452831),(158,138553498501241),(161,1153044112771252383),(163,873803341943267476),(167,8855482113653128855688),(170,14056689230934203318292),(174,123156108132508),(176,14765695171),(181,127006143865001),(182,12765570287955625025562),(184,102266259726501),(188,124825391345871549815398435),(191,1711436583582212125),(195,10773132750418941878306),(199,94569275629730),(200,584364524697841972512619298978),(201,98967590576290),(202,1053944575775580218),(206,93694961019345754533543961),(212,10846928735012546469922),(213,10847144907794660253730),(214,10847144912193109418018),(215,6247576424156337638436999453360148),(216,77379554485579865845629104),(221,968383333574025374),(222,886435798775245876927977603158),(225,819750800968704162),(226,1035923583082487970),(227,76171182108818195604684958),(230,38217840444967089187908114970323238916),(235,752757008528485587979675664392),(237,116560783286356),(238,277322144661395775843974905862),(241,14094348402495188680798),(243,116561924366499),(245,4612100382032457539620),(252,14094393462680987287646),(256,860289794953273506),(263,1342132618984276011),(265,14757800630218742456355),(273,103915929772194),(281,10920972421984172711972),(288,846779546565255325),(291,9445818463007429755055),(293,520010941697286677950813439790964336017412),(298,8892402604704668139686),(302,1369121227842879528),(303,1369155862660497452),(304,1369155862660481064),(311,1080961229026295973),(326,98966516719765),(333,100063678767157),(337,117659824758836),(339,842274297536159913),(341,1711436585461260333),(343,2292177235513468507785855307759638),(352,13135135721761327120452),(378,1139543211977195740),(403,68726657818669),(406,13691756725),(408,1153060609002799277),(417,12175278980096028401733),(424,113812272791734),(425,105015508500628),(428,1720433888440598590),(430,117660227412026),(433,112162334081172),(435,1080963974516498486),(437,1013431976714698941),(439,138554169589859),(440,131955758366832),(451,1878046129221296178),(453,1468220763093450823),(455,1080981572541161584),(456,123709756711108),(464,1459212463857246274),(469,116561924366530),(473,1468220762757849154),(483,8560325195777231667336),(485,106663500767381),(488,1116992771199557683),(493,127557241962632),(494,1541591888941272553707278082113540),(495,933444572722413705096765423620),(497,9445818464107209818285),(502,8781650092016235233475),(505,1058459725174702275),(507,1053954476615459010),(508,1053964922982588610),(510,92367097372725),(520,981897982089142466),(539,886437612311621332146138185824),(540,12215083159),(542,9445818463007429746864),(543,178126521458757),(544,122609439637699),(545,123709756727494),(551,1765458338164301890),(552,563016477834649641),(553,1513262256791076940),(554,1513271052884099148),(563,1080987069898670284),(566,2089298664070889265111775794298884),(573,1117021365884354671),(576,15827743316089871400992),(579,1603328202158407701),(590,13208364209366475989071),(592,8892344065607100440745),(593,8634085149369223168093),(595,83419239239165634297397269),(601,210564866211900),(603,1080987063388135509),(613,59152836550375828698353982974990712836),(616,1085491220020043936),(624,8892402629997261234345),(628,846777897163530409),(629,1603410125640269892),(645,1333096279584350225),(652,16644751572),(653,121510733455532),(661,25637150830),(664,13245041498890372005926),(677,1947346557762028715567063146561542),(686,6369414459848786694579663816376346),(689,128657088520298),(690,8389533799),(691,1612349146650714147),(692,9445818463007429755053),(695,210014304608303),(703,7768472397364624291697602515845179),(728,846777347407683748),(742,242662544862056434120058617881),(749,136905372786872),(751,1711436584052023325),(765,1121520016903847990),(766,1711436585461309485),(770,7870515798429806254981881165643780),(771,1711436584387567645),(774,2515296122368746694291070814126084),(778,139104127639708),(779,14056842373115293614154),(782,138554573168874),(783,1153054010859307228),(786,954864288220373155),(809,131957436268774),(810,195720250826797),(814,1657439569421647980),(822,13208377722364716572713),(824,63140865341167904900768945786106986500),(826,138553498501205),(837,237501088940082),(842,139104932913336),(860,11363464597822077575204),(882,14351864145614343290884),(883,140754199945385),(884,14499438098204019703812),(885,16712081633),(886,14647012050793696116740),(887,230905831366748),(888,14765695045),(889,14942159955973048942596),(890,14794631044877875544068),(891,15089787958356128956422),(892,4612194985665668808784),(893,199019188805674),(894,19932323896),(895,3514709),(896,3547433),(897,229253677752355),(898,210014304690223),(899,208915598319661),(900,14315015698961427202052),(901,3416427),(902,14610163604140780027908),(903,14794640053176776130566),(904,14942204997467551956996),(905,9335137998564702781628),(906,14351918195407746891782),(907,3088747),(908,14610172612439680614406),(909,130869835760325128897200163),(910,126034132481866612198375459),(911,107900798860221099312390203),(912,1947341606001797778061369811271684),(913,202317723713553),(914,9445818456959310553295),(915,3252501),(917,123709756711060),(918,3514649),(919,3186971),(920,3219739),(921,1117005968963780728),(923,1720435536634036255),(924,14094393464880010543198),(925,233103042428978),(926,231453774987314),(927,3514711),(928,3514715),(929,3219749),(930,1080995317913739438),(932,3252519),(936,3449129),(937,1878133001713328188),(939,23892639749),(940,3186987),(941,3219755),(943,1135034114589556822),(946,1085496718383702182),(950,136355213410394),(951,3449141),(954,3547445),(955,3383607),(957,128656686538949),(959,3547447),(961,3383611),(962,3416379),(966,3547451),(968,3219773),(969,196819494387719),(971,954863182198333499),(972,193137688850243785514731831302),(973,11476992165),(974,1080966177231274096),(975,3383643),(977,3219781),(978,3252549),(979,131404995747998),(981,3187015),(983,3252551),(985,3187019),(986,3219787),(988,3318091),(990,1747458233507364940),(992,52178243255081260602010120081843200026),(993,3416411),(994,229254751731762),(995,1711436585126076507),(996,3449173),(997,4464364296557258113044),(998,3383639),(999,4169446090902021226537),(1000,3219805),(1001,1715972625379713127),(1002,113261375897624),(1003,229256563843149),(1005,9298239979326845288572),(1008,1008908583192756275),(1010,11363460092572981239833),(1011,1008919577906888800),(1012,102816686710948),(1014,3514721),(1015,1049462422934053061),(1017,567611759402302399128500322556890023329796),(1018,1342104578082299938),(1019,3481957),(1022,1603350194001715241),(1024,121510263562434),(1025,1071983719337287846),(1028,1896077572711030825),(1029,3481963),(1031,1603402427918024807),(1033,15385543905566645510197),(1034,8892371098751414485046),(1035,7748157799204035661956604951134214),(1040,13577312605488510902349),(1041,954869784503271508),(1042,227055728476210),(1043,11363577187812761837597),(1044,963883581633183830),(1045,1603340847884378153),(1046,1878059875398467634),(1047,16711999672),(1050,76171182108807199683149992),(1051,828761848514101396),(1054,1153045213624393821),(1055,959367887847751827),(1056,11363757331797856657449),(1058,136901748498596),(1059,103366241058837),(1063,1612350796187099174),(1064,14094465490586465845309),(1065,9150666026737168875640),(1070,544997684500004920),(1071,11585118262331840045082),(1072,210019539492951),(1073,136905372786913),(1075,1657393389933281360),(1076,11437233557518980210713),(1078,886454532439454422123831173156),(1080,37782916625420250870333460),(1082,1711436583985127484),(1084,963872586918969395),(1086,14021128846211247677481),(1088,563010433809350718),(1089,206716306628649),(1090,208922041360492),(1092,14094708618988599263263),(1094,210470662604424519479910858758),(1096,104576178997238185388007450),(1098,4612194957624632320041),(1100,16644833494),(1102,13577366650333441122352),(1104,15034138745),(1106,11363464596172608577555),(1107,15385070979222629425188),(1109,981884780365406231),(1111,13134590733973505613865),(1113,968380585264734377),(1115,14462675240287337824262),(1117,959381083128357000),(1119,959381083598143624),(1122,76170960747878315168432252),(1124,138546787393623),(1126,210013029621815),(1128,131957099831405),(1130,195720318378052),(1132,72544035498905756378816562),(1134,855785096552456355),(1136,208915598680141),(1138,1720507014756220990),(1140,1711436585125765173),(1142,3449189),(1144,210013633912911),(1146,93090424327065194845323289),(1148,16712081639),(1150,69521056876091379293683876),(1152,98966986522773),(1154,1396148323836420134),(1156,98964167139369),(1158,113262516822174),(1160,11585118262331840045098),(1252,4169450608248899756111),(1253,116559172567189),(1254,207266331328604),(1255,14462598659850004201478),(1256,1582191371073917402547305542893572),(1257,2089281327771555914135819929124868),(1258,15503966423),(1259,210014103363639),(1260,2761035),(1261,9298240003517040574610),(1262,117270416607518954876960772),(1263,544968543952085028),(1264,196270409736286),(1265,14462675234789779685392),(1266,9445818464107142709421),(1267,14499483139698522718212),(1268,1582216129875072045039775274549252),(1269,3137899),(1270,1135039055815106667),(1271,93695551328666912121307177),(1272,32644797429120389653872681),(1273,207265190395972),(1274,11363865416539444756516),(1275,3481959),(1276,2941239),(1277,272379151208766884959312298022),(1278,102266125508775),(1279,3088741),(1280,51132928401425),(1281,1630363545428901930),(1282,62129588387908),(1283,3383659),(1284,1630371791967707210),(1285,1121500773102297254),(1286,1630365194897940522),(1287,2711877),(1288,495455339551440964),(1289,1769969080590188548),(1290,231452701007907),(1291,108207494967665988298145850),(1292,195720318345252),(1293,3383655),(1294,14362566807),(1295,11363757331797856657444),(1296,14352066847730554765318),(1297,136905372795105),(1298,1603407919570575428),(1299,116554340130821),(1300,127008022798502),(1301,9445746393866908729503),(1302,136905372795061),(1303,109411956125732189210689610),(1304,195718640336932),(1305,9445818436615727816864),(1306,15503909014),(1307,17181909175),(1308,1387139475112869893),(1309,486442641329258546),(1310,544992184458739750),(1311,1135006073419169829),(1312,140754200363191),(1313,139104932921527),(1314,3088681),(1315,195719982514212),(1316,927842690590482582),(1317,1711436584387829820),(1318,3088753),(1319,544996034964029478),(1320,3383679),(1321,3137913),(1322,544997684231520312),(1323,139103322153156),(1324,32644797429120939409686569),(1325,31132348864501445294325780),(1326,16711590057),(1327,16980582584),(1328,16980213949),(1329,9445818437715239444640),(1330,104465887043734),(1331,210013231210558),(1332,33249260510079333622497321),(1333,25637412926),(1334,16712007905),(1335,3416445),(1336,196819762864198),(1337,25636249679),(1338,120960574922947),(1339,169881123831858),(1340,3481897),(1341,1121500773102297238),(1342,4464607518428148195369),(1343,1724940787072729136),(1344,1711436585461309493),(1345,9445872480910902206624),(1346,74962256307206961366515768),(1347,210014304976975),(1348,25300811838),(1349,932357836096700611),(1350,188421),(1351,1603350194404778020),(1352,1603343596931948585),(1353,25636233278),(1354,1008926177526521949),(1355,102266796671027),(1356,1716003415128850526),(1357,210012828524606),(1358,25703686200),(1359,196819762864166),(1360,11363577187812560371741),(1361,3137917),(1362,3449209),(1363,14765695181),(1364,15101239501),(1365,127008492937366),(1366,17181909233),(1367,16712007849),(1368,139104396091548),(1369,3416421),(1370,15532464787827211018276),(1371,66527836225592),(1372,122603667570744),(1373,3416373),(1374,17181909173),(1375,16712007737),(1376,138546787590229),(1377,140754199961781),(1378,1720433887635169342),(1379,140754200436967),(1380,1630365194897940554),(1381,130857454854359),(1382,16711950519),(1383,569483248557709473859642834972),(1384,210014305083454),(1385,1085498367583641769),(1386,102816686727318),(1387,544994935116832809),(1388,196820165517350),(1389,1270064574820999191),(1390,196819494158374),(1391,196819964190790),(1392,196820165517382),(1393,139103322153108),(1394,77380587593332631719747760),(1395,1603335349655412804),(1396,37782326334113491792052260),(1397,107603253202604875472871475),(1398,210013633888335),(1399,34156102471260893585268777),(1400,27918278712),(1401,123709488226454),(1402,128651249950725),(1403,1720428389808431159),(1404,77380144857966264442429647),(1405,139100570427540),(1406,1153024870512320663),(1407,1139547060199948383),(1408,1035950524204638402),(1409,1067481769648562348),(1410,1582216135013560243774555336785924),(1411,104465886945446),(1412,196828621234246),(1413,1153022671489073213),(1414,4612181464967960551479),(1415,126034132639500296744484900),(1416,9445818460807802511536),(1417,210013902397502),(1418,470968576149796767899684002923542193684484),(1419,196819493969961),(1420,9335137999664952508589),(1421,8302039254095380144290),(1422,208915598762076),(1423,15532644931812305838116),(1424,999917327058641054),(1425,130857387475113),(1426,52178243255081865064906414398525161498),(1427,7343049350197241128486661276581930),(1428,11437260579666835972118),(1429,195720653922372),(1430,4058562950183015301158),(1431,208915598762044),(1432,195720251088973),(1433,563016481458847800),(1434,1711436585126076501),(1435,14020340737721699901547),(1436,24764162104),(1437,1612420065151172646),(1438,9445579743086698168480),(1439,118210520432786),(1440,2089303612203088261587729672962052),(1441,1121499673590669476),(1442,4464621033075992297528),(1443,1720437187243941975),(1444,231454446207012),(1445,122060220588191),(1446,226506643882020),(1447,210563725279268),(1448,131405465313438),(1449,544994935116857380),(1450,170980635459634),(1451,1044962120432017571),(1452,1071983718196240547),(1453,1153058409979224233),(1454,16712081589),(1455,231454446207044),(1456,210014305083486),(1457,8560329686730864517286),(1458,13208364209366475661353),(1459,15705358435),(1460,14295400541),(1461,968382784556253333),(1462,138546787311701),(1463,1085495068646228104),(1464,855784546662473897),(1465,1612349146650828835),(1466,14094645568593279131684),(1467,93090424309049696622772249),(1468,881506398875245757379910189092),(1469,17181909223),(1470,3449191),(1471,3137895),(1472,3449143),(1473,3137847),(1474,127008559980710),(1475,508966138702184496),(1476,4169446102448839639090),(1477,77380144844449417641975969),(1478,58830785069094),(1479,1603340847884443689),(1480,1121528812326649992),(1481,131956429430987),(1482,1612350796187099206),(1483,1711436584052023349),(1484,210564866080828),(1485,563016481123303480),(1486,195720318345284),(1487,16711614633),(1488,25569378398),(1489,1067456478129332397),(1490,563016480049299512),(1491,563010433809367132),(1492,4169459615996366512183),(1493,113261375897751),(1494,230905831194684),(1495,1720507014756221022),(1496,272379151208766884959312298025),(1497,9445818463006825767088),(1498,1711436585461702748),(1499,4612172461069388365874),(1500,3481969),(1501,14429184071),(1502,837768498012176421),(1503,64079857656638373778071698),(1504,1071984270166532259),(1505,94905288791508336031121434),(1506,141299929243814),(1507,139103322218668),(1508,139103053717676),(1509,1139515721233211549),(1510,210012559826975),(1511,131957302050973),(1512,1414163272303042586),(1513,11363460092572981370921),(1514,1724175665335251888982071854546948),(1515,1040435979876753577),(1516,107606351922296704683245572),(1517,196819964190758),(1518,123160268906652),(1519,1085498367651094704),(1520,981901272838471763),(1521,210013633830991),(1522,136904701313193),(1523,228712847859815),(1524,130857387614377),(1525,1153058409308160169),(1526,1860040527677186101),(1527,954862088324022309),(1528,1837514832556367938),(1529,123159530381396),(1530,1720571884666208359),(1531,9445746380121671336093),(1532,1067465824917815432),(1533,563012083009699932),(1534,1053942376752324662),(1535,210013902397534),(1536,17181909161),(1537,1720433888440623195),(1538,16712081577),(1539,9445818464106941358256),(1540,562165081495519316631958159016609311752198),(1541,1711436585461702716),(1542,16711950517),(1543,954863184681533497),(1544,93090719474970923953963037),(1545,93091900048575593386844185),(1546,210013230948383),(1547,210013230915615),(1548,11437481256048577101871),(1549,100066833408057),(1550,1711436584051974173),(1551,1711436584387518493),(1552,230905831325756),(1553,132507057873052),(1554,77380144799411771899748512),(1555,9445746393866909114528),(1556,117110337872029),(1557,127558315794568),(1558,93091900048575592447320089),(1559,11437260581316170539046),(1560,123159933796447),(1561,1153060608667254971),(1562,104465887043750),(1563,31132348864501445294366740),(1564,14647124667723489001476),(1565,1751954682080706564),(1566,126458065084500),(1567,15385620501941931622450),(1568,4058747612061388652585),(1569,441402797100351538),(1570,3615985221895981555762),(1571,1153058409979633848),(1572,15033098325),(1573,15034138709),(1574,15034138836),(1575,1135030265762709628),(1576,1878054926186668085),(1577,104575551794423932041486355),(1578,1603340845535633449),(1579,98962556772404),(1580,563010433742258268),(1581,15121510078609214046209153087049875460),(1582,14429184023),(1583,4058725100662133604402),(1584,104575662488404121520398365),(1585,1135024762164027489),(1586,756651470199521301),(1587,1085495068646211720),(1588,27918188638),(1589,1396148323836420118),(1590,210012828319775),(1591,14094708618988599263279),(1592,11363613216609780801565),(1593,38365611197765780921311502653806152128594427559940),(1594,63472726119674608206348597806191656964),(1595,15121652085187000624538223610226065412),(1596,1612347497383387177),(1597,11363739317399145783337),(1598,1044962122177134807),(1599,33249076024624198285975602),(1600,1878054926790713394),(1601,1878059874593038386),(1602,64379764447928394629660708),(1603,3137883),(1604,126038375449184045097173033),(1605,32644797429122588878479401),(1606,77379517452468584166178972),(1607,210013029621791),(1608,756671261677363240),(1609,144292685089085652270550895188233391587332),(1610,104465886994601),(1611,544987235918217271),(1612,8892393614000101343428),(1613,1008908583193346144),(1614,8781690615065019236521),(1615,139102851514458),(1616,210014305001551),(1617,34156102471260893316792361),(1618,1720437187243892823),(1619,8377598313280522735265044985069572),(1620,139100368961684),(1621,123160134688926),(1622,1720437187243630647),(1623,10182981076687983411221),(1624,188185324230183448801647394820),(1625,1085496718383702214),(1626,132506923622615),(1627,12175256455500821782597),(1628,1657386792662081613),(1629,1139515721300426910),(1630,16979017745),(1631,7010609525906457469077),(1632,1080962875004870708),(1633,1896069325031907378),(1634,210014103625815),(1635,1823999633479925784),(1636,4103490942438558604681512558470662736918396932),(1637,23891640325),(1638,132506252443808),(1639,136355146301539),(1640,1333096278779002897),(1641,9335137998565172445353),(1642,486442641329111076),(1643,102262702350394),(1644,1080992568462663776),(1645,15348659377334850609202),(1646,1008908583193346100),(1647,1071984270166581417),(1648,8120967185),(1649,1053965465556934752),(1650,130857387614374),(1651,12212095882857438904326),(1652,132507124949207),(1653,1878060973500547109),(1654,116561320050837),(1655,128654940856372),(1656,120408603852852),(1657,8486331036854419472534),(1658,123157785550906),(1659,1396148323769171990),(1660,9445818464107210014889),(1661,103366375415956),(1662,228705801035831),(1663,107605761446326966176481300),(1664,127006345191593),(1665,90069069184355891866329122),(1666,544968544220520489),(1667,1711436585126027349),(1668,563012082405703748),(1669,1765472632016846924),(1670,129208052138042),(1671,1008859096914763817),(1672,954809304316551209),(1673,77380587593335932133900513),(1674,195721459228708),(1675,954864288220348567),(1676,113944690002938164670849074),(1677,25569247294),(1678,4612122917623183138869),(1679,208915598368813),(1680,123157382897716),(1681,98964167368756),(1682,1657386792527847503),(1683,1603350193733214249),(1684,14462598669197799194630),(1685,210014304657455),(1686,846777897163497635),(1687,9445818463005818880169),(1688,855785096552505507),(1689,6715425557287482589209),(1690,1333096279584350215),(1691,1071983718196240559),(1692,136901278638132),(1693,1053968768722395188),(1694,14899929295),(1695,15101255887),(1696,108208159068491229607297148),(1697,1612345298024849487),(1698,210563859537958),(1699,495452590168326182),(1700,123709890928812),(1701,100066162565269),(1702,8486511180289757937703),(1703,206720401211513),(1704,1067456477927940244),(1705,269893900405549592242462785540),(1706,102816686727334),(1707,145655974592827369775372087065332959723524),(1708,13691756731),(1709,8892398125847408255189),(1710,1040435979876753583),(1711,1153045214564843679),(1712,16711606441),(1713,1040432131384615062),(1714,1071983719336976550),(1715,1878069771338784859),(1716,8523364145386782736542),(1717,1040435979809628329),(1718,1076489519061254295),(1719,1040449724778799287),(1720,113262516953269),(1721,69823399142077063319019656),(1722,8560329682882506596518),(1723,132506654793897),(1724,126451958202465),(1725,1697919189106729001),(1726,1135039061854838870),(1727,9445561728687853133984),(1728,13208350698567593484329),(1729,1135019818724311220),(1730,9298194960917522522197),(1731,1135039061720621140),(1732,101167217778845),(1733,13135162773048992120900),(1734,131949516423265),(1735,1135039062526074983),(1737,1135043461647220856),(1739,210563725279300),(1741,16980582583),(1743,1117015867252473951),(1744,9298212981914578173990),(1745,1607847196559679575),(1747,8855491124144743628838),(1748,1080987070233444447),(1749,1035951073959657567),(1754,1135035764393869423),(1756,824258248953856148),(1760,8855392020768249675860),(1761,103366375415972),(1762,112162468438180),(1763,8486457095857577295910),(1764,4464621031426389106729),(1765,1080981572541087827),(1766,1612349146919657510),(1767,13135216819544397938756),(1769,76171182108828090672513192),(1770,7859231810341714550933),(1773,1080966173539754042),(1775,1040440378392961190),(1777,116560715784250),(1778,8892402629996791333040),(1779,102261091639354),(1781,4464575970687882510377),(1782,1724937488067649577),(1783,114857103286218826661691484),(1784,138554573144173),(1787,136901815607444),(1788,131957100691567),(1789,1711499815500619836),(1791,824258248886730900),(1793,8265096210409544024148),(1795,8191322743263917785246),(1796,16712081591),(1797,968387181260587166),(1801,64382827039860022221922453),(1804,9445782428162425848005),(1805,132506252443807),(1806,1135009372893577279)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2473926 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x363c6bccd791355 0x364626389269b1f 0x364a594c2c91651 0x2ac6c385651b22) (w 0x1fbe3f783909b2b 0x1fbc6be84c1124d 0x2ac6c98d950aca 0x364c5608d869b2b)) (q (w 0x35f26ccc0ab1b2a 0x36643f7892b0982 0x36560558d951b26 0x36664c384c71245) (w 0x130449147ef8fde 0x364c3f78d9d932a 0x26ba3f7c0ab1b2a 0x363c6c94d8d9b1a))) (q (q (w 0x1fca055c0ab0fde 0x1fbe53786b1050a 0x31a23f9cd911315 0xb5448c4c6998a2) (w 0x130c4904d8f928e 0x2522261cbf3098e 0xc2c3604bf39a46 0x365626489249b23)) (q (w 0x2232055c69f0155 0x8bc32f4da5816e 0x27dc5dc862f17b6 0x36be0ad85829b5b) (w 0x2102251c4a31381 0xc444f84db185a6 0x107424949f184f2 0x263c25d899c9b67)))) (q (q (q (w 0x28be2c88a2e9b6f 0x16c20bac5eb02e9 0x102457345b1831a 0x2b9e661899a8bd7) (w 0xac2661c0bd1b49 0x13a26d2c0d50596 0x18d44cb400d801a 0x1e5e3cb896e9b77)) (q (w 0x27c26dec01b01c9 0x257449989490bea 0x2aa4f8c96f1312 0xcdc5054dbf8b96) (w 0x215454f8b13032e 0x1ffa6e8c0dd0ffe 0x12b44ce4dd781ba 0x33de0d08cf69bb3))) (q (q (w 0x35f46c38565096d 0x15946e889bc896f 0x36fc25b4dd185be 0x303405544b7989e) (w 0x374405544b7896e 0x25a2627cdbf0d46 0x241c4c5893f039a 0x15944de8897119e)) (q (w 0x17446df86a3189e 0xf2c41b41cd8156 0x374616f88fc989f 0x5dc6e88cf712d9) (w 0x201c559877f0b3e 0x33c1d68adf0ffe 0x1a8c2578df1095a 0x18b44bf80ab1286))))) (q (q (q (q (w 0x16246df89c5096e 0x73605585d1039a 0x282a00fc015003d 0x12de03e834d038a) (w 0x33cc25b8b2101cd 0x126441f85171baa 0x18740648d610926 0x7346df82df0d46)) (q (w 0x36a408d44b78156 0x1ffc5598a8e8237 0xedc08d8df90b52 0x62c4ed8397075a) (w 0x2d9c273829f02ee 0x231428b832d0a36 0x124c24c80c505d2 0x1a8c30e80c90722))) (q (q (w 0x7340558dbf096e 0x145c006851a8237 0x1a8c30e80c90926 0x46c17581cd1b7e) (w 0x36dc495400d8156 0x73631689c48237 0x1f6a175c5651b95 0x36fc006879d0aca)) (q (w 0x1b342a48714801b 0x2a844578b050e12 0x1dd43f88b171a86 0x1a2c41287ff10aa) (w 0x9cc2c4846918a2 0x250c4ce8a3f039a 0x235c48789c5131e 0x3225bc97f113e)))) (q (q (q (w 0x1872006c0ab0ba2 0x139e1c880c90d46 0x146e16282d1122d 0x17440bb8dd112c9) (w 0x23b45288d1513ae 0x26ac59a88491086 0x30344dd85f3130e 0x26dc35189b51bf2)) (q (w 0x2ac00689771b7e 0x25442e88044907f 0x36fc055883f115f 0x2cfa41fc00d12ee) (w 0x26544b283b71baa 0x11345a389d707aa 0x31406e86f910aa 0xba402384ef0a2e))) (q (q (w 0x187406484930932 0x25dc35189b51bf2 0x26dc2ff80ab107e 0x174400689bb1b7e) (w 0x139c4d588af0156 0x3441f89770156 0x33ca006c69f1b7e 0xba434d44e781c2)) (q (w 0x379a41fc00d0df3 0x1a4a457ce030002 0x105c3414a8f801a 0x2cd6006869a9643) (w 0x1a62590c41f1641 0xb7c34c4cf7801a 0x20fe36e883e9b6f 0x24a59ac6dd1669)))))) (q (q (q (q (q (w 0x258c6a688410672 0x26cc4ba894f1272 0xb0c17682e3115e 0x374a049c83f166a) (w 0x26ca41fc2e905da 0x20fc67b412b8256 0x1b6c54740938126 0x12ec48c48af8126)) (q (w 0x2cd625d8922951f 0x20d267bcd87130d 0x3434d82e905da 0x290404986df115e) (w 0x24e04986df001a 0x1a4a367c6cf0d25 0x1a7c04948358da2 0x22be04c855c8127))) (q (q (w 0x3732520c53b17fd 0x15a31cc639034e 0xe4c2084057844e 0x10461ff8cb68727) (w 0xd0a65bc2db15f5 0xd2c64a434387fe 0xcc636b8330992b 0x2c625e1c2731785)) (q (w 0x16540bc4b198c36 0x1656139887082f3 0x3602438c6e11a25 0xeec6b94d138b22) (w 0x47e030811e9a9b 0x1422bbc5771715 0x5c0e340518506 0x77604581dc838f)))) (q (q (q (w 0x33225c5cccb17b1 0x332c2654bd98e46 0x90619482408997 0x139a002c5610009) (w 0x17f430243298032 0x15fe2f9857e89cf 0x2862302c0270fdd 0x2b923f7c603030a)) (q (w 0x202c39d4ae588c2 0x35ce04985189993 0x208a6c0c36d0d05 0x36fe0098017002a) (w 0x25fa6e5caa31199 0x11941234dd19bb6 0x2962123c6db0b96 0xb8c4f846db8586))) (q (q (w 0x2f7c34d8c050c92 0x361c13286df0b96 0xba4f8cdbf131e 0x1b7c2328ccd1b02) (w 0x2e5c47484ef0bde 0x9cc23488251086 0x17bc36d89349b03 0x20a41238c05005e)) (q (w 0x172c18882731b02 0x301402383c6848f 0x91c4f843c788ca 0x241c63a42478506) (w 0x14142ff88cf112e 0x2e5c0bf88e90e0e 0x20943e2884310aa 0x27c4123827305d6))))) (q (q (q (q (w 0xa0c2a8854f0a66 0xbae2e583c6848f 0x1a6c2e887ef096d 0x7343668e1d05c6) (w 0x1fc442a82eb138a 0x267423488250f8a 0xa0c36f89f1048e 0x31342a785510a66)) (q (w 0x91e34f82731ae6 0x91c4b88a8f12dd 0x261c59a8994848f 0x30040224247848e) (w 0x153c36f82eb078f 0x12dc2c48976896f 0x91e6b98c4d048e 0x33c225bc2791889))) (q (q (w 0x153c17589550aca 0x12da175c09312a2 0xd9c4b645518b12 0x1b2e6fc86ca86cf) (w 0x215213ec27d0dd9 0xcdc6a346db81ba 0x5560aa86b293e3 0x2a3e4b385f112d1)) (q (w 0xf641eb841508cd 0x1ac42fa84a2966b 0x38c5d544a38d66 0x31d61638b76988b) (w 0x224c465890313d1 0x25b40d08da09127 0x1aba678c9bb1286 0x33c427f8a999532)))) (q (q (q (w 0x254466089589ae7 0xf545c983969983 0x11c69889db076e 0x3246b983290696) (w 0x187441f8b9f0d32 0x33dc0e3812b1be2 0x14cc35180730d3e 0x1a9c04985590aae)) (q (w 0xd9c4b24329989a 0x248c2b28926907f 0x23d613888f49727 0x25da5cfcd7d1329) (w 0x30341754d739ba2 0x91e19486a7048e 0x1b220c9c2250325 0x68459642eb8966))) (q (q (w 0x16442f144b384e2 0x36065c9892a9afb 0x24a6c3c45d0b09 0xca4123854d0d4e) (w 0x16e45a885b48127 0xca61e284ac848f 0xfe01f80410b71 0x162c2f089eb0d8d)) (q (w 0x195a2dcc62b0be2 0x1e9c2db465784a6 0x16d26dfc247121a 0x1b126e8c4450892) (w 0x30bc4b44b999732 0x2efc41b4ddd92f6 0x6e41728d74977f 0x337e3288cde9aeb))))))) (q (q (q (q (q (q (w 0x24946f0c4bf132d 0x37a625f89989bcf 0x6426f9c927135e 0x6dc2dd4191840a) (w 0x26fc2fa89c6836f 0x256456b8942840b 0x10fc50784108b77 0x37d63858d7c941f)) (q (w 0x27ce34785ef13e5 0x34ce14d8d331229 0x35426fecadf1375 0x142c46f4d5180ae) (w 0x32ac1bc4e0191c6 0x253c54889389c07 0x17240db4e05935a 0x89c0918334836f))) (q (q (w 0xdd41bd8d59065a 0xcd60d38bda8247 0xcd2101c21b0405 0x2774273421b8c5e) (w 0x1d4c41943358bfa 0x5c00f44e78d1e 0x8841138378803f 0x1d4e3158ac88c5f)) (q (w 0x16564be859512ad 0x27764b988e91299 0x24a5edc22500c5 0x30e43904e0d97ca) (w 0xa1418c87c50e1a 0x162c58e8b2f0bd6 0x34540be865514de 0x2cc14942859566)))) (q (q (q (w 0x2d8a707c2d504ee 0x26425ebcbd70372 0xf52708c46b08d2 0x213c4df43b5876a) (w 0x1e9a70ac9c31372 0x171c6ba4e17869a 0x26cc278898e9aeb 0xeca278ca951352)) (q (w 0x17fc58f43818702 0x6e45144a958306 0x21630080849c3f 0x352a710c4e900c5) (w 0x1b4c6004e238296 0x100c0868d529c4b 0x1b12201c6af0d66 0x38445f04e27839a))) (q (q (w 0x26a42fa89a297c3 0x2ff65fe896c9c53 0x2f865f08e111301 0x28b2708c6a51359) (w 0x1a8c2514a2d8b7e 0x38ae35289248947 0x2efe41b80a9177d 0x3082716c5371351)) (q (w 0xb9c1534c21963e 0x38be36f8c00854f 0x18de1f286370bc1 0x3744123814b0961) (w 0x12ac0a582469c63 0x2ac40638ae28957 0x11942e083d89c67 0x382e00a8e0a9c6b))))) (q (q (q (q (w 0x1f542608b3f1051 0x38de00a80170026 0x1cca71cc46507a9 0x117c45f47339c6e) (w 0x2dbe2e58b6e9c6f 0x382c41484bb0fa9 0x5400b80131046 0x20bc52f81c69047)) (q (w 0x124a705c65b0e66 0x1f5270cc51f1c32 0x157c70c87e7097e 0x2eac02084b11052) (w 0x5c00a80130d26 0x276c41187330d3e 0x5c00a801316f6 0x71a349c65b0e66))) (q (q (w 0x1a4459a8835007e 0x10401d8e0b0d26 0x1ccc00a80170026 0x2dbc3f3403f8cb6) (w 0x20a4020803b097e 0x5400b8733167e 0x1f5401f801f0026 0x9b42e78bde8027)) (q (w 0x18fc21885ae802b 0x684482401795da 0x864074401f859a 0xee149828f022a) (w 0x2cd201fc5ff0f8d 0x17144ea80419856 0x1dc00940e9877e 0x1e6a03bc07b00f2)))) (q (q (q (w 0xb7c150407997ca 0x71e1748a5e80f7 0x257a166c6df0d35 0xe6452d42df998a) (w 0x147c57184930162 0x3e42ae45af8306 0x1b1411f86c88d23 0xdc04a88b4847f)) (q (w 0x27e400f4095806a 0x11ac5db469398f2 0x233462e8c6a8e67 0x18a3eaca510eee) (w 0x124c24b83a9018e 0x1b6453083768fcf 0x34a439b89ce9047 0x12d658d84b48e6f))) (q (q (w 0x1936326864b0025 0xde2414c9fd0ec9 0x17b24edcd590692 0x19f420786a51052) (w 0x20a632280610c22 0x296e35785411b95 0x2cd64188a510e71 0xb9c614832d1c41)) (q (w 0x107420f8492967f 0x35aa615cb3f1757 0x18ac4e14c5d9ae2 0x171c36986f89c17) (w 0x16dc0ec81428df3 0x12bc6e887450026 0x98c6df837483b3 0x17240ec808100fa)))))) (q (q (q (q (q (w 0x30405486151562 0xcbc1738afb053e 0x362451940c18d6e 0x1a7415080cb179e) (w 0x1adc615832f05ce 0x1be461585190182 0x32e0ef837c8183 0x4a0ecc5411339)) (q (w 0x194400941df8692 0x14dc4c242638c9e 0x1be629b8dca8d6f 0x2c8a3a2c3bf0a31) (w 0x12c4256814b1ada 0x30430e85190e8a 0x91e6e8824695f7 0xd8a6dfc225031d))) (q (q (w 0x10745fc4dcb8152 0x2bec0238dbf1b96 0x6428c87450962 0x2fe62e0824695f7) (w 0x14646e5ce310959 0xe4c1ea4dd18e8a 0x27f404085ed081e 0x1ce46b685bd0386)) (q (w 0xa641b1831f0656 0x12c40a58533189e 0x377a0e1c047095a 0x15d40098379049e) (w 0xf5421d84670ae6 0x63c030821f0756 0x2a45fc8019054a 0x11c256814b0036)))) (q (q (q (w 0x20c452881c30962 0x2fe457d80190d1e 0x12b40a5801b0152 0x1d1425880e11836) (w 0x2a66e885c90a32 0x70e400856d07a9 0x25f2127c6d90d81 0x2e044df8c6b0d4a)) (q (w 0x341c5d388490c56 0x270c4e385ff09f2 0xd8e197824e8533 0xb2c4d881c30532) (w 0x269c4b58941098a 0x33c0548929131a 0x2fe457d80e10a66 0x12b4258814b0036))) (q (q (w 0x172402387450a32 0x130c05240a99ba2 0x195c16d8d5c814b 0x91c69b85c10ca2) (w 0x154c054801301ca 0x12c4256814b0a9a 0x2a605285190e8a 0x2d120e1c4190c41)) (q (w 0x18ac49242998be2 0x31c29084968727 0x12c425584ac8757 0x10662568553081f) (w 0x13044cc44c38786 0xe941e94521924e 0x32022b9c3b90adb 0x1b846d745938b26))))) (q (q (q (q (w 0x190419d86c68caf 0x2bee6c4815c8e8b 0x31d25fcce271375 0x30c03b4c7584e2) (w 0x2e9e29b8ba68187 0x1fd2640c62d1989 0x17c45c38a0d162a 0x1bb43ae87b707d6)) (q (w 0x136c39180a30856 0x1f0c3858bb902da 0x1b140b4885510b2 0x18b4570873d0f26) (w 0xa45be846b15b2 0x28e2c4839d073e 0x200a0b4c2e115a9 0x2d54617464f8c9e))) (q (q (w 0xe6c4f347b784f2 0x163c0d5439b8dd2 0x185c35748038b12 0x191c32480128c2f) (w 0xb745b18d6a8c93 0x2d563a0878a962b 0x12b2643cc8709b9 0x1d044084d898082)) (q (w 0x1c4e28f87129b5f 0x24b26bfc2651afd 0x159449d4c919922 0x377e2fa893c9ba3) (w 0x107c1128c230c45 0x2d265a4881e9c33 0x1ee403785450685 0x1ee621681f30ec2)))) (q (q (q (w 0xefc4ea8449081d 0x15044d0440f8b8a 0xce41ac4e21932a 0x2be057807686b3) (w 0x1962713c76b0d71 0x2a5a718c07f00fa 0x352c24c4e3b8d42 0x1b3e2e586ce9c7b)) (q (w 0x38fe49b846b1265 0x39064d0846b130d 0x298235bc6b71305 0xf946ab4e438a46) (w 0x39160d98a289aaf 0x26244c38ca312b9 0x26ba651c98b1266 0x4a723c9ad0be2))) (q (q (w 0xf0c2da4e4984a6 0x392e26289748b6b 0xdf41ba81411955 0x38361768e0c9957) (w 0x2f92207c40f1595 0xb1c4b14acb85da 0x2eec5384be59242 0x17445574e4d97fe)) (q (w 0x338e67189aa9c9f 0x1fd429c847918c1 0x1d6438a86e500aa 0x103a3d4c7a10f52) (w 0x1a944de440f8b8a 0x9c40c18cd48feb 0x27a607b89e898c3 0x222458b801703b9)))))))) (q (q (q (q (q (q (q (w 0x1de43ff8855039e 0x322200bc1a10e9e 0x7761388589058a 0x26925d3c4f5174d) (w 0x9141374c898d46 0x49411080629ca3 0x49620f837706ea 0x1a1435784830b39)) (q (w 0x1c1412c8a7e8907 0xdf4728837694ff 0x2fe67168bf89ca3 0x394e22c83bb07a5) (w 0x395649b84f91265 0x246c48f88751255 0x39e00c80e69caf 0x40a072c01901c9))) (q (q (w 0x6c08140198032 0x38607080768037 0xbd203bc0c500ed 0x164431b40c58a3e) (w 0x67613c819c8207 0x35a04bc6cf012d 0xb845eb42f58d1a 0x10661df84188c6f)) (q (w 0x167c2ce817d0735 0x1d2c0d5439b9426 0x1a143448b0e97af 0x9dc05b8292961f) (w 0x396e01f897a9cb3 0x2d4a125c7d70495 0xde272ec5f10b16 0x56c22481431c92)))) (q (q (q (w 0x186c5588b030cae 0x173c00a86830c1e 0x1c0a307c26d08ca 0x2ef2587c17d161e) (w 0x20943b58c751c5e 0x392c6068947152e 0x25cc23585890552 0x2464049897712de)) (q (w 0x131456689749c93 0x39244ad891912de 0xbb42d789309c93 0x251c54b8a5f0586) (w 0x25dc7248acd181a 0x2df46008a168b5f 0x1b4c51b869d10ae 0x16bc4ba85370d8a))) (q (q (w 0x376c4bf897b0c5a 0x12fc4b845af92ee 0x16bc34f8972942f 0x1cc4bb8ddb12fe) (w 0x376e35189728b5f 0x110a378c4ef0de1 0x151c5434443877e 0x376e6ed8978950f)) (q (w 0x72402380e9142d 0x25d448c865b0b5e 0x285c5578930942f 0x16ba50bc5af0b8a) (w 0x285e50b897b11f2 0x285c36f8b7b0b5d 0x5260a480e68b5f 0x275250bc6d316f5))))) (q (q (q (q (w 0x2b2c0234e498a66 0x2dec1df86df1b12 0xb3617182cc9b13 0x6ea725c6d116f5) (w 0x30445d24e5f81c6 0x304613882c90632 0x398616482711111 0x12725b1cb630571)) (q (w 0x34ba24ecaed0c7e 0x51400d426984d2 0x51400c4aed807a 0x80c3f4414595da) (w 0x514184824902e6 0xb6c1a28ad50572 0x299a0b9c31f0482 0x9ac031420394a6))) (q (q (w 0xcb41bb837502b6 0x17d449242498dc2 0x2bb66ef82cb06ef 0x2bb44a182cb1255) (w 0x81436e8ac295db 0x24ac16882d712b2 0x2bb45fe8df11286 0x8147048df09cc7)) (q (w 0x398c1bb8ddf05ae 0x4a576caed17fa 0x2622731c34b069a 0x17d44cb4e658bea) (w 0x240c12589b49ccf 0x26b2734c5f50c16 0x182c4494e6b8bea 0x99433d4e6d8bea)))) (q (q (q (w 0x382737c64d0026 0x39ba2dac64d0b6a 0x2be6370864d15f2 0x16ba737c26b1a91) (w 0x1a9c7068e718002 0x2bda516c093145a 0x1cc4684af79706 0x39ce2fa89b49c1b)) (q (w 0x10f633d843d0cb1 0x4c1e083a71515 0x299446e80e301c2 0x2a2e59f8c9505c2) (w 0x2d5c51a80e30b69 0x16d646885c1077e 0x39aa1ecc45b07b1 0x8144318e67097e))) (q (q (w 0x1aac46883770982 0x1a3a2dac5b51cce 0x155400942038406 0xadc2de4e758aa6) (w 0x39de0c18b74856f 0x339a73cc5c111a1 0x10bc2eb83eb1196 0x43426f84dd071a)) (q (w 0x232e02484fd174a 0x234425e8ce91ccd 0x39e457c8e6b19cf 0x2be6468864d0bde) (w 0x39ac37084650cf1 0x39e446885ef19ce 0x19bc23189da99cf 0x1614337c1590dc2)))))) (q (q (q (q (q (w 0x275c36281950a66 0x1b84313883114a2 0x1a3a0cac15911a2 0x2be4673819515da) (w 0x65635585b517fa 0x65413684650d05 0x234473c85ef0dc2 0x39ac2648376832b)) (q (w 0x8120cac1950b6b 0x1aac4688195158e 0x65410288d10dba 0x1a9c2d741958d56) (w 0x9c453b88f495f3 0x39b457688ca97fb 0x189c099842f002a 0x1b2411f816d09b6))) (q (q (w 0x1aac528879f0d8a 0x11ac27c860911a2 0x10be1f18d4882db 0x9b437085ef1a5d) (w 0x65473948cb91a2 0x307627e8c1c99cf 0x232e46884651195 0x187a697c4651a5d)) (q (w 0x2bd47344e679a92 0x6545b38ce70f26 0x189c055867895eb 0x4ec2a286c71c52) (w 0x3992734c68d0bde 0xddc3708e67098e 0x177c3cc437791a2 0x67c57a804909fa)))) (q (q (q (w 0x16ac5b28e291cd2 0x189c0558ab70d8e 0xddc13583e30d06 0x29443c9849d08ca) (w 0x20e44188a6f13ee 0x377c576868f1066 0x2d9c2f786ab1196 0x1b843468ce7032a)) (q (w 0x9b4697437791a2 0x111445f45ab8dc2 0x386c0ad801300c6 0x5b47328d490b0e) (w 0xf8c13280ab1c52 0x1b143138de50cf2 0x11c1bb85330d1a 0x2bb4347883114a2))) (q (q (w 0x1b8423286ab0b56 0x16d42f788d1032a 0x2ac70682048157 0x3241c840ab8d56) (w 0x6560008af882db 0x8f62d6823d0b51 0x15b21bbc5551695 0x21545204445876e)) (q (w 0x167437886ae8adb 0x2f9c2d6cab314de 0x177e2c585ac8b6b 0x1ffc7268a4112bd) (w 0x25944b185df10aa 0x28422efc6dd158e 0x2dbc5c883ad0732 0x3014023863508ca))))) (q (q (q (q (w 0x259c2ef886312ca 0x260a2efce090156 0x2512378c91f0176 0x146e28d89150596) (w 0x4a465c2cb0b99 0x11c42e648d182b2 0x2bac13889668b9b 0x124a520c8ed0e7a)) (q (w 0x18c6a4857d082a 0x2b1e3528df0882b 0x2702575c6a51345 0x2daa576c9c50df6) (w 0x17b257ac0591202 0x131449341fb83f6 0x27e64fc89ee9697 0x193a5b7c3bf1c69))) (q (q (w 0x2ada5c8c2b3032e 0x2b625f3c6310a86 0x22ba5bfcc8116fe 0xa7a457c0bf000e) (w 0x275a673c32f1ca2 0x23d2697c96319b2 0x7344dd48f58622 0x377e2e28df8839b)) (q (w 0x38364d2862b1345 0x1a62074c0e91bc1 0x377c5574de185d2 0x2abc02380e8955f) (w 0xe4c2b0862b1bf2 0x26b46ef8a6c81d3 0x37e2074c62b01d2 0x33646f48ddf1b12)))) (q (q (q (w 0x3a44938ddf14da 0xe4e46489b281d3 0xdf40a08bcb02b9 0x1b4c174832f06ea) (w 0x7760ee87fe9193 0x276a557c6df0001 0x2da435a4ddf82b2 0x2a8c6834b698162)) (q (w 0x269429b89ae9547 0x38a636f8b7a9bd3 0xa7c57d807d04dd 0x1b4c464832f19ce) (w 0x15944d048c985d2 0x4ac6f485371c5a 0x281405188569bd3 0x27044d489bb17f2))) (q (q (w 0x33dc6f88a99138a 0x23246f484f10256 0x2a666f085c50126 0xe24215809b1925) (w 0x137426d8cb90302 0x291c6fe8567091e 0x1cf405187c31772 0x216447687c916fa)) (q (w 0x11ac2c4885710aa 0x26a44dd81cd17f2 0x26e44f8943138a 0x342424780991425) (w 0xffc1ce83ea9927 0x4cc4e787b51926 0x1b14364823f0c62 0x210c52888490f92))))))) (q (q (q (q (q (q (w 0x324e26e85ff0d5e 0x1abc30b88430f3e 0x268444788ff118e 0x24c2b285ff1c82) (w 0x2a642ea809b1696 0x33dc09584f11bd2 0x37842e280931192 0x17fc6c286ae8137)) (q (w 0x303404d48c98aca 0x15042b289a88137 0x360254ccb9f1c42 0x1444b94b4b898a) (w 0x2092684c937129a 0x10c426d427f84fe 0x36161d984318856 0x392526ca4d0ccd))) (q (q (w 0x3964ea8a350296 0x1262710c30f0ab9 0x2e6a71ac3a500b2 0x13f45d24e6589de) (w 0x39a60f881789ccf 0x236a1c3c385070d 0x35d44734e6b898e 0x24c16888f511be)) (q (w 0x9cc14888db08fa 0x2ec46d48f58622 0x23dc735890b11ea 0x29bc5cb8abb09f2) (w 0x23d440988ee91eb 0x23d62e18cf89027 0x30e46bac75d0ab9 0x1f1435188f709aa)))) (q (q (q (w 0x1acc59780ab0b36 0x21943c28a6f11d2 0x12c14a817d1146 0xc4413988130162) (w 0x29bc54048139576 0x228e2ea80aa90cb 0x2fbc72a8d110d71 0x2aec1888283180a)) (q (w 0x11ac4c58b9708d6 0x121c14a4d1194de 0x121e55d8ab30306 0x26942438c051c7d) (w 0x16243e28d111306 0x121e18882730aca 0x316c2ae8aa10269 0x3144381858d0b36))) (q (q (w 0x1e1455d831104e6 0x17d4304860b1026 0x261c43a89a0826b 0x121e5378311090e) (w 0x21d635584f1172d 0xa4449b82c317d5 0x9cc48f86f1009e 0x1b7c55d89830622)) (q (w 0x13e409a86b48de3 0x262c6888897119e 0x2a046238a6f0622 0x29bc24386f10dbe) (w 0x21046328bee826b 0x9cc1488a1f0506 0xb0c17684878622 0x21d455d81350de3))))) (q (q (q (q (w 0x13c49f413594de 0x1a6c2df85c7124e 0xc4413986f11502 0x4d40498abb14de) (w 0xb44499404f8dbe 0x262c602891b090e 0x13c55d8a6f1502 0xc4435584a2809f)) (q (w 0x13e027813514de 0x3222035c06b01f9 0x2a046fd89af1496 0x2aa09aca6f0622) (w 0x29bc47484878d46 0x258400789368947 0xa5445782c705a2 0x2aec18882730d72))) (q (q (w 0x24da2e3c47d0f0a 0x1ca42e38183180a 0x1c4437a86dd0ec2 0x204c38384a3110e) (w 0x307c5258135009e 0x175418886b3081a 0x171e53788e90156 0x1a6e0c18c051271)) (q (w 0x343c49c800f17c9 0x171c36e869b0d72 0x3e55d8311026a 0x146c49782c71225) (w 0x182435a41358506 0x82c0b18c5b09f6 0x2f4419c85931222 0x24bc456893b126e)))) (q (q (q (w 0x28e4409878514de 0xc441398135143e 0x2c439588411576 0x2b3460281350522) (w 0x218c55d831104e6 0x1b7c1e3800f009e 0x58c5e1400f801e 0x27a2027c4d51872)) (q (w 0x244442f81ef01ea 0x226c46988130f0a 0x226c4e8420b801e 0x360c091451b91a6) (w 0x228c474412386ea 0x12e44c8459394de 0x9cc0278cea8b8f 0xc4435988e90f0a))) (q (q (w 0x1ac107404f94de 0x3f4099891110be 0x9cc24280b70f8a 0xc4435988e90f0a) (w 0x157427c8a6f02fe 0x1cd43948761115e 0x1c1c38186f50e22 0x94409878504e6)) (q (w 0x1acc08b88e9081a 0xc4414a8a6f0622 0x23a405585d51576 0x4a2035c27314de) (w 0xb5405988d31876 0x3c40987c500d6 0x23a420680250d72 0xa5453786b3022e)))))) (q (q (q (q (q (w 0x1ae55d82730622 0x204c39487070de9 0xc4435988e9081a 0x13543b640fd94de) (w 0x3f407880be8253 0x1ae40358485013a 0x29bc3598117004a 0x2aec1398311052a)) (q (w 0x398c09185aa80d7 0x191c055409d84da 0x29bc47485ef0cf2 0x346205fc45d0dc2) (w 0x1a3c45c8983160a 0x395c16a84c71826 0x204c55d86ab04e6 0xc44359840d004e))) (q (q (w 0x1ac53788e9042e 0x22b42e18ace81e3 0x2c1419d859b0f26 0x34644fb833d01ae) (w 0x304c34787211072 0x204c55d827305aa 0x1acc2068027001e 0x29bc47482170622)) (q (w 0x13c38640fd80d6 0x22a448f804f89fa 0x121c078847d01fa 0x23a4359840d042e) (w 0x9c4098a6f0622 0x2502078c42300d6 0x19240c1867f04da 0x13f4582820b137e)))) (q (q (q (w 0x103410b8487134e 0xc4447486b30bde 0x1ac013881314de 0x3c469842300fe) (w 0x117405f856101e2 0x204c02740bf8dc2 0xc44359840d004e 0x1ac53788e9042e)) (q (w 0x3c655d8db0809f 0x135400185930ab9 0xa442428721009e 0x1d842b087851576) (w 0x166c3e282170e22 0xc4435988e9081a 0x204c035802714de 0x274648400384e6))) (q (q (w 0x1b8414182c30536 0x3f4638800281fb 0x1aac17786b301e2 0x2fc55d8a6f0622) (w 0x3c62f785aa8007 0x2ec4c68b691282 0xc55d89290522 0x29bc1888273001e)) (q (w 0x1b84170809c81fb 0x25ac16380fc813b 0xa0c1778941013a 0xc49480bf0d56) (w 0xe0358183001e 0x5f459781290ab9 0x1d842cd87c5040a 0x9cc4d88c1f0e22))))) (q (q (q (q (w 0x85c01388130f0a 0xc44359840d00d6 0x3c355800311d2 0x1324390409d94de) (w 0x2aec13982d51826 0x1ac10b80271026 0x23a418886b3081a 0x11f448f806b94de)) (q (w 0xc4435586b309e2 0x230c02740bf94de 0x27425180bf1496 0xe53783110006) (w 0x249c02784c700d5 0x3c00189c3119e 0x3524553400390ca 0x18a027c063001f))) (q (q (w 0xb9c3f4406b84ce 0x15ec3248de4813b 0x10cc1d940bf82b2 0x3f62b3819b15ba) (w 0x37f2091c077092d 0x15bc12e41299b6a 0x83e26088da8417 0x23cc51a8e2313a9)) (q (w 0x2e9210bc2a9041e 0x243c19c868f1a32 0x1a8c34e827911ee 0xa9418586a511d6) (w 0x38046688177042e 0x38c6b642178392 0xefc2de84b104cf 0xa6e10788f28523)))) (q (q (q (w 0x85c0cb88e70522 0x1a3c41c8a7903aa 0x242a10bc08b010e 0x85e10b82918b8a) (w 0x236a219c6a511d5 0x85c148848585ae 0xa4637e850a842f 0x3342243c90b05a6)) (q (w 0x1d92251c68f148a 0x21c0e844d5842e 0x10ca2aec1830116 0x65c2ae874f1026) (w 0x238c34e890f09aa 0x65c5b188e68867 0x142c0e882c3058a 0x22c043881f0ea2))) (q (q (w 0x199c4718183042e 0x23421989070bfe 0x74634e890f0116 0xa6a219cce111f5) (w 0x242c219890b0832 0x74610b81d11bc2 0x1a3c4198a6f166d 0x19c02480651126)) (q (w 0x85e0258069009a 0x74410b8ca9121d 0x3cc0678a34842f 0x1a3c41d872d11b6) (w 0x85c058820f11e6 0x83e24280870112 0x23410bc5f10cc5 0x224c32d80e90116))))))))) (q (q (q (q (q (q (q (q (w 0x134033804900ca 0x20ba26ac04b00d2 0x83c485850b85d2 0x1576404881e841f) (w 0x23448380e90cc6 0x12403288930116 0x12c034804d00ce 0x224c2fa88f903a2)) (q (w 0x134033804900ca 0x83c471804b00d2 0x157426a459383a2 0x19c02480651126) (w 0x238c0258069009a 0x1b3c48381d1041e 0x238c2438593121e 0x2d24330420f841e))) (q (q (w 0x16fc48380e90be2 0x5dc045808d157e 0x744449858b041e 0x134033804900ca) (w 0x85a243c04b00d2 0x243c367890701d2 0x1d44559881f1a2a 0x22c0468cd10e9e)) (q (w 0x19c02480651126 0x121c0258069009a 0x7460e8820f02ee 0x83c0bb84850945) (w 0x23ba0e8c1d11216 0x132426388fb0a3e 0x85e07988da841f 0x744243c565159d)))) (q (q (q (w 0x12c0348049009a 0x1cc483806500ce 0x14ae2958a0a89ab 0x14ac47180451979) (w 0x2b645b2819711ce 0x207c5be81c90b12 0x18b4391881b14a2 0x135448786cf120e)) (q (w 0x12402681d1159e 0x194033804b00d2 0x1354148890a89ab 0x14ae1978dc28523) (w 0x65c15e80cf042d 0x1d5450d872d153e 0x2c40bb8cd10e9a 0x22465b82db0a56))) (q (q (w 0x23ac34988e7010e 0x242c0e88acf0d42 0x238c34e889309aa 0x19c02480650522) (w 0x85e0258069009a 0xd4a148cb390e45 0xaf406780f30162 0x23ac22888e30572)) (q (w 0x128c0bb80891aaa 0x239c0cb883b0e5a 0x20e453c81d50342 0x242c10b890f0d1e) (w 0x2b3c045808709aa 0x1a4024804d03a2 0x236c03280670096 0x22416d8e008113))))) (q (q (q (q (w 0x7540d088e70392 0x242c347883914f2 0x2b3c045808709aa 0x1a4024804d03a2) (w 0x121403280670096 0x2cfa043c4d51216 0x131c47188ef1552 0x236c04388df05aa)) (q (w 0x56c55883628113 0x2ac35840cf978e 0xdd40ac830b0c92 0x2944363833714c6) (w 0x9b4419883114de 0x22421940f38dc2 0x4c7318b708113 0x23ec47983771a7e))) (q (q (w 0x237c46d84c90982 0x17fc52641d1810e 0x224045808d0d1e 0x2b4434e890283ab) (w 0x754418890f14a2 0x237c6bb89070d1e 0x85e19b8089010e 0x1b842be820f11b5)) (q (w 0x23cc23888f6841f 0x243c10785530a9e 0x2bc422e800318a2 0x2b3c2c48a55120e) (w 0xd1473188eb042e 0x7444718089066e 0x1a40248ce111f6 0x12c026806500ce)))) (q (q (q (w 0x6d458d8e0683a3 0xaec15c88dd01c6 0x74414d808711be 0x237c1708ce111f6) (w 0x1a8448741d1810e 0x85e044868e841f 0x29821a9c6270029 0x12162d5860f0c32)) (q (w 0x241c36b860f0865 0x21c46f833914aa 0x128e0e888e70112 0x241c2e7846119a5) (w 0x298435e833914aa 0x22404388df0946 0x275a251c1d111ce 0x28642f78cf90c4e))) (q (q (w 0x238c17381e502ee 0x20c4559800314a2 0x9b40e888e71066 0x10ca26ac08711be) (w 0x173c10b84d50dc2 0x128c48781d5120e 0x1b120eac08711be 0x189c2f786af107a)) (q (w 0x1b8400a85ab08ca 0x29bc5288ce111f6 0x21c46f88331062 0x23ac10780890d1e) (w 0x18b433241d583aa 0x241c34788391772 0x224045808d03aa 0x23fc6b2829a8117)))))) (q (q (q (q (q (w 0x23604388df0116 0x13042c2855511e5 0x1b84232815911b6 0x75432685b683ab) (w 0x237c04588ff0b92 0x22414841d5810e 0x754483808d0c4e 0x12f451488f2811b)) (q (w 0x22c47f808d11f6 0x1342045c08711be 0x1174009408d8a3a 0x1174588857c83ab) (w 0x294442886b0841f 0x85e419883114de 0x1a94148c90511d5 0x22c0cb81d111ce))) (q (q (w 0x22434788310eee 0x239c04482908537 0x22e045819703a2 0xde4340815903a9) (w 0x341c50041d18dc2 0x243c0558b1d0b3a 0x22c35386a111ee 0x1ddc14d88930b16)) (q (w 0x20cc4188ab314de 0x1a402480890d1e 0x12c026806500ce 0x224565890a8113) (w 0x242a045c08711be 0x21c46f80891c4a 0x134045848683ab 0x19c02580690092)))) (q (q (q (w 0x3014483404980ca 0x237c044890b0092 0x1260ea890f010e 0x269a025c4bf1365) (w 0x33e2026c9a50d9e 0x6e458a40658b9e 0x1a613d827c80cf 0x22a2043c4c11151)) (q (w 0x2264568d3505a2 0x22e23885410951 0x159446b869f1182 0x9f625f88a883ab) (w 0x201439f803503a9 0x75601c803715ba 0x201439f80350115 0x22e01c803715ba))) (q (q (w 0x234c0ea85cb119d 0x159446b41d5810e 0xa6e34f88cf0523 0xa6a13ec27d1185) (w 0x7560ea827d1446 0x7560ea808711a5 0x22e0ea808b1181 0x7562b286d311ad)) (q (w 0x7560ea86dd119d 0xa6e01b80391479 0x10ce46184c91151 0x75446988cf0dc2) (w 0x121c36c8290890f 0x7560ea88d30866 0x132425685531185 0x38c00980e10782))))) (q (q (q (q (w 0x22f415d8b7111ba 0x35c2148c2dd0116 0x22f426488c31a7e 0xa6a045c2910116) (w 0x22a404588b105aa 0x22b416b8a3c8117 0xdc01c88a90116 0x22a4167829a8073)) (q (w 0xe64698039116a 0x9e40bb88450b5d 0xd416582b103a6 0x1dfc38080370066) (w 0x22d201ac0391152 0x75445680351586 0xe44588793100e 0xe40ea88b10dce))) (q (q (w 0xe40ea8696806b 0xb0c17280948117 0x201c3bf80390116 0xd404480350f26) (w 0x16243c988070e02 0xe62e28d88806b 0x22601a840f118d 0x29b4044827d1179)) (q (w 0x22601a88c70b8a 0x234c45c84c71151 0x387c463408b8112 0x13044694095806a) (w 0x154c19441d58112 0x22434788d284fb 0xa6e0a185848523 0xb9601a8419118d)))) (q (q (q (w 0x22a417284c11179 0x234c01a88c70b92 0x352c15242e58112 0x38dc2aa832d1b8a) (w 0x22f41df8a3513aa 0xd4463804703aa 0x5dc0458d351162 0x29e4019803703a6)) (q (w 0xb9445682911072 0x22446984331152 0x22b404a88b48067 0x234c45482d7059e) (w 0x22f2019c0330112 0x2244698033010e 0xd6352893c8067 0x29443cf8b611925))) (q (q (w 0x17fc30b86af1086 0x12401984f908d6 0xc1c0868ada806f 0x834681408785fe) (w 0x1d843e28bd1060e 0x36403780a1013e 0x31ac6378889086a 0x9e44eb88cd0672)) (q (w 0x22602480330f0a 0x22e18481450961 0x25aa04ac1e7031d 0x27e4be89b90aa2) (w 0x25f2050c5cf07a5 0x35243f3414587a2 0xaf40a482b883a7 0x7562e084188293))))))) (q (q (q (q (q (q (w 0x79e49d8565127d 0x1244e942918596 0xca6024870885cb 0x1c321e8c04913cd) (w 0x12402a44338092 0x10d6024871080ab 0x1ba243c0490de9 0x1c3a037c0330092)) (q (w 0x1bda251c0330092 0x1c52254c0330092 0x1c6225ec0490066 0x273a26ac0330092) (w 0x1b922a7c0330092 0xcc37645518066 0xcc0248c768abb 0x1240198c728b27))) (q (q (w 0x183e01986e88b7f 0x1bca005c0330015 0x12406c46618066 0x12439040d98066) (w 0x1240198b048cc7 0xcc0248d288d37 0x1ad60198bd88d67 0x2d0235ec0331425)) (q (w 0x1244f146e58092 0x1ba601988b68dcf 0x1bb601980491119 0x43a378c0331871) (w 0x3022087c0330092 0x11b2379c0330092 0x1246a9446d8092 0x12401983de8deb)))) (q (q (q (w 0xcc0248a2087bf 0x1bf60198c3a8def 0x1c26019804918b5 0x1c360248033102d) (w 0x152e02480330a95 0x32c2302c0490c09 0xcc661470f8092 0xcc33847118092)) (q (w 0xcc65346718092 0x1836024860c8e2b 0xf7219ac0490669 0x12401d43dd8092) (w 0x12401982848077 0x100e0248402850b 0x1c66019804917a9 0x1c8602480330e6d))) (q (q (w 0x1ee2042c0490109 0x92a391c0330092 0x1e62125c0490066 0x5a395c0330092) (w 0xcc1cd40178066 0xcc6ab439b8092 0x1243d4472d8092 0x12401547358066)) (q (w 0x12428d402b8066 0xce01980688093 0x1a606a82cb0565 0x2e7c2a08a991349) (w 0x1cde25e83288a37 0x26a39fc5510651 0x1d361748e2f005e 0x137426d88cd0805))))) (q (q (q (q (w 0x100e3ec884910ae 0x137c37884f70865 0x514412475189c6 0xaec0cb89f08eab) (w 0x382c4df4765857a 0x1e4e05586ae8edb 0x2723ccc1190cc5 0x3a43b647a98312)) (q (w 0x1ee62b7865e8edb 0x1c2c2d4842b145d 0x1b1442b885516fa 0x10ae2c8862d1392) (w 0x153a3f4ca5313ad 0x149c59f48058f6a 0x30619780c10d82 0x1b045e4826b1955))) (q (q (w 0xea464c48099562 0x1c22409c5270c32 0x6246dc481783e2 0xecc06882ae9037) (w 0xf4421987ad0aba 0x19b64fc866c855f 0x36a241ec7b30651 0x33ca420c533095a)) (q (w 0x1ebc26a485181c2 0x21d619c866c90bf 0x22360f781ed0e59 0x1c4a449cded06b1) (w 0x192c25548a39c66 0x33a44ea8a350b82 0x93e530824e8957 0x6a2454c2cb13dd)))) (q (q (q (w 0x1b1a456c4d50e92 0x393c00048af9a8a 0x1a842d78abd0ac2 0x18c42a748b18da6) (w 0x159428589a0916b 0x1ff245bc8b11352 0x1a944d188b99b46 0x196c49b80391322)) (q (w 0x26a42b289a11c9e 0x342445b894d1162 0x22c6727865b116e 0x22c645880731349) (w 0x1ecc0f9800907d1 0x96421283290eb2 0x227443384010632 0x28343a98bb51816))) (q (q (w 0x2acc503884b103a 0x2a4419387f10fee 0x393c49b88870c56 0x96635089a905de) (w 0x1ece0cb82e31aa9 0x268463c8a9f12c2 0x1ff43f88a1b10c6 0x22c44cf8259134a)) (q (w 0x1a844d48e4f126e 0x30344a642599346 0x22c44cf8259113b 0x377c00942598d4a) (w 0x22de6f2845d08c6 0x5a431c8631341 0xa3c52c8abb0c16 0x5e0c18271058a)))))) (q (q (q (q (q (w 0x342245ec63314fd 0x267c60682591c9e 0x17ea460c65b1162 0x24dc458899f002e) (w 0x1344d483111c9e 0x9642d7868d1182 0x2694458899f10c6 0x22c44cf889d1182)) (q (w 0x197c39a843e802f 0x18a45178d7d1972 0x96642f83b2809b 0x1f2a2fdc6a512e1) (w 0x1bc43e2468d8306 0xef61de83d88f97 0xf6634789ff0b49 0x1a322d2c85d135d))) (q (q (w 0x14a4558468d85a6 0x16840058bf090c7 0x2e343827504ee 0x21744cb84c11249) (w 0x227624983990a42 0x27541df8559048d 0xfce1e083f2848f 0x22c64d6853b132d)) (q (w 0x2f5a460c6a31861 0x14ec49a46618cc2 0x1d6c2a7453b9272 0x142e28580009187) (w 0x36a42b28dab1596 0x652463cc3115f2 0x31e20cacc311c9e 0x14ec6d585df1bae)))) (q (q (q (w 0x231c36e8b5b0bb6 0x2304458819505d2 0x6545168c30832b 0x5bc0e24195918e) (w 0x14ee352897e838b 0x24a227c60f089d 0x1ecc6d044438886 0x1a943538e2d19e2)) (q (w 0x22c635287da8f67 0x1a8c30e80c914d9 0x139400643918722 0x36dc06486a70926) (w 0x1ecc46240c98c3a 0x1a8c1c889b30192 0x16240ee8b648193 0x32435387da83bb))) (q (q (w 0x375407040c99c9e 0x2f1445d88bf00f6 0x38c6e9855b0876 0x12b451b82e31aaa) (w 0xeb44b681970962 0x2df456f8b6515b2 0x7344d98bf910ae 0x3244e289bb0b12)) (q (w 0x1ee72780471286 0x30344b681dd12b1 0x26ec0e6807b159a 0x12a03dce4f1286) (w 0x2dfc0d0896d159a 0x393c4a1807b133a 0x24ac4dd80c9002e 0xe842d0404b938a))))) (q (q (q (q (w 0x32657b8c6a80f7 0x12c71483931339 0x1ef2025c04b081e 0x1bf42d04391897a) (w 0xe4653983908727 0x263a025c0730095 0x13964ce804b16da 0x1b1436385450e55)) (q (w 0x1ffc42a849d162e 0x2b1c5c747b38b12 0x1f6c02287b31566 0x110c00b89bb039a) (w 0x26c4ac894309ca 0x139420782a90096 0x26ec0e68c408f67 0x1ecc4b682711c52))) (q (q (w 0x11ac4a1809b12b2 0x263c2728443002e 0x1cf2221ce2f0096 0x162400b885708d6) (w 0x263c4dd809317f2 0x9c422189b30096 0x29744ac8d6112da 0x23b40518a468f67)) (q (w 0x13c442b809b147e 0x2fe46f487b3002e 0x26cc01c89bb0126 0x263c4e284e50886) (w 0x2b8a025c0730096 0x1fec720877513ea 0x9c40c18a910f9e 0x24ec4db8951136a)))) (q (q (q (w 0x38ec33640a392ca 0xb0c0e3869d0146 0x20d42e886d10d2e 0x110e3678e4b0d3e) (w 0x133c1f387b11b09 0x15042a284a909ae 0x2b7c43687530206 0x281c3cf87010d9a)) (q (w 0x1fc43fd8a511436 0x110c4a28a910306 0x3a45b380170be2 0xb0c0e3869d0146) (w 0x20d42e886d10d2e 0x110e3678e4b0d3e 0x281c41284d70ea5 0x283431c8722899f))) (q (q (w 0x20343ff88270ea6 0xe7452087c5055e 0x295c5f78e3f1662 0xb0450c839902fa) (w 0x133c3f8876b0caa 0x2d9c00b85410a86 0x1a5c16180a301d2 0x1b3c725869f0da2)) (q (w 0x24bc496827110de 0xabe41a85d10be2 0x183c43481030a9d 0x69c0d28b810e16) (w 0x215c42a847708f2 0xabc3668c5f1a8e 0x24b448982710be2 0x5c221886f125e)))))))) (q (q (q (q (q (q (q (w 0x1a7405180e916ce 0x1b4434b82c3038e 0x392c34f88350ba2 0x12cc4a942af8d9e) (w 0x3a4157893d12ce 0xb0c0e3869d0146 0x20d42e886d10d2e 0xabe3678e4b0d3e)) (q (w 0x31e40d082710a61 0x26f449f896912aa 0x71c34e80a3055e 0x174436886970586) (w 0x1b3c725869f106a 0x2e3c38f8a58855f 0x259c5478945125e 0x16bc54b833912d2))) (q (q (w 0x3a405182af0d42 0x1a7c36781c70d3a 0xb0c41a85d11c96 0x113a051c6d10d2e) (w 0x281c56f85670206 0x11c423b84791436 0x17c454887cf0fe2 0x12c6cd80a2855f)) (q (w 0x1b342a2854e8887 0xa0614082f90c1e 0x24d44ca813510e9 0x252c4cb899912be) (w 0x113e350804a826b 0x1cc01c8c491325 0x12ce03986ab0256 0x312a26bc03903f1)))) (q (q (q (w 0x1aac5a544e5881e 0x18e635287928a63 0x12cc27280730a61 0x139635280aa8967) (w 0x1e4a298c3e70065 0x1caa368c0e91742 0x8fc47884dd0266 0x14dc528879f0d92)) (q (w 0xa4012848e8e3f 0x162453b8c748f67 0x26dc493893f0306 0x31d46c047bd84e2) (w 0x23240c188490ede 0x11ac41f87bd1ba2 0x1d3466086a7002e 0x2b34355847d0966))) (q (q (w 0x12cc717840f0966 0x26a3dec4b30dd6 0x150401b47cf94ba 0x209e35286d08fb7) (w 0x24d44af818318e9 0x1ecc01b8541123a 0x13e423587c90ede 0x13e423e83710dde)) (q (w 0x2dec6604371802e 0x1bbc56683708ddf 0x1bac3e786df1c5e 0x11f435586a70f7a) (w 0x1142d743718966 0x1b7c71786ef0f67 0x11f425987cf06e2 0xdc625986eb0d56))))) (q (q (q (q (w 0x209437f8599091d 0x12ce149876b0ee6 0x20cc48281990111 0x1666418877714a2) (w 0x33343b9cb19178d 0x398c12447bd88ca 0x1f3e16d846308ba 0x16403183f91025)) (q (w 0x1a74198849702b6 0x1b5428f8587018a 0x1bc3b4405988ca 0xfe635289b4818b) (w 0xce413c88690055 0x247c4b982cf033a 0x21941ef894c833b 0x38425848139066))) (q (q (w 0xefc2e08b570986 0x219650e8308906b 0x1bc2436c4c71305 0x11ac4164875944e) (w 0xf041f6482d931a 0x16fe39e85be87db 0x28bc08183e70099 0x2316000895a9183)) (q (w 0x1ecc35288b912cd 0xba4369894512da 0x20bc5bd896312be 0x24bc71485c51b12) (w 0x1ece47c89691c9e 0x2594355807306cd 0x1a8446243678f66 0x110c4b68e4f038e)))) (q (q (q (w 0x8f4456436786ce 0x18a11ec58915ba 0x124c24b83a90186 0x1ece322867c8187) (w 0x171e00b85c7134d 0x269c45cc4c7123d 0x132448f48c5802e 0x267c00b89a7118f)) (q (w 0x24413d82ac9193 0x20e04184d4919f 0xa2e2cf828b0d61 0x2534469c2d5123d) (w 0x92a46bc017134e 0x247a46dc589093a 0x3ca46fc93705ae 0x12f419a40f38c4e))) (q (q (w 0x36cc5d943358e0a 0x2cfc13683751cc6 0xa7614e849691c7 0x2374473ca750245) (w 0x13442be88e306aa 0x2cfc28e87cf0dc2 0xb5c4b0893706ab 0x5c4d3891f059e)) (q (w 0x232446289830586 0x34fc4c844d191ae 0x15944d084c118ba 0x232448f84d1134a) (w 0x134646b8017134e 0x13444b082cf123d 0x269c46f8017134e 0x13044c844d1802e)))))) (q (q (q (q (q (w 0xcac007832c9193 0x38e470b8248801f 0x2ccc4d287cf1bca 0x87c1d2849309de) (w 0x375403180771b7e 0x33ec14f80471552 0x134400b89a7001e 0x2922007c2db1852)) (q (w 0x398c1b98afb027e 0x13244cf413f85b6 0x247c00b89a7001e 0x238e462898291bf) (w 0x1a940b948eb91be 0x67413c8c6e82e7 0x1ddc5288017134e 0x1a3c4d3419d92e6))) (q (q (w 0x15546a548ef802e 0x23ce4ea8a35092e 0x2d841a08d250a95 0x1a944d185f315a2) (w 0x4040c680ce91ef 0x228c05440cf865e 0x23ee49b86931342 0x269c3508973019e)) (q (w 0x1a744d1832f002e 0x52473a865691ff 0x56c16d87cf1afe 0x2ac46df808f12c2) (w 0x1aec36c80cf11fe 0x124c4c140cf844a 0x188420e88c511ff 0x1a7435d8225019e)))) (q (q (q (w 0x1b0405a88e2819f 0x26a436c832f019e 0xa7c17388fa816b 0xcbc4d286a112e6) (w 0x1a744d18017134e 0x26a405a852b12c2 0xb3c1cc885c819f 0x260c28f891f0926)) (q (w 0x268c00b89a7118a 0x2d429589610d3a 0x159405ac0cf1352 0x4c0718990819f) (w 0x294419a8423150e 0x260c419883114de 0x357453288df0d1e 0x221c19b833d1ad6))) (q (q (w 0xb6c00b89a709a2 0x215c55288ee8c43 0x17b235dc4d11526 0xfc407380610402) (w 0x30ac6b18b3f069a 0x127c0078d6b18ba 0x221c19a802b1306 0xbbc4198a6f0ac2)) (q (w 0x383431387050d76 0x1a3c4188a510d8e 0x33c4d0862109a2 0x196c05a8017134e) (w 0x2d6415b84b4801f 0xd2c7318d6f0c9e 0x35ac46f80a88403 0x3c2a489910402))))) (q (q (q (q (w 0x1b1c36486271c1a 0x20c4528865b0c42 0x134406789a10d1e 0x3e00b89a7016a) (w 0x3e007817312e5 0x20e45dc856111ed 0x294400789611a56 0x2d4268868f1062)) (q (w 0x1422067c017134e 0x46418d80530b8e 0x20cc5378b9b0d62 0x5c4d384d10d1e) (w 0x1e3c3ef85ff0506 0x127c5438bcd097a 0x25846958561019e 0x1a3c4188a51001e))) (q (q (w 0x2d400b89a709a2 0xbbc0ce40cf92e6 0x134434788310ac2 0x258400b89a7016a) (w 0x2642007c0cf001e 0x33e5e680d31722 0x40445b815b1845 0x26840d0893704da)) (q (w 0x1b1c31386e1019e 0x31ac4b9831f0566 0x247c040813909a2 0x3c4d283410d92) (w 0x33a44d040cf816a 0x1b1c31389a31626 0xd1c0ff825481a7 0x65c06980cf0026)))) (q (q (q (w 0x1ddc63582b312e6 0x4b4268868f1062 0x1b1c3138bcd1322 0x26941a086c90272) (w 0x5c4d380b5001e 0x269c464891e819f 0xeec22540d3802e 0x18c00989a307e2)) (q (w 0x26840ad815918f2 0x34c73a8ce90b0a 0x20e44fb86e108ca 0x269c05a84d10d1e) (w 0x24dc132826b002e 0x34e00789a504da 0x379209cc60907a1 0xcb435884630bde))) (q (q (w 0x17044d041ff8616 0x211c05342019432 0x1cbc2a880ff01a2 0x1a14343858f0b1a) (w 0x1c3c18d85eb0f1e 0x221c1008177042a 0x29e08c8ab30506 0x3fe4d08c791345)) (q (w 0x17bc5cd80a70d61 0x247c37086811bca 0x29bc0ff819d05de 0x3c4d285611066) (w 0x2d4268868f1062 0x34c2328017134e 0x29e067800f134a 0x357c324864d01fd))))))) (q (q (q (q (w 0x1b1429986e108ca 0x3c4d280a70c4e 0x1344347883913ee 0x33e00b89a7016a) (w 0x24da069c2e701e5 0x134434780d3019e 0x269c05a800f134a 0xdd2053c0a7002e)) (q (w 0x29a067c26d05ce 0x134400b89a7153a 0x23ac4b040a7816a 0x268a079c0b5014e) (w 0xcdc0ad8b131846 0x170c06781011342 0x34c6f2868103fe 0x29bc52880f304da))) (q (q (w 0x1f3c34788331062 0x5c4d380a712c2 0x269437080b509a2 0xd842c2400f801e) (w 0x2a2444140a786be 0x5c4d3800f129a 0x9b449b80a70a66 0x2b4464f40a7866e)) (q (w 0x2d6347883114a2 0x2694069c017134e 0x31bc203873681e7 0xaac73082711822) (w 0xd1421489611666 0x1ddc4ee865f0cce 0x29bc55d8bb914a2 0x1a3c41988391062)))) (q (w 0x269407989a90bfe 0x3c4a68887014e 0x95c19b8017134e 0x3ce34e89a8814f) (w 0x199c33285ff1c1a 0x269434788391772 0x3fe12b8017134e 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,123157383282747),(1,229256563482677),(2,92365486776373),(5,881438698217605028860584558596),(6,1049465171914481850),(7,123709689339994),(8,968378385838825631),(9,13825851550),(10,132507124900009),(11,16711893082),(12,981874339568910491),(13,981891931754954907),(15,11437526317883642535977),(16,7932973754488771240105),(17,120960573808661),(21,115455957953430488042815518),(22,32644612943664154335805460),(23,16712081592),(24,1153045214429700177),(25,1787965339641208836),(26,102815612354600),(27,4612194976868434878468),(28,136905305678039),(29,51177793126404014208789262432135839748),(30,106663500800151),(31,1711436585461620827),(32,8855482113654403940488),(34,131952670105653),(35,1376393),(36,614054530138126393590352691218),(37,16913473660),(38,151404599881235030769198111992803726821817544591553562210721873924),(39,123709353722012),(40,131945355190313),(42,1842014031989407748),(43,15906611389),(44,9335137992516919009460),(45,11437373172956055117849),(49,13691617436),(50,1153054011731837097),(51,1044962119425368233),(52,93694961032856002720219161),(53,112162065686684),(55,222656339492894),(56,229255422951492),(57,2040049),(58,210030746722351),(59,959373385405841557),(60,1121523313157693605),(61,107606351877260708409786404),(65,30830486299436118354182174),(66,1747458785141817348),(67,777511577262194832877031866391),(68,8458710684607684723173633831485464),(69,539806844196996526658985214108),(70,1085491219550281888),(71,94569275646117),(72,195720317820963),(73,136904634491092),(74,7822338329890272903333),(75,76473450340096064073752635),(77,1121528262839148712),(78,102816485286052),(79,74961887156150509528399954),(80,1085481872694739113),(81,139104932864182),(82,16644833492),(83,68010121070592766174249016),(84,136354945728693),(85,15704498285),(86,8855491099960051826794),(87,873787398487720084),(90,76472601416039116023775288),(95,72846488553453821007102113),(96,9445872503452903841961),(97,990909029030396066),(98,167680758104094),(100,3579060195906585813014),(101,77379849484852512190406816),(102,8154307658476785270941),(103,9445818437715709305001),(105,9335034348144247160888),(107,1116927346164015145),(108,421968579764885573702909716409178833223698),(109,11363446581224343371796),(110,1878102211830980715),(111,968380583385489559),(112,968380584794800279),(114,127008022904995),(115,117658684211351),(116,136905305702511),(118,1342130966160039973),(120,132506252025965),(121,129207247011930),(125,7018411948854286449054533474811925),(126,108210888596563414812532771),(127,8855419037412171055160),(128,8892344056810403340448),(129,13355929156956256428111),(132,4464382312605236477972),(135,57491017589530227767376192838092308498),(136,210013633863759),(141,138552828133500),(142,102265185853589),(143,8892393595856011739300),(145,990909029030469794),(146,9445800440359764328632),(147,1153025970023932053),(148,13209003792540432826438),(149,1135039062929571936),(151,106389051217826614904086559),(152,1387139475112747028),(154,39881586526911832996043307707607244850),(155,14094852751220917452831),(156,14499703851815465615364),(158,138553498501241),(159,8265069189911492862128),(161,1153044112771252383),(162,1116994974384062515),(163,873803341943267476),(164,963871487609323683),(167,8855482113653128855688),(170,37782326334113491792052244),(174,123156108132508),(176,14765695171),(180,102816619503766),(181,127006143865001),(182,1062977620265361621),(184,102266259726501),(185,119859318284469),(186,8818602124757169373347),(188,15237474504785585840163),(191,1711436583582212125),(195,10773132750418941878306),(199,94569275629730),(200,39216972425023949205077171292744253602),(201,130304208838818),(202,1121519466879885407),(206,124829634493348912942219319),(212,10846928735012546469922),(213,10847144907794660253730),(214,10847144912193109418018),(215,6247576424156337638436999453360148),(216,77379554485579865845629104),(219,1071983718196175017),(221,968383333574025374),(222,886435798775245876927977603158),(225,1080994218401996972),(226,1035923583082487973),(227,16980582581),(230,1135039062928752751),(232,596759038582123027520885751982),(233,123709353795756),(234,132506655138007),(235,752757008528485587979675664392),(236,1135024762163814491),(237,116560783286356),(238,7858808427987819995177),(239,113262516986030),(241,14094348402495188680798),(243,1080990365681426472),(245,4612100382032457539620),(252,14094393462680987287646),(253,8781713157803979694253),(257,544988887333191736),(258,1135043461243666541),(261,14094681628726513729576),(263,77380144830938618558800048),(265,14757800630218742456355),(267,113950704024366042743423084),(269,1612350795918270511),(273,103915929772194),(281,10920972421984172711972),(286,886396200846194710691126198302),(287,25636356143),(288,102816619602077),(291,127558852763863),(292,8892344065607100465333),(293,69293758047160185673788709002958569476),(295,1139540463198109900),(300,3173191300486070124574),(302,1369121227842879528),(303,1369155862660497452),(304,1369155862660481064),(305,131407411994782),(307,8818602140153620652183),(308,9445818463005818855593),(311,1080961229026295973),(318,127008694264015),(319,1860040527677186083),(320,519969735386028427293172324555856571285508),(322,126035128862781461175377924),(325,114861087508179586424184885),(326,98966516719765),(328,72544035435825117576749081),(332,4464621033075925188664),(333,77379554427021524877967519),(334,990909028694925477),(337,117659824758836),(339,102816485318825),(341,1711436585461260333),(343,2292184664363847655393738298302468),(352,13135135721761327120452),(358,136904768757943),(367,14094276342697295568950),(370,255039224581488759049782706180),(373,563009333357953084),(378,544970193487962153),(403,68726657818669),(404,1747438439814627332),(406,13691756725),(408,139104395952301),(410,7748821340807896200923446633545732),(417,1486240109874995269),(424,113812272791734),(425,132506252025967),(426,72846082625982465056350377),(428,14093794414105383624759),(430,117660227412026),(433,1139540463198109877),(435,16711598134),(437,1013431976714698941),(439,138554169589859),(440,16711131221),(443,123709488029855),(448,1468220762757849157),(451,229252805451826),(453,1468220763093450823),(455,1080981572541161584),(456,14093816920007684505630),(457,14353170208199186464772),(461,973128469260990032959909281796),(464,1459212463857246274),(469,123709353795741),(473,1468220762757849154),(474,936862535101472904),(478,1085495069048955016),(483,1153058409911115829),(485,106663500767381),(488,1769956437951479812),(492,544994933103591460),(493,127557241962632),(494,188182603630526434778720468996),(495,13909408043658937589764),(497,9445818464107209818285),(502,8781650096414416019651),(505,1058464123825193155),(507,1053954476615459010),(508,126456387420262),(510,92367097372725),(513,8518921546956674294852568243142660),(519,16711999703),(520,1486237360290619461),(522,9445746397715535069340),(524,127558852813015),(533,508966138702258255),(535,633898146676459634463824584912),(536,12765561280206010441799),(537,1783467236833591300),(538,1823999633479925764),(539,886437612311621332146138185824),(540,12215083159),(542,633898146602663654818626011310),(543,178126521458757),(544,122609439637699),(545,16711950460),(546,1044953325345833155),(551,16711639164),(552,563016477834649641),(553,1513262256791076940),(554,1513271052884099148),(563,1080987069898670284),(566,255041340828965974745089818628),(573,1117021365884354671),(576,15827743316089871400992),(577,14021128846213328314451),(578,1153060609002840233),(579,1805985234970443780),(590,1720571877149917263),(592,8892344065607100440745),(593,220457316237342),(595,83419239239165634297397269),(596,224855362748446),(597,16175128791),(601,2211010453457959771250509704626196),(603,441404446032224311),(606,213860246470686),(609,1044962122244219075),(613,7220805242965799401654538937376796),(615,124825760321310163221569586),(616,119855156772921),(618,217708537167902),(619,115461603332727914093789278),(624,8892402629997261234345),(626,12550381677),(627,8855491066420986871864),(628,846777897163530409),(629,1603410125640269892),(632,1135030266031145053),(645,1121523315842023483),(652,16644751572),(653,9298240003518651613279),(656,131955757621360),(661,139100503318692),(664,119989835609852520901795844),(669,138554236698682),(677,29017724957496355705962526),(679,215509513912350),(680,1751936541212688388),(686,1787965338231652356),(689,128657088520298),(690,8389533799),(691,1612349146650714147),(692,9445818463007429755053),(694,1873556275771220055),(695,210014304608303),(697,1044962121438855363),(699,8892389113150460780705),(703,948299853193923863182257569851),(713,225330175238654026754770034692),(714,614074481177551579073395228692),(716,113944431604402645790695448),(722,72543813863217157588418616),(725,132506990682281),(726,1878118150991347810),(727,16711630906),(728,846777347407716521),(730,64987621680271052640149602),(732,62129588224062),(733,76168968220261088685293666),(735,145657137991884338798340874955976585134084),(742,242663753972343489486328840217),(749,136905372786872),(751,9187564044874708656182),(757,195719647174733),(765,129206978265146),(766,1711436585461309485),(770,8458074322377181040175263919734821),(771,1711436584387567645),(774,307042983687591149205452980228),(775,1769950939722170372),(778,139104127639708),(779,37782916783066031587999818),(782,138554573168874),(783,1153054010859307228),(786,954864288220373155),(791,1153051809486839968),(795,127558852468905),(796,208919759659100),(804,132507192090782),(806,132507192058014),(807,1058472920455176358),(809,131957436268774),(810,195720250826797),(811,8892344075504718577821),(814,1657439569421647980),(816,252559716987521837669936152580),(817,237712598388891330329757057028),(822,279806791444479166608707043369),(823,8892407127548030836895),(824,940872212367771638941302087684),(826,138553498501205),(837,237501088940082),(838,544964695325745172),(840,52178243255090629814032643203130474515),(841,4464594007626648838185),(842,139104932913336),(845,23576857671343687828996100),(857,215509514051643),(858,61146779990770796011112817503074746372),(859,1008926177526276180),(860,11363464597822077575204),(862,216060678782980),(869,14094393464882962612286),(871,16980582641),(872,9187559541269175451740),(877,1724979824500383851),(882,255041944849009797557095907332),(883,1765463285496799278),(884,1765463286167887918),(885,16712081633),(886,3136257270044453732370),(887,9445868009750693052468),(888,1787979085415464964),(889,8376912496917237589239450678476830),(890,32946032764349315459284996),(891,213862461562910),(892,1715924790449496119),(893,199019188805674),(894,213861655527428),(895,3514709),(896,3547433),(897,229253677752355),(898,210014304690223),(899,208915598319661),(900,225328059175747842285173432324),(901,3416427),(902,115456548321307236879417374),(903,22971841336692315527544836),(904,382843905034723349),(905,9335137998564702724284),(906,1022656044101626310457158811652),(907,3088747),(908,25692219515670119061798916),(909,130869835760325128897200163),(910,126034132481866612198375459),(911,1022569605868661915266578858038),(912,118488824130149766220177454),(913,235231277369251942769885536290),(914,9445818456959310553295),(915,3252501),(917,2877975834164675854366),(918,264946674236686412472698241028),(919,3186971),(920,3219739),(921,37782916801080430097506354),(922,31608596910420216748407497223438236767691204739076),(923,23576857594774246886965252),(924,14094393464880010543198),(925,233103042428978),(926,231453774987314),(927,22972025741072761161400324),(928,3514715),(929,3219749),(930,210013633601583),(932,3252519),(934,136904298889397),(936,57491078444189398967406892503074553860),(937,199019188805706),(938,124830741298040616528920658),(939,23892639749),(940,3186987),(941,3219755),(943,1135034114589556822),(946,6789226060327678697566),(950,131957099790447),(951,3449141),(953,9335137999664214417616),(954,3547445),(955,3383607),(957,128656686538949),(959,3547447),(961,3383611),(962,3416379),(966,3547451),(968,3219773),(969,208922913775708),(971,954865387798429759),(972,237712598388891330330898038788),(973,11476992165),(974,1080966177231274096),(975,3383643),(977,3219781),(978,3252549),(979,131404995747998),(980,102816485286051),(981,3187015),(983,3252551),(985,72846488553457669969150128),(986,3219787),(987,29621708125842119395303462),(988,14094969859106759606319),(990,1139543212849635488),(992,52178243255081260602010120081843200026),(993,3416411),(994,229254751731762),(995,1711436585126076507),(996,3449173),(997,126045163851022411464196100),(998,3383639),(999,1085491219281666229),(1000,3219805),(1001,1715972625379713127),(1002,1860104847563882551),(1003,229256563843149),(1005,4612194975218899001348),(1008,1008908583192756275),(1010,11363460092572981239833),(1011,120960574726316),(1012,207265324294199),(1014,3514721),(1015,1603343596663513133),(1017,131955623403632),(1018,131953945608298),(1019,3481957),(1022,1603350194001715241),(1024,121510263562434),(1025,1324112719359836199),(1026,181974409265182),(1028,633901773564544892998792970396),(1029,3481963),(1031,1603402427918024807),(1033,113949302089811597067771908),(1034,8892371098751414485046),(1035,2170443155649904483204641665015812),(1037,824258248953847956),(1040,13577312605488510902349),(1041,9335065923376129704096),(1042,227055728476210),(1043,9187559515430652199004),(1044,8892389116999288594608),(1045,1603340847884378153),(1046,1032516953986783234313620774962),(1047,16711999672),(1050,1085494518890553527),(1051,828761848514101396),(1054,1490733261054509060),(1055,1135039062929227830),(1056,1080987069159702623),(1058,136901748498596),(1063,1612350796187099174),(1064,69521167601592367714730146),(1065,9150666026737168875640),(1070,544997684500004920),(1071,179775386009630),(1072,210019539492951),(1073,1139543212782493909),(1074,7896062250843532247191),(1075,1657393389933281360),(1076,11437233557518980210713),(1078,981901275120222233),(1080,9335137999664952705249),(1082,1788045606406217762),(1084,963872586918969395),(1086,14021128846211247677481),(1088,563010433809350718),(1089,206716306628649),(1090,208922041360492),(1092,14094708618988599263263),(1094,264946674236744958718098243588),(1096,104576178997238185388007450),(1097,3948067154216469585961),(1098,4612194957624632320041),(1100,16644833494),(1102,72544183244013826613387320),(1104,15034138745),(1105,9335137992516583260341),(1106,11363464596172608577555),(1107,15385070979222629425188),(1108,93695551328666362029875225),(1109,981884780365406231),(1110,23576045938032805247467550),(1111,60480052248614),(1112,9298240006264880169084),(1113,968380585264734377),(1114,1765473183785664542),(1116,119854888337493),(1117,959381083128357000),(1118,508966135480573993),(1119,959381083598143624),(1120,2256104348320290904778213977706487876501900310215504707588),(1121,164382223220766),(1123,119854888394842),(1125,242662544862056433569967185945),(1126,210013029621815),(1127,107605835413450544845873187),(1128,123708883976353),(1129,981851245260513333),(1130,195720318378052),(1131,119858847760441),(1132,72544035498905756378816562),(1133,8458710699116233602738718129750020),(1134,855785096552456355),(1136,208915598680141),(1138,1720507014756220990),(1139,990909029768667298),(1140,1711436585125765173),(1142,3449189),(1143,206722816491576),(1144,210013633912911),(1145,8523409192930680414390),(1146,9445818464107210006697),(1148,16712081639),(1150,69521056876091379293683876),(1151,990911777943011412),(1152,98966986522773),(1154,1396148323836420134),(1156,98964167139369),(1158,113262516822174),(1253,116559172567189),(1254,207266331328604),(1258,15503966423),(1259,210014103363639),(1260,2761035),(1261,9445651802879423676575),(1262,114855996481574404088496218),(1263,544968543952085028),(1264,196270409736286),(1266,9445818464107142709421),(1269,3137899),(1270,1135039055815106667),(1273,1067419638717513784),(1275,3481959),(1277,272379151208766884959312298022),(1278,102266125508775),(1281,1630363545428901930),(1282,62129588387908),(1283,3383659),(1284,1630371791967707210),(1285,1121500773102297254),(1286,1630365194897940522),(1287,405370151186817093),(1288,495455339551440964),(1290,231452701007907),(1291,16980582631),(1292,195720318345252),(1293,3383655),(1298,1603407919570575428),(1300,127008022798502),(1301,9445746393866908729503),(1303,13355951675504417628234),(1304,195718640336932),(1305,9445818436615727816864),(1306,15503909014),(1308,1387139475112869893),(1309,486442641329258546),(1310,544992184458739750),(1311,1135006073419169829),(1313,139104932921527),(1315,195719982514212),(1316,927842690590482582),(1317,1711436584387829820),(1319,544996034964029478),(1320,3383679),(1322,544997684231520312),(1324,32644797429120939409686569),(1325,37782916774058282308821047),(1327,16980582584),(1328,16980213949),(1329,9445818437715239444640),(1330,104465887043734),(1331,210013231210558),(1332,33249260510079333622497321),(1333,25637412926),(1334,16712007905),(1335,3416445),(1336,196819762864198),(1337,25636249679),(1340,3481897),(1341,1121500773102297238),(1342,4464607518428148195369),(1344,1711436585461309493),(1345,9445872480910902206624),(1346,74962256307206961366515768),(1347,210014304919631),(1349,7933059322881624154281),(1350,188421),(1352,1603343596931948585),(1353,25636233278),(1354,127244054709397895025958953),(1355,102266796671027),(1357,210012828524606),(1358,25703686200),(1359,196819762864166),(1361,1724947384008138837),(1362,3449209),(1363,14765695181),(1365,127008492937366),(1366,17181909233),(1367,1157562005512847419),(1368,139104396091548),(1369,3416421),(1370,15532464787827211018276),(1371,66527836225592),(1372,122603667570744),(1373,3416373),(1374,17181909173),(1376,138546787590229),(1378,1720433887635169342),(1380,1630365194897940554),(1381,16711999657),(1382,16711950519),(1384,210014305083454),(1385,1085498367583641769),(1386,102816686727318),(1387,544994935116832809),(1388,196820165517350),(1390,196819494158374),(1392,196820165517382),(1393,139103322153108),(1394,9445872508951737245872),(1395,127248593063336578107744306),(1396,37782326334113491792052260),(1397,119859317653594),(1398,13356577748428912558122),(1399,34156102471260893585268777),(1401,123709488226454),(1402,968382783616680085),(1405,1008907483748769950),(1406,1153024870512320663),(1407,1139547060199948383),(1408,1035950524204638402),(1409,1067481769648562348),(1411,104465886945446),(1412,196828621234246),(1413,1153022671489073213),(1414,4612181464967960551479),(1415,1878047777616207907),(1416,9445818460807802511536),(1417,210013902397502),(1419,196819493969961),(1422,208915598762076),(1423,15532644931812305838116),(1424,9445818460807668277424),(1425,130857387475113),(1426,52178243255081865064906414398525161498),(1427,7343049350197241128486661276581930),(1428,11437526295343385714710),(1429,195720653922372),(1430,4058562950183015301158),(1433,563016481458847800),(1434,13909926024142915027038),(1437,1612420065151172646),(1438,9445579743086698168480),(1439,117111680049321),(1441,1121499673590669476),(1442,4464621033075992297528),(1443,1720437187243941975),(1446,226506643882020),(1447,210563725279268),(1448,131405465313438),(1449,544994935116857380),(1450,2842939),(1452,1071983718196240547),(1454,16712081589),(1455,231454446207044),(1456,210014305083486),(1457,1044962119492493478),(1458,13208364209366475661353),(1459,15705358435),(1461,968382784556253333),(1463,1085494518890553480),(1465,1612349146650828835),(1466,14094645568593279131684),(1467,93090424309049696622772249),(1468,881506398875245757379910189092),(1469,17181909223),(1470,3449191),(1472,3449143),(1473,3137847),(1474,127008559980710),(1475,508966138702184496),(1476,4169446102448839639090),(1477,13135541006139734458404),(1478,58830785069094),(1479,1603340847884443689),(1481,131956831395864),(1482,1612350796187099206),(1484,563010432869826620),(1485,563016481123303480),(1486,195720318345284),(1487,1135039062929490006),(1489,1067456478129332397),(1490,563016480049299512),(1491,563010433809391707),(1492,4169459615996366512183),(1493,15906545869),(1494,230905831194684),(1495,1720507014756221022),(1496,272379151208766884959312298025),(1497,9445818463006825767088),(1498,1711436585461702748),(1499,4612172461069388365874),(1500,3481969),(1501,14429184071),(1502,837768498012176421),(1503,7822248249101363986583),(1504,1071984270166532259),(1505,11585118260682169860122),(1507,139103322218668),(1508,139103053717676),(1509,1139515721233211549),(1510,210012559826975),(1511,131957302050973),(1513,11363460092572981370921),(1517,130305819451548),(1518,123160268906652),(1519,1085498367651094704),(1520,119861130461267),(1521,210013633830991),(1523,544997683426353208),(1524,130857387614377),(1526,1860040527677186101),(1527,954862088324022309),(1529,116560313131060),(1530,1720571884666208359),(1531,9445746380121671336093),(1533,563012083009699932),(1534,29621818896379103888711705),(1535,210013902397534),(1536,17181909161),(1537,1720433888440623195),(1538,16712081577),(1539,9445818464106941358256),(1541,1711436585461702716),(1542,16711950517),(1543,954863184681533497),(1546,210013230948383),(1547,210013230915615),(1548,11437481256048577101871),(1549,100066833408057),(1550,1711436583984865309),(1551,1711436584387518493),(1552,4612172440176251281444),(1553,132507057873052),(1554,77380144799411771899748512),(1555,9445746393866909114528),(1556,117110337872029),(1557,130306423562409),(1558,93091900048575592447320089),(1559,11437260581316170539046),(1560,123159933796447),(1561,1153060608667254971),(1562,104465887043750),(1563,31132348864501445294366740),(1566,126458065084500),(1567,15385620501941931622450),(1569,441402797100351538),(1570,968387181864665239),(1574,15034138836),(1575,7158165462447820128407),(1576,1878054926186668085),(1577,104575551794423932041486355),(1578,1603340845535633449),(1579,98962556772404),(1580,563010433742258268),(1583,4058725100662133604402),(1584,3984938117768413618217),(1585,1135024762164027489),(1587,1085495068646211720),(1588,4058725100662133579829),(1589,1396148323836420118),(1590,210012828319775),(1591,14094708618988599263279),(1596,1612347497383387177),(1597,11363739317399145783337),(1598,1044962122177134807),(1599,33249076024624198285975602),(1600,1720437186975457367),(1601,1878059874593038386),(1602,64379764447928394629660708),(1603,14130629349410131820570),(1605,32644797429122588878479401),(1606,77379517452468584166178972),(1607,210013029621791),(1608,810740300024061992),(1610,12282355881),(1611,544987235918217271),(1613,1008908583193346144),(1614,8781690615065019236521),(1616,210014305001551),(1617,4868357730335843326791920290250802),(1618,1720437187243892823),(1621,9445741893564474261680),(1622,1720437187243630647),(1623,10182981076687983411221),(1625,1085496718383702214),(1626,132506923622615),(1627,139100503318676),(1628,1657386792662081613),(1629,1139515721300426910),(1631,7010609525906457469077),(1632,1135039062929211444),(1634,210014103625815),(1635,1823999633479925784),(1636,199567937781810),(1637,23891640325),(1638,132506252443808),(1639,136355146301539),(1642,486442641329111076),(1643,102262702350394),(1644,1080992568462663776),(1645,15348659377334850609202),(1646,1008908583193346100),(1647,1058473471284469929),(1649,1053968771675185248),(1650,130857387614374),(1651,77380587588802642001068192),(1654,116561320050837),(1655,128654940856372),(1657,8486331036854419472534),(1658,123157785550906),(1659,1135039062929473620),(1661,103366375415956),(1662,228705801035831),(1663,107605761446326966176481300),(1664,127006345191593),(1666,544968544220520489),(1667,1711436585126027349),(1669,1765472632016846924),(1670,129208052138042),(1673,1612347497383321641),(1674,195721459228708),(1675,954864288220348567),(1677,25569247294),(1678,4612122917623183138869),(1679,208915598368813),(1680,123157382897716),(1681,98964167368756),(1682,1657386792527847503),(1683,1603350193733214249),(1685,210014304657455),(1686,846777897163497635),(1687,115461271264317937090822203),(1688,855785096552505507),(1689,100067638714425),(1691,1071983718196240559),(1692,136901278638132),(1693,1053968768722395188),(1694,14899929295),(1695,15101255887),(1696,108208159068491229607297148),(1697,1612345298024849487),(1700,123709890928812),(1701,100066162565269),(1702,8523364153085578993800),(1703,206720401211513),(1704,1067474619869798548),(1706,102816686727334),(1708,13691756731),(1709,8892398125847408255189),(1710,1040435979876753583),(1715,1878069771338784859),(1716,8523364145386782736542),(1721,1135039062929260602),(1722,8032611661429480801512135193804826),(1723,132506654793897),(1724,126458870571110),(1725,1697919189106729001),(1726,13355938164705535516714),(1728,138554573111320),(1731,9445818456959444705440),(1733,13135162773048992120900),(1734,131956428710000),(1735,837768494858059833),(1736,1153060608667254845),(1737,1135043461647220856),(1738,128650981490785),(1739,210563725279300),(1740,126458065264742),(1741,16980582583),(1742,126458199482470),(1743,1117015867252473951),(1746,93694961001328056549556249),(1747,8855491124144743628838),(1750,1914091971288031279),(1751,2974043),(1754,1135035764393869423),(1757,1053959967998795862),(1758,107214598815895),(1759,130303403532450),(1760,8855392020768249675860),(1761,103366375415972),(1762,112162468438180),(1763,8486457095857577295910),(1764,4464621031426389106729),(1765,127558852731078),(1766,1612349146919657510),(1767,13135216819544397938756),(1768,1035920281661481000),(1770,7859231810341714550933),(1772,1135029165176619094),(1773,102261695660090),(1774,767595366769121160316886384678),(1777,116560715784250),(1778,8892402629996791333040),(1779,128657222615137),(1780,9298240003519054299231),(1781,4464575970687882510377),(1783,114857103286218826661691484),(1784,138554573144173),(1785,131956429471856),(1786,15385080012813586194474),(1787,136901815607444),(1788,131957100691567),(1789,1711499815500619836),(1791,824258248886730900),(1793,77379517592081272931745950),(1794,107603032030833776471711840),(1795,8191322743263917785246),(1796,16712081591),(1798,1080992568060010586),(1799,11363739314099469885459),(1800,123157852536928),(1801,64382827039860022221922453),(1802,108208011521562439939194918),(1804,9298244510966770606236),(1805,132506252443807),(1806,1135009372893577279),(1807,127008022913193),(1808,52178243255080958149180773441946755098),(1810,16980582569),(1811,15200387365153664311332),(1812,16711999713),(1813,12550225944),(1815,16711950505),(1816,131407344877727),(1818,117111076061340),(1819,1013427027905659016),(1820,1085491218543575176),(1822,959374484984545431),(1825,139103322218685),(1826,127008022798499),(1827,1080992568462647392),(1828,15503908959),(1830,1720571884666183783),(1831,2039977),(1832,77380107739269544057020576),(1833,1044958823038181572),(1836,11363577186163292930067),(1837,114856808138283408859815994),(1838,544997684499906596),(1839,968383333574025367),(1840,14094708654722727190559),(1841,13825990839),(1842,995364245246672952),(1843,4612231004014105788445),(1844,124825538942345436901744675),(1847,1085491220087218353),(1848,1121519465001287848),(1850,123710025162926),(1851,14094645568593681834025)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2473926 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd244d4845112e5 0x19cc49b801310e2 0x3fc136845d0cee 0x5c4d3800f129a) (w 0x29e053844d048a 0x269c22e80b51349 0xf342de40b5802e 0x1ddc15681970b6e)) (q (w 0x5c4d3868f1062 0x3fe007894d04e2 0x26820efc34703bd 0x5c4d38a5501fe) (w 0x7fe23289a481ff 0x2d4731896101fe 0x2a7456840b5866e 0x148c36086151346))) (q (q (w 0x3fe00b89a700be 0x161a069c33701a5 0x1dcc100cab102b6 0x2d406989a51bca) (w 0xaa05ac0a70db2 0x2ca460c80d39156 0xd144b082711112 0x29443bb89dd0d8e)) (q (w 0x1a3c419883114de 0x25342b08de50bde 0x26a40538337001e 0x29e00b89a7016a) (w 0x9c444480d31651 0x1b1c1a2863312c2 0x204c528877712e6 0x25342b088871062)))) (q (q (q (w 0x269c4d48337001e 0x2694069c8ef002e 0x34a053c0b5014e 0x234c05381ff016a) (w 0x5c4d3800f129a 0xdd40ad806a814f 0x1ae36c8a611046 0x25ca05ac4d111dd)) (q (w 0xfa2069c8130d4a 0x165c200842d107a 0x2d120ffc5e30bca 0x2084122c3d10dd2) (w 0x2d8418c81ff046e 0xaac6058bb515a2 0x29bc3858bb914a2 0x383441988391062))) (q (q (w 0x221c4d185f3016a 0x134432d800f129a 0x9120ffc017134e 0x1b1436388210f72) (w 0x5c4d384d1110e 0x221c06980b4848b 0x20c205ac1ff001e 0xb843478961033a)) (q (w 0x34e00b89a70586 0x23fa079c0b501e5 0x4245a983990e22 0x269c2c585f110ba) (w 0x3fa084c9a3002e 0xc3418784270d36 0x42414c8ab70616 0x1ac1fd85231c1a))))) (q (q (q (q (w 0x29c00b89a7110e 0x2d44d486d90cb6 0x25cc13980f31346 0x34a07fc00f129a) (w 0x1a3a069c0ff0ac2 0x253406989371af6 0x268c00b89a7001e 0x3c46b40d381e6)) (q (w 0x2d44d486a101a6 0x1b0432b8ab081a7 0x6c2079c6e10ee6 0x1b84438824f0cee) (w 0x19cc5fb40ff88c6 0x1b8407980ff1562 0x160c1b4867e833b 0x298429184630c32))) (q (q (w 0x161a0cec6e1033a 0x118c30c867f06d2 0x26943708a610a46 0x80436041b181a6) (w 0x34c4d286e10ee6 0x19cc1bc41ff8362 0x6c40ff80ff0aea 0x34c4d2819d0dc2)) (q (w 0x220c4d340a7814e 0x3fe007894d002e 0xc3fe8aeb12e5 0x24dc07f88331566) (w 0x26a4007894d002a 0x29e06989a5014e 0x2ffc069c13b0e55 0x164424e8c791626)))) (q (q (q (w 0x9c463740ff9a26 0x21a406882e4833b 0x309412741b198d6 0x22e44c141ff8dc2) (w 0x80600b89a70a3e 0x3c48f805910d9 0x15f202cc017134e 0x1b8405386271572)) (q (w 0x16ac49b82d308ca 0x5c4d3800f129a 0x16ac441893684ab 0x5c4d3800f129a) (w 0xc31c89728567 0x2534159883314de 0x13bc02c89a9001e 0x2e6c4d3405984aa))) (q (q (w 0x134402c85ef002e 0x534224801284ab 0x56c1bc858304a6 0x18645588a610a4a) (w 0x536334866b0dc2 0x189c00b8ab7134d 0x1640a689a909a2 0x13bc2be8533014e)) (q (w 0x19a40a689a904aa 0x16605386e100b2 0xaac35883190489 0x20c45378bb914a2) (w 0x2e6c34788331072 0x25342688017134e 0x26940538627001e 0xcdc568424580b2)))))) (q (q (q (q (q (w 0x2f1c30a862f1346 0x1b6402c89a50a4a 0x95432e858284ab 0x20e44188bb914a2) (w 0x1644d280a70c4e 0x17bc12289a90db2 0x8c4062820a84ab 0x195432f8d250276)) (q (w 0x268c5488b6115a2 0x2ee4528815b0c2a 0x20e441882551566 0x189c007894d1066) (w 0x26a402c89a5014e 0x23ba118c5ef048a 0x3c4a6823111a6 0x422118c017134e))) (q (q (w 0xc944b982730d3a 0xb5410086c10616 0x3c4a686d9123e 0x1644d28017134e) (w 0x2d44d441098462 0x16602c89a50212 0x2ada05ac4750f89 0x3c4a6891f05aa)) (q (w 0x29c02c85330c4e 0x48a007c017134e 0x584061405982c2 0x3c463899e814f) (w 0x2bea007c017134e 0xb6c532837301c6 0x30e37b89d6802f 0x3402084c23b0e55)))) (q (q (q (w 0x48e0dc864f1cc6 0x15720b0c2770ab9 0x362100c43302fa 0x2a4c13c8089000e) (w 0x59c0048b26800f 0x9dc05a40d98352 0xf4468540b58dca 0xaf43128cf28463)) (q (w 0x29e5e480a68477 0x9161f383e10e7d 0x230212ac5af12f9 0x176c6e340918122) (w 0x1adc0cb8bfb1316 0x2b341718d5509e2 0x12c1b889890d4e 0x33da159c6a50d42))) (q (q (w 0x1ff215bc04b06e2 0x14dc36842d393c2 0x32fc24b42e589ea 0x13bc18582570116) (w 0x37ec32f899303d2 0x207466286fb0d5e 0x2acc5288a071096 0x26b470287f10fee)) (q (w 0x1a642d982e5135e 0x35542ed86a501d2 0x5cc0b582e3068a 0x2b3400782b309ca) (w 0x4ac27a88268117 0x2b34355800f1bd2 0x1a942ef408b8116 0x113c15982a90116))))) (q (q (q (q (w 0x2e9c095408b8d4e 0x107c20985ec82e7 0x486090849684af 0x162c159c4cf0fe1) (w 0x1a9c007432585a6 0xd2636d804a868f 0x12bc21c80790611 0x1b1c2998c31066e)) (q (w 0x2e9c4d683490d8a 0x3a4353800f0156 0x211418f82e90bb6 0x1a84025808b0d4a) (w 0x9c41924079981a 0x26bc4a789391c0a 0x1a8402582e5135a 0x1e4565808b06ce))) (q (q (w 0x23e41a386a51c52 0x12c055817300f3 0x5ce1a386a501d2 0x2d9c4de85b5136d) (w 0x1a946f8804b00f2 0x2a4415982d285cb 0xb946e88565136a 0x5b4377800f04e2)) (q (w 0x5cc5368c0d0dbe 0x1e45b3808b06ce 0x1a9430e804b1c9e 0x1e4025837119ee) (w 0x1b74556816d8d42 0x1594025416d82da 0xb4e0b68df28567 0x3942172c8c303e5)))) (q (q (q (w 0x1a840b940cb8196 0x15041a3417380e6 0x34e449681a1171a 0x30344a5895312a2) (w 0x1e4352808b06ce 0x328a0b9c17302da 0x1a943538be10dd6 0x22c1b3827102da)) (q (w 0x110c1b8807902e6 0x1aac28d8bae864b 0x2d9c39e885700e6 0xd9c138816d0d4a) (w 0x1e422181730116 0x24d46dd81dc8693 0x22c1b3834908e2 0x5cc192816d0d4a))) (q (q (w 0x2ac63041dd801e 0x265449d847116ce 0x1a941b3800f03ba 0x110c0b9808b02da) (w 0x1b7c60086a700f2 0x5b40ca86d083bb 0x774350804b0d4a 0xac40cc855c864b)) (q (w 0x360451c80d50866 0x1cf4162847508e6 0xd9c1388b671ba2 0x2e043b78e4f0116) (w 0x29bc0b982ab10ae 0x7740ca8baf10aa 0x12c352816d00f2 0x307c19285010d42))))))) (q (q (q (q (q (q (w 0x2ebc42a8a6f02e6 0x1a940b68079032a 0x5ce0ee86a10096 0x10da162c1dd05a5) (w 0x2df416281bd02e6 0x1a940748baf10ae 0x65472780790116 0x5b40ee86a10096)) (q (w 0x1a8c007407980e6 0x5b607b83028117 0x3a0b9c00310a9 0x22342f041958d3e) (w 0x13cc26f41bd8bc6 0xb1638481dd8ea2 0x16ba169c7e50379 0x322181c0790a16))) (q (q (w 0x16bc6c080d50522 0x1584181804b00f2 0x248a064c07306ce 0x12fc489886b055e) (w 0x127c6f98c571bce 0x1e42d782790ac2 0x3a45bd800f06ce 0x1a7c34e86d3038e)) (q (w 0x32672780730192 0x3e417d86bd176d 0x2e4a06ac4dd0d66 0x20bc0258073097e) (w 0x3260648d9b05c6 0x1a5c52f86df0255 0xbb446c85ae81d3 0xb8c03c82e9152e)))) (q (q (q (w 0x39c2074c07301d2 0x38a441782ed05d2 0x32403c80e90523 0x366c71281348193) (w 0x1e443c85af0d3a 0xa440398b9f038e 0x110c00040e980f2 0x16bc3558e25026b)) (q (w 0xf1c2d7429180f2 0x2abc2d742af80f2 0xa4466082af00f2 0xa4672780730072) (w 0x2b7426b83ad1081 0x1df45c089f710ae 0x393c49f81a11152 0xa440e38c0d1b02))) (q (q (w 0xce413c80730072 0xabe03c85af06ce 0x18b40d082cb1659 0x12c72782af1ba2) (w 0xe414881c71b02 0xd9c19c827900e6 0x2d9a157c0790b5e 0x29bc2d6803f0116)) (q (w 0x24ec2ff82cb19b6 0x9e419c82af136e 0x393c03c85af06ce 0x30346c0804b0256) (w 0xa440398039038e 0x37a468d803e855f 0x4ac5b386a3001e 0x29ea176c9b70096))))) (q (q (q (q (w 0x105c1ab83d51cbe 0xe646e28b430926 0x2af42cf859d02ee 0x1b2a181ce4f008e) (w 0x3c00686a30a66 0xc0c3fb884b007e 0x1e417685ad10aa 0xabc17486990256)) (q (w 0x71c0258c0d0bfe 0x1cc01c89b70522 0x19c431886b4801b 0x212c47085fd0c0e) (w 0x16b4181881d0fee 0xcf40e3804b0bfe 0x3712174c0790b5e 0x20421d81c5117e))) (q (q (w 0x2d9c176c6a30ab6 0x38c0dd84ad05d2 0x3419b8a0b14f6 0x4ac44789b71276) (w 0x71c0398c0d0072 0xa441578e4f008e 0xace0e382b2801b 0x12c445f88bb1c25)) (q (w 0x34f41dd843b1bee 0x11c55e8e6306ae 0xbb46d342e99c9e 0x38c0dd84ad1082) (w 0x282c53d82b3032e 0x11c157800d05d2 0xe47278291181a 0x36064807301d2)))) (q (q (q (w 0x366c207802f056d 0x28c000402f85c6 0x16bc15b8e25038e 0xbe017840f00f2) (w 0x30145ae86eb0001 0xbe03c85af005e 0x30c41b88c3d096d 0x16bc36786eb0096)) (q (w 0xbc0498be100f2 0xadc0518c4c8073 0xe61b3802f0072 0x3702039c00d1899) (w 0x1cc71786eb0e9a 0xe450b804b06e2 0xe6006802f00f2 0x6e442a8861160d))) (q (q (w 0x16bc4a480010006 0x2614017898100f2 0x12c1b885c5059a 0x26a017c2e30d2a) (w 0x171401785db00ce 0x290c15b402f85c6 0x12e01785d1180a 0x1ce0258e090135)) (q (w 0x172c15b86ab0269 0xbc03980790b5e 0xbc1668000805f 0x12c03980790b5e) (w 0x802006c00d0072 0x229c32a88a50fca 0x1b02017cab31576 0x12a440c40399956)))))) (q (q (q (q (q (w 0x1c61cc80708097 0x178c49e8ad712a5 0x2d9c34788330e16 0x1e600680a480e7) (w 0x253a049c00d1131 0x174a04dc95909ea 0x344dc40a3801a 0x3260068928814b)) (q (w 0x2632074c00d12ad 0x344cd4135801a 0x71e00689c68373 0x270a100c00d0dc5) (w 0x344b54291801a 0xace00689be855f 0x26c215bc00d1135 0x344a042cd801a))) (q (q (w 0xba60068afe85c7 0x214a06bc00d01ad 0x346f742ed801a 0xc9600685188607) (w 0x364a1a4c00d1509 0x345734357801a 0x816006820486bf 0x38521b0c00d0b29)) (q (w 0x340544367801a 0xda60068cce8153 0x12204fc00d013d 0x340a24049801a) (w 0xdc60068754828b 0x20b21b9c00d1b3d 0x3423d43c7801a 0x5ce0b988cc801b)))) (q (q (q (w 0xae416d82e10001 0x2ffc4f58a0c879b 0x37e414880a50566 0xfee276800e87c3) (w 0xb8a207c64d15a5 0x348407444279922 0x10de6c782548853 0xa42221cab11c31)) (q (w 0x3674052444b8fe6 0x11462938aa6889f 0x205209ec13d038d 0x1b64242447b906a) (w 0x15e02b8124890b 0x18da092c2db1491 0x17041de44b58b92 0xf7601383dc877b))) (q (q (w 0x29225bc0290e31 0x16ec0e344cf9af2 0x135e1138ba289a3 0xd52123c24718f9) (w 0x6bc148435585ce 0x13b64708670835f 0x6721cdcccb0735 0x2407e419d8592)) (q (w 0xb26104873481fb 0x3a1f7c3ef001d 0x143c00744f18aae 0x142e288800e89e7) (w 0x3a287c513001d 0x153400745118a2a 0x14562ac800e8a27 0x412007c517001d))))) (q (q (q (q (w 0x13341fa4105899a 0x6e266801a87eb 0x14ba00cc4cd0031 0x13342ad4517899a) (w 0x146e26686a88a33 0x157a296c4cd0a59 0x82c13044cd899a 0x8b611682c88417)) (q (w 0x1e2130c1bf16c5 0x24aa164c4ad0aa6 0xa0c16a84370006 0x3254468837a8a5f) (w 0x8b22a6c2e104da 0x197c1f3843f02c6 0x178450681031972 0x1f0c385881f0b3e))) (q (q (w 0x28443ff8b7d1566 0x13e44e64163972a 0xacc2f88290845b 0x17640b686f687cf) (w 0x3dc07a873682db 0x18ec31e85d709be 0x7c423b82c4887f 0xc1a162c5e909b6)) (q (w 0x95226cc68909b2 0x114453045578d42 0x156e10281350ab3 0x9ac5d981430a31) (w 0x17bc2ad86c11792 0xf9c09a81950dae 0xf2471e4143840a 0x9a60098c9504d2)))) (q (q (q (w 0xabc1e4ce631919 0x12b413482e31126 0x31fa134c26b095e 0xf24157855b828a) (w 0x162c13481b908e2 0x1a8412a819505d2 0x2f241358529014a 0x3232134c6d70d82)) (q (w 0x11c40dc43c99976 0x9cc69e8c5f0abb 0xde459e833701d2 0x9a404083c902ba) (w 0x9540ca82e90b16 0x2f2413585290d42 0x642134c6d70d82 0x224c15781251202))) (q (q (w 0xf3c2e7849905c6 0x38c457e843d07c6 0x9ac134807f00fa 0xacc36085291792) (w 0x1a8412a82e90dae 0xbfa03fc00d014a 0x11dc3c28301102e 0x9a63668c5f10aa)) (q (w 0xc142ee81f103b9 0x50c2ac807e8603 0x8141f381350bde 0xa5416884a680ff) (w 0x17a4406876f0d72 0xbf4243872d0e52 0xa520a1c27301ea 0x23b43b785a10046)))))))) (q (q (q (q (q (q (q (w 0x1e1c3ec83008047 0xb8c0c180230286 0xce419e82af1aee 0x162c15b82690676) (w 0x9cc09a85f90bee 0x5b401187868287 0x10fc27b83290d36 0x9cc2fc85f70b16)) (q (w 0x1a6a011c1830c76 0x3d618282ff01ea 0x1d04011806505c5 0x18ec2ec80f50f16) (w 0x3a413981430c4e 0x17bc18586bf065e 0x17e42fb82cd056e 0x9540ca82e90dae))) (q (q (w 0x3d2011c1350d42 0x18ec2ec843f16aa 0xadc04b82688287 0xdd419b826882db) (w 0x177407a42698586 0x1e0c3cf82c507ca 0xa3c3b8876b1016 0x5b4171818304d2)) (q (w 0x162c16682b70286 0x65417485f90bee 0x149c27786a104aa 0x17bc3608bc904d6) (w 0x36bc26d40f58dae 0x57c37882451406 0x3dc25e822b0322 0xacc34d830701f2)))) (q (q (q (w 0xadc219832904aa 0x137c17986cc81f3 0x2044405874110b2 0xacc07c83e51406) (w 0x1bc462f40f984aa 0x50e0ca81f105e2 0x17a41f2869b0d99 0x1e243c2880b10aa)) (q (w 0xacc2c5814301f2 0x9ac277819505d2 0xa0c36b86c11792 0x1a8412a830f0866) (w 0x12ac2ae40f9856e 0x162c07c809718be 0x9540ca82e90566 0x1b5c36085270d42))) (q (q (w 0x3dc3c68306812f 0x10fc37b869b0fba 0xca404b863b0bb2 0x17dc15b80f5061e) (w 0x9540ca82e90bf2 0x1b0427781350d42 0x17bc159807f0046 0x25e1f382050dae)) (q (w 0x17bc31385c10cf5 0x136207ac26b0dae 0x1c2c162873d0bba 0x215c42a87850f86) (w 0xabc19c80f50d9a 0x25c074803905b6 0x17dc2c582cd056e 0x9540ca82e90bf2))))) (q (q (q (q (w 0x2f2413584ef0d42 0xacc03f80230d82 0x4d410286d70bde 0xb6c01c409787ce) (w 0x25c0a2827301d2 0x8c3608bc904d6 0x1b5c350825500fe 0x81415985ef026a)) (q (w 0x11f403c402387ce 0x25e26280c880ff 0x8a07ac2d10191 0x11ac0ca402380fe) (w 0x1454278801280ff 0x50e36b8c3281f3 0x1a2429b8c870d89 0x5b611b82e482bf))) (q (q (w 0x2dcc6a181a301b1 0x369206cc591153e 0xce45d841918342 0x124c1d4824e8347) (w 0x81414ac51f04d3 0x275a162c0230bde 0xb9639e88570bb2 0x43407b80c30651)) (q (w 0xadc172830705fe 0x1a2c3c685f90bee 0xce4235873d10ae 0xabc1598369032a) (w 0x51412a82c5026a 0x3de1ca83f68187 0x812162c2c70191 0x1a840e340c38186)))) (q (q (q (w 0x7ca061c0c30156 0x6c01e42c78456 0x994128867e8037 0x15c435f8378807b) (w 0x60c1688e2684a3 0x1b04074830b17da 0x9b43b982e306c6 0x1b8422e8bb30892)) (q (w 0xb9606486a104aa 0x2ddc18587130269 0x2fb40c1876b051e 0xaec07482c304e6) (w 0xb8c0ac814b1506 0xb94731854d099a 0x65437081b908e2 0x52e06486a104aa))) (q (q (w 0xf415c83651999 0x94412786c108c6 0x52c73a834b04ca 0x17bc10283690dc2) (w 0x15f20a5c0230186 0x1b8453084630a46 0x9460a58023040a 0x81215cc1590c99)) (q (w 0x144403142e58a3e 0x361c73142f38a16 0x9440a586e106f2 0x8145e3826b0186) (w 0xb240dc42fd8046 0x11f41398c5f0a82 0x2efc15e42c988d6 0x14ac0c689cb038a)))))) (q (q (q (q (q (w 0x95416480e9196e 0xd2c731835b0f4e 0x189c23e8337068a 0x56432680a50b22) (w 0x12cc1398556838b 0xb8c07480bb0306 0xdd416182e105b6 0x15ec06480f3038a)) (q (w 0x1494235826b05fa 0x13bc102850f178e 0x8c37080c30566 0x812061c2510296) (w 0x8c37080c30d82 0x812061c2510bde 0x52c01185ef03fe 0x814198841481e7))) (q (q (w 0x1b8406181350296 0xb9401180f302b6 0x8e01180c3026a 0x145a061c34704a9) (w 0x1c52079c06100ba 0x311415d414b84fe 0xd8c07441c59aba 0x8c1f341ff85a2)) (q (w 0x6e416a891c840b 0x105c21d846684a3 0xefc4ea804707aa 0x34cc157427f8926) (w 0xaf635289468577 0xa2e5598a6f0515 0x1c8a164c6a504a9 0x178c3a9856f02fa)))) (q (q (q (w 0x2d844eb859f0caa 0x21543f8880b0cbe 0x209439d8a3b103a 0xb22172c2710f8a) (w 0x97217ec1c714b6 0xb14074425d8c66 0x22d215dc2bb1a66 0xc67e42c58c66)) (q (w 0x19040d388ae85ff 0x22c15941a7867e 0xc1627c87328603 0x792198cd2d00ed) (w 0x2fc1be41e58b9e 0xbcc196826b0c26 0xe2412c433b8a16 0x17846be853f046a))) (q (q (w 0x16446e68a71093a 0xacc052800d17fe 0x641a34259840a 0x1f8a1b2c31f0612) (w 0x299c0ca4395890e 0xf3e5f68b4c8793 0x155a1f1cc030599 0x159c6be82818502)) (q (w 0x294450d8a07162e 0x235451d837f0fe2 0x111c1ea83991002 0x8142c882b70846) (w 0x4d423586350baa 0x40c1c4828086ff 0x29c42b385e11afa 0x294450d8a07104a))))) (q (q (q (q (w 0x8a40bb8a190fe2 0xdfc32c822b049a 0x4d4135861b08d6 0x147c5e38e430ee6) (w 0x8142c882b70a1e 0xb8c23286350baa 0x8ae0528485008e 0x3a41858c8b04a9)) (q (w 0xd8c360814303fe 0x50e24282e30daa 0x2ac40a6815b0f79 0x1754102822b0286) (w 0x187a0a1c0a50192 0x156c12a414d8a66 0xbec26e41ff855e 0x159c024422b8d12))) (q (q (w 0x7c46fa87fe849b 0x17541028049049a 0x29431481628093 0xadc16682b3040a) (w 0x16944d6424d96ce 0x249c59589248503 0xdfe29c854e85f7 0x13a1f3c537156d)) (q (w 0x6fc0a443f780c2 0x105e47380628293 0x8405781470209 0x206c24d83a701c2) (w 0x17340dc405f80be 0x9fc2e48dca815f 0x28c0a74105877e 0x5b45064105820a)))) (q (q (q (w 0x17602e80a6828f 0x3532053c7030169 0x2c8c28c80e1008e 0x27541df80e316b2) (w 0x53e31380e1946a 0x10ca211c3ad1611 0x1bc4384875d1c42 0x9d40b0443f84e6)) (q (w 0x24c46e4895a82c3 0x51a223c97712f2 0x2b443158d250276 0x1c5c347414796c2) (w 0xf1e1e381948893 0x25ba025c04b0c85 0x19540a344678d4a 0x1c2c3818bb914a2))) (q (q (w 0x20cc41c88311566 0x129e73a89d48937 0x29a0dbc3bf036e 0x6345e340a7894a) (w 0x222423687c4894b 0x225c4b48ddd04f2 0x34dc253446d92f6 0x99c55544a7877e)) (q (w 0x194473a4267894e 0x12b2133c4a704ce 0x4ec08444a78a26 0x1296252829e8213) (w 0x12ce4bb804512a1 0x13164a58d3b1989 0x13663f8876b16f1 0x2acc59584110ea5))))))) (q (q (q (q (q (q (w 0x33fc43944dd8e16 0x960148025004e 0x162c2fc81810b3d 0xa6444802a804f) (w 0xdfa015c9d908a9 0x7dc38e41818a6a 0x33242f1437f834a 0xb7e65682de88ab)) (q (w 0x364227bc51f11e5 0xa320d7c1af0bde 0x114451a824f179e 0x398c00981c1186a) (w 0x2b8c28f869d04fa 0x2eac5ed41c186ee 0x147c1b1852b018e 0x18ac16f40c795c6))) (q (q (w 0x126e2f8849a85bf 0x143e4c4879715a1 0x198463580d10111 0xb7c4b84089920a) (w 0xb7e39c8541132e 0x24fa223c44712f5 0x25a44de89b70d26 0x1b6406080a88a23)) (q (w 0x2aec0d7859c8183 0x25a44aa82711566 0x24140cb8a28835f 0x2c429081af0ef2) (w 0x25ec2498ae30732 0xaec36c851f0d42 0x26f42c589690182 0x2a7416f41af8896)))) (q (q (q (w 0x392459a45158576 0x65435085150d1e 0x6be0d780c10576 0x25bc347847f0935) (w 0xd264a389790692 0x6ba24dca9d0a1d 0x2a946a741af8d3a 0x1a8429082df10ae)) (q (w 0x6bc27b82df832a 0x136641284d88a1f 0x9c41df84a708d6 0x262c4aa858b0306) (w 0xaec4b489bd127e 0x11465689448a4f 0x29443508349015a 0xaec293868f1062))) (q (q (w 0x6bc16f850f0152 0x13a43f341af8d3a 0x147c19782e709d3 0x143c28a85208a1f) (w 0xb7c19281950d42 0x27cc12742df8d3a 0x143c15d84510a2b 0x124c1cc81af16ce)) (q (w 0xc455b45278a3e 0xd8c2f78c1b168a 0x24b2018c51f0db2 0x2b425989450346) (w 0x11401882bb152e 0x1a8429384470a22 0x245a018c1af1bf2 0x294448c8925195a))))) (q (q (q (q (w 0x1a3c24d8831098e 0x14cc5a781f88347 0x272c0bb83cb095e 0x17bc5e7829f19da) (w 0xcbc5b383630542 0xcbc35082e7094a 0x7e601882df035e 0xc422586a10345)) (q (w 0x68a0fcc1f90576 0x1a8422385111836 0x1a740fc8031035e 0x68e731806a8063) (w 0x6be2628c8104a1 0x23b413485ef101d 0x113c44e81af10ae 0x31c0ca851f0a42))) (q (q (w 0x4a0d7c031096a 0xddc0fccd3f192a 0x109a0d7c031035e 0x9a644e82519212) (w 0x2d9c1cc83a90a29 0x94413481c10926 0xc40d780c70a3e 0xd8c0e1857c835f)) (q (w 0x16c464a8bc71cea 0x68a0e0c6d9065e 0x68e170845908be 0x398a0e1cc951ce9) (w 0x15f4291806b1a7a 0x70c17086d90346 0x24520d1c32500d7 0x37041a484c7008a)))) (q (q (q (w 0x70e35082510896 0xd8c6df815b1395 0x32dc29582db19ce 0xc40d181c30db2) (w 0x272c4284269835e 0x32dc16d80a919da 0xc9413485250386 0x1a7401881af0346)) (q (w 0x68e69789748063 0x91a0d7c4750c1d 0x14dc0d141c38b92 0x114459f42698e72) (w 0xc4350826885bf 0x1a3c4188a51032a 0x1e416f82bb0d3a 0x14dc50742698062))) (q (q (w 0x2d843a9885d1942 0x20cc3858939127a 0xd26347883114a2 0x245a0a3c17b028d) (w 0x13746ca43cb8992 0x20cc69584a90f76 0x1ce429f85371942 0x1a3c4188a510346)) (q (w 0x1a8434e82691836 0x1ed435944278062 0x259c4ad8ad109ba 0x68c6508537084e) (w 0x20cc4188a510e72 0x9a460d80310d1e 0xc46c686a10d3a 0x283416a84488347)))))) (q (q (q (q (q (w 0x26b44908cd9129e 0x237402e8e3484d3 0x2b42010c2e10042 0x1014528802f05e2) (w 0xa644198831070e 0x1f8416a868f0502 0x391c4ba894f04d2 0x222c4d6892119b2)) (q (w 0x228470f81a2805f 0x8bc048405d8062 0x213c3f785f1170e 0x1324267892505f6) (w 0x1c2c5dc87570852 0x3e44768b7d0f86 0x215c42a88590a66 0x398c1a583c91a7a))) (q (q (w 0x11f40d18021066e 0xc4350869d005e 0xbe01888a100ba 0x2b40008bbd1cb9) (w 0x1a8434e802f04a2 0xb544a4402f8062 0xbc03c405d9236 0x1724033402f8062)) (q (w 0x398c22083ec80cf 0x2cfc1988a8b074e 0x19c329807905b6 0x68c017832f196e) (w 0xc4450869d0062 0x2dac1d2810480cf 0x87c09f83c500f2 0xcbc018818f00c2)))) (q (q (q (w 0x11c017852b196e 0x2752048c1a300ce 0x6fc61a8e63170a 0x22840d1802f0122) (w 0x10470340918062 0x38c09f80810782 0x63c4288cf3043e 0xb6c295832f0062)) (q (w 0x2440518047005e 0xf6a020c1a300ce 0x215c47685a10732 0x2b619b8e6311ca) (w 0x33d4020816f0799 0x2445b380a3015a 0x1a7403380470d42 0x68c017852b02ee))) (q (q (w 0xbe01888a10062 0x3632020c24304dd 0x152a017c02f0062 0x712018c4d50de2) (w 0x1a8417640679cc6 0x1eb40d2860e8123 0x11e423b83b3171a 0xb3415b824d0a6e)) (q (w 0x81415980a50856 0xabc0e182e5032a 0x81424f80e90522 0x1a741b482b30eda) (w 0x2302051c47d005e 0xf8450287ef03e2 0x1f0c3858bb91b5a 0x216429980f911da))))) (q (q (q (q (w 0x95469e885710aa 0xd141a58e6311ca 0x387c0528021066e 0x3a414882b70146) (w 0x1a741598205059a 0x4d2051c47d005e 0xbc16680a3012e 0x93c5e78af4812f)) (q (w 0xe645088451075a 0x81428f8ae30926 0xbc05280970eda 0x1c8c0b68c5e8147) (w 0x8340818a2f0362 0x28ec5fe880d073a 0x65423584550e7a 0x2b645b980c910d2))) (q (q (w 0xf1c3bc87ff0436 0xadc15d82af04e2 0x1db410280e90522 0x4d405282b306d2) (w 0x25c035802f0146 0x25c2e4841880d7 0x217a035c69d00d6 0x150c2a2838103de)) (q (w 0x7fc51d84551712 0x11ac12a81c1028a 0xa4424f81350d42 0x6543b682b3040a) (w 0xbc34e8369014a 0x1ac287806b0182 0x1ae03582df00f2 0x1aa04bc1df06f1)))) (q (q (q (w 0x1c2c16940a3890a 0x1b3442b88550ede 0x32417482550672 0x8c1598369055e) (w 0x65435082b701d2 0x12ac03540ad8576 0x5641a6837a8183 0x50e0a182b2820b)) (q (w 0x1b0471882531c05 0x2b945308065087a 0x19613685cf0dae 0x21a20b7c0a300f1) (w 0xabc05683591706 0x9cc17482b30576 0x32407486a104aa 0xe646cb86cc815b))) (q (q (w 0xa341bd8495066e 0x57619986bf02ba 0xdf465581211561 0x1d94071815d0072) (w 0xba40118b6704da 0x29400680ad05c2 0x5bc36b869d0182 0x34f201cc06b0146)) (q (w 0x842e78e631622 0x1ddc43481bc8043 0x25d45ce87f1140e 0x26b4671892112c6) (w 0x80c5b3888b1356 0x41c1cc8127066e 0x218c5588493092e 0xaec54b80650bde))))))))) (q (q (q (q (q (q (q (q (w 0x1a7405180c104da 0x5bc0ca86a10dae 0x9b4010803900d6 0x86035816f0dae) (w 0xa7c0c68bc715f5 0x2f2c0a08ab10d82 0xcbc17380cf1466 0x8603580210dae)) (q (w 0x11c42a086a103fd 0x1a741b4876d032a 0xe601780210372 0x840494065896a) (w 0x28e010832480d7 0x132056c8ad06cd 0xebc3e1870b1772 0x21640b382350412))) (q (q (w 0x28142158b8710aa 0xf8c5c683e102c6 0x18b42c482b7059a 0xacc1028291014a) (w 0xcf4056404d8a82 0x1ffc1d881f103de 0x31445c4845518be 0xa44052862d04e6)) (q (w 0x3a2056c2b3040a 0x1a8412a80ad0a1e 0x6542388541009a 0x162401081b90392) (w 0xe41548065014a 0xbc34e80a308fa 0xe625d80c88043 0x1aa026c32f1145)))) (q (q (q (w 0x244010c021090a 0x10461a4065805e 0x1b1c0dc8337002e 0xacc1b48b4f168e) (w 0x5dc34e876d040a 0xa44032832f0a56 0x5e0178021059a 0x60c34e8023079d)) (q (w 0x11c400b802105c6 0x1062ab81950372 0x11e423b833d0091 0x20943668b170206) (w 0x1fc45288a1b140e 0xacc052800d171e 0x8417184ab04e6 0x155c29b869d0046))) (q (q (w 0x5c16681950082 0x8e34e80e906d2 0x1cac344813309c5 0x29442fb8a670076) (w 0x18ec2eb8abb0f86 0x20cc4188ad70c7a 0x2ef4347858b156e 0x14dc43d893112f2)) (q (w 0x841fe86ab000a 0x65434e82a91936 0x8466e80230042 0x6040ee40238d42) (w 0x11e43078593048a 0x30a4404404188ee 0x1e4024c32f0dae 0x5e00b802305b6))))) (q (q (q (q (w 0x30d41ba826b011d 0x14ac19786d70042 0x162c26c402385b6 0x26aa032c46b0306) (w 0x26b44ba86930956 0x1a74010893912c6 0x228400b802f0d42 0x2ef42c58c8480d7)) (q (w 0xaec010800512f2 0x33743508a970d3a 0x8403c86a100d6 0x1a4c4d54005802e) (w 0x24e44b189ad12ea 0x664187804080d7 0x24145e9828f0c7a 0x1e7c3ba8ac50d9a))) (q (q (w 0x1fc43fd8a510eee 0x60c138859f18c2 0x1a8412a83390a6e 0x8417182b7032a) (w 0xacc1b48205055e 0x3a416680170576 0x264a002c69d000a 0x9e419c85cd0956)) (q (w 0x25d403589210b16 0x335a020c963135a 0x1041e58537192e 0xbc35080490586) (w 0x1e400280170042 0x1ae25580a48083 0x14dc2e681b91126 0xb0c0648339059a)))) (q (q (q (w 0x1a840a282550092 0x5c157802105c6 0x9fa002c00500f2 0xd9c0dc8a050732) (w 0x3245be81cb097e 0x2d845c38857169e 0x1e429b80050522 0x814166802105c6)) (q (w 0x65402082b306d2 0xe6471c40058d3a 0x1fc453885a1075a 0x162c61f88250ffe) (w 0x5e4b78273130e 0x201c0f8819b0e35 0xeb43d08a710aa2 0xe642fb8e390742))) (q (q (w 0x9cc2c585a10b3e 0x1d9c07781d68083 0x1dd443a8c7b0526 0x1fc43fd8e690e02) (w 0x5c23c84770082 0x25bc5f7898704e6 0x131c23d887f1292 0x11c32d8005064a)) (q (w 0x5e350802104a2 0x245448c827300c9 0x8412880171236 0x244a00bc5630d42) (w 0x5c020c933098e 0x2dbc4c040178042 0x246c34985cd130e 0x2fcc032896f0f2e)))))) (q (q (q (q (q (w 0x11c15d80050b16 0x1a841548a970042 0x8402080170ac6 0x2ddc0644017832a) (w 0x60c1398bed0ed6 0x11ac01082e30aae 0x3a401082e301ea 0x5c1b48195026a)) (q (w 0x2fb42ab40178d3a 0x841718a910fe2 0xbc14882b300fe 0xbc09a80e906d2) (w 0x333200bc69d002e 0xa54024cab102b6 0x5c002802f0a3e 0x125c058802c80cb))) (q (q (w 0x1a7410280c905a2 0x9cc01082e30306 0x1428f86a104aa 0x1a7403280e906d2) (w 0x192c6794017802e 0x272c6768c4f0ee6 0x32dc16d87cf1cc6 0x8e29280210046)) (q (w 0x5c017804906c5 0x1a4c4c3402d800a 0x1a4c491404992ba 0x158c02484c7122e) (w 0x1a7401680230152 0x378c0028017005e 0x13401080410d42 0x8e0028017005e)))) (q (q (q (w 0x8c02680a90285 0xb600280170d3a 0x272c5df80a90475 0x32dc16d8ce702b6) (w 0x5c01686d90042 0x2a4052402f800a 0x11ac01782af15de 0xb8c350813504aa)) (q (w 0x8414881950566 0x8c01680170d3a 0x29427b80ae805f 0x51419c82cb0cda) (w 0x32412a80c7055e 0xb4148802f0d42 0x8c17182b306d2 0x8400b869d032a))) (q (q (w 0x4142074005800a 0x5e370826d05c2 0x2752010c323012d 0x1456040238a26) (w 0x5e00b82e2805b 0x24ba017c1d50649 0xe4a020c19d1cee 0x21f472c8329096e)) (q (w 0x2aec587870702fe 0x220c4198ab314de 0x119c4c440498306 0x1a3c41982850006) (w 0x19240ab8216809b 0x542f78c230c4e 0x19637085ab04da 0x187c2c385771ce9))))) (q (q (q (q (w 0x2cec00a407f88ca 0x1d4663874b0352 0x248c48985890fae 0x1c1c0bf8049098e) (w 0x2c3c4fb8a510eae 0x20e44188ab314de 0xdaa024c68f1066 0xcdc299837500ae)) (q (w 0xa2c42a86c70d8a 0x248c2f786270b12 0x1b842d5826d002a 0x124161825105aa) (w 0x23e01682a908ca 0x398426388db1245 0x1ddc3ab870702fe 0x2acc53789f714a2))) (q (q (w 0x1a3c41988391062 0x23c15d802d0092 0x46a024cd23005e 0xe2409b408f800a) (w 0xca4125810f0aa2 0x1f0c2a08c1d1536 0x29bc38387d70006 0x132048c70300ea)) (q (w 0x144c7887f0ac2 0x124026c94900ba 0xc5c0c28c208093 0x141c05e815480bb) (w 0xd1412a40978632 0xa1c55a8bac8147 0x140e3848b0512 0x2be3528204815b)))) (q (q (q (w 0x3a4060c27304aa 0x123c27c8346818f 0x31c2ce87f90dfe 0x162409a81c7015a) (w 0x9cc12a8689014a 0x1962056c00501d2 0x5464a8e531846 0xb8c08385cf0b56)) (q (w 0xe6413b81830dda 0x12da063c271055e 0x1dd414b8c2d062e 0x9dc13a8a190ff6) (w 0x71c19280c9018e 0x2940608135091a 0x2b607480ad000a 0x15c082820f16a1))) (q (q (w 0x5413682e1160e 0x30637083450b56 0x2b601780490159 0x284423583ad094d) (w 0x542f786271476 0x30dc17185890b56 0x3a419280c90176 0x12401780a5026a)) (q (w 0x108c05040c7815a 0xa4c0c182e3002a 0x1f1441287ff0ed6 0x31c1cc847f091a) (w 0x2942c4813501d2 0x2b42328049005e 0x2d4473a8d3c805f 0xb8408281e5036a))))))) (q (q (q (q (q (q (w 0x2b613680150dc2 0x398a063c0f505c5 0x192446e8b03041e 0x2b40828193044a) (w 0x16ac00a826d064a 0xbc15d82c30b9e 0x12407480c70dc2 0x362a017c079005e)) (q (w 0x13e42448ab30116 0xe3c3478b331066 0x1425c802f0236 0x3be002892a8093) (w 0x3bc27c8b330895 0xbc26380490046 0xaec25a83fc8047 0x8e69180230093))) (q (q (w 0x8c00284c71b01 0x8e03c804d005e 0x29bc0018d070185 0xa442ff813501d2) (w 0x1401181c7005e 0x71c54080c2809b 0x29cc43340f5800a 0x2c7a08dc54f058a)) (q (w 0x3d2090c317030a 0x140e385ff1a0e 0x315472c84b681eb 0x2ec06441278306) (w 0xb8c0b580bb86c2 0x71c2ff80e9024e 0x5ac1714127800a 0xc6405e8a9506c2)))) (q (q (q (w 0x140e385ff01d2 0x23b450a8126817b 0x3a42ff81210ede 0x1423580bd038e) (w 0x2f41a380ba817b 0x3d442481c70bfe 0x3a409a802f0522 0x123a05dc0050046)) (q (w 0x14141cf846f016e 0x25c08d83d10736 0xabc13888891a56 0x23b43e481210176) (w 0x3a415b80f51092 0xbc14885ff026a 0x20743bc8023038e 0x136002804d10aa))) (q (q (w 0x12d404bc0c701d1 0x2ee01180b78576 0x13205ec34705d9 0xbc01183570176) (w 0x170433c4023800a 0x17bc055864508ca 0x144aa86e112b2 0x2f7c1328012805f)) (q (w 0x386c023864d077a 0x854331404d8b82 0x2ee08c859f0bd6 0xbc5cd84ef0099) (w 0xbe002895512b2 0x31e00284e512b1 0x31c07ac7c7068d 0x2564017894f19ba))))) (q (q (q (q (w 0x14347883314de 0x31e4aa8d77005f 0x2acc12d84cb0ccd 0x1a3c41c8bb91066) (w 0xf7c01f84fb0e1e 0x29bc358811917ce 0x2ccc2ff868f1066 0x2564439808b0243)) (q (w 0x2ec677800508fa 0x29bc3588ab30ac2 0x2ccc2ff868f1066 0x2564439892d0242) (w 0x49e002802308fa 0x484093834719b9 0x256443980c7125a 0x12d4002802308fa))) (q (q (w 0x49e04580aa818f 0x33ba0a0c00512b2 0x11f42b080bb0116 0x2e6c55988730046) (w 0x1a3c4198a6f0d62 0x251a0a1c00512b2 0x21c6354157868e 0x14c0fa831b0672)) (q (w 0x1d6c3c887d10a12 0x163c444811b0e62 0x17fc05d86870b16 0x8545c540538232) (w 0x426a870f0f4a 0x15842808ca1182e 0x2ee43c28ab300a6 0x294469587771072)))) (q (q (q (w 0x46443981211062 0x20cc53785ff0d62 0x2564599892d0d1e 0x8c23e802f000a) (w 0x1bd2017c0c7128a 0x1fb4466856b0226 0x2e94418883b14a2 0x253c04d85370d1e)) (q (w 0x1ecc322844d09c2 0x25642f780ab0c12 0x170c063894510e6 0x21e002802f04da) (w 0x241463788cf0355 0x1c3c3a382790672 0x29444198ab307a2 0x57634788310eee))) (q (q (w 0x18c22e815b0041 0x254c32288290d02 0x85468f8d15128e 0x1b84358815d040e) (w 0x13ec27e8ab314de 0x1a3c5cd88330136 0x1443989590b4e 0x333415c80148043)) (q (w 0x28d406f864c8137 0x9b4043802082c7 0x170c0e480c7128a 0x55a010c955005e) (w 0x253c280815d1a3e 0x1abc35881190286 0x1a3c4198a6f0282 0x251443989590b4e)))))) (q (q (q (q (q (w 0x31c01081c9000a 0x1b0c6294021805e 0xfac40182ad0562 0x13543da86bd0e92) (w 0x1a1c2c688890236 0x34545a9865f0d0a 0x2acc2ff82150422 0x20e45dc88330f86)) (q (w 0x20c45288d2b0eee 0x57459984fb0d1e 0x1ac408c8be709f6 0x17fc347883314de) (w 0x1e8c5c540879666 0x305c0ae811b042a 0x1e1455980530a02 0x34ac3bb88391772))) (q (q (w 0x1ac408c883114a2 0x17fc347883314de 0x72401080871666 0x21cc0638945005e) (w 0x169c011847d12b2 0xe542864021800a 0x45c08c8296805f 0x10c2e08c6680a7)) (q (w 0x1da42d081d70732 0x2acc30684350b16 0x3522021c005138a 0x170402684650ad2) (w 0x27142f780c78dc2 0x45e002813d000a 0x1ea08dc6a51261 0x73c0d680090b1e)))) (q (q (q (w 0x260c18b7504be 0x1d2c3b487a50236 0x182400184350866 0x45c60e80ab0c16) (w 0x2aec53c8a51004a 0x20e44188ab314de 0x8c23e868f1066 0x1ee15480210b4e)) (q (w 0x270438686a51c39 0x29e42d380430bee 0x39840ce89431072 0x8644188a510eee) (w 0x2aec06d89df022a 0x144b6868f1066 0x103451886f28087 0xec29b85f70816))) (q (q (w 0x398402180011366 0x169c51f896d04e2 0x94418877714a2 0x1a3c4198ab31576) (w 0x150c3794043800a 0x664356854f0de2 0x240e789df1cc2 0x20e453c8ab30306)) (q (w 0x17d4418877714a2 0x10cc3d2874b07a2 0x182421a876904be 0x1a3c4198a6f183a) (w 0x10408d81178c16 0x9402180ab0006 0x2aec53c8a510eee 0x20cc41c88311566))))) (q (q (q (q (w 0x8c23e868f00f6 0xba020c0210b4e 0xbe002889f00a6 0xc1c363823903e9) (w 0x154418e809905ea 0x10d419487610f2a 0x10e0028115113e 0x14e002830d0a75)) (q (w 0x136c2a08cb51339 0x1ee002840907fe 0x1e144a180530085 0x1a3c4188a511066) (w 0x1f0c453807b000a 0x163c2c688330d1a 0x1a14343836f0b16 0x28fc268868f07b2))) (q (q (w 0x10401089c51286 0x224455b4053800a 0x36c2a780990a86 0x2dd434286fd1cc2) (w 0x2aec0c18ad70012 0x294441c8a790f86 0xca41e888310eee 0x1e9421a87690e96)) (q (w 0x13ec53787070866 0x1a3c4198ab31996 0x24c2004cb9b09fa 0x332c1428009006a) (w 0x20cc27a8ab30006 0x169c23e868f1736 0x84011804100a6 0x1a3c3f4897e806b)))) (q (q (q (w 0x1a0c313864d0cde 0x9b42e186e109c2 0x1409e4041800a 0x35dc4b6804100a7) (w 0x1ee00289c50bde 0x15cc7228163036d 0xd204cc5c308ca 0x26c4e2407b80f6)) (q (w 0x179a08dc00501b7 0x1d7426a81f307ca 0x5f423886f10112 0x27042cf87c51906) (w 0x3524103861306de 0x7242d380410236 0x2acc13889c5113e 0x67473088330e16))) (q (q (w 0x14418877714a2 0x8403d802300a6 0x271401a8d7712da 0x1382020c68f000a) (w 0x170c2f780ab0c8a 0x1abc277809a80f7 0x25ea04dc07b0113 0x94142809b0fea)) (q (w 0x2aec559802308fa 0x15844198a6f0006 0x26e25588a0804b 0x9408dc1c31141) (w 0x960208021006a 0x35a473a80df095d 0x19146598cdf1782 0x1a3a01ac5c30986)))))))) (q (q (q (q (q (w 0xa144194025804a 0x1e72020c5610d1e 0x13cc0268025068e 0x12ac4508023004a) (w 0x1ff404589bc81bf 0x24fc34788331566 0x9401080df138a 0x13cc06d40df800a)) (q (w 0x22206dc0050046 0x1ec347883314de 0xd1c4bd408981b6 0x4f634788330006) (w 0x20a044c08901b6 0xce44828a93119e 0x37c04480528107 0x228206dc021004a))) (q (q (w 0x36c09e84ab0112 0x9606f80250042 0xe0c13381d909b5 0x9c400585a112da) (w 0xec01786870d12 0x227c2b086010c06 0x1cbc07d400b800a 0xc74021878f07fe)) (q (w 0x12542778d49040e 0xe6434680b1022a 0x1a14343858f0b1a 0x2c2688c55114e) (w 0x196c022802308fa 0x29443e187851576 0x2a444e08a3f1062 0x20cc55980211286)))) (q (q (q (w 0xbe00280250d1e 0x219c333818304b9 0x1efc3d284531716 0x10d41e884330ed2) (w 0x17fc5998ccb09f6 0x20e45dc8ab317ce 0x20cc53782ab183a 0x11f4017803b8d1e)) (q (w 0x158401280210046 0x3294299875e805f 0x1f2a021c00516c2 0x2e400581310b36) (w 0x2acc44f80850fca 0x2e00287c31576 0x12f400580830a75 0x9c46958e6109aa))) (q (q (w 0x11f449584b512da 0xbc0e480210b4e 0x1ddc4198ab317ce 0x20c452880431382) (w 0x1401180250d1e 0x84011847d0076 0x259a005c561004a 0x22c2017c97902d6)) (q (w 0x318a022c0050cb6 0x2704022800517d2 0x26cc1f3862713da 0x1400580250cb6) (w 0x29bc01f803a8017 0x11f4005868f1066 0x2e01280210046 0x10b41a1813b1009))))) (q (q (q (w 0x1d4c5b08ad1046e 0x196c4e08dcf15da 0x294401dc08b000a 0x20cc559870b1062) (w 0x9400580458d1e 0x1e6420482c0810b 0x37c46fd87931996 0x2acc32d802308fa)) (q (w 0x1a3c4198a6f0556 0x842b0808b000a 0x226042800b004a 0x2acc1a481831715) (w 0x10cc3d2868f1066 0x1e4c6658c1f0a02 0x8c23e8df11c0a 0x29bc1558ab30cb6))) (q (q (w 0x94042868f1066 0x22600280890042 0x226044800b0115 0x18c410588890189) (w 0x219c333802f0c66 0x1e641428687080e 0x332c1558dfb0176 0xc5dc8a510eee)) (q (w 0x20e44188ab314de 0x724599868f1066 0x11f4002865b1be2 0x2c01280210046) (w 0x22c2b08089010a 0x2e044811b0016 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,123157383282747),(1,229256563482677),(2,253),(3,567654464948745912604771971550828539658264),(4,20771641883032565926843724285493026857),(5,127005673594936),(6,128658296471663),(7,121510330736730),(8,968378385838825631),(9,13825851550),(10,132507124900009),(11,8892371098749266493480),(12,734173611150237787),(13,5977456734395329339483),(15,11437526317883642535977),(17,1736884),(19,195720250761257),(20,63476924583418556495841787358304682030),(21,1490753054747246668),(22,8322490453),(24,1947346556552992215487991983095812),(25,1787965339641208836),(26,8892389116449130209449),(27,4612194976868434878468),(28,8053776469),(29,14094942971100597723226),(30,9445818463005818871975),(31,1711436585461620827),(32,557110801074878078047402500100),(33,14094352872005325119579),(34,558512881831460920),(35,1376393),(36,1040430478089723957),(37,33854018603831621241389086),(38,1085494518890594472),(39,123709353722012),(40,131945355190313),(41,1835132),(42,1842014031989407748),(43,1153051811567354040),(44,120960574726306),(45,11437373172956055117849),(46,563009330807742509),(47,299484210213473424677606588725804917751899),(49,13691617436),(50,13909930528294915350653),(51,1040449725248503991),(52,93694961032856002720219161),(53,132505580535910),(55,222656339492894),(56,229261395722338),(57,4746653354080422687793224968765482),(58,210030746722351),(59,959373385405841557),(60,1835220),(61,8892371098748327010413),(63,9445818462457204277463),(65,520010613588820803938669461338510883880990),(67,20771641885506632210699051339773968388),(69,1925210),(70,1085491219550281888),(71,14363033724),(72,38094646352610753117863497718801368000678219366404),(73,1835222),(74,7822338329890272903333),(75,98967321772089),(76,8892371098751414739113),(77,132506655129721),(78,102816485286052),(79,8486340043500696617042),(80,1085481872694739113),(81,105015642357818),(82,15436021862),(83,69288098611142878895368244446273716228),(84,15503884469),(85,15704498285),(86,8892344071653944533156),(87,12550340717),(90,69288098611140460453352136186829979652),(91,127005673586745),(94,1080962877890691162),(95,72846488553453821007102113),(96,8892375602349162815657),(97,8053801018),(99,8892393620048757563560),(100,983064),(101,77380107941933727385690272),(102,8154307658476785270941),(103,9445818437715709305001),(105,3505232689414258737198),(106,470971567196745970474242163844809042124804),(107,34638576132137),(108,492788356948253381277838026985703154712611),(110,1878102211830980715),(112,71939609671757018034528347),(114,127008022904995),(115,117658684211351),(116,12080578612),(118,1342130966160039973),(119,1015832),(120,132506252025965),(121,1135028616360730715),(122,1711470671127478369),(123,128656552321223),(124,122609976328282),(126,13209336986885182267427),(127,14094924819811480846377),(128,8892344056810403340448),(129,13355929156956256428111),(130,9445746376822800908447),(132,3505232689414258737191),(135,57491017589530227767376192838092308498),(136,210013633863759),(139,1393961290185156656765193093999072659881926660),(141,127008626778233),(142,102265185853589),(143,8892393595856011739300),(144,2535600816101477954887779837353988),(145,1058472920454979753),(146,113261980065942),(147,8389501018),(148,13209003792540432826438),(149,1135039062929571936),(151,106389051217826614904086559),(154,14228062292),(155,14094852751220917452831),(156,14499703851815465615364),(159,8265069189911492862128),(162,102266796179507),(163,63478101621766621327870868988193218597),(164,1040449174016286883),(165,1022656044101626319253721800708),(166,1153054010859290719),(167,69823731192480886873251931),(170,37782326334113491792052244),(175,4058720595963598495770),(176,1787965339506991108),(180,102816619503766),(181,127006143865001),(182,23576378033471526839533598),(184,102266259726501),(185,563001634427691061),(186,8818602124757169373347),(188,15237474504785585840163),(195,10773132750418941878306),(200,93695551441256352714137625),(211,6912663599),(212,10846928735012546469922),(215,14499532700737450819588),(220,14362280022),(221,968383333574025374),(225,127008627155113),(227,16912449656),(230,1135039062928752751),(232,596759038582123027520885751982),(233,123709353795756),(237,116560783286356),(239,13825990843),(241,14094348402495188680798),(242,8892159402627806052516),(243,1080990365681426472),(245,4612100382032457539620),(252,1013428125940654238),(253,8781713157803979694253),(255,56221765767415521902051410),(256,141304157569248),(258,15704457325),(261,1720542186711646248),(263,77380144830938618558800048),(265,14757800630218742456355),(273,103915929772194),(277,104575551798932478733279283),(278,1697925786243915861),(280,33852911673072113168908292),(281,10920972421984172711972),(285,69521056876091379293683862),(286,886396200846194710691126198302),(287,25636356143),(288,102816619602077),(290,264946674236677399775751061508),(291,127558852804823),(292,8892344065607100465333),(293,69293758047160185673788709002958569476),(296,98967321780281),(298,12483231802),(299,1071985918763180202),(300,945895611009628379503976521814),(304,1044962119492493475),(305,131407411994782),(307,1058472921126330551),(318,127008694264015),(322,126035128862781461175377924),(328,16107110512),(333,77379554427021524877967519),(334,990909028694925477),(337,117659824758836),(339,102816485318825),(343,12214796342),(345,15704457322),(347,983045),(349,12215287865),(350,129204696334388),(355,10995047629754472947746),(356,15771566138),(358,15033368672),(369,11275272232),(373,563009333357953084),(374,1080966177231274104),(377,123709890592858),(378,544970193487962153),(382,623992808619439035046863495223),(383,563010430520713269),(384,8053932122),(385,14020363264514386231388),(386,4612172461069321281586),(402,1753300),(403,68726657818669),(404,1747438439814627332),(406,13691756725),(408,64382458077957500022628501),(410,7748821340807896200923446633545732),(413,633898146565729628224159653978),(419,1531994),(424,113812272791734),(425,132506252025967),(426,8892344070554433003689),(427,138554573111416),(428,14093794414105383624759),(430,117660227412026),(431,15533122346360974778418),(432,56221692002962723429613588),(434,57430876329223455153307804),(436,15704457315),(437,1013431976714698941),(439,138554169589859),(440,15237848374478392541266),(441,123159664590943),(443,123709488029855),(447,4650111008089364958651736194094351541703311395),(453,1468220763093450823),(456,14093816920007684505630),(461,118790096345335697382801426),(469,123709353795741),(474,936862535101472904),(488,1769956437951479812),(494,22971509232241996432949276),(495,13909408043658937589764),(503,113813212455002),(505,1058464123825193155),(506,927853687049044059),(507,123709353992348),(508,126456387420262),(509,999920077112557658),(510,92367097372725),(513,8518921546956674294852568243142660),(520,1486237360290619461),(522,9445746397715535069340),(523,8117526758670178992284),(524,127558852813015),(532,15033860148),(535,633898146676459634463824584912),(536,12765561280206010441799),(537,1783467236833591300),(538,1823999633479925764),(539,102266661453881),(540,12215083159),(543,427412266969547655196163672719884716097540),(545,1085497817156591772),(546,1044953325345833155),(551,15436791910),(554,33249445018061265269309482),(566,38094646287259592249519641752863826626582418014264),(576,15827743316089871400992),(577,14021128846213328314451),(579,1805985234970443780),(590,1720571877149917263),(592,8892344065607100440745),(593,220457316237342),(595,123709488152666),(596,224855362748446),(597,16175128791),(602,15503646889),(606,213860246470686),(614,1004420378473513051),(616,9297969753449839820898),(618,217708537167902),(619,130304477405357),(627,8855491066420986871864),(628,8117526762519275151529),(629,1603410125640269892),(630,114852564986300248021753860),(632,122609976598618),(633,123709890928730),(645,123709890863194),(649,123710025162842),(651,9298154425229186924635),(652,1008928925903208539),(653,138554170097755),(656,131955757621360),(662,9298167940975871361115),(663,15385719566842565435445),(664,119989835609852520901795844),(669,138554236698682),(679,215509513912350),(680,1751936541212688388),(690,8389533799),(691,1612349146650714147),(694,1873556275771220055),(695,210014304608303),(703,948299853193923863182257569851),(713,225330175238654026754770034692),(716,113944431604402645790695448),(725,132506990682281),(732,62129588224062),(735,145657137991884338798340874955976585134084),(757,195719647174733),(765,129206978265146),(770,8458074322377181040175263919734821),(771,1711436584387567645),(774,307042983687591149205452980228),(775,1769950939722170372),(779,37782916783066031587999818),(782,138554573168874),(783,1153054010859307228),(791,1153051809486839968),(796,208919759659100),(804,132507192090782),(806,132507192058014),(826,138553498501205),(837,237501088940082),(838,544964695325745172),(840,52178243255090629814032643203130474515),(845,23576857671343687828996100),(857,215509514051643),(862,216060678782980),(883,1765463285496799278),(888,1787979085415464964),(892,1715924790449496119),(898,210014304690223),(899,208915598319661),(900,225328059175747842285173432324),(901,3416427),(903,22971841336692315527544836),(911,1022569605868661915266578858038),(912,118488824130149766220177454),(913,235231277369251942769885536290),(914,9445818456959310553295),(915,3252501),(917,2877975834164675854366),(923,23576857594774246886965252),(925,233103042428978),(926,231453774987314),(929,3219749),(930,210013633601583),(932,3252519),(939,23892639749),(940,3186987),(941,3219755),(950,131957099790447),(955,3383607),(957,128656686538949),(959,3547447),(961,3383611),(962,3416379),(969,208922913775708),(971,954865387798429759),(972,237712598388891330330898038788),(973,11476992165),(975,3383643),(980,102816485286051),(981,3187015),(983,3252551),(986,3219787),(987,29621708125842119395303462),(992,52178243255081260602010120081843200026),(993,3416411),(994,229254751731762),(995,1711436585126076507),(998,3383639),(999,1085491219281666229),(1001,1715972625379713127),(1002,1860104847563882551),(1003,229256563843149),(1005,4612194975218899001348),(1014,3514721),(1018,131953945608298),(1019,3481957),(1022,1603350194001715241),(1029,3481963),(1031,1603402427918024807),(1042,227055728476210),(1045,1603340847884378153),(1051,828761848514101396),(1055,1135039062929227830),(1064,69521167601592367714730146),(1074,7896062250843532247191),(1076,11437233557518980210713),(1088,563010433809350718),(1090,208922041360492),(1092,14094708618988599263263),(1098,4612194957624632320041),(1102,72544183244013826613387320),(1104,15034138745),(1108,93695551328666362029875225),(1110,23576045938032805247467550),(1113,968380585264734377),(1117,959381083128357000),(1118,508966135480573993),(1125,242662544862056433569967185945),(1126,210013029621815),(1128,123708883976353),(1130,195720318378052),(1133,8458710699116233602738718129750020),(1136,208915598680141),(1139,990909029768667298),(1140,1711436585125765173),(1142,3449189),(1144,210013633912911),(1145,8523409192930680414390),(1146,9445818464107210006697),(1150,69521056876091379293683876),(1154,1396148323836420134),(1156,98964167139369),(1158,113262516822174),(1258,15503966423),(1259,210014103363639),(1261,9445651802879423676575),(1266,9445818464107142709421),(1275,3481959),(1277,272379151208766884959312298022),(1278,102266125508775),(1284,1630371791967707210),(1292,195720318345252),(1293,3383655),(1298,1603407919570575428),(1301,9445746393866908729503),(1306,15503909014),(1310,544992184458739750),(1311,1135006073419169829),(1315,195719982514212),(1317,1711436584387829820),(1319,544996034964029478),(1320,3383679),(1322,544997684231520312),(1324,32644797429120939409686569),(1329,9445818437715239444640),(1331,210013231210558),(1332,33249260510079333622497321),(1333,25637412926),(1335,3416445),(1340,3481897),(1342,4464607518428148195369),(1344,1711436585461309493),(1347,210014304919631),(1350,188421),(1353,25636233278),(1357,210012828524606),(1359,196819762864166),(1361,1724947384008138837),(1362,3449209),(1363,14765695181),(1369,3416421),(1371,66527836225592),(1373,3416373),(1380,1630365194897940554),(1384,210014305083454),(1386,102816686727318),(1387,544994935116832809),(1392,196820165517382),(1396,37782326334113491792052260),(1398,13356577748428912558122),(1401,123709488226454),(1408,1035950524204638402),(1413,1153022671489073213),(1414,4612181464967960551479),(1417,210013902397502),(1419,196819493969961),(1422,208915598762076),(1424,9445818460807668277424),(1426,52178243255081865064906414398525161498),(1430,4058562950183015301158),(1439,117111680049321),(1443,1720437187243941975),(1447,210563725279268),(1448,131405465313438),(1455,231454446207044),(1456,210014305083486),(1458,13208364209366475661353),(1459,15705358435),(1466,14094645568593279131684),(1470,3449191),(1472,3449143),(1478,58830785069094),(1479,1603340847884443689),(1481,131956831395864),(1484,563010432869826620),(1485,563016481123303480),(1486,195720318345284),(1490,563016480049299512),(1491,563010433809391707),(1492,4169459615996366512183),(1493,15906545869),(1499,4612172461069388365874),(1500,3481969),(1501,14429184071),(1504,1071984270166532259),(1505,11585118260682169860122),(1510,210012559826975),(1518,123160268906652),(1521,210013633830991),(1530,1720571884666208359),(1535,210013902397534),(1537,1720433888440623195),(1539,9445818464106941358256),(1543,954863184681533497),(1546,210013230948383),(1547,210013230915615),(1549,100066833408057),(1550,1711436583984865309),(1551,1711436584387518493),(1552,4612172440176251281444),(1553,132507057873052),(1555,9445746393866909114528),(1556,117110337872029),(1557,130306423562409),(1559,11437260581316170539046),(1562,104465887043750),(1569,441402797100351538),(1570,968387181864665239),(1574,15034138836),(1580,563010433742258268),(1583,4058725100662133604402),(1584,3984938117768413618217),(1588,4058725100662133579829),(1589,1396148323836420118),(1590,210012828319775),(1591,14094708618988599263279),(1596,1612347497383387177),(1597,11363739317399145783337),(1601,1878059874593038386),(1607,210013029621791),(1610,12282355881),(1614,8781690615065019236521),(1618,1720437187243892823),(1622,1720437187243630647),(1623,10182981076687983411221),(1632,1135039062929211444),(1634,210014103625815),(1637,23891640325),(1642,486442641329111076),(1643,102262702350394),(1650,130857387614374),(1658,123157785550906),(1659,1135039062929473620),(1661,103366375415956),(1666,544968544220520489),(1667,1711436585126027349),(1670,129208052138042),(1674,195721459228708),(1675,954864288220348567),(1678,4612122917623183138869),(1679,208915598368813),(1680,123157382897716),(1683,1603350193733214249),(1688,855785096552505507),(1693,1053968768722395188),(1694,14899929295),(1695,15101255887),(1696,108208159068491229607297148),(1697,1612345298024849487),(1700,123709890928812),(1701,100066162565269),(1704,1067474619869798548),(1706,102816686727334),(1708,13691756731),(1709,8892398125847408255189),(1715,1878069771338784859),(1721,1135039062929260602),(1722,8032611661429480801512135193804826),(1723,132506654793897),(1724,126458870571110),(1728,138554573111320),(1734,131956428710000),(1740,126458065264742),(1754,1135035764393869423),(1758,107214598815895),(1761,103366375415972),(1762,112162468438180),(1770,7859231810341714550933),(1772,1135029165176619094),(1773,102261695660090),(1777,116560715784250),(1778,8892402629996791333040),(1781,4464575970687882510377),(1789,1711499815500619836),(1791,824258248886730900),(1795,8191322743263917785246),(1799,11363739314099469885459),(1800,123157852536928),(1805,132506252443807),(1806,1135009372893577279),(1807,127008022913193),(1813,12550225944),(1819,1013427027905659016),(1820,1085491218543575176),(1828,15503908959),(1830,1720571884666183783),(1832,77380107739269544057020576),(1837,114856808138283408859815994),(1841,13825990839),(1842,995364245246672952),(1843,4612231004014105788445),(1847,1085491220087218353),(1850,123710025162926)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2473926 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa6a010c30f1a09 0x884340864d02b2 0x1340638d49044e 0x1caa012c5c108ca) (w 0x1b1c5b2813b05ea 0x127403a8db5156e 0xbe00289bb0b12 0x227c0108c7b0c19)) (q (w 0x256432d853b000a 0x250c51f8a470816 0x8600285d51376 0x295453e80d3156d) (w 0x844e28051039a 0x294403a849d005e 0x20c45598abb13ee 0x1a3c26888331072))) (q (q (w 0x26ec2c4894312b2 0x1fa010c0050016 0x356c017c465085e 0x276c324404d80fe) (w 0x184c135802f017e 0x14603f8d490a3a 0x282436382f10e45 0x29445ce882b0d62)) (q (w 0x66c5598a6f0e16 0x1cc4198831033e 0x34ec3478a4f156e 0x2c4a88953125a) (w 0xa1449e40738156 0x1a3c56b883310de 0x11f403980ab16ce 0x8400585610046)))) (q (q (q (w 0x187c3598a6a80e7 0x11cc23a84f30c1e 0x1b84026408588e2 0xddc044c649009b) (w 0x7c4a282a30046 0x24b43bb8cc100e6 0x2c4a8868f1062 0x2c603982bd000a)) (q (w 0x2dd41a381170011 0x11f449d89770306 0x242004c65b0006 0x162423887c504ee) (w 0x294441c89f70116 0x2acc3ab88310f9a 0x127400185fb1066 0x1d5c004858913ee))) (q (q (w 0x29e44188a511566 0x2634788331072 0x1a3c41980031a19 0x160460e84f28123) (w 0x4b40ac85550496 0x12740448a6f0e0e 0x1b8400480910b12 0x20c4528883913ee)) (q (w 0x1a3c4198ab30eae 0x35ca004c00b0046 0x20cc00480030d4a 0x8403980b10d1e) (w 0x2d2004c0050016 0x1d243858cc501b2 0x1ed46ec849d09aa 0xeb4299813b0dce))))) (q (q (q (q (w 0x27040948ab70d8e 0x27dc419889f1b6a 0x1a3c4188a511072 0x3312010c0051376) (w 0x1ce002899d06a6 0x22600a8e1b0c91 0x20c4528807309e6 0x4ec05340738d1e)) (q (w 0x7345708a55156e 0x227c4ce8073138a 0x27dc03a80211066 0x1a3c4188a511072) (w 0x140e489bb0b12 0x1fc6ad85aa80e7 0x2eec55b40918dc2 0x2444e281cd15c2))) (q (q (w 0x27dc03a802100e6 0x1a3c4188a511072 0x140e489bb0b12 0x2c4ac80090046) (w 0x13044954021800a 0x254402089b480e7 0x2c011847d111e 0x2acc40740418042)) (q (w 0x2e6c34784ef1066 0x8405580230082 0x24032868e8083 0x31b2004c0210082) (w 0x12743eb824b0d36 0x1065378d1f0b12 0x20cc02083151ccd 0x20c4528883913ee)))) (q (q (q (w 0x8542cf40418d1e 0x10fa053c60b0d62 0xfe46b940b188ee 0x2acc3ab82850006) (w 0x11f42b0868f1066 0x15943fa40b5800a 0x1d5c14280031ae6 0x158434788331566)) (q (w 0x330400280b508fa 0x2c01180210012 0x1cc4ce4009800a 0x240294021800a) (w 0x2c0048d7880e7 0x251c3528d3a816b 0x236c29f8c15156e 0x20c4528883913ee))) (q (q (w 0x20cc5598a6f014e 0x2ee4a785890d1e 0x181c2818639128d 0x1d5c53780730176) (w 0x2c34788331566 0x2ee004894f016a 0x137c2b5802b07d5 0xae281853708ee)) (q (w 0x291c70783850aa1 0x25d2062c18302f2 0xc23e82851c22 0x1c7a063c68f1066) (w 0xd1c66b40d389ea 0x307c46d8c1701a6 0x294441c89f7018e 0x29bc05380031062)))))) (q (q (q (q (q (w 0x20cc55987570b12 0x8c004868f0016 0x1a340628cae81a7 0xfac26f40c58d12) (w 0x28f206cc47709ea 0x36410981a90716 0x228424f80d3018a 0x1b245ff81f70266)) (q (w 0x1d243d787610f76 0xca429f8c170e4e 0x10cc21a8055090e 0x1d40638c1f11b6) (w 0x8c23e87d7093a 0x27dc3e18abb0012 0x1d5c4188a511072 0x2acc53780a70016))) (q (q (w 0x1a3c41980030b12 0x18242808b9a8013 0x2d400480ba8017 0x1324077400980e6) (w 0x1d840be837e80e7 0x162421984350de2 0x10e425740b584e2 0x356c04440bb8612)) (q (w 0x2e40aa40898b56 0x2e618882730a06 0xe6a062c60b0271 0x2124059818511da) (w 0x31435883611842 0x95418882b70172 0x2ce00281c701d2 0x2ba43c1810b0f81)))) (q (q (q (w 0x307c281884302aa 0xc44139860b018a 0x2f0c0858cae8173 0x210c076873d0f06) (w 0x1ac41b08c211092 0x1c9c3b080b30172 0x305426a806f0a9e 0x1ffc42a849d00ea)) (q (w 0x95413980030622 0x162407481c7056e 0x4bc2a7406f800a 0x1ba059c6c90462) (w 0xb3423e85d50d4a 0x30540be88ac8173 0x308424e8a9f00ea 0xbfc52c87ff10aa))) (q (q (w 0x162413980030622 0x345d380c3018f 0x169c05c82050566 0x1416680e9038e) (w 0x34e002897e8173 0x187206cc0051285 0x1431140db800a 0x3b6002899c81bf)) (q (w 0x26ea07dc0051365 0x144e2410b800a 0x45e002898e822b 0x71a094c00512b1) (w 0x144b6412d800a 0x4c60028200825f 0x227a099c0051381 0x1470e4139800a))))) (q (q (q (q (w 0x4f60028d408277 0x4aa0a0c00506ad 0x1467b412b800a 0x556002883e8287) (w 0x36020abc00506dd 0x140e6415d800a 0x59e0028aec82c7 0x14ba0b7c0051ae5)) (q (w 0x1428b4179800a 0x606002852c82ff 0x19d20c7c0050a35 0x1417e4193800a) (w 0x1600280f2832b 0x2401180b900d5 0x23c411f80b280d7 0x15aa059c7eb10ae))) (q (q (w 0x1b603681510462 0x2e60b48c951889 0x5cc19b88b3055d 0x4b400188550d92) (w 0x22cc22d844481e7 0x1c1404140b98172 0x15942ff82af182a 0xb8c4768e1f025a)) (q (w 0x2254424877910aa 0x4b41488a810006 0x23b430288d48107 0x17fc42b8855169e) (w 0x39245b04151864e 0xacc1b4815102d3 0x95409682910d4a 0x3a416681410106)))) (q (q (q (w 0x31a035c00900d6 0x95403785f50c6a 0xd1a037c0e9025a 0x2bc352800d174e) (w 0x4b423e80a500de 0x46bb82ae80df 0x6074812d02e6 0x20e09680af01e9)) (q (w 0x20942a78473035d 0x35dc1578271179a 0x1b140be82e30c76 0x294468a87fd047e) (w 0x20c424884311da 0x95435282b306d2 0xadc011806f0002 0xdcc16680e9025a))) (q (q (w 0x6004806b0372 0xbb40b984b5055d 0xdcc074812d04aa 0xda40a88b4680df) (w 0x50403786a50566 0x3a409680010522 0x2403581b9059a 0x238460f83d08003)) (q (w 0x164c6ba406b8e0e 0x1be1398bb70de2 0x1d434d8c6d0a9d 0xc3ff8855093a) (w 0x127425e40838b12 0x27dc057c85510d2 0x1a2c39d87c50efe 0x31404182c8818f))))))) (q (q (q (q (q (q (w 0x182430582b709fa 0x2c2041c0a5025a 0x210c0be873d0f06 0xc0c13981eb1092) (w 0x3a409682b704aa 0x1de43ff80ae81eb 0x9c42c480c7016a 0x3d2057c329034e)) (q (w 0x2942c480830d4a 0x182430585d501d2 0x20e004812d0116 0x3142a282330a9d) (w 0x13f436486c71526 0x7ac06b874f10aa 0xb8c16481830006 0x22c0418035016b))) (q (q (w 0x4b415b85ff0522 0x20e000800901d2 0x1e0c03785eb0161 0x6140be88ed0e7a) (w 0x2124421849d00ea 0x23a43ff88551842 0x162413980030622 0x60c01a82e280df)) (q (w 0xc440378c21014a 0xb242ea812d056e 0x400480e90116 0x1f5415740358106) (w 0xbb454081231086 0xa44074812d04aa 0x2401a81410d4a 0x1ffc72680a4806b)))) (q (q (q (w 0x4b4159828510aa 0x11f407482b70ac2 0x8c04c800080df 0x4370806f004a) (w 0x502037c0230012 0x2154037829102d2 0x11f401a82b3050a 0x3a409682b70046)) (q (w 0xd600480010ac2 0x13f4621863f0d35 0x95407a827318d2 0x1624074812d056e) (w 0x2037c4710a82 0x1a9403740838b56 0x4b430586090116 0x2405285d50372))) (q (q (w 0x5f4042873c80df 0x215461088491a86 0xc18888e90ffe 0x4b42c482b704e6) (w 0xdf417082ae810b 0x41c0ad8323015e 0x9b404180c91846 0xd1c096805d056e)) (q (w 0x294037808504aa 0x407485d50dc2 0x20e00481b90046 0x58439583af026d) (w 0x10cc54d8be300ea 0x294450d87cd104a 0x318461087f10632 0x20c1718183171e))))) (q (q (q (q (w 0x4b402e8589056e 0x21412a834708e2 0x3a437080a500de 0x240dc80230002) (w 0x21241ff8b5e8107 0x20c27d86af0c2e 0x9541a3854108e2 0x2942c4806f010a)) (q (w 0x6e4074812d0046 0x1be00086e10012 0x4b415b807b0169 0xabc06b801680f7) (w 0x4b4188817305d6 0x1ec164801781d2 0x3a4037808b0a82 0x1be00481b90002))) (q (q (w 0x1acc35e875b0d21 0x22c2388a9b0e7a 0x30843c18a8702fa 0xc44424884310aa) (w 0x9541398a810006 0x1742ea81b9056e 0xd403782910bfe 0x1a94004812d01d2)) (q (w 0x2940a68bfe8007 0x53400b406f8566 0x32740e8407b8dc2 0x16c6ac821d066e) (w 0x32460382af01be 0x9b42e18d7711ea 0x4370800901d2 0x1bc03d80c280b7)))) (q (q (q (w 0xa1442a820509e6 0xadc2b0812d0566 0x8c23e800901d2 0x43a037c0010dc2) (w 0x9d413b879f048a 0x308466a87f10632 0x16c17181830ffa 0x3431d801704aa)) (q (w 0x2a6c662823f0c4e 0xda4037854108e2 0x21543bc820500ba 0x158409682b3050a) (w 0x2407482b70002 0x2f200bc02308fa 0x12f43b1820b0392 0x2a1c32f85490ade))) (q (q (w 0xa443b68ca516c2 0xa1440e8855002e 0xc10282b300ba 0x8c23e80350372) (w 0x1584074812d056e 0x88a000c0090002 0xafc1ba810501ce 0x9b41708e6303ca)) (q (w 0x18bc2b880ba8007 0xa00bc21d0642 0x42454f400396a2 0x3fa01acb1317fe) (w 0x20e441889f714a2 0x16e49989890d1e 0x56437084651455 0x160473789da80bb)))))) (q (q (q (q (q (w 0x15540ac86e1011a 0x1ee55186c480df 0x8f2008c34f0021 0x212439e82130716) (w 0x153c25187af00d6 0x1d44788c1509aa 0x5e413987ff10aa 0x242415d82a9086e)) (q (w 0x162416a886b01de 0x1ac1a280b880d7 0x11f424f82bb0b9e 0x2484491800104a2) (w 0x1ae011800105aa 0x29bc3038c1511b5 0x1ae0358d208107 0x12b4042c0e30a31))) (q (q (w 0xedc1d283f30962 0xcdc60188b3124a 0x10dc0bc8d1d10aa 0x3bc49082510576) (w 0x2e34715409985aa 0x14dc04c8d55032e 0xb0c16a89211246 0x1ac00080230576)) (q (w 0x398c459406b8852 0x3e204cc3b70776 0x2be04c84ad192a 0x32416882e30576) (w 0x28a058c0e90002 0x212051c8b301e6 0x111425884ad08b6 0x14dc05185cf0132)))) (q (q (q (w 0x32416882e30162 0x3a400082bb0046 0x37a035c06b059a 0x2b4050841d044a) (w 0x119404885ab0132 0xaec12880858046 0xaea048c06b0002 0xb441718001010a)) (q (w 0x24400080e90192 0x216049806b80d6 0x24642a83530d89 0x15840bc82851c55) (w 0x28e16a886b01de 0x1504056c4f30c3d 0x11f405180910a66 0xff448e86e10046))) (q (q (w 0x214035800105aa 0xa048c06b0546 0x1b8415d826d020a 0x16fa001c0010586) (w 0x15c2388541066e 0xc10784ef09e6 0xacc21b82730622 0x542d585cf0182)) (q (w 0x4b415d82c30112 0xb8c13681b9056e 0x406486e105a2 0x2942c4802301d2) (w 0xe042809100d6 0xc15d8d7704a1 0x35dc04b40238002 0x8c00080030576))))) (q (q (q (q (w 0x8e72d89748007 0x22035c2510011 0x21609480ef05aa 0x249a048c549191d) (w 0xc4aa800905aa 0xb5449140978aca 0x214004809712a2 0x2470f82ba810b)) (q (w 0x19a035c06b010a 0xcf4636409784fa 0x2402480848147 0x504004c06b0546) (w 0x7f418440038006 0xc05b80008093 0xe14180018012 0x4c40f08b0b1749))) (q (q (w 0x13bc05083d507a6 0x38c28c843b17ba 0xea425884ad0926 0x2cfc6148099015e) (w 0x20a004c00105ba 0x3744da89ad014e 0x1ae0008a6f1566 0x376a042c08b16ce)) (q (w 0x2864bb893101fe 0x2acc3ab82db0109 0x35e2042c0a10002 0x27dc0428cf50082) (w 0x1d5c4188a511072 0x2434788331566 0x2403980fa8013 0x14dc01584028013)))) (q (q (q (w 0x2c74089810d0116 0x92c2818ba50f26 0x1fb4053849d182e 0x29bc3e189f714a2) (w 0x20c441d8aa51566 0x1a3c00588331072 0x256c4ba865b0b12 0xc0b7897710f6)) (q (w 0x2d9c528806a8057 0x27dc0458ab30eae 0x1a3c41988391062 0x2a9a035c00105ce) (w 0x14dc0f1400f801e 0x20c452880411356 0x1a3c4198ab30eae 0xae004802b00d6))) (q (q (w 0x1b1c60a84c9000d 0x20cc4188a510eee 0x3ec097813b0d1e 0x7c4b1400781a6) (w 0x29bc68f80831272 0x31bc29e8736803f 0x2c3038c1504f2 0x7c4d5896503c6)) (q (w 0x20e44fb8a6f1a3e 0x1d5c418877714a2 0x33d434788331566 0x127c00480070056) (w 0x1dec1f780f6800f 0x129c08e83fb0116 0x13aa004c51306ee 0x124c1cc808b0156)))))))) (q (q (q (q (q (q (q (w 0x2e4198ab309e6 0x2e7200fc0070d1e 0x20cc559839901e2 0x2fc080402b8d1e) (w 0x2e6c3c9832b0bde 0xac24984ef1a92 0x1a3c136883314de 0xae000816f12ee)) (q (w 0x1040008355136d 0xdac198406b87be 0x17c25684570782 0x2cfc73a80130a3a) (w 0x416e8377192a 0x2acc3ab806a80bf 0xac00f868f1066 0x1f544b2406b800e))) (q (q (w 0x1c015801f0082 0x2acc3ab883100d6 0x79200fc68f1066 0x5643928de516a2) (w 0x118c28e8bab053a 0xb9c25080cf14c6 0x105a015c00104da 0x40c681891a92)) (q (w 0x17c01d811480d7 0x1c2c559800106aa 0x1a3c4188a511066 0x1f140d280308077) (w 0x9e446689051112 0x1d1424e803b025e 0x20c44fb8a510eee 0x127c34788331072)))) (q (q (q (w 0x162406981390ac2 0x7e003801f0216 0x13cc24b80090925 0x308c324802e8013) (w 0x1b8407f8979005f 0xeac0b789771262 0x20c4528883913ee 0x1d5c02040318002)) (q (w 0xee34788331566 0x374370802f1369 0xc41ef803b136e 0x2acc3ab83ab05b6) (w 0xddc00f868f1066 0xbe00080070012 0xc60b7805d0061 0x3442a78c830c1d))) (q (q (w 0x150c637804b0332 0x9e44eb890518d6 0x24ec4b281e30b32 0xc41ef80a30082) (w 0x2944003849f0016 0x2acc3ab88310eee 0xbc00f868f1066 0x105401e8e748017)) (q (w 0x30d412480611756 0x43e782db0756 0x14740c58dc4805f 0x154c3928e07082a) (w 0xddc0178e630696 0xbe37080010756 0x27dc085816317e9 0xbc4188a511072))))) (q (q (q (q (w 0x9e46f540318d1e 0x364018812f0276 0x7c005810b01a6 0x3142a74007800e) (w 0x7e00380788017 0x5bc01a806512f1 0x20e44fb849d0552 0xc64188a510b12)) (q (w 0xe7419484830295 0x1ac45ce83150f32 0x29bc05388311736 0x1a3c4198ab30b12) (w 0x10401ec1270077 0x7c2b080310097 0x20cc3eb8ab30eae 0x6ec71c40318d1e))) (q (q (w 0x38c0bb8a470732 0x5bc11d88fd008e 0x129a02fc00105b6 0x19600083770376) (w 0x1f5c018804b00bd 0x1d5c00f8561000e 0xc634788331566 0x17bc05586490cfd)) (q (w 0x1c0188d988097 0x17e0038de28063 0xb6003802d022d 0xdb419d40318062) (w 0x17403f85850096 0x144c05586e108ca 0x9e401440738002 0xea014c95d0f2e)))) (q (q (q (w 0x1d5c3eb804100e6 0x158434788331566 0x11b419c81548077 0x17c02080290076) (w 0x1ddc3ab8075093a 0x20c455989f714a2 0x159434788331072 0xc4003849f0b12)) (q (w 0x1c6cc801f0ac2 0x135c1794007805a 0xb9c289861f0b56 0x1c1ae401f8002) (w 0x27dc041803c8053 0x162453780a71072 0x1043eb883114a2 0x1a3c4198ab30eae))) (q (q (w 0xa6003844f0052 0x82016c0590001 0x258a003c0070052 0xf7c4b440298a6e) (w 0x29c387403190ee 0x1304076403b8006 0x1062638116807b 0x202fc09b000d)) (q (w 0x30ac2d540738152 0x9600080250107 0x1c02f86e10152 0x1f4266405f8002) (w 0xf7c4c5407d8102 0x38c13180e08103 0xf5a042ca3504ce 0x37fc03b84910772)))))) (q (q (q (q (q (w 0x416d8261005a 0x15e42bd80ca8143 0xcac6e283b907aa 0x352428e80770922) (w 0x2840a4802d1bfe 0x22c04288a10143 0x12d402382db00be 0x2a4057c001000e)) (q (w 0x1a058c001000e 0x5d45e040b58236 0x239c03584210366 0x30a428e83a908be) (w 0x42e482e7167e 0xc205ac007016a 0x20c445080230faa 0x17c347883314de))) (q (q (w 0xfd432881fa8047 0x15541d5804f1b7a 0x28d469f8e371cea 0x2de00083bf13aa) (w 0xc41ef8a8d18d5 0x8c05b852106ba 0x11c34788310eee 0x2c402f8007016a)) (q (w 0xf7c1ae40318116 0x1c01880a88163 0x32c6e240318002 0x91c0988bdd065a) (w 0x30a400489d5001e 0xb2004c00105b6 0x240a48b9b09de 0x1c055805f05b6)))) (q (q (q (w 0x162004c0010062 0x16600080e51cca 0x16445084f31139 0x1c055805f0012) (w 0x26018818f0062 0x2a2018c08112dd 0x2600080070012 0x2402f808b01b5)) (q (w 0x332c057803080b3 0x2e6c41984f91566 0x36c02c85ef0d1e 0x1482018c05f0012) (w 0x2acc4798ccb0162 0x8c5cd883309de 0x17bc02f80070d1e 0x2a401880590012))) (q (q (w 0x332a004c001000e 0x17ac01d40238bfe 0x9637080248063 0x2402f80450229) (w 0x4cc04280208077 0x1a3c4188a510086 0xec004805f022a 0x99c0c94021800e)) (q (w 0x2b4417c87c4808b 0x454099815702ce 0x11404740598e16 0x45c2358059022e) (w 0x20cc06980070042 0x17c347883114a2 0x3b2010c03b0012 0x2a6c313819719ca))))) (q (q (q (q (w 0x4bc09d89d7120a 0x29443bb803b0042 0x34c003868f1062 0xea41e940078012) (w 0x26403c8b3f08c2 0x34f2004c0010b9e 0x87c09f802189e2 0x30a41968dc500c6)) (q (w 0xee0008079001e 0x11616b84c91271 0x1ec441280fd0de1 0x299c25484d50456) (w 0x1e7c03a81110146 0x13d42c48a511436 0x189c12b40598a6e 0x124c17b815f0302))) (q (q (w 0x168437883990e7a 0x2df40bb879b01fa 0xc2c3d580b31b86 0x238419483d10866) (w 0x349c3c986071496 0x14dc02c87f11086 0x2484489858909ea 0x1e4614892310d6)) (q (w 0x114161803b093e 0x196c0048001000e 0xa45cc400999ea 0x13bc198830b161a) (w 0x19f424984990c4e 0x11841d48bab088a 0xb0c2e78b3f001e 0x1e4003800104da)))) (q (q (q (w 0x33d400380091836 0x462281248013 0x24e416b89208053 0x17e4fe81e480b3) (w 0x7e2004c0091141 0x1c1618075820a 0x20613680090dc2 0x23e28986e10159)) (q (w 0x7e00486e1003d 0x24340ac808d167d 0x1ac01581e506a2 0x413686e10756) (w 0xcdc02b861e8057 0x189c03d88810a66 0x5402e85ab0096 0x13e413686e108ca))) (q (q (w 0x7c0158c0f0097 0x2400382c30102 0x9241d18850803f 0x1c9473a8e631a62) (w 0x11c71c86e10c3e 0x15e000805d0376 0xcb40bf80950199 0x38e402b80050836)) (q (w 0x11c017805d0376 0xb0c03280058002 0x306c00f8009000e 0x200fc007003e) (w 0x20c000405786aa 0xd4412988d080d7 0x419684a10202 0x2403583248103))))))) (q (q (q (q (q (q (w 0x1f432c4083803e 0x204590820f0afa 0x119400a85cf0112 0x375203ec26d0dc2) (w 0xb424984970752 0x33ea044c00109e6 0x2c0471b832d1baa 0x1b8430f802d003a)) (q (w 0xed403b401d8002 0x33ec731818b0922 0x147419582491b8a 0x43e7801d1a92) (w 0x241618325003b 0x1c0418047003e 0x2600380831836 0x15c020401f80a6))) (q (q (w 0x364167812f003e 0x2400380ef05ae 0x36416b80ee8013 0x22842558008803f) (w 0x22041c009004a 0x2600080830152 0x572041cb3f0001 0x70c004812b0992)) (q (w 0xfdc59f408d9142 0x1c04682c31852 0x131c0a1408d8002 0x256004815d011a) (w 0x404a808d0151 0x13bc18584e8811b 0x25600086af0d62 0x17fc491814f174d)))) (q (q (q (w 0x363401d80450aca 0x16460d801f0586 0x2e4c16b81e68077 0xec4504099803e) (w 0x15e42bd8e508077 0xcac6e283b91176 0x30a4016804f0a3a 0x25c050402d8002)) (q (w 0x2416180990076 0x2340038c1b008e 0x2a404c403b8002 0xec0468009000e) (w 0xb5c48d40078002 0xd1c00340099266 0x8e01188968077 0x2046c6a50265))) (q (q (w 0xc7c000409785ce 0x28e15080008143 0x61a054c2a50001 0xc16c40ad8006) (w 0x2c614f8000815f 0x2059c2db0001 0x30a400040b5906e 0x2ee12080008173)) (q (w 0x205ecd170001 0x40400040bf865a 0x31e06e80008183 0x2065c0030e1d) (w 0xc1ee40cd9aa2 0x34e153800081a3 0x206bc3ab0001 0x74c000407780ee))))) (q (q (q (q (w 0x3766e1800081b7 0x204ec09d0001 0x4fc00040df8f52 0x33e067800081c3) (w 0x2071c8e70001 0xc043400186ca 0xe0018120810f 0x2ac072c6a5000d)) (q (w 0x38c425888481cf 0x3945b3859f0fee 0x37c041809d02ee 0x1f1204ec0e7000e) (w 0x344243821302ca 0x2acc2cf80a70bd6 0x29e53786b10232 0x13bc41980710925))) (q (q (w 0x572038cb9b0d1e 0xec03c84c70096 0x1c04e81db012e 0x142025c09d064a) (w 0x1460d40518dc2 0x1c204ec68f0586 0x16c4c340d19836 0x2600382ef0012)) (q (w 0x1f1c49187d31249 0xb0c60d8059008a 0x2d9c055804b00e2 0xbc068404581ca) (w 0x2d9c055804b008a 0x306a022c03b01ca 0x1c402382c3003a 0x2ac02580451142)))) (q (q (q (w 0x122022c0e516ce 0xeec03b81df0032 0x28471c8499076e 0x6606b804f00de) (w 0xc94004822d0139 0x394055804b00f2 0xc2004c0450076 0x20cc5598a6f0eae)) (q (w 0x139c5cd868f0232 0x2ac5b380090132 0x12c00382ef01ca 0x24012809b0013) (w 0x38a018c00900e6 0x11606f80830a3a 0x306c0018087125d 0x20cc55980230a42))) (q (q (w 0x242d38c1b0d1e 0x31c42a40498062 0xe5c20980e28097 0x28c03b83a70786) (w 0x28404b80df0106 0x13c4508009000e 0x1c04b80d30172 0xc24000801a80b3)) (q (w 0xd1456a80110f36 0x28405d80b301ba 0x24e400189ae8003 0x13d4559802311e6) (w 0x1a3c5cd883309de 0x2400380011836 0x394055847d0062 0x2192001c0590076)))))) (q (q (q (q (q (w 0x3741a28ad50f36 0x12400380a10166 0x11f401d80590006 0x14c001c00900e6) (w 0x4602280068013 0x6844fb8a510069 0x293c41c88310a86 0x1c177868f156e)) (q (w 0xc00f80d90216 0x76059801c8037 0x8e0088047005e 0x2a411481fd00ed) (w 0x291c5ce81770bde 0x641358399074a 0x130407680d7009e 0x8c09e87ff1566))) (q (q (w 0x3bc0048011008e 0xec001810b01ca 0x209200cc0070142 0x62011c17b0de2) (w 0xc077803d0956 0x11400d808c8033 0x6400381630012 0x4ca00dc0030076)) (q (w 0x20c452886a50086 0x24008801f0d1e 0xc00c8115000e 0x3bc020801b0076) (w 0x1e09680038006 0x382004c003056d 0x2fc031826b0042 0x3e05980b9001e)))) (q (q (q (w 0xc0400380c70ad9 0x2cc166800f0372 0x3e00180a50006 0x2df44058a5104b1) (w 0x1e4c424884b1086 0x4d427f849f0116 0xc00382cd001e 0x2152007c00f189a)) (q (w 0x345898881014e 0x127c04582b3040a 0xabc19c80a50b12 0x240e4847d04aa) (w 0x3c0498003000e 0x181c60a87368023 0x29bc42b8d2711c2 0x1de45c0863f1566))) (q (q (w 0xce416588a9165a 0x1c00481a70342 0x29400882e30192 0x5141578255059a) (w 0xd1c03c8003001e 0x64403582e2801f 0x5341ac88571702 0xabc0a2808b0566)) (q (w 0x1b8405282550112 0x23c0dc80c909e6 0x461a38003001e 0x4400780650649) (w 0x187c28580808033 0x3c28986e1002a 0x10442d1401b8032 0x1c843a187b5015a))))) (q (q (q (q (w 0x7b40f881ef0a8e 0x115462f85e10fe2 0x11a4406885706e2 0x3400d81b906be) (w 0x72404582b3040a 0x4409a80a50b12 0x641578339028a 0xbca00dc00304aa)) (q (w 0x1b84232807f13ca 0x1df44fb8b650c4e 0xce42c480c91152 0xb2c064401f8006) (w 0xacc00689fb0043 0x2940d08339003e 0x843db401f8006 0x7c0dc84690043))) (q (q (w 0xce400d82e30342 0x95400c82af028a 0x4d400780a50b12 0x3e1a380030022) (w 0xfc42f6817100bd 0x9b464a80290c8e 0x20c3088061012e 0xacc0068c588023)) (q (w 0x24a00cc003000e 0x3ac05740118022 0x15440d28c2f056a 0x347c06283290f02) (w 0x29bc6b388e10c0e 0x11dc42b88551702 0x27c19c88cd08f2 0x72400882af028a)))) (q (q (q (w 0x13d429b8019014a 0xc12a800f059a 0x1202008c0070012 0x13b434d884d02a6) (w 0x182c60a86c90722 0x6e00380090c12 0x1fb4303806d0015 0x6c42a885b14de)) (q (w 0x1c004860b0c12 0x8ac01184d48017 0x1e7c60a86c91432 0x2124421885511da) (w 0x13d42c487c71ace 0x24320863f0a6e 0x18fc320800b000e 0x1c12a853709ea))) (q (q (w 0x10c4005401b8006 0x2c5c2b385a90de2 0xc545be87c30866 0x182c304885710aa) (w 0x6c5d386c51732 0x95429b84f50b12 0x32400180070012 0xc17182cd014a)) (q (w 0x1e4007865b0022 0x13d429b80190d4a 0x1c001800f059a 0xbc04b802a8017) (w 0xacc313804c8023 0x1df44fb8c7916ca 0xce400882e31152 0x162401782af028a))))))))) (q (q (q (q (q (q (w 0x2c0648255014a 0x15c03e40118006 0x6600780110016 0x232a00dc0470039) (w 0x6c15781450672 0x6e4238801905c6 0x2942c480c90022 0xc12a800b001e)) (q (w 0x25c37080748023 0xd4c0ff401984da 0x76001846b0b12 0x16ac30f841f0101) (w 0x6400e8533002a 0xc9400181350dc2 0x3c008800b014a 0x2cc00240158006))) (q (q (w 0xce40d08020800b 0x2942c48005055e 0x4d423582550016 0x54171800f0022) (w 0x4600883250006 0x2bcc30f84430179 0x154c04b86e10b56 0x5425d81b8802b)) (q (w 0x3240ef8045026a 0x1b8406080cf02b6 0x309a00ac0030142 0x5c0ef835b08ba) (w 0x2c42498d49023e 0x178c0bb839903d2 0x2acc3858d15144a 0x341578c790ffe)))) (q (q (q (w 0x14401782b3040a 0xb8c05086e10b12 0x5e0018007014a 0x40c034834102d9) (w 0x1c2c3bf8d270bc6 0x1ffc403827b1566 0x8140068c7914d2 0xabc0d086a50566)) (q (w 0x5c0dc84710036 0xb8c17785890192 0x3c0058011002a 0x5e0018007014a) (w 0xeec3ae82c70025 0xe641ce83d50066 0x1c2c6938a250bc6 0x29a43ff827b1566))) (q (q (w 0x3400282af18f2 0x11c35282b3040a 0xbbc2c4846500ba 0x4d423580a505c6) (w 0x5400180070012 0x3c00b800b0022 0x1401c81b8800b 0x160018017026a)) (q (w 0x63cd800110c9 0x2e04984ab0009 0x2e00580250009 0x1600580730009) (w 0x2e00280030521 0x3600180050281 0x3e00585ff000d 0x252008c4b50019))))) (q (q (q (q (w 0x3c54d885514de 0x70a009c007012e 0x22c00981b90832 0x4e001800d0b92) (w 0x2c00386f9007d 0xabc19c8012802b 0x4600182550022 0x1a9400880730019)) (q (w 0x1e7c06a8a9a8023 0x359c421863110aa 0x17fc01f84f5174e 0x1c00484710a82) (w 0xb403b40138016 0xb340a48047016a 0x21405981b90026 0xc00680050022))) (q (q (w 0x352c06680b68027 0x155402388f301b6 0x3400889d5146a 0x1c243ac8b24802f) (w 0x163c18983290f0a 0x13f427d88550b1a 0x65454d8c4305d6 0xb3400b81b90a82)) (q (w 0x51419c8015117a 0xb8c2ea8013055e 0x22c12a85ff0022 0x2c00180070012) (w 0xb3429b80368023 0x24003813504ce 0x4e00680030016 0x4c1578e491199)))) (q (q (q (w 0x341c4218a5104aa 0x4409a85ff0116 0x2c0018007001a 0x4c3ed81b88027) (w 0x1c00881350116 0x1a94001800b0012 0x4400182b28023 0x19c27889d48027)) (q (w 0x2d1a00ac00d0166 0x2cc04482cd0096 0x4c00380150372 0x178a00bc0030016) (w 0x212c39e880b05f2 0x24456883351092 0x6e4234857f150e 0x24009800f0eda))) (q (q (w 0x44001800b000e 0x5c09a8015000a 0x44001825506d2 0xd1c00ac011031e) (w 0x5ac00080dc802f 0x2cc56a83450142 0x600a8017001a 0x1eec1f484251751)) (q (w 0x37ec68f831500aa 0x16e4537838d0802 0xce442a857f1102 0x4157876d195a) (w 0xc009800506d2 0x1c004800f0016 0x5600180c30022 0x15fc44084d30b71)))))) (q (q (q (w 0xabc3b68cad0672 0x2c1b480150002 0x4400780070026 0x329200bc0050006) (w 0x32c0dc8215169e 0x13bc27e84fb11e6 0xb341b48b1d1bf6 0x43b68015174e)) (q (w 0x2c0078013002e 0x1c00680090006 0x3452006c011000a 0x202c5288027028e) (w 0x212c42188ed1772 0x114171800d1092 0x1db400a8ba7059a 0x2c009801704aa))) (q (q (w 0xc0028007001e 0x14c4182400d8022 0x212c40583691592 0xcfc2a284d51a0e) (w 0x150c15784f91102 0x1db4006813500f6 0x4c00480150002 0xc005800f000e)) (w 0x50022 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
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
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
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
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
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
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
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
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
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
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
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
  intro h32 h44 h50 h52 h58 h59 h61 h63 h64 h76 h96 h100 h114 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2473926 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3787,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1051 u69 69),(R u6 Z1914 6),(R u50 Z2765 50)⟩,⟨⟨(R u71 Z313 71),Z3918,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u57 Z1235 57),(R u44 Z2121 44),Z2910⟩,⟨⟨(R Z627 u69 69),Z4004,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1451 u61 61),Z2343,Z3339⟩,⟨⟨(R u50 Z858 50),Z4113,(R u50 Z858 50),(R u50 Z858 50)⟩,(R u1 Z1644 1),(R Z2484 u108 108),Z3582⟩⟩,⟨⟨⟨Z35,Z3829,Z35,Z35⟩,(R u70 Z1099 70),Z1952,(R Z2802 u114 114)⟩,⟨⟨(R u1 Z383 1),Z3936,(R u1 Z383 1),(R u1 Z383 1)⟩,(R (R Z1318 u89 89) u122 122),(R u44 Z2175 44),(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨(R u70 Z670 70),(R Z4024 u76 76),(R u70 Z670 70),(R u70 Z670 70)⟩,(R u96 Z1509 96),Z2368,Z3403⟩,⟨⟨Z907,Z4134,Z907,Z907⟩,(R Z1715 u36 36),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3632⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3868,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1139 71),(R u71 Z1999 71),(R u63 Z2824 63)⟩,⟨⟨Z453,Z3961,Z453,Z453⟩,(R (R Z1374 u89 89) u123 123),(R u44 Z2233 44),(R Z3210 u122 122)⟩,⟨⟨(R u71 Z720 71),Z4045,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u63 Z1553 63),(R u63 Z2394 63),Z3486⟩,⟨⟨Z942,Z4160,Z942,Z942⟩,Z1783,(R u100 Z2679 100),Z3696⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3896,(R u70 Z279 70),(R u70 Z279 70)⟩,(R Z1189 u32 32),(R u100 Z2049 100),(R Z2882 u52 52)⟩,⟨⟨Z516,Z3982,Z516,Z516⟩,(R u96 Z1406 96),(R Z2301 u61 61),(R u96 Z3310 96)⟩,⟨⟨(R u1 Z795 1),Z4068,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u96 Z1622 96),Z2435,Z3524⟩,⟨Z996,Z1860,(R Z2721 u61 61),Z3743⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3801,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u6 Z1060 6),(R u6 Z1923 6),(R u50 Z2770 50)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3922,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1277,(R u44 Z2128 44),(R u57 Z2928 57)⟩,⟨⟨(R u6 Z635 6),Z4008,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1475 u89 89),Z2351,Z3372⟩,⟨⟨Z873,Z4118,Z873,Z873⟩,(R u1 Z1653 1),(R u57 (R u50 Z2490 50) 57),Z3594⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3837,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1105,(R u7 Z1968 7),Z2807⟩,⟨⟨(R u65 Z396 65),(R Z3943 u76 76),(R u65 Z396 65),(R u65 Z396 65)⟩,Z1322,(R Z2196 u59 59),(R (R u125 Z3155 125) u127 127)⟩,⟨⟨(R u70 Z677 70),(R Z4029 u76 76),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1513,Z2374,Z3417⟩,⟨⟨Z919,Z4138,Z919,Z919⟩,(R u100 Z1730 100),(R (R Z2615 u52 52) u59 59),Z3641⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3876,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u71 Z1148 71),(R u71 Z2004 71),Z2836⟩,⟨⟨(R Z468 u76 76),Z3968,(R Z468 u76 76),(R Z468 u76 76)⟩,Z1379,(R u44 Z2242 44),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z729 71),Z4052,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u96 Z1563 96),(R u63 Z2401 63),Z3501⟩,⟨Z951,(R u100 Z1826 100),(R u100 Z2683 100),Z3710⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3901,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1202,(R u57 Z2067 57),Z2888⟩,⟨⟨(R u44 Z531 44),Z3986,(R u44 Z531 44),(R u44 Z531 44)⟩,(R u96 Z1414 96),(R u125 Z2316 125),Z3319⟩,⟨⟨(R u1 Z806 1),Z4073,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u96 Z1627 96),(R u44 Z2448 44),Z3550⟩,⟨Z1004,(R Z1874 u5 5),(R Z2726 u61 61),Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3808,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u6 Z1071 6),(R u70 Z1938 70),Z2782⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3928,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1292 u58 58),Z2161,Z3096⟩,⟨⟨(R u6 Z644 6),Z4012,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1488,Z2357,Z3378⟩,⟨⟨(R Z895 u114 114),Z4123,(R Z895 u114 114),(R Z895 u114 114)⟩,(R u65 Z1670 65),(R u57 Z2499 57),Z3599⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3858,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u7 Z1118 7),(R u7 Z1976 7),(R u63 Z2814 63)⟩,⟨⟨Z421,Z3947,Z421,Z421⟩,(R Z1346 u59 59),(R (R (R Z2220 u105 105) u108 108) u123 123),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u7 Z697 7),Z4034,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u96 Z1522 96),Z2381,Z3443⟩,⟨⟨Z926,Z4144,Z926,Z926⟩,Z1763,Z2627,Z3651⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3880,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u71 Z1155 71),Z2025,Z2845⟩,⟨⟨Z477,Z3972,Z477,Z477⟩,Z1389,Z2280,Z3302⟩,⟨⟨Z746,Z4057,Z746,Z746⟩,(R Z1586 u127 127),Z2412,Z3510⟩,⟨(R Z974 u52 52),(R u100 Z1841 100),(R u100 Z2693 100),Z3722⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3906,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u57 Z1220 57),(R u57 Z2076 57),Z2896⟩,⟨⟨(R u44 Z543 44),Z3994,(R u44 Z543 44),(R u44 Z543 44)⟩,Z1430,Z2330,Z3323⟩,⟨⟨(R u65 Z824 65),Z4080,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u96 Z1633 96),Z2465,Z3568⟩,⟨Z1022,Z1881,(R u50 Z2754 50),Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3825,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u6 Z1077 6),(R u70 Z1947 70),Z2793⟩,⟨⟨(R u1 Z373 1),Z3932,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1306,(R (R (R Z2167 u105 105) u108 108) u122 122),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨(R u6 Z653 6),(R Z4018 u76 76),(R u6 Z653 6),(R u6 Z653 6)⟩,Z1500,Z2361,Z3385⟩,⟨⟨Z900,Z4128,Z900,Z900⟩,Z1693,(R u50 Z2547 50),Z3610⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3862,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1126 7),(R u71 Z1991 71),Z2819⟩,⟨⟨Z433,Z3957,Z433,Z433⟩,(R (R Z1370 u89 89) u123 123),(R u44 Z2226 44),(R u125 Z3187 125)⟩,⟨⟨(R u7 Z704 7),Z4040,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u63 Z1547 63),Z2386,Z3472⟩,⟨⟨Z933,Z4155,Z933,Z933⟩,(R u100 Z1775 100),(R (R Z2644 u113 113) u123 123),Z3668⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3884,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1170,(R u100 Z2042 100),(R Z2858 u127 127)⟩,⟨⟨Z496,Z3976,Z496,Z496⟩,(R Z1401 u32 32),Z2294,(R u96 Z3306 96)⟩,⟨⟨(R u96 Z775 96),Z4061,(R u96 Z775 96),(R u96 Z775 96)⟩,(R u96 Z1618 96),Z2421,Z3517⟩,⟨Z978,(R (R u100 Z1850 100) u108 108),Z2704,Z3737⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3910,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u57 Z1229 57),(R u57 Z2083 57),Z2906⟩,⟨⟨Z599,Z3998,Z599,Z599⟩,Z1439,Z2335,Z3331⟩,⟨⟨Z847,Z4085,Z847,Z847⟩,(R u96 Z1637 96),Z2475,Z3574⟩,⟨Z1031,(R Z1904 u69 69),(R u50 Z2760 50),Z3782⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3789,(R u1 Z10 1),(R u1 Z10 1)⟩,(R Z1053 u69 69),(R u6 Z1915 6),(R u50 Z2766 50)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3919,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1269,Z2122,Z2911⟩,⟨⟨(R Z628 u69 69),Z4005,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1452 u61 61),Z2345,Z3341⟩,⟨⟨(R u50 Z860 50),Z4114,(R u50 Z860 50),(R u50 Z860 50)⟩,(R u1 Z1647 1),Z2485,Z3589⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3830,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u70 Z1100 70),Z1958,(R Z2804 u114 114)⟩,⟨⟨(R u1 Z385 1),Z3939,(R u1 Z385 1),(R u1 Z385 1)⟩,(R (R Z1319 u89 89) u122 122),(R u44 Z2177 44),(R u125 (R u121 Z3148 121) 125)⟩,⟨⟨(R u70 Z673 70),(R Z4026 u76 76),(R u70 Z673 70),(R u70 Z673 70)⟩,(R u96 Z1510 96),Z2369,Z3412⟩,⟨⟨Z911,Z4135,Z911,Z911⟩,(R u100 Z1720 100),(R (R u50 Z2566 50) u58 58),Z3633⟩⟩,⟨⟨⟨Z141,Z3873,Z141,Z141⟩,(R u71 Z1142 71),(R u71 Z2000 71),Z2829⟩,⟨⟨Z454,Z3963,Z454,Z454⟩,Z1375,(R u44 Z2235 44),(R u63 Z3231 63)⟩,⟨⟨(R u71 Z721 71),Z4046,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1555 u32 32),(R u63 Z2396 63),Z3489⟩,⟨⟨Z945,Z4162,Z945,Z945⟩,Z1786,Z2680,Z3701⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3897,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u96 Z1194 96),Z2051,(R Z2883 u64 64)⟩,⟨⟨Z519,Z3983,Z519,Z519⟩,(R u96 Z1408 96),(R Z2302 u61 61),(R Z3311 u127 127)⟩,⟨⟨(R u1 Z798 1),Z4069,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u96 Z1623 96),(R u44 Z2436 44),Z3545⟩,⟨Z998,Z1864,(R Z2722 u61 61),Z3746⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3803,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u6 Z1063 6),(R u6 Z1924 6),(R u50 Z2771 50)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3923,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1280,(R u44 Z2130 44),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u6 Z638 6),Z4009,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1481,Z2354,Z3373⟩,⟨⟨Z876,Z4119,Z876,Z876⟩,(R u1 Z1655 1),(R u57 (R u50 Z2493 50) 57),Z3595⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3839,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1110,(R u7 Z1971 7),(R u63 Z2808 63)⟩,⟨⟨(R u65 Z399 65),(R Z3944 u76 76),(R u65 Z399 65),(R u65 Z399 65)⟩,Z1339,Z2214,Z3158⟩,⟨⟨(R u70 Z679 70),(R Z4030 u76 76),(R u70 Z679 70),(R u70 Z679 70)⟩,(R u96 Z1518 96),Z2377,Z3425⟩,⟨⟨Z921,Z4141,Z921,Z921⟩,(R Z1744 u114 114),(R (R Z2616 u52 52) u59 59),Z3642⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3877,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u71 Z1150 71),Z2005,Z2838⟩,⟨⟨(R Z469 u76 76),Z3969,(R Z469 u76 76),(R Z469 u76 76)⟩,Z1383,(R u44 (R Z2247 u36 36) 44),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨(R u71 Z730 71),Z4053,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u96 Z1565 96),Z2404,Z3505⟩,⟨Z952,(R u100 Z1828 100),(R u100 Z2690 100),Z3713⟩⟩,⟨⟨⟨(R u7 Z295 7),(R Z3903 u76 76),(R u7 Z295 7),(R u7 Z295 7)⟩,(R u96 Z1204 96),(R u57 Z2070 57),Z2889⟩,⟨⟨(R u44 Z537 44),Z3987,(R u44 Z537 44),(R u44 Z537 44)⟩,Z1416,(R u125 Z2318 125),Z3320⟩,⟨⟨(R u1 Z811 1),Z4074,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u96 Z1629 96),(R Z2459 u64 64),Z3563⟩,⟨Z1009,(R Z1875 u5 5),Z2742,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3817,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u6 Z1073 6),(R u70 Z1940 70),Z2783⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3929,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R Z1293 u58 58),(R (R (R Z2164 u105 105) u108 108) u122 122),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨(R u6 Z647 6),(R Z4015 u76 76),(R u6 Z647 6),(R u6 Z647 6)⟩,Z1490,Z2358,Z3380⟩,⟨⟨(R Z896 u114 114),Z4124,(R Z896 u114 114),(R Z896 u114 114)⟩,(R u65 Z1673 65),(R u57 Z2502 57),Z3602⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3859,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1120 7),(R u7 Z1977 7),(R u63 Z2815 63)⟩,⟨⟨Z424,Z3948,Z424,Z424⟩,(R Z1347 u59 59),(R (R Z2221 u108 108) u123 123),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u7 Z700 7),Z4037,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u96 Z1523 96),Z2382,Z3445⟩,⟨⟨Z928,Z4145,Z928,Z928⟩,(R Z1768 u36 36),Z2630,Z3661⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3881,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u71 Z1156 71),(R Z2033 u36 36),(R Z2853 u127 127)⟩,⟨⟨Z480,Z3973,Z480,Z480⟩,Z1390,Z2281,(R u96 Z3303 96)⟩,⟨⟨Z752,Z4058,Z752,Z752⟩,(R u96 Z1614 96),Z2413,Z3512⟩,⟨(R Z975 u52 52),(R (R u100 Z1846 100) u108 108),(R Z2695 u114 114),Z3729⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3907,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u57 Z1223 57),(R u57 Z2078 57),Z2901⟩,⟨⟨Z548,Z3995,Z548,Z548⟩,Z1431,Z2331,Z3325⟩,⟨⟨(R u65 Z830 65),Z4081,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u96 Z1634 96),Z2469,Z3569⟩,⟨(R Z1025 u5 5),Z1890,Z2755,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3826,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1089 70),(R u70 Z1949 70),Z2794⟩,⟨⟨(R u1 Z376 1),Z3933,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1309,(R (R Z2168 u105 105) u122 122),(R (R Z3103 u108 108) u123 123)⟩,⟨⟨(R u70 Z661 70),(R Z4021 u76 76),(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1502 u32 32),Z2362,Z3386⟩,⟨⟨Z902,Z4129,Z902,Z902⟩,(R u50 Z1699 50),(R u50 Z2548 50),Z3611⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3863,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1127 7),(R u71 Z1993 71),(R u63 Z2820 63)⟩,⟨⟨Z437,Z3958,Z437,Z437⟩,(R (R Z1371 u89 89) u123 123),(R u44 Z2227 44),(R u125 Z3192 125)⟩,⟨⟨(R u7 Z706 7),Z4042,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u63 Z1549 63),(R u63 Z2388 63),Z3477⟩,⟨⟨Z935,Z4156,Z935,Z935⟩,(R u100 Z1777 100),(R Z2645 u123 123),Z3670⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3885,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1176,(R u100 Z2043 100),Z2859⟩,⟨⟨Z500,(R Z3979 u76 76),Z500,Z500⟩,(R u96 Z1402 96),(R Z2297 u61 61),Z3307⟩,⟨⟨(R u96 Z781 96),Z4063,(R u96 Z781 96),(R u96 Z781 96)⟩,(R u96 Z1619 96),(R Z2432 u127 127),Z3519⟩,⟨Z983,(R (R u100 Z1851 100) u108 108),Z2707,Z3739⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3911,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u57 Z1231 57),Z2086,Z2907⟩,⟨⟨(R Z601 u5 5),Z3999,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1440,Z2337,Z3333⟩,⟨⟨(R u50 Z849 50),Z4086,(R u50 Z849 50),(R u50 Z849 50)⟩,(R u96 Z1638 96),Z2476,Z3575⟩,⟨Z1034,Z1905,Z2761,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3791,(R u1 Z11 1),(R u1 Z11 1)⟩,(R Z1056 u69 69),(R u6 Z1918 6),Z2767⟩,⟨⟨Z315,Z3920,Z315,Z315⟩,Z1274,Z2124,(R u57 Z2926 57)⟩,⟨⟨(R Z630 u69 69),Z4006,(R Z630 u69 69),(R Z630 u69 69)⟩,(R Z1453 u61 61),Z2346,Z3352⟩,⟨⟨(R u50 Z863 50),Z4115,(R u50 Z863 50),(R u50 Z863 50)⟩,(R u1 Z1649 1),(R Z2486 u108 108),Z3591⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3833,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u70 Z1102 70),(R u7 Z1962 7),(R Z2805 u114 114)⟩,⟨⟨(R u1 Z386 1),Z3940,(R u1 Z386 1),(R u1 Z386 1)⟩,(R (R Z1320 u89 89) u122 122),Z2181,(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨(R u70 Z674 70),(R Z4027 u76 76),(R u70 Z674 70),(R u70 Z674 70)⟩,(R u96 Z1511 96),Z2371,Z3413⟩,⟨⟨Z913,Z4136,Z913,Z913⟩,(R u100 Z1721 100),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3635⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3874,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u71 Z1144 71),(R u71 Z2002 71),Z2833⟩,⟨⟨Z457,Z3964,Z457,Z457⟩,Z1377,(R u44 Z2236 44),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z723 71),Z4048,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u96 Z1561 96),(R u63 Z2398 63),Z3491⟩,⟨⟨Z947,Z4163,Z947,Z947⟩,Z1789,(R u100 Z2681 100),Z3703⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3899,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u96 Z1198 96),(R u100 Z2054 100),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R Z521 u76 76),Z3984,(R Z521 u76 76),(R Z521 u76 76)⟩,Z1410,(R u125 Z2305 125),Z3317⟩,⟨⟨(R u1 Z800 1),Z4071,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u96 Z1625 96),Z2437,Z3546⟩,⟨Z999,Z1866,(R Z2724 u61 61),Z3749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3805,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u6 Z1065 6),(R u6 Z1925 6),Z2777⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3924,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1286,(R u44 Z2132 44),Z3052⟩,⟨⟨(R u6 Z641 6),Z4010,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1486,Z2355,Z3375⟩,⟨⟨Z882,Z4120,Z882,Z882⟩,(R u1 Z1658 1),(R u57 (R u50 Z2496 50) 57),Z3596⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3841,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u7 Z1113 7),(R u7 Z1973 7),(R u63 Z2811 63)⟩,⟨⟨(R u65 Z405 65),Z3945,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1344 u59 59),(R (R (R Z2217 u105 105) u108 108) u123 123),Z3178⟩,⟨⟨Z686,Z4032,Z686,Z686⟩,(R u96 Z1519 96),Z2379,Z3437⟩,⟨⟨Z924,Z4142,Z924,Z924⟩,Z1746,(R (R Z2618 u52 52) u59 59),Z3644⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3878,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u71 Z1152 71),Z2011,Z2839⟩,⟨⟨Z472,Z3970,Z472,Z472⟩,Z1384,Z2276,(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩,⟨⟨(R u71 Z732 71),Z4054,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u96 Z1566 96),Z2409,Z3508⟩,⟨Z953,(R u100 Z1831 100),Z2691,Z3716⟩⟩,⟨⟨⟨(R u7 Z296 7),(R Z3904 u76 76),(R u7 Z296 7),(R u7 Z296 7)⟩,(R u96 Z1207 96),(R u57 Z2072 57),Z2890⟩,⟨⟨(R u44 Z540 44),Z3988,(R u44 Z540 44),(R u44 Z540 44)⟩,(R u96 Z1419 96),(R Z2324 u105 105),Z3321⟩,⟨⟨Z814,Z4075,Z814,Z814⟩,(R u96 Z1630 96),Z2463,Z3564⟩,⟨Z1013,Z1879,(R Z2749 u113 113),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3823,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u6 Z1074 6),(R u70 Z1944 70),Z2787⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3930,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R Z1294 u58 58),(R (R Z2165 u105 105) u108 108),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u6 Z650 6),(R Z4016 u76 76),(R u6 Z650 6),(R u6 Z650 6)⟩,Z1491,Z2359,Z3382⟩,⟨⟨(R Z897 u114 114),Z4126,(R Z897 u114 114),(R Z897 u114 114)⟩,(R u65 Z1679 65),(R u57 Z2503 57),Z3603⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3860,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1122 7),(R u7 Z1978 7),(R u63 Z2817 63)⟩,⟨⟨Z427,Z3949,Z427,Z427⟩,(R Z1348 u59 59),(R (R Z2222 u105 105) u123 123),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R u7 Z701 7),Z4038,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1532,Z2384,Z3446⟩,⟨⟨Z929,Z4153,Z929,Z929⟩,(R u100 Z1773 100),(R (R Z2641 u113 113) u123 123),Z3663⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3882,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1158,(R Z2034 u36 36),(R Z2854 u127 127)⟩,⟨⟨Z484,Z3974,Z484,Z484⟩,Z1391,Z2283,Z3304⟩,⟨⟨(R Z760 u32 32),Z4059,(R Z760 u32 32),(R Z760 u32 32)⟩,(R u96 Z1616 96),Z2415,Z3514⟩,⟨(R Z976 u52 52),(R (R u100 Z1847 100) u108 108),Z2700,Z3733⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3908,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u57 Z1225 57),(R u57 Z2080 57),Z2903⟩,⟨⟨Z590,Z3996,Z590,Z590⟩,Z1433,Z2332,Z3327⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4082,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u96 Z1635 96),Z2470,Z3570⟩,⟨(R Z1027 u5 5),(R Z1900 u69 69),(R u50 Z2758 50),Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3827,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1093 70),(R u70 Z1950 70),(R Z2800 u114 114)⟩,⟨⟨(R u1 Z377 1),Z3934,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1312,(R (R Z2169 u108 108) u122 122),(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨(R u70 Z664 70),(R Z4022 u76 76),(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1505 u32 32),Z2366,Z3388⟩,⟨⟨Z903,Z4130,Z903,Z903⟩,(R u50 Z1701 50),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3613⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3864,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1129 7),(R u71 Z1994 71),(R u63 Z2821 63)⟩,⟨⟨Z440,Z3959,Z440,Z440⟩,(R (R Z1372 u89 89) u123 123),(R u44 Z2229 44),(R u125 Z3193 125)⟩,⟨⟨(R u71 Z714 71),Z4043,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u63 Z1550 63),(R u63 Z2390 63),Z3479⟩,⟨⟨Z937,Z4158,Z937,Z937⟩,(R u100 Z1778 100),(R (R Z2646 u113 113) u123 123),Z3689⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3886,(R u70 Z277 70),(R u70 Z277 70)⟩,(R Z1184 u32 32),Z2045,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z512,(R Z3980 u76 76),Z512,Z512⟩,Z1403,(R Z2299 u61 61),(R u96 Z3308 96)⟩,⟨⟨(R Z787 u76 76),Z4066,(R Z787 u76 76),(R Z787 u76 76)⟩,(R u96 Z1620 96),(R Z2433 u127 127),Z3521⟩,⟨Z986,Z1852,Z2710,Z3741⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3912,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u57 Z1232 57),Z2117,Z2908⟩,⟨⟨(R Z602 u5 5),Z4000,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1442,Z2339,Z3335⟩,⟨⟨(R u50 Z854 50),Z4087,(R u50 Z854 50),(R u50 Z854 50)⟩,(R u96 Z1639 96),(R Z2482 u108 108),Z3577⟩,⟨Z1035,(R u6 Z1909 6),Z2762,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3792,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1057,(R u6 Z1920 6),Z2768⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3921,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1275,Z2126,(R u57 Z2927 57)⟩,⟨⟨Z633,Z4007,Z633,Z633⟩,(R Z1454 u61 61),Z2348,Z3353⟩,⟨⟨Z866,Z4117,Z866,Z866⟩,(R u1 Z1650 1),(R Z2487 u108 108),Z3593⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3835,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u70 Z1103 70),(R u7 Z1967 7),Z2806⟩,⟨⟨Z391,Z3942,Z391,Z391⟩,(R Z1321 u122 122),Z2183,(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨(R u70 Z676 70),(R Z4028 u76 76),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1512,Z2372,Z3415⟩,⟨⟨Z916,Z4137,Z916,Z916⟩,Z1724,Z2594,Z3639⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3875,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u71 Z1146 71),(R u71 Z2003 71),Z2835⟩,⟨⟨Z466,Z3967,Z466,Z466⟩,Z1378,(R u44 Z2239 44),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z726 71),Z4049,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u96 Z1562 96),(R u63 Z2399 63),Z3500⟩,⟨⟨Z950,Z4165,Z950,Z950⟩,Z1798,Z2682,Z3707⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3900,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u96 Z1200 96),Z2061,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R Z522 u76 76),Z3985,(R Z522 u76 76),(R Z522 u76 76)⟩,(R u96 Z1412 96),(R u125 Z2310 125),Z3318⟩,⟨⟨(R u1 Z804 1),Z4072,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u96 Z1626 96),(R u44 Z2440 44),Z3547⟩,⟨Z1002,Z1869,(R Z2725 u61 61),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3806,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u6 Z1067 6),(R u70 Z1935 70),Z2781⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3927,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1291 u58 58),(R Z2142 u58 58),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u6 Z642 6),Z4011,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1487,Z2356,Z3376⟩,⟨⟨(R Z894 u114 114),Z4121,(R Z894 u114 114),(R Z894 u114 114)⟩,(R u1 Z1659 1),(R u57 (R u50 Z2497 50) 57),Z3598⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3854,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u7 Z1116 7),(R u7 Z1974 7),Z2813⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3946,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R Z1345 u59 59),(R (R (R Z2219 u105 105) u108 108) u123 123),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u7 Z694 7),Z4033,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u96 Z1520 96),Z2380,Z3441⟩,⟨⟨Z925,Z4143,Z925,Z925⟩,Z1760,(R (R Z2619 u52 52) u59 59),Z3645⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3879,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u71 Z1153 71),Z2019,Z2844⟩,⟨⟨Z474,Z3971,Z474,Z474⟩,Z1385,Z2278,Z3301⟩,⟨⟨Z739,Z4055,Z739,Z739⟩,Z1572,Z2410,Z3509⟩,⟨(R Z973 u52 52),(R u100 Z1837 100),(R u100 Z2692 100),Z3719⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3905,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1212,(R u57 Z2074 57),Z2895⟩,⟨⟨(R u44 Z542 44),Z3993,(R u44 Z542 44),(R u44 Z542 44)⟩,Z1428,Z2329,Z3322⟩,⟨⟨(R u65 Z821 65),Z4079,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u96 Z1632 96),Z2464,Z3566⟩,⟨Z1019,Z1880,Z2753,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3824,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u6 Z1076 6),(R u70 Z1946 70),Z2788⟩,⟨⟨(R u1 Z370 1),Z3931,(R u1 Z370 1),(R u1 Z370 1)⟩,(R Z1295 u58 58),(R (R (R Z2166 u105 105) u108 108) u122 122),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨(R u6 Z651 6),(R Z4017 u76 76),(R u6 Z651 6),(R u6 Z651 6)⟩,Z1499,Z2360,Z3384⟩,⟨⟨Z898,Z4127,Z898,Z898⟩,(R (R Z1687 u105 105) u113 113),(R u57 Z2505 57),Z3609⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3861,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1124 7),(R u71 Z1988 71),Z2818⟩,⟨⟨Z431,Z3950,Z431,Z431⟩,Z1365,(R u44 Z2224 44),(R u125 Z3186 125)⟩,⟨⟨(R u7 Z703 7),Z4039,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1534,(R u63 Z2385 63),Z3470⟩,⟨⟨Z931,Z4154,Z931,Z931⟩,(R u100 Z1774 100),(R (R Z2642 u113 113) u123 123),Z3665⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3883,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1163,Z2039,(R Z2856 u127 127)⟩,⟨⟨Z490,Z3975,Z490,Z490⟩,Z1395,Z2287,(R u96 Z3305 96)⟩,⟨⟨(R u96 Z768 96),Z4060,(R u96 Z768 96),(R u96 Z768 96)⟩,(R u96 Z1617 96),Z2419,Z3515⟩,⟨(R Z977 u52 52),(R (R u100 Z1849 100) u108 108),Z2703,Z3735⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3909,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u57 Z1226 57),(R u57 Z2081 57),Z2904⟩,⟨⟨Z596,Z3997,Z596,Z596⟩,Z1434,Z2333,Z3328⟩,⟨⟨Z845,Z4084,Z845,Z845⟩,(R u96 Z1636 96),Z2471,Z3572⟩,⟨(R Z1028 u5 5),(R Z1901 u69 69),(R u50 Z2759 50),Z3780⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3828,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u70 Z1095 70),(R u70 Z1951 70),(R Z2801 u114 114)⟩,⟨⟨(R u1 Z379 1),Z3935,(R u1 Z379 1),(R u1 Z379 1)⟩,(R (R Z1317 u89 89) u122 122),Z2170,(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨(R u70 Z667 70),(R Z4023 u76 76),(R u70 Z667 70),(R u70 Z667 70)⟩,(R u96 Z1508 96),Z2367,Z3390⟩,⟨⟨Z905,Z4132,Z905,Z905⟩,(R u50 Z1710 50),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3620⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3866,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1130 7),(R u71 Z1997 71),(R u63 Z2823 63)⟩,⟨⟨Z443,Z3960,Z443,Z443⟩,(R Z1373 u123 123),(R u44 Z2230 44),(R u125 Z3194 125)⟩,⟨⟨(R u71 Z717 71),Z4044,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u63 Z1552 63),(R u63 Z2392 63),Z3483⟩,⟨⟨Z939,Z4159,Z939,Z939⟩,(R u100 Z1780 100),Z2678,Z3690⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3895,(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1187 u32 32),(R u100 Z2048 100),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z513,Z3981,Z513,Z513⟩,Z1405,(R Z2300 u61 61),(R u96 Z3309 96)⟩,⟨⟨Z792,Z4067,Z792,Z792⟩,(R u96 Z1621 96),(R Z2434 u127 127),Z3522⟩,⟨Z990,Z1858,Z2713,Z3742⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3917,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u57 Z1234 57),(R u44 Z2119 44),Z2909⟩,⟨⟨(R Z604 u5 5),Z4003,(R Z604 u5 5),(R Z604 u5 5)⟩,(R Z1450 u61 61),Z2341,Z3337⟩,⟨⟨Z856,Z4088,Z856,Z856⟩,Z1640,(R Z2483 u108 108),Z3579⟩,⟨Z1045,(R u6 Z1912 6),(R u50 Z2764 50),Z3786⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
