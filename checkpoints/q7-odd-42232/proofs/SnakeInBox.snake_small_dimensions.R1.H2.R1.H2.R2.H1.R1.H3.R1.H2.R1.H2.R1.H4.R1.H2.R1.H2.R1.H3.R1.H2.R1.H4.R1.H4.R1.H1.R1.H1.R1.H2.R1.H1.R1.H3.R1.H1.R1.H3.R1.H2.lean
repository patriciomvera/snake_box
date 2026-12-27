import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s2438909 : Store4 := (node (node (node (node (node (lf 286739) (lf 105015642742935) (lf 14899929286) (lf 3277083)) (node (lf 720660063086346376) (lf 33539064504349) (lf 7181492323) (lf 3457381)) (node (lf 29140078370853) (lf 9445602264933595545760) (lf 139104127639757) (lf 128654135607336)) (node (lf 7315365933) (lf 14698504387) (lf 2072701) (lf 119861129461846))) (node (node (lf 1417373) (lf 35737953542185) (lf 52233044189211) (lf 3309867)) (node (lf 1286173) (lf 103916399665325) (lf 130857454854310) (lf 3408241)) (node (lf 56628003266595) (lf 5167980613) (lf 69826438324271) (lf 138550545711156)) (node (lf 3154468903) (lf 14832771277) (lf 140754602934462) (lf 136354877866086))) (node (node (lf 84672462880915) (lf 101717107875993) (lf 68725718605909) (lf 3440955)) (node (lf 14832607389) (lf 35738356211743) (lf 1117020816129196200) (lf 3187075)) (node (lf 10920724719606218145828) (lf 14430052551) (lf 1974385) (lf 1523770)) (node (lf 132503030833321) (lf 1071978771065159878) (lf 3162371) (lf 132503030833321))) (node (node (lf 47832447000599) (lf 11584834534455804051482) (lf 1135028616763637916) (lf 3342663)) (node (lf 12886220952) (lf 139650863194298) (lf 7584194667) (lf 105563317338136)) (node (lf 102815948431523) (lf 128107132035269) (lf 811059) (lf 139650862661696)) (node (lf 1482805) (lf 51132995624981) (lf 3195149) (lf 1482805)))) (node (node (node (lf 1335443) (lf 855785096552431766) (lf 122060220711062) (lf 3178789)) (node (lf 828750302635262088) (lf 35738221977645) (lf 7315431461) (lf 3424615)) (node (lf 10773132750418941878306) (lf 4765294659) (lf 1135039063399416012) (lf 139649252048936)) (node (lf 15906218155) (lf 5167996997) (lf 1711436585126035516) (lf 138552827412566))) (node (node (lf 385055) (lf 66524279119913) (lf 12765570287955625000986) (lf 3195187)) (node (lf 2214830101) (lf 106115557138605) (lf 136905372803303) (lf 3359091)) (node (lf 10847144912193109418018) (lf 112713432342723) (lf 13503584176538450182190) (lf 116560447045686)) (node (lf 7449468967) (lf 15906611405) (lf 141304358969585) (lf 136355146301546))) (node (node (lf 29139004497941) (lf 136902151184565) (lf 68725718556701) (lf 3277119)) (node (lf 6375612447) (lf 69823216705591) (lf 61030076801067) (lf 3416479)) (node (lf 101716705222823) (lf 15503777987) (lf 141303419363561) (lf 136351925076026)) (node (lf 131953275011240) (lf 16174948553) (lf 3227907) (lf 131953275011240))) (node (node (lf 118207768879251) (lf 105016045559963) (lf 52232909938719) (lf 3211601)) (node (lf 2886000675) (lf 35738356260913) (lf 7315742765) (lf 131951596797976)) (node (lf 102266125508770) (lf 936859236700815496) (lf 2040021) (lf 131954818023496)) (node (lf 11363464596172608782356) (lf 51132995510293) (lf 3326221) (lf 11363464596172608782356)))) (node (node (node (lf 40134926082057) (lf 31339772813353) (lf 8120885321) (lf 3309863)) (node (lf 10404224882845128286226) (lf 68723839311901) (lf 195720318058532) (lf 3441003)) (node (lf 94569275629730) (lf 5570617411) (lf 1957999) (lf 109963242962996)) (node (lf 12684992677) (lf 6241755205) (lf 2089087) (lf 1884262))) (node (node (lf 3422724115) (lf 66524279021593) (lf 122610379350171) (lf 3473717)) (node (lf 6241624093) (lf 9298023808194401697964) (lf 136904835915945) (lf 3539315)) (node (lf 127005875298467) (lf 116561655931074) (lf 140203907735783) (lf 128655075131446)) (node (lf 35737416605737) (lf 1827025) (lf 141304224751809) (lf 138554572243056))) (node (node (lf 99516071190675) (lf 136902151184537) (lf 139103053766869) (lf 3408193)) (node (lf 6375596055) (lf 69823216672799) (lf 13355938164155175485482) (lf 3359103)) (node (lf 8560118009301034123428) (lf 4899528773) (lf 141303419314353) (lf 116561118134336)) (node (lf 3959857203) (lf 5704933443) (lf 3416479) (lf 3959857203))) (node (node (lf 117659959222418) (lf 104466222637210) (lf 14967070935) (lf 3359067)) (node (lf 11208532131) (lf 11806208974138999439392) (lf 68727060930637) (lf 100066832859176)) (node (lf 1417261) (lf 1044949476249731208) (lf 1745077) (lf 119860995244116)) (node (lf 12685090997) (lf 14295802005) (lf 3260687) (lf 12685090997)))) (node (node (node (lf 368669) (lf 66524816023607) (lf 8120868889) (lf 3162411)) (node (lf 120409073885339) (lf 106115557187765) (lf 1612345298024710182) (lf 3342701)) (node (lf 1368103) (lf 111063963566275) (lf 62129856897071) (lf 126455917625396)) (node (lf 3288719403) (lf 13758980293) (lf 210015244501054) (lf 2064508))) (node (node (lf 5570256915) (lf 136901614297269) (lf 122060556427418) (lf 3424567)) (node (lf 14832345243) (lf 1564735) (lf 132506789159081) (lf 3424633)) (node (lf 126456052375714) (lf 56630687899719) (lf 16040943847) (lf 139650191573046)) (node (lf 11216124826914795126824) (lf 1958091) (lf 1157564759124410560) (lf 139654889193596))) (node (node (lf 117108525703317) (lf 1531963) (lf 139103053717709) (lf 3195205)) (node (lf 1297054836638056472) (lf 140200686117051) (lf 1071986469458493610) (lf 3473791)) (node (lf 1400875) (lf 44535120437257) (lf 9445818464107209818288) (lf 128655746220096)) (node (lf 3691405347) (lf 5839151123) (lf 3383707) (lf 3691405347))) (node (node (lf 84122774184073) (lf 1548349) (lf 843875) (lf 3342687)) (node (lf 1351717) (lf 106115691323553) (lf 110016824881924623630434348) (lf 116559507521576)) (node (lf 4094042157) (lf 14698520779) (lf 17249018089) (lf 131955623329876)) (node (lf 11437260579666835947542) (lf 6376054807) (lf 3277077) (lf 11437260579666835947542))))) (node (node (node (node (lf 548883) (lf 104465954168998) (lf 14899929238) (lf 3178785)) (node (lf 828750302635278484) (lf 68723570860085) (lf 6913024035) (lf 3539301)) (node (lf 3020234789) (lf 9445602264933595480224) (lf 139104127639725) (lf 131952670539816)) (node (lf 11879686315) (lf 15772246211) (lf 208915598770268) (lf 1753174))) (node (node (lf 1679517) (lf 35737953542169) (lf 51133398278171) (lf 3178801)) (node (lf 2214830107) (lf 103916399665309) (lf 127558852591782) (lf 3441009)) (node (lf 56628540137507) (lf 5704851525) (lf 69826438291503) (lf 139650057355316)) (node (lf 4228243499) (lf 15906513101) (lf 140203706269886) (lf 138553901154406))) (node (node (lf 1220629) (lf 136901614297257) (lf 68725718605901) (lf 3522875)) (node (lf 8117414157133615939732) (lf 69823350956087) (lf 1117024664621220008) (lf 3219847)) (node (lf 10920724715757726105608) (lf 15503794375) (lf 1657386792662171728) (lf 126456320278586)) (node (lf 132504104607917) (lf 1712209) (lf 3187075) (lf 132504104607917))) (node (node (lf 47832447049751) (lf 11584825526706189451290) (lf 1135028616360984732) (lf 3162443)) (node (lf 1335331) (lf 139650863194294) (lf 68727060930667) (lf 116558433779736)) (node (lf 129204227498147) (lf 114912455598217) (lf 679987) (lf 1638472)) (node (lf 31339638579237) (lf 46734814781461) (lf 3244301) (lf 31339638579237)))) (node (node (node (lf 1597587) (lf 104465886920854) (lf 5839167561) (lf 3227941)) (node (lf 1269787) (lf 35738221977629) (lf 195720318304324) (lf 3457383)) (node (lf 95119098552483) (lf 5033730115) (lf 1135039063399415980) (lf 100067638165556)) (node (lf 11879686309) (lf 7315497035) (lf 1711436585126035516) (lf 139652339056726))) (node (node (lf 18119770142) (lf 66524279119897) (lf 12765561280206010400794) (lf 3375413)) (node (lf 6241394717) (lf 106115557138589) (lf 132506789404873) (lf 3391859)) (node (lf 100616656707747) (lf 117111478853827) (lf 132507192090855) (lf 117659958689846)) (node (lf 7449600047) (lf 8707854109071898132676) (lf 141304358969537) (lf 138554169589866))) (node (node (lf 46732801155093) (lf 136901614280873) (lf 12839352759550854397980) (lf 3309887)) (node (lf 4228112411) (lf 69823216705583) (lf 13355938164705535475786) (lf 3441021)) (node (lf 128104984289447) (lf 15503909063) (lf 132507192074417) (lf 138550948364346)) (node (lf 131954281685164) (lf 132505178579145) (lf 3260675) (lf 131954281685164))) (node (node (lf 118209782161559) (lf 103916399583387) (lf 69825364451359) (lf 3244369)) (node (lf 3422871587) (lf 11806208975238779568176) (lf 8389533805) (lf 138548666662936)) (node (lf 128654404575394) (lf 8560226109437932765320) (lf 2039989) (lf 138551887888456)) (node (lf 11363446580124630417428) (lf 12544200348022960848916) (lf 3162383) (lf 11363446580124630417428)))) (node (node (node (lf 145140366901257) (lf 31339772813337) (lf 8120885273) (lf 3408169)) (node (lf 10404368998033204142098) (lf 68723570810925) (lf 1892455) (lf 3457387)) (node (lf 98967322140834) (lf 13356277955) (lf 62129856929895) (lf 116560312827956)) (node (lf 15906218149) (lf 7315497029) (lf 69826438225983) (lf 1917034))) (node (node (lf 5570207763) (lf 106115288719541) (lf 121510733373595) (lf 3522869)) (node (lf 10805813403) (lf 9298023808194401697948) (lf 128108608430249) (lf 3252619)) (node (lf 100066833784994) (lf 116561924366530) (lf 16175194343) (lf 131953610063926)) (node (lf 62126769446957) (lf 1958097) (lf 141304224686273) (lf 139654083887216))) (node (node (lf 117108257235091) (lf 136901614182553) (lf 121510733455517) (lf 3440961)) (node (lf 6375858207) (lf 96111964126363120197550110) (lf 130307900137643) (lf 3383707)) (node (lf 8560118005452542083208) (lf 5436416071) (lf 9445818464107210014928) (lf 117660629778496)) (node (lf 3557187619) (lf 5704933395) (lf 3449251) (lf 3557187619))) (node (node (lf 1253401) (lf 855787295844155546) (lf 140202699612375) (lf 3391835)) (node (lf 11476967587) (lf 106115691421873) (lf 68727060930605) (lf 102265856147496)) (node (lf 3020251173) (lf 1663051) (lf 138555109834932) (lf 1736788)) (node (lf 846777897163456660) (lf 120960574849172) (lf 3293455) (lf 846777897163456660)))) (node (node (node (lf 630813) (lf 31339772715033) (lf 8120770585) (lf 3195179)) (node (lf 120409073868947) (lf 106115557187757) (lf 131407277777063) (lf 3285391)) (node (lf 56627600613411) (lf 1613893) (lf 69826572574767) (lf 128654940913716)) (node (lf 3288719399) (lf 14832738507) (lf 141304358887615) (lf 2080894))) (node (node (lf 10134659219) (lf 106115288719529) (lf 120960977551514) (lf 3522871)) (node (lf 10805813397) (lf 35738356244535) (lf 136904835670185) (lf 3449251)) (node (lf 1384489) (lf 56630687883331) (lf 17114718443) (lf 105565599039546)) (node (lf 11216124835161333678124) (lf 1827015) (lf 1157564759124345024) (lf 11216124835161333678124))) (node (node (lf 117110136316053) (lf 34638710399027) (lf 139103053717661) (lf 3227973)) (node (lf 106113677893785) (lf 140200686117047) (lf 129758144315562) (lf 3539327)) (node (lf 10994520702001000833058) (lf 128106595147973) (lf 9445818464106941382832) (lf 131954281152576)) (node (lf 3691405331) (lf 6107586627) (lf 3178761) (lf 3691405331))) (node (node (lf 88520954929289) (lf 35738222026805) (lf 876643) (lf 3375461)) (node (lf 29139809902627) (lf 141300197744801) (lf 139104396091627) (lf 117659019165736)) (node (lf 7315267629) (lf 15772262603) (lf 17249018041) (lf 136353669906516)) (node (lf 11437233557518980268054) (lf 5839052823) (lf 3227927) (lf 11437233557518980268054))))) (node (node (node (node (lf 548899) (lf 104465954168982) (lf 14430027926) (lf 3277089)) (node (lf 828746454143238280) (lf 68723570860077) (lf 7181459523) (lf 3359079)) (node (lf 3557105701) (lf 9445602263833815416992) (lf 139104396091597) (lf 136350717116456)) (node (lf 11611234469) (lf 15772377291) (lf 208915598770236) (lf 128657222615126))) (node (node (lf 1679533) (lf 66524816023605) (lf 52232909905995) (lf 3211569)) (node (lf 1946378261) (lf 139100906021037) (lf 1071984270166769830) (lf 3457393)) (node (lf 56628540203047) (lf 5704884293) (lf 13503521126143666995246) (lf 102266795671606)) (node (lf 7449468971) (lf 14832738501) (lf 141304359002353) (lf 139653412798566))) (node (node (lf 29138736029715) (lf 136901614297241) (lf 68725718605853) (lf 3178813)) (node (lf 2214846491) (lf 69823350956079) (lf 1925227) (lf 3375485)) (node (lf 10920724719606218129416) (lf 127008023060679) (lf 1657386792662171696) (lf 128655343566906)) (node (lf 132504104607913) (lf 184723389907016) (lf 3195139) (lf 132504104607913))) (node (node (lf 10256777031044749778962) (lf 11584834533905444192282) (lf 1826911) (lf 3195211)) (node (lf 2617548835) (lf 139650796044470) (lf 8389501035) (lf 119856968712216)) (node (lf 129205167038635) (lf 128106595131529) (lf 203416228479026) (lf 126457259802696)) (node (lf 33538661834789) (lf 6241820741) (lf 3260685) (lf 33538661834789)))) (node (node (node (lf 1597603) (lf 1515577) (lf 8120885333) (lf 3309861)) (node (lf 50029859676187) (lf 68723839311925) (lf 195720318304292) (lf 3359083)) (node (lf 99517145063587) (lf 5570601027) (lf 1135037413930401964) (lf 102266661453876)) (node (lf 12685025453) (lf 5436448837) (lf 16980484285) (lf 1785946))) (node (node (lf 1204243) (lf 66524816023593) (lf 12765570287405265141786) (lf 3391797)) (node (lf 4093878293) (lf 139101174472877) (lf 132506789404841) (lf 3424627)) (node (lf 127004935774371) (lf 117111747322053) (lf 140203907735787) (lf 1490998)) (node (lf 1450033) (lf 1712331) (lf 141304358904001) (lf 139653681234026))) (node (node (lf 46732801187861) (lf 106115288604825) (lf 12839492372788570325020) (lf 3350935)) (node (lf 6375596059) (lf 69823216705567) (lf 13355938164705535475754) (lf 3473789)) (node (lf 128105521160359) (lf 1646665) (lf 141303419347177) (lf 139650460008506)) (node (lf 131954281685160) (lf 5839167571) (lf 3293443) (lf 131954281685160))) (node (node (lf 118209782145171) (lf 105015911211163) (lf 69825364418591) (lf 3342673)) (node (lf 6644129827) (lf 11806208975238779568160) (lf 7584194637) (lf 139648178307096)) (node (lf 128655344107691) (lf 1044945627757707400) (lf 2072789) (lf 139651399532616)) (node (lf 11363464594523139899412) (lf 14832804037) (lf 3211535) (lf 11363464594523139899412)))) (node (node (node (lf 110512261243017) (lf 66524279136309) (lf 8120868937) (lf 3457321)) (node (lf 102814874558611) (lf 68723570810909) (lf 1612349146651181126) (lf 3178861)) (node (lf 98967590576290) (lf 13624713411) (lf 69826572574827) (lf 117659824472116)) (node (lf 15906349229) (lf 7315628109) (lf 210015244632158) (lf 1966192))) (node (node (lf 1812127763) (lf 101717107974313) (lf 122610245001371) (lf 3359031)) (node (lf 10537361557) (lf 9298010295745849426076) (lf 136905372803273) (lf 3375481)) (node (lf 126455112851618) (lf 116561924391109) (lf 17114734831) (lf 136351656640566)) (node (lf 62126769446953) (lf 1663175) (lf 141303956250817) (lf 138555109113976))) (node (node (lf 99516339626131) (lf 9150449853405433594024) (lf 139103053766861) (lf 3522881)) (node (lf 1318945) (lf 96114251527134608856825886) (lf 130857723322570) (lf 3408255)) (node (lf 8560118009301034123400) (lf 4899528713) (lf 9445818464107210014896) (lf 1572928)) (node (lf 3557187603) (lf 6107619411) (lf 3482023) (lf 3557187603))) (node (node (lf 3825410069) (lf 103366643761306) (lf 17114587355) (lf 3277149)) (node (lf 11476983971) (lf 106115691389105) (lf 8389501005) (lf 105564391079976)) (node (lf 4094009387) (lf 1486237360156401730) (lf 2039929) (lf 126458065109076)) (node (lf 1499191) (lf 1761367) (lf 3326223) (lf 1499191)))) (node (node (node (lf 630829) (lf 66524279136297) (lf 1794139) (lf 3244331)) (node (lf 102265051635858) (lf 106115557187741) (lf 128108608413863) (lf 3309935)) (node (lf 56628003282983) (lf 4899512387) (lf 69826438324327) (lf 131953475846196)) (node (lf 4228259887) (lf 15906480331) (lf 140754603065566) (lf 128658296356966))) (node (node (lf 10403094675) (lf 106115288719513) (lf 122060489179290) (lf 3359035)) (node (lf 12684894365) (lf 69823350956091) (lf 1117024664621465800) (lf 3473785)) (node (lf 26940786663461) (lf 1468220762355195970) (lf 17114718439) (lf 109963645616186)) (node (lf 11216124835161333661736) (lf 1958087) (lf 1157564758855909568) (lf 11216124835161333661736))) (node (node (lf 954862087519248530) (lf 34638576115755) (lf 1135028616763703500) (lf 3211591)) (node (lf 10805805208) (lf 140200551866551) (lf 130857655943338) (lf 92369177608216)) (node (lf 10994736874783114616866) (lf 110514274869385) (lf 9445818463007429755056) (lf 136352327729216)) (node (lf 3959840787) (lf 6107586579) (lf 3211529) (lf 3959840787))) (node (node (lf 101715631349911) (lf 68723839311931) (lf 811075) (lf 3391845)) (node (lf 2751766563) (lf 7121298999747529801888) (lf 132507057873101) (lf 1376296)) (node (lf 4094009381) (lf 129206375243971) (lf 16712016057) (lf 138552693194836)) (node (lf 11437260579666835849238) (lf 52232641470535) (lf 3162395) (lf 11437260579666835849238))))) (node (node (node (node (lf 141841429446674) (lf 101167352037526) (lf 122060220711062) (lf 3359011)) (node (lf 828750302635278472) (lf 68723570860061) (lf 7315677221) (lf 3408231)) (node (lf 3557138469) (lf 1597507) (lf 139104396091565) (lf 138549740404776)) (node (lf 12684992683) (lf 129207314768067) (lf 208915598639164) (lf 131955757547606))) (node (node (lf 13691617436) (lf 31339638497305) (lf 12765570287955625001034) (lf 3309873)) (node (lf 6241361947) (lf 139100906021021) (lf 130857387475110) (lf 3482023)) (node (lf 10846928735012546469922) (lf 11953868503918762827842) (lf 13503584177088541573166) (lf 105565330604086)) (node (lf 4228243495) (lf 15906480325) (lf 141304359002305) (lf 131957099724906))) (node (node (lf 46732801122323) (lf 106115288703129) (lf 68725718556749) (lf 3277117)) (node (lf 4228128799) (lf 69823350956063) (lf 59930565173291) (lf 3391869)) (node (lf 97318121824421) (lf 14430036163) (lf 1657386792527724592) (lf 131953878499386)) (node (lf 105564995944616) (lf 14027432137) (lf 3219847) (lf 105564995944616))) (node (node (lf 100615582834835) (lf 105016045559979) (lf 69825364451415) (lf 3178833)) (node (lf 2885984291) (lf 1581121) (lf 7315742797) (lf 1245208)) (node (lf 129205167022243) (lf 1044949476249747652) (lf 2072825) (lf 128656283091016)) (node (lf 11363464596172608782372) (lf 5704818709) (lf 3293453) (lf 11363464596172608782372)))) (node (node (node (lf 13020446866) (lf 35737953558581) (lf 5839167513) (lf 3227943)) (node (lf 50031738707987) (lf 68723839311917) (lf 195719646969892) (lf 3391851)) (node (lf 99517413531813) (lf 5033746499) (lf 1135039063399170220) (lf 105565196386356)) (node (lf 15906250925) (lf 6241787981) (lf 1153060608667254972) (lf 139652607492186))) (node (node (lf 1812111379) (lf 66524816023577) (lf 122610379350219) (lf 3424565)) (node (lf 6241361941) (lf 139101174472861) (lf 136904835915977) (lf 3473779)) (node (lf 127005875314855) (lf 112163609419970) (lf 16175194347) (lf 126456051843126)) (node (lf 62126769446959) (lf 1712327) (lf 141304224751857) (lf 136355548954736))) (node (node (lf 10182981046451145187346) (lf 136902151184553) (lf 121510733455565) (lf 3375425)) (node (lf 4228112407) (lf 69823216672815) (lf 13355929156955920744490) (lf 3539325)) (node (lf 6789194545579406164104) (lf 44535120453701) (lf 132507057856689) (lf 109964048269376)) (node (lf 3691421747) (lf 6107603027) (lf 3350935) (lf 3691421747))) (node (node (lf 117657945956498) (lf 104466222637226) (lf 1576312102422495262) (lf 3424597)) (node (lf 87650737709102135901454371) (lf 11806208975238511067168) (lf 7584194605) (lf 98967321215016)) (node (lf 128655344099490) (lf 1044949476249747592) (lf 2072757) (lf 117661971955796)) (node (lf 11363464596172608667668) (lf 121510330671253) (lf 3244303) (lf 11363464596172608667668)))) (node (node (node (lf 13423149193) (lf 35737953558569) (lf 5704851481) (lf 3522857)) (node (lf 120407060603027) (lf 95509714830349899919622172) (lf 1612349146651181094) (lf 3309933)) (node (lf 98967590600869) (lf 13624729795) (lf 69826572574823) (lf 1474612)) (node (lf 8707709976289488486564) (lf 14027432139) (lf 210015244632126) (lf 2031736))) (node (node (lf 5570224147) (lf 101717107974297) (lf 122060556427466) (lf 3408183)) (node (lf 12684861595) (lf 9298023808193998979228) (lf 136905372803241) (lf 3408249)) (node (lf 126456052383911) (lf 1630279) (lf 140203773485287) (lf 138550679928886)) (node (lf 11215908654132681343016) (lf 1827019) (lf 1157564759124410608) (lf 139654620758136))) (node (node (lf 99516339658901) (lf 9150449853405299277976) (lf 139103053766813) (lf 3547567)) (node (lf 35736342732825) (lf 106115691405495) (lf 130857723322538) (lf 3441023)) (node (lf 8560118009301034107016) (lf 5436416069) (lf 8892402629997261095088) (lf 126456722931776)) (node (lf 3959873587) (lf 5839151171) (lf 3547567) (lf 3959873587))) (node (node (lf 88520954929301) (lf 104466155389082) (lf 17114587351) (lf 3318163)) (node (lf 93469629776035) (lf 141300197744825) (lf 8389500973) (lf 109962437656616)) (node (lf 7315234859) (lf 1486246156249423938) (lf 25233924152) (lf 128657088397396)) (node (lf 11437260579666835947558) (lf 6376054855) (lf 3227925) (lf 11437260579666835947558)))) (node (node (node (lf 147339658756124) (lf 66524279136281) (lf 52233044189259) (lf 3260715)) (node (lf 119857237680274) (lf 139101174472891) (lf 130857454854342) (lf 3375473)) (node (lf 56628540153895) (lf 5704818755) (lf 61030076833839) (lf 136351522422836)) (node (lf 7449485359) (lf 14027432133) (lf 140754603065534) (lf 131956831289446))) (node (node (lf 10403111059) (lf 136902151184567) (lf 1810525) (lf 3391803)) (node (lf 14832378013) (lf 35738356211759) (lf 1117024664621465768) (lf 3539321)) (node (lf 31338833174565) (lf 13490512067) (lf 1144046262788374758) (lf 116560715481146)) (node (lf 106114751766697) (lf 1958111) (lf 1157563659344281792) (lf 106114751766697))) (node (node (lf 1237015) (lf 11584834534455804051498) (lf 1135028616763703452) (lf 3227975)) (node (lf 12886220956) (lf 105565935583414) (lf 1941613) (lf 100065759117336)) (node (lf 10994736881380318609451) (lf 128107132035271) (lf 811091) (lf 138551351017536)) (node (lf 92484965266054652776169490) (lf 1744981) (lf 3178765) (lf 92484965266054652776169490))) (node (node (lf 6789122479188201341064) (lf 33539064504365) (lf 811043) (lf 3424613)) (node (lf 3557072931) (lf 9445602264933595545776) (lf 132507057873069) (lf 126455112319016)) (node (lf 7315234853) (lf 129207314784459) (lf 140754200363192) (lf 139652204838996)) (node (lf 105015777091735) (lf 47834326425623) (lf 3244315) (lf 105015777091735))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dcc3ddc40d0f05 0x1c3a3dfc7970f7b 0x1c2a3e0c2150432 0x1f0e3e08727044a) (w 0x10463c184110ec5 0x1f16393822d0de1 0x10123e3c2250e4d 0xc5426a47c980d6)) (q (w 0x1aa436986b48f97 0x8643e6c5650aee 0x1f462e986ca8f9f 0x17b401547d38b06) (w 0x171436185ec8fab 0x4943ebc0070056 0xe0418c47d98246 0x1d8a3eec33f0fb7))) (q (q (w 0xd1420047df8646 0x1f8e14685848fc3 0xb242cb47e589d6 0x1fa614c82708fcf) (w 0xe143f5c475086d 0x140c28080268fdb 0x1fbe36986348a03 0x1b042ef47f18d6a)) (q (w 0x1c3f9c01f0b82 0x1fde1c384da8feb 0x125a2e0c5c1000d 0x171c2f047f98a26) (w 0x17b43fdc01f0bc3 0x6541ce80268bdb 0x14023fec4d709ba 0x115401347ff854e)))) (q (q (q (w 0x1c08387f29003 0x200e20087be8fe7 0x1bf23efc7df0ee5 0x17543404805820a) (w 0x10e2403c48b0d03 0x1a9c34548098136 0x1b9c02587168d17 0x203636486b69017)) (q (w 0x16942ce480f8cfa 0x10ea409c5351023 0x144c3c8439d873a 0x205e23d84d0902b) (w 0x1a3240cc5a90b39 0x132c362881b8da6 0x207623d84e50fc6 0x207e23d84e50995))) (q (q (w 0x208623d84e10999 0x1a411c16709b9 0x171e2e385c508fa 0x1232412c3cf0ac9) (w 0xc8c247482788f2 0x20ae36986849053 0x20b60e8828303cd 0x187e300869b0c3d)) (q (w 0x197a406c80d0c59 0x19f4247465f8d66 0x20c61a28404905f 0x97c31ec5d90c79) (w 0x183e359860e9067 0x19f441ac479091d 0x102241bc6b70ba2 0x20ac35a483988e6))))) (q (q (q (q (w 0x20f636986d09077 0x18c241fc5970d6a 0x174441746318d02 0x1b2431681ea905f) (w 0xab401348418d6e 0x18ce2eb86329087 0x18aa422c2330409 0x1b2436348478fde)) (q (w 0x10f2425c6b71093 0x1aa2426c471070a 0x213e2b2862b0da6 0x161a2eac5d50c29) (w 0x13ac413461584fa 0x174c35c857690a3 0x215635a857690a7 0x165c42bc6d10bb2))) (q (q (w 0x17f636085fc90b3 0x1ae242dc8570b31 0x1b4c327485d8ba6 0x145c41f46358c6a) (w 0x141c013483f8aee 0x217e364867c8a0f 0x18b2430c8570b29 0x21042bb48638d92)) (q (w 0x219632282969083 0x127a433c3370929 0x14f42ce4869868a 0x184e42f861290d7) (w 0x9c2436c65105e1 0x4bc250486f85ba 0x21ce16b820490e3 0x21d623c8517092d)))) (q (q (q (w 0x125243bc4790931 0x21ee28b887988f2 0x211243ec7d10c5d 0x1414283484585b6) (w 0x141e43e85868a0b 0x19ea43fc28d03de 0x220e2cc8881907a 0x21da30bc5d70c2d)) (q (w 0x215642a85d90d0a 0x17d2442c28304c1 0x19e42e7c02b0b9e 0x221e27585848beb) (w 0xce424a488984fa 0x1922446c4811117 0xb4c324c5f10d36 0x20ac33d488f8056))) (q (q (w 0x224e16185989123 0x1b1240cc52d1031 0x225e2c18895907a 0x174444cc6b70aed) (w 0x227616185969137 0x18b244fc119094d 0x14cc24f462d9136 0x101e1a084069137)) (q (w 0x15da450c3410809 0x12ac25048a38d7a 0x229e1a1849e914b 0x156a454c2db0b41) (w 0x1592455c5350792 0x1a3435484cb084a 0x10962c486c50bb2 0xcca346c4571001)))))) (q (q (q (q (q (w 0xd2c44d4801874a 0x22b611d82029137 0x552421c2af1085 0x8415848af825e) (w 0xe6419942b18566 0x1b0433142b3862a 0x17cc33b869c8cc7 0x19fa292c02b0a4a)) (q (w 0xc8c458c48b0fa6 0x22d602581e89167 0x160a45bc28d0b0d 0x170c2e048b989ca) (w 0x122a2e1c1d50b83 0x1f4c35c48bb8646 0x177e2ef801e8d73 0x8940e8827b03cd))) (q (q (w 0x22f613d82ec8fa7 0x1f8a44ec51d1139 0x73c0fc48bf89ca 0x17b62f6802a9183) (w 0x122a2e2c6c30b89 0x231623d88c389c2 0x122a463c4e50b09 0x232623d84e7064a)) (q (w 0x7e2465c11f0931 0xf5c2e048cd8576 0x234628e8496919f 0x15123e8c7d10cfd) (w 0x1f4446348d3827a 0x235e28e849491ab 0x195246cc67b0919 0x11ec24645d78bae)))) (q (q (q (w 0x174433e848c8cab 0x4c4253467d8d6e 0x2376288859c91b7 0x151246fc5150b29) (w 0x4140f548e1836a 0x239608281ee91c7 0x1aa62ec86a90ac9 0x125a473c27b04c1)) (q (w 0x21a474c4790246 0xf9c24748eb80d6 0x18c441448ed83d6 0x1a22414c10503ce) (w 0x23c636b88ef8d76 0x7aa31cc6bb0c71 0x137c24548f38096 0x174c36b859491eb))) (q (q (w 0x41441345d38d12 0x23de0e781e68d13 0x23e628984810929 0x79a47dc345097d) (w 0x214c36548fd820a 0x15da47fc58710a7 0x22542ca49018d72 0x241644a85869207)) (q (w 0x1b44483c6d30d3d 0x242641586c48da3 0x1ae62bb84eb0d71 0x17462e886c70b05) (w 0x1a142ec86c50b05 0x242e11285768bb3 0x79a486c2830b0d 0x17c0fc45078a0e))))) (q (q (q (q (w 0x244642988b6921f 0x22a2489c4e30b05 0x17bc01549158b4e 0x245e27086548bdf) (w 0x165a43cc33910f1 0x1a9c3524919857a 0x246e15c82028d4b 0x100a48ec51109a9)) (q (w 0xcdc200490f921e 0x248628884d6923f 0x22ee23c84eb1175 0x18ea491c4eb0a85) (w 0x18e40fc463b8cae 0x176443d49258d96 0x83c49245d989d6 0x249616181cf116e))) (q (q (w 0x19fa493c2df0b45 0x1744350467f8d76 0x1aec33745d18a86 0x24a60da85468cdf) (w 0x21c044803b00e1 0x24b60e881e69257 0x1674497c2d90b7d 0x224424549318b46)) (q (w 0x18c40f34891892a 0x201e40386ae8c63 0x50a2f5c6c10bd5 0x11ec3ce46138c26) (w 0x18c4344493388f2 0x201c4124631820a 0x73c39248078646 0x1aac2b2482583a2)))) (q (q (q (w 0x24d615d81f68d57 0x24de3a2827d0eb1 0x116622d8459004d 0xbaa22dc80d03cd) (w 0x1e6c3a081b5057a 0x1c9a49cc6fd0f2a 0x24ee3f38597057a 0x24f60eb82c904c1)) (q (w 0xc9a49fc12f0405 0x2506246849108fa 0x142628480250a15 0x9dc13780b70ff9) (w 0x161442486a08a17 0x11e424b47fd8a8a 0x25161ea87709287 0x15fa4a3c3830631))) (q (q (w 0x241c34249498976 0x1ff627587fc8d0b 0x241e18d83c306d1 0x168a4a5c0b301b9) (w 0x1194200494d88e6 0x9ba4a7c3370b2a 0x14742ca495182ce 0xac32482d492a7)) (q (w 0xec420042d58a32 0x25560c2826e8c93 0x4524abc0f504dd 0x2d402e495981e6) (w 0x12ec3df495b807a 0x1966361865892bb 0x257e0ce819b03ed 0x189232dc6b30cb5))))))) (q (q (q (q (q (q (w 0x6dc2f0c01f0bc2 0x17162e2800692c3 0x16124b1c4b70afd 0x1b1c443496589c6) (w 0x19dc2f346c78d92 0x2bc0f445e7803e 0x12414a81e892cf 0x6ac0d481f68093)) (q (w 0x25ae14a858692d3 0xaa4b6c18902d5 0x2bc2c345eb8bd6 0x25c60b2826e92df) (w 0x25ce27e84ff004d 0x18ba347c6c90d1d 0x25d60f3862f8d76 0x2224bbc4d30875))) (q (q (w 0x1a9c3494979802a 0xe1429c84d48d27 0xd3e1a785428d4f 0x165a4bdc0db0609) (w 0xd2c25346d18da2 0x25fe1e3836892fb 0xada4c0c385086d 0x260e0608463004a)) (q (w 0x12324c2c1830395 0x261e2b081d90212 0x25224acc18512b1 0x144c446498984a6) (w 0x224623c8890911b 0x201a16ac51705a9 0x1724003480788f6 0x172e2e580068b93)))) (q (q (q (w 0x7a003c5cd000d 0x178c00f45cd8bca 0x7e2f4801e8bc7 0xaa2f2c5f10055) (w 0x181c077402b8be6 0x77e31481de81df 0x15922f4c6af0ac9 0x1ac42b245f18d5a)) (q (w 0x17ce32b86428acb 0x3ba303c6d30ce1 0x1b2431f40ef8da6 0x18fe36486728c53) (w 0x17c2321c6c90d55 0x1b0430c45f18d76 0x186e361861a8c33 0x77a32bc6c30cc9))) (q (q (w 0x1acc2fb41df8d86 0x17ee35985fa8bef 0x1722305c6b30c15 0x1a6c2e545c98d66) (w 0x173634d85cc8b97 0x1a2f2c69b0bc9 0x19dc01540078cee 0x7e326801e8057)) (q (w 0x209a326c1cf130d 0x18d417546658206 0x13540c484dc8c6b 0x19ce1c383188ce3) (w 0x19de0e8822111f9 0x143a34dc1051059 0x7ea355c4d50ce2 0x190c24c83ff87fe))))) (q (q (q (q (w 0x272356c479023e 0x21f42c246af8046 0xa0c275869b0d63 0x1aee0c184d68d67) (w 0x812360c1c9031e 0x104c37346c380da 0x20543c944138f06 0x1b4e20987968d93)) (q (w 0x1b9a40ac32d06d1 0x106e3cb87630836 0x1e9a416c2c90b31 0x122a47ec4eb09ca) (w 0x1394245498788f6 0x1eb24c6c9331317 0x237c398498f930e 0x1eb24c8c82d0e66))) (q (q (w 0x263e4c7899389ca 0x265615e82c90e4d 0xc62468c48111a1 0x127a4cbc3bb076e) (w 0x19c40b449998956 0x13524cdc3b709ba 0x440a2499d92e6 0x139439840118462)) (q (w 0x87c10e86dc933f 0x1bc411886de843f 0x144c266421f843e 0x142e0b3850a8dbf) (w 0x26861d883bb06dd 0x1e0a4d1c1d703ed 0x26963cd878d08ce 0x1bc233bc27b0ced)))) (q (q (q (w 0x1c2a4d3c6ef042a 0x269e4d3821d0452 0x8a438749a98aee 0x89437749ab8dea) (w 0x1f5a4d5c9ab045a 0x12c47149ad88fe 0x26b623e89ac91c7 0x1e624d7c6430da9)) (q (w 0x17ec2f749b18ace 0x26ce4d887be8bf7 0x178a4dac1d10c85 0x18740ae45f78bee) (w 0x172c2fc461d8b92 0x8a42bb49b7809e 0xb3416585ec9373 0x26f62b687989377))) (q (q (w 0x1b542ca49b39366 0x270616481f8937f 0x270e3b9840b0ec5 0x23424e2c6630bbd) (w 0x4040f349c7823e 0x1ac10249c984fe 0x47408d87d69397 0x273e0358402939b)) (q (w 0x15da418c06b1061 0x7c34c49d19356 0x8b442d469989f2 0xf742e4485b857a) (w 0x119402f840287bb 0xf441e985c093a7 0x211e423867693ab 0x7ac2af83e3091d)))))) (q (q (q (q (q (w 0x27260e889c887c7 0x145c3ca49d78452 0x14ac24f49d98f22 0x27761a284ab13b7) (w 0x105427687630f2a 0x17042ef83250922 0x13402387910f26 0x11f423f847908f6)) (q (w 0x218c32189d703d6 0x4142bb86b710be 0x277e11483cf03a2 0x1bf43c689b10f2e) (w 0x1c5c4de89b30ee6 0x278608284909367 0x18b6082862d1259 0x151a4f1c4e70999))) (q (q (w 0x4640a049e5835a 0x27a64e7841a93cf 0x744140804d03d1 0x27b60b184d693d7) (w 0x187e049861f02b9 0x1924f7c5170ead 0x1960fc89690bf6 0x9922fdc85d0c81)) (q (w 0x18042f78093034a 0x5022e5c5cb0b92 0x10e20d4c19f0352 0x11c420449f18116) (w 0x1aa446c49f38696 0x1d8415d873891b3 0x27de1e6878a93eb 0x27e603584710805)))) (q (q (q (w 0x1b540fc89d30b31 0x3d40b449d38c6e 0xf441e985c493f7 0x82403587be87a3) (w 0xbfc0d681410232 0xae4164872d047a 0x14543c949fd87be 0x21543c849ff8f2a)) (q (w 0x81c19b811913e6 0x27ce11e806b0812 0x1aa423f847d0b95 0x7e22e5c3cd08da) (w 0x27cc396806501a2 0x165c23285cb0f06 0x12c37389fd0b32 0x1fbc41e81eb008e))) (q (q (w 0x1ad443186290baa 0xa042bb86b70d7a 0x1e5c114862d04f2 0x159c08281d1083a) (w 0x27ce31687968b97 0x19e406c840f08dd 0x28c2f585cf0c06 0x166417680cd034a)) (q (w 0x1944130825f0b2e 0x18ac431863d107a 0x88413d82bd03a2 0x180e28e87928147) (w 0x1d54051c0a30ced 0x1e6c37e841d0b96 0x172c2b687728b97 0x171a2e5c9b30f32))))) (q (q (q (q (w 0xd1425345c788fe 0x26ce25588688cf3 0x27f638d85150e39 0x280638e85170e31) (w 0x98a2e5c5cb0e2d 0x1864242809302ba 0x178c2e486a90bfa 0x3ec02383e10bbe)) (q (w 0x24b44f581e9072a 0x18a4486858513ae 0x1adc35a884910c6 0x15dc11481d10506) (w 0xb3420e87970452 0x1a6a242c6fd0596 0x24343658a038c5e 0x1e4423c8828940b))) (q (q (w 0x1e5425a84a90ec6 0x744141857f0d66 0x20a63aa823f0dfa 0x21d4503c68b0bd1) (w 0x1e543c8811908f2 0x15fc25a84af0406 0x27e43c183cd1386 0x8fc41482270dce)) (q (w 0x121437e872d0eaa 0x172c15c82c9057a 0x24a242c3df03a2 0x7444f581e9008e) (w 0x2826264815c9053 0x1e5c505c2290c59 0x982506c6fd0506 0x1b14317863d1052)))) (q (q (q (w 0x18aa507c1d10d96 0x177c4e481771066 0x24342c284470892 0x17942f58601141e) (w 0x177a419c1d10506 0x98422388290bfa 0x18a44f589c9121a 0x1b5c36a862f1092)) (q (w 0x20a602381ec8bfb 0x57400c81010126 0x98412f80ed0992 0x1b1431785f10c7a) (w 0x177a264c1d10d96 0x1614223844909ee 0x180431084c9121a 0x165c2f2802b0bd6))) (q (q (w 0x18840ae44c98506 0x131c07681770bce 0x161412f84470892 0x17c44248629121a) (w 0x1324507c6d70daa 0x1b9c4fc8783079a 0x20cc10882270e5a 0x1bf420e81d10506)) (q (w 0x284650186408993 0x74414181a504be 0x284c2fe85969427 0x154a2fec1d10506) (w 0x1b3c2c284df075e 0x97c254849f0be6 0x148c0d287950f22 0x74414185110a36)))))))) (q (q (q (q (q (q (q (w 0x285e1dc84da942b 0x5643c98a1989ae 0x161412f84df098e 0x1b542f888490c52) (w 0xf3450a85970dae 0x1cb437389f90f06 0x13242fe8211044e 0x1bf420e81d10506)) (q (w 0x284413044c9941a 0x17f60e88283019a 0x17f42cc8a030dad 0x11b450785988bfb) (w 0x1b9c4fc8783079a 0x17f410882270e5a 0x121437e84c90052 0x1e6c0e885cb0506))) (q (q (w 0xbc3008092890b 0x7444e481e90b9a 0x17f6254857e8993 0x7b2263c4c702b9) (w 0x17dc02749f98202 0x280e42489d28bef 0x19d2316c2830c59 0x112e22586758b9a)) (q (w 0x18b4506c5690f2d 0x8a4506462d8ee6 0x172c37e87730c5a 0x22542cc4485890a) (w 0x27ce14189f28c5b 0x1dca502c4411409 0x1e344f98a050ad2 0x27ce37e84850b96)))) (q (q (q (w 0x281623289cf1349 0x181c214808f1359 0x243436586c50be2 0x28143b98441079e) (w 0x1cb43cb86e70ad2 0x172c16682cb0f1a 0x8a4108848503a2 0x2432047c9f3044e)) (q (w 0x1dcc2cc8441112a 0x1e5c3738569140a 0x89c047878d0e5a 0x12142e582110452) (w 0x23e3cd86fd13e6 0x12163ea84f50ff5 0x16122e5c465139d 0x27ce14289ad89ee))) (q (q (w 0x2702047c08f0e2d 0x13dc33249c183ae 0xb3416587d4940b 0x283e07d81ea941b) (w 0x1fea508c61b02b9 0xa044b34a15872a 0x259e05186fc8503 0x1e5428b87e10f21)) (q (w 0x1f9c4b387550b66 0x10543b189cf0e5a 0x11943b9841d0f76 0x277c4d249678dce) (w 0x1bf404789670f1a 0x259e3b984190ee6 0x1b9c11e89cb0f75 0x1adc43188e30e5a))))) (q (q (q (q (w 0xae415e87550aee 0x8a44b3882d0b32 0x1e6437e87970ee6 0x74414048e383a2) (w 0x17962f286048503 0x1e5a302c9bd11c5 0x1b5c42e86fd1372 0x282c37e46058c0a)) (q (w 0x18163cb86050506 0x238e189835b065d 0x1812375c9cf0dd5 0x9fc4fc49678ad2) (w 0x27421d427f83a2 0x277e15e85989373 0x572443c283110d 0x9fe000802f04fe))) (q (q (w 0x22d243ec87d03d1 0x1b1c36a48b5844e 0x1f5428a8a108d8f 0x165c07d80cd034a) (w 0x24b4130825f0b32 0x18bc314883d1392 0x24e432986510c9e 0x1e5415e827b0442)) (q (w 0x9642d885af0eaa 0x26ea0d2c6fd03a2 0x1614223844909e6 0xa0c31986cf121a) (w 0x41441485c68b5f 0x16c63b983cd0be2 0x28342d889cb0f05 0x22d437388870d96)))) (q (q (q (w 0xa0c37e81d10b5e 0xae404781a50f32 0x1dcc30282c90e5a 0xb24396823f12ce) (w 0x18140d285bb0f2a 0x1b1c2cc45af811e 0x18bc0f445b18506 0x9fc2e3848c8c9f)) (q (w 0x1f5430d810509d6 0x97c2cb851b0a2a 0x18bc31e883d04c2 0x221c36586c50cfe) (w 0x1cb44e7878308da 0x1acc11382110dce 0xa0c0e885b108ca 0x3b607684c684ff))) (q (q (w 0x243406684411065 0x18cc31e86cf04c2 0x74411388b50c56 0x16bc13f42278506) (w 0x6943cc86fd0f2a 0x132213fc08f0c0a 0xbb42208447018a 0x175c4f5890d04c2)) (q (w 0x1b6c31788490c52 0xa0c0e886d70daa 0x110405144c78442 0x179406c40a3921a) (w 0x27ac13082ed019a 0x1b3c317863d0bae 0x89c05186cb0d8a 0x131c2cc85971426)))))) (q (q (q (q (q (w 0xaf411085690ee6 0xa0c13f85b50eaa 0x181437e81a50f32 0x1e6c047c1d1011e) (w 0xc541cc832e8147 0x120c08d849681b3 0x13ac4698826834b 0x13cc2c2422790ea)) (q (w 0x178a142c28504ff 0xa1c2c344c78cb6 0x28e05187168993 0x1d42279c40d0ea1) (w 0x10343bc45af882a 0x179624086428b63 0x5140a1819b0375 0x14542cb41438026))) (q (q (w 0x1b1e19188c48c0b 0xb2c414c51b0b2d 0x20ce34085e88597 0x237a45ac40d0df1) (w 0x1e72469c8c51102 0x24e62ca88df0a2e 0x11ba48bc105122d 0xf3437c446f8bea)) (q (w 0x259e2f986ce8beb 0x27263628607084d 0x27e622184451375 0x5ce073817302b9) (w 0x1712406c80d03d1 0x14ac2504a0d87ae 0x1fe624087f89423 0x1512509c0d30fa9)))) (q (q (q (w 0x69c0ce88750d0a 0x284a50dc51709d6 0x2c450d8a1d8ff6 0x16142cb817d0642) (w 0x20f4413848b0b06 0x1a8434f867f1092 0x145c23c84eb0d46 0xc841a985428643)) (q (w 0x122a190c51709d6 0x1b6433f86a5069e 0x13ac19085950dae 0x422190c51708f2) (w 0x189430681b70fc6 0x66c05887fb0bce 0x15140be80e50722 0x21d411385830b0a))) (q (q (w 0x212435288270916 0x1b5436c867f11de 0x145c23c84eb0dae 0x89e1c683c481cb) (w 0x1b342c1838f0789 0x199c113848b0d02 0x11e427585430bd6 0xc842cb8a1b01a6)) (q (w 0x89e28b80e50b2a 0xc9a11cc2390405 0xd3e1c8865907ca 0xd3c32e83f70679) (w 0x212424585830612 0x89c35186a10cfe 0x165423c84eb0642 0xf12072c51701ca))))) (q (q (q (q (w 0x5f400f866d06ae 0x209c2c285430162 0xe4442f88490d46 0x22442ec868711de) (w 0x11e428b80e5092a 0x74c321401f89d6 0xa4c4d640e588fe 0x165c08c891a844f)) (q (w 0xd3e07f87f28643 0xd4e23f81d30be1 0x10f4060839b004d 0x20cc24543578872) (w 0x17661c48326871b 0x79a306c2dd04dd 0x18bc24686678ac2 0x20cc48b466d8cfe))) (q (q (w 0x217c350469f88f6 0x41433646a391c2 0x56a3f9c28d0442 0xb52419c1a101d2) (w 0x125c0fd81f7019e 0x19ec146882b0fde 0x11e43448631023e 0x61c13b42d5839e)) (q (w 0x1a1c24b491b84e2 0x1b2c33f848a935b 0xcee19d87d69437 0x287e01180210a19) (w 0x10ea32ac1070ca9 0x1aa43624a21876e 0xc9418f87f49447 0xebc1b84a25809a)))) (q (q (q (w 0x37c0444a2786da 0x19b432982ea9453 0x7a2515c105036a 0x11fc2e046b18d62) (w 0x19f42bb4a2d88fa 0x25a42cb467d820a 0xc2c1ba4a2f859e 0xa5c2e686469463)) (q (w 0x9fe149827e8c8f 0x160a048c02f0121 0x13d44f082938722 0x28d606885989467) (w 0x129a168c2d103f2 0x12d42bf4a378266 0x47c4d64a398b6a 0x28ee2378598935b))) (q (q (w 0x22f610782bb1179 0x83c160806303f1 0x5ac13a4063839e 0xb0614682ea83f3) (w 0x1104233862d116d 0x7dc09e82c0947b 0x18bc31c85d703ce 0x73c10786d70db6)) (q (w 0x128209ec28d0586 0x11042c346db895a 0x76c1e98642947f 0x16b416d859e9483) (w 0x29160ea86429487 0x8f4523c06b10e5 0x168c2a485a0847b 0x292e10084089493))))))) (q (q (q (q (q (q (w 0x31e06380c90b31 0x32629d84750b45 0x10dc526c3bf09a9 0x294616385ec949f) (w 0x123a42ac33710a9 0x165a18ec31d08fa 0x11ac2cc4a538a3a 0x9ec0e8863094ab)) (q (w 0x6c4081814094af 0xa2408381ee94b3 0x296e25688708513 0x297627b828f0b09) (w 0x297e07f81d303d5 0x24fe11d82d7127d 0x40c07ec0fd0fe9 0x4740d484968207))) (q (q (w 0x5040bd87fa8feb 0x3f2530c9cd0faa 0x298207ec8270cca 0x11e408180fd0fea) (w 0xc9418f834e81fb 0xd3e146858a8207 0x8540e7845b0aed 0x162e05b809c88b7)) (q (w 0xb52332c4670b29 0x2e413942d58422 0x83c0fb4a618182 0x288421c4a63839e) (w 0x15dc40788c49443 0x299e243866694cb 0x1d7c3a589350e6d 0x31c0cf87d4926b)))) (q (q (q (w 0x199c2474a698b2e 0xf72535c67f0c5e 0x121c32143db87b6 0x13c414385de87bb) (w 0x20a2536c5830b0e 0xa8c0134829833a 0x59c26d4a6f8542 0x29ce09a820694e3)) (q (w 0x1c943a689c70e89 0xffe2b183fe94eb 0x155253bc4e10995 0x51c17e4a79838a) (w 0x9c407a80b30222 0x8cc0f9820304de 0x1fa20a3c02105ae 0x51e16b8147016a))) (q (q (w 0x7aa18bc31709a9 0x283a53dc48f0ac2 0x255c0994a0f83a6 0x29fe108863094fb) (w 0x1f92540c09b0875 0x22c2541c6810d9a 0x25bc0f74a8589d6 0x1394246496f852a)) (q (w 0x2a2604d8274950f 0x812407c80f091d 0xbaa0a6c20b029a 0xe1c21b4a8b82f6) (w 0x2a3e14782ea951b 0x165a548c27d0b09 0x7ba549c2c50a46 0xb3c2cb4a958096))))) (q (q (q (q (w 0x1fcc3654a978a36 0x7f254dc7e31533 0x11242c341fd8432 0x1fea54fc291153b) (w 0xbb2550c4450886 0x86442c4aa38156 0x1b4447048598586 0x13bc2ef46d18a2a)) (q (w 0x2a9e1168576954b 0x4c4554c11701ed 0x2ab616385989557 0x250a557c1790371) (w 0x2ac62918597034e 0x22b2452c5311149 0x1fbc4d148ad85b6 0x73c0fd4ab38c56))) (q (q (w 0x2ade0068332956b 0x6e255cc2d90b3d 0xbc617682f1033a 0x80a16ac4eb05a9) (w 0x1a044514abb8256 0x2af60b384d69147 0x442433c86706d1 0xb0c5314abf81e6)) (q (w 0x2b0e14185849583 0x2b16025821303d1 0x2b1e0358237040d 0x23da564c2dd0405) (w 0xb244d148f7841e 0x2b3602980409597 0x1aca567c03f00dd 0x5dc07646b38442)))) (q (q (q (w 0x5de18585d881db 0x235a2ecc537094d 0xefc4cd48d78902 0x295e1108a569337) (w 0x19f253bc47b14ed 0x1644047467d8452 0x2b462c880a2811f 0x22ca515c2211455)) (q (w 0x4ec05148b388f2 0x1174011845e95a7 0x117e274865488bb 0x23a32ac4c51319) (w 0x784569408f83c2 0x2b4e00a8154931b 0x18c256ac01502ad 0x1bec14684eb0442))) (q (q (w 0x23f2318c7530f0e 0xcca56bc4df09aa 0x2b661b6836f073e 0x100256dc84f0ced) (w 0x2b7e23b8add8682 0x11dc570c53b0b39 0x2ec00a808495c7 0x118a572c0df01c2)) (q (w 0x10f421b80b9074a 0xe842314ae78566 0xeb421e84370172 0x125448e876695d3) (w 0xd3c36588ef11f2 0x2a1248ec7110e9e 0x24743b984790646 0x1e543c884eb08f2)))))) (q (q (q (q (q (w 0x26c42b4856b123b 0xea41a085ab066e 0x10dc05c843f08c6 0x2bae2b48567087a) (w 0x2bb63b984410f19 0x2472577c4790915 0x15a457683370682 0x15ac4d885ab15d6)) (q (w 0x1c6445d8710923b 0x1be2578c71d0e26 0x4640a886f70646 0x1a2423c848b0932) (w 0x25644c28af10f22 0x14241de8adf09ba 0x1b2c33f88ef123a 0xcdc2b3856b0b06))) (q (q (w 0x2bb42bd85790b56 0x5462b489b115d6 0x2b5a2bdc3b50801 0x10042bd8151077a) (w 0xef42ce41519362 0x2b5e01f809c923b 0x2472575c02108c5 0x2720a8c40102a2)) (q (w 0x10f421b8af18172 0x2bd608286f295e7 0x1bcc3a182d50e49 0x288c2c142d58e8e) (w 0x233610788cc95ef 0x54257cc47302a1 0x75c38541518fc2 0xce44484afb8e1a)))) (q (q (q (w 0x262e23d898a95fb 0x277a57fc8491521 0x14744484b01912a 0x177c30c815a9607) (w 0x2c161dd849e8c33 0x207a583c56b0e2d 0x240c45c4b0986e6 0x224619188909207)) (q (w 0x2c2e48c88951521 0x15fa586c1590999 0x28c3864b0f85ea 0x2c4e20687149623) (w 0x167258ac159032d 0x3340484b178a6a 0x24aa048c42b084e 0x12e456940cd802a))) (q (q (w 0x24ae28e871a884f 0x9d2450c06b1141 0xd2c2004ad38132 0x341c1816a9633) (w 0x93c2da89629637 0x2c76478894292c7 0xba405685eb10c9 0x79c0f580cf02f2)) (q (w 0x7dc0fd87f50282 0x20ac3f786170c66 0x414247867b0d06 0x33e108811f08f2) (w 0x2b5a174c6131069 0x20e421b80b98172 0x1282309c3b9087a 0x135a251c4a3077a))))) (q (q (q (q (w 0x12bc1b346178a02 0x1cb408f87908c67 0x232c2b081fa8d07 0x1d6a41cc82b0fde) (w 0x22ca432c7b30586 0x11ec54348b389ca 0x74411287cc950f 0x114c2278026963f)) (q (w 0x23ae12088ea9643 0x79a252c3430949 0x2c8e08388270302 0x594592c099004d) (w 0x2ca61378271164f 0x9ba595c52f09a9 0x6045454b2d82c2 0x149629285969517))) (q (q (w 0x2cbe37d822d0ea5 0x2cc615382a5004d 0xa7614e829b004d 0xaf42bb85fb04bd) (w 0x1f545508a6c8bf7 0xa142cc846b0bd6 0x20f416586b71092 0x17ac5364b338d6a)) (q (w 0x2ccc166828513f2 0x1ad4424883d0596 0x174c46842858d6e 0xa944b842cb8a3a) (w 0x29a40558a148ba7 0xbb43f188b702f6 0x194c36586d70582 0xdfc013417b851a)))) (q (q (q (w 0xb0621c84370132 0xaa615582a9004d 0x168a155c5210bd5 0x11dc204497185ba) (w 0x28562df859c93f3 0x27c2534c53b0b45 0x29b630a8261087e 0x2cce098853d12f9)) (q (w 0x178a586cb0d04dd 0x1b4204460b8c16 0x2cde16b8270966b 0x129236dc5310db5) (w 0xd1c4fc44a58a7a 0x2ce6141896493f3 0x129a4b3c96704c1 0xd2c00789f90402))) (q (q (w 0x168a4fcc59b1666 0x27e64fc8b338a7a 0x21aa59dc34b1669 0x27e623b8b3b13f2) (w 0x1a8e48b84e10d45 0xdaa59dc06704ad 0x43c0f9436b8566 0x2cfe29b85a2967b)) (q (w 0x8945a0c8530fc9 0x2d1634786869687 0x250c41dc83b0aed 0x8c01282b4968f) (w 0x138423d838c856b 0x2d2e01f80709693 0x112a4cec37f1339 0xa9c013438f871e))))))))) (q (q (q (q (q (q (q (q (w 0x2d362b68332854f 0x1c7438d87c114c9 0x1d525a7c71f0e16 0x23f44248b518fc6) (w 0x10dc1dc859c96a7 0x2d32497c92f08ea 0x1b9a5a6c43706f2 0x1e0c3b98b55881e)) (q (w 0x2d66159843696af 0x24bc2b48b5b88ea 0x24be0068475169a 0x2d363c388c50f09) (w 0x1dfc3bb88d30ef1 0x1ee446987aa96bb 0x11c43df48d38f62 0x12425b0c43716bf))) (q (q (w 0xacc5b04b6391fa 0x2d9600f879096c3 0x10443d486050f6d 0x1e545b1867b107a) (w 0x181420887b48c0b 0x130c09680f701f2 0x1c40434605897a 0x4c40e682f505f2)) (q (w 0x73600480f7032e 0x166436b867f0921 0x1b4c0e680f90f36 0x23f423282b90966) (w 0x65c0a580f696c7 0x2d8c0a5c4bf0216 0x9c46982b90c0a 0x11c43028365065a)))) (q (q (q (w 0xc6c538843708ca 0x264136892f0572 0x2d8451082690ada 0x2d8e23d867c8c0b) (w 0x1e9c38187af0e3a 0x73407884a696cf 0xee40a584b30da6 0x264013840106ca)) (q (w 0x10d40068379065e 0x9b41348605076a 0x14fc1e0414b9442 0x24e43cd41cd94e2) (w 0x2d4c3ca86d50c0b 0x1eac16587a29273 0x159c58389390f72 0x3dc08c813705ae))) (q (q (w 0x15ac08b413788ca 0x29c421d826d026e 0xd6c25784bb039a 0xacc1988025073e) (w 0x52c497800d0666 0x1e7c19c8768826f 0x1c840e780ce839b 0x33e3d187070e6e)) (q (w 0x1e9c3c381cd1605 0x73647e87b30f3e 0x4de0a58569026d 0x1c244c9867d0e45) (w 0x16e42ac414b8f6e 0x52c3dc492f838e 0x2d8425a83308297 0x1b4a49cc137001a))))) (q (q (q (q (w 0x37c1f889938102 0x2416e807105b2 0xed419783650802 0x3423a87eb06f2) (w 0x15da3f5ca210132 0x203e49989a7101e 0x1ed452988810ca9 0x264a440c7a90f42)) (q (w 0x62c581c0f70402 0xb8c2dc80df0ab2 0x3e4407888096d3 0x2da416b81c3032e) (w 0x2b743cd857107e2 0xcbc2b682b90636 0x19f2407c027001a 0x12e44074b6b89ca))) (q (q (w 0xeb419783650956 0x10dc1bc83850772 0x1fac04c826d001a 0x4dc49c8a2104d2) (w 0xd941f88b68901f 0x344978025065e 0xbd42ac4b698ada 0x21436942f585ee)) (q (w 0x1e5c2b889a896db 0xb5c2cc86d710ba 0x26413682b916d2 0x1e6c1d883bf08ca) (w 0x203c09b87eb08e2 0x22025b4c9391442 0x2da425c84ad0822 0x11c41db8a710f36)))) (q (q (q (w 0xae418d87eb101e 0x4de49c856d026e 0x195438d81050e01 0x203e49987eb891e) (w 0x1b5c2cc4b698cfe 0x20e433d4b6996d2 0x195408f80610436 0x1e9439c86ed0672)) (q (w 0x1c243d687b90f16 0x15a409b40618eda 0x8c4dc41379272 0x3400483330566) (w 0xb6c50a421b826e 0x20e634186fc8ddb 0x24e63bc83cd0f0d 0x1724dcc481092d))) (q (q (w 0x2ee04280870176 0x1eaa50ac00d065d 0x1c44c94b6f918a 0x22124c9c00911b6) (w 0x217c407488583a2 0x45c58182de96e3 0x2c0e0b684b90b5a 0x1ec25b9c8fd0915)) (q (w 0x1b4a5b7cb7316de 0x16fc25f82f712f2 0x15a42ce89931606 0x28541b284010ae2) (w 0x8405a80b30ada 0xde41da83b9013a 0x11d43f684371442 0xde610d81370012)))))) (q (q (q (q (q (w 0xcbc011809d1441 0x264e09b800d0012 0x1d2a50ac4110f2d 0x2d404e4b038146) (w 0x2dd600f874696e7 0x2dde051874d0e86 0x12cc5554b799606 0x1bcc5b587449557)) (q (w 0x81a5bdc08f0e96 0x4ac11d897900de 0x2df63cd888116f6 0x2dfe49980090802) (w 0x24cc5bf847116f9 0x15c42b487171556 0x84059856d02da 0xae4510809d16e6))) (q (q (w 0x5b617282e10012 0x5b4555c385149d 0x86c1bc899306b6 0x1eda09bc31b026e) (w 0x16643cd416d9102 0xde64ec85968437 0x220605189a90e91 0x47c33d882b0ff1)) (q (w 0x1eb43d98739131e 0x264e38487b90f4a 0x1ec2134c2690875 0x2df647e87ab09c2) (w 0x2dbe36b867f16dd 0x3e44174b7f8b32 0x2e0610a8a64905f 0x263a42bc21910ad)))) (q (q (q (w 0x1c8c3d987611506 0xd6c18983309507 0xd841cf83349707 0xcd400586ae970b) (w 0x19dc38346af8662 0x19de3a587210ebe 0x1eba5c3c98f0f71 0x28c3a04b89803e)) (q (w 0x2e3647e85849717 0x2e3e3d588c30f61 0x2dfe4998b7f0f35 0x1eda5b9c03d16e5) (w 0x1eba5c8c78b081a 0x2d3420687a91186 0x2e442cc86d70cfe 0x15625a6c9331187))) (q (q (w 0xacc21d4b918b66 0x1e642b58b769727 0x2d7c25a84af0976 0x2d6c5c986af086e) (w 0xbcc2c74b958566 0x1d1a179c5b31722 0x157c2b087451692 0x230e15c88c30146)) (q (w 0x2d7446184b31699 0x15bc2b388c38572 0x119423883bf05e6 0xb845c986af086e) (w 0x2e1418d8b9516b6 0x1f043e342f38566 0x1cd4107875c8d5f 0x47c3fc46af8d5e))))) (q (q (q (q (w 0x1fc5b480608f8f 0xbd45a5895b019e 0x71c17c82d70ad6 0xefc23285790ab2) (w 0x9421d843708e2 0x12dc2548335002e 0x2e1415c831b096a 0x2d845ad82590566)) (q (w 0x26c007406185e6 0x166217ac43b00ff 0x1e645a98a830daa 0xc6c16b856b160e) (w 0x2d845ac84650572 0x12c451b42f996b6 0xbe41df8b7f12b7 0x2d840308b5908ca))) (q (q (w 0x4dc15c831b16b6 0x163a030c2f31706 0x44c0cb426984d2 0x9a42bc8b6085f3) (w 0x18615982f300c2 0x16b408982b1032d 0x1b4a089c5510972 0xb7c17b82fb0112)) (q (w 0x15a42ce81130dda 0x25c20080270ae2 0xcbc007816f06ca 0xe641dc8315076a) (w 0x28845b98137086e 0x29943a3409780c2 0x25a089c7450e92 0x14743d1409788ea)))) (q (q (q (w 0x1b4007416f8f56 0xac61a3800e84d3 0xbce201840100da 0xbce17984ab1429) (w 0x10dc5bd84b901b1 0x24cc0b685710e2e 0xae418d879b05e6 0x11c450a42f38ad2)) (q (w 0x2a0e25484ab146f 0x12e42b88b7b0e2d 0x24cc3cd816d0822 0xbcc54184710ad2) (w 0x18409b82b90636 0xbce04b82e5012e 0x1c7a495c92b0e31 0x1ea43da87af1672))) (q (q (w 0x28c0894a838e92 0x12cc2b880a28227 0x1d0421b80d91673 0x1e6c5b783789693) (w 0xc6c5a483799266 0x2ce43a04b498572 0x1c321bcc379142a 0x2ce60518af595ea)) (q (w 0xae418d856906f1 0x25c1798b4908e2 0x25e030856d00c2 0x2852179c315001d) (w 0x15a4238800f0656 0x288404d82f3086e 0x18404b8379826e 0x1d64529875680c3))))))) (q (q (q (q (q (q (w 0x2040ff8088812f 0x239e0e888e683ff 0x1e2e3b6840b0f15 0x1d2438f81d104c1) (w 0x1cb43e386fc9693 0x2d363ca87910f26 0x1dfa4fec9fd0e45 0x29d4379478b8f16)) (q (w 0x271c3834a758e86 0x2d4e3d587370f46 0x10da5acc3b71501 0x1e82179c80905e6) (w 0x1ede3db87b51712 0x4dc030899b1301 0x1841598a4e826f 0x293e10c857680c3))) (q (q (w 0x1c0c3ad813d0e39 0x21242c284eb0e66 0x2d64007413d8daa 0x1841bc813696b7) (w 0x2c578843c80c3 0xacc03081379002 0x2df449988b086f3 0x231646287929163)) (q (w 0x12d425788b10f31 0x10fc18d837916be 0xde603083a5066a 0x22c623985670f7d) (w 0x230a5aec1c31721 0xefc2388b5d0ade 0x22c4232868d05c2 0x2bc41bc843d0ace)))) (q (q (q (w 0x2e1440083350016 0x1841d2831b0566 0x4da1bcc06107da 0x9f438741378566) (w 0xfb409b48b18506 0x344cd413780c2 0x18409b83ed1002 0x10bc526413786f2)) (q (w 0x5941c284da86f3 0x230e4008060885f 0x1ada4cdc4730801 0xfb44614a4d96e2) (w 0x24744cd48c380c2 0x11c4200491d88e6 0x2d7623887e095e3 0x1efa5b4c4b9065d))) (q (q (w 0x2dbe461831315e2 0x1825b8c16509b5 0x10f25b7cb6f07da 0x136c3e5826d077e) (w 0x24cc50d4b7f862a 0xe941f68332970b 0x26406081f89713 0x159c2314b91804e)) (q (w 0x1841d28b910042 0x230c5bf800d16de 0x18603083ed026e 0x4de3cf851d0f4d) (w 0x4dc28b85150f39 0x161c45c8936826f 0x24de2398a149187 0x2dbe03084751491))))) (q (q (q (q (w 0x1c825bfc4511001 0xb240b64b91820a 0x1d7a0b6c7490e6a 0x1e4a5c9c74b057a) (w 0xe9421b4b9594a6 0x1c5a197c0d9065e 0x2dec3a44b978ae2 0x261a5bdc7170146)) (q (w 0x1d124cfc731133e 0x14743f3498b9316 0x1d2c3d187ab0e6e 0x1e6c2b88b7a9733) (w 0x52a5cecae71737 0x1f4445c4b9f96f6 0x2e1e3d687b9170e 0x12ac25c89331739))) (q (q (w 0x262a5cecb6f065e 0x2e642cc899f0592 0x1adc35a885f107a 0x1f04357870a9317) (w 0x262c10f85768f83 0x2e2a10fc79b02da 0x8cc5cf499f8ae2 0xefc09a892f0412)) (q (w 0x9404e8ad70012 0xccc159843b0046 0x24cc5cd89331002 0xf410680848413) (w 0x262c04e8ad70aee 0x1e6c011843b02da 0x87c40083330566 0x22020b6c31b08ca)))) (q (q (q (w 0x5b43cd898b0ae2 0xd8425584b90412 0x18418d8a3706ca 0x5b65ce846516de) (w 0x20ac3f783ff0931 0x10dc2b682b28413 0x5b42b68330843f 0x2b5c20287be86c3)) (q (w 0x20ae011843b07ff 0x10ec011835b07fd 0xffe2b683330566 0x5b60b68b7f06c2) (w 0x2bea1b0c2c90e51 0x1fb40b64825904a 0x262e4f6800e9103 0x15da440cb891101))) (q (q (w 0x26ac4304837906e 0x80c59d800e95f7 0xa0c1314b3b8416 0x1d0c114883696df) (w 0x1d243798af50e1a 0x2da42b884ab0146 0x13541bf82b301b2 0x14bc440816d0636)) (q (w 0xb0c392416d82da 0x2d943ca48378e76 0x2b0c38b48818f36 0x2d3e3578b4e96d3) (w 0x168c5ccc3b9086d 0xacc4154b9b88ea 0x1845cd899f0666 0xd6e0b684c306b6)))))) (q (q (q (q (q (w 0x1eaa5cecb891735 0x206c36684cb1586 0x4dc245867b0d02 0x2df43cd87170e82) (w 0xdcc15985711266 0xc6c19784370966 0x20aa5cfcb9d1712 0x2e2419982b31706)) (q (w 0x122c3e88ac29057 0x12cc49987410e2e 0x2df44158571146e 0x2e745cf846511a6) (w 0x1845c4835b0636 0x93406f435b82da 0x3da415c081010a 0x2e244c04b9d8216))) (q (q (w 0x5a426c4b8986b6 0x10ec04e8009077e 0xccc1598023004a 0x42c0a741699002) (w 0xefc1c284d4973f 0xd6e1ad8b891743 0x11cc5c4c56d0f7d 0x2e8e1ad8b7f043e)) (q (w 0x4cc102820d0225 0x241df84a70ade 0x12cc21d809d15ae 0xcc41598b830046) (w 0x5b4030831b0666 0x2e8c1ad8b7f043e 0x12f2089c35b0ada 0x2dfc0b6811307fe)))) (q (q (q (w 0x5a421b411386b6 0x3a0b4cb7f0566 0x15b40b4403b8076 0x15da089c11306b6) (w 0x75c3214169901a 0x426305810882db 0x1cea10fc0db0101 0x68c0ae435b851a)) (q (w 0x1d8a0aec26304c2 0x10e21ffc7911116 0x27bc3ad460b88ea 0x1d5448c8740901b) (w 0x27be46f87469117 0x1d324fbc9f70efd 0xfc00749f593ea 0x13ce2798752807f))) (q (q (w 0x26464c889ef0e89 0x1d3a4f7c4e30a89 0x1bea56bc73d057a 0xd6c38648b5916a) (w 0x22dc39d435b9162 0x2dfe2c388b10e1a 0x1e0a30acb010c29 0x1acc3aa49c39386)) (q (w 0x1e543cc86fd0e2e 0x1c4c2758a568d67 0x1aca580c6f90ea2 0x372359c7410ad6) (w 0x72417f830304a2 0x1acc2d5856b056a 0x8c01284b50976 0x18408983330662))))) (q (q (q (q (w 0xad616a870c81bb 0x376089856901b9 0xcc216ac5670225 0x2e8e2578b838ad2) (w 0x288206ec2d501b9 0x15ac08942d596e6 0x12d425d84af16f2 0x37606e81130662)) (q (w 0x37606e85690225 0x1e6c3cc8b650399 0x44c2b380dc839b 0x44e116886081bb) (w 0x17b2198c5150e65 0x14740894b659562 0x1ed438387a30ebe 0x235646a86548227))) (q (q (w 0x15c4400856b16c1 0x2e9e0b38276974b 0x1cba4b2c28d12c9 0x1cca397c7570586) (w 0x5ec3ad486590ca 0x1d825d4c5150b26 0x2ea65d487b312ca 0x1c1c3908b630f55)) (q (w 0x2e465c8870696c7 0x2db25d5c16101ed 0x9545ae83f100e2 0xa6c0c88bab0262) (w 0xcb4013816104de 0x26404d84c306ca 0xefc25341919442 0xcbc09683658776)))) (q (q (q (w 0x26c00781910966 0x2e940308b611442 0x41422d419181ba 0x1ea438d87010e62) (w 0x130e1ec8a0c87e3 0x6442558a37065d 0x1ee45d489b88323 0x28363d287230f5a)) (q (w 0x288639882c30eb1 0x4dc2cb872f1372 0x2124345883d141a 0x1adc35e86b510ba) (w 0x2c92397c7c10aee 0x283621b84390732 0x2c9606e8b5b05e5 0x2d763d488d50f69))) (q (q (w 0x2d86013832d0f7d 0x2ad25b6c0611735 0x2d3c4304b9b8fde 0x2e7408c812b0e5e) (w 0x12fc18d879b026e 0x9bc152829b0f6e 0x1652397ca0d02c2 0x20f44c787b7826e)) (q (w 0x263e36586c50cfe 0x584013832d16bd 0x2e3413c8b4f84de 0x119418d88d3131e) (w 0x263e2b68b5e91a7 0xedc21d809911a6 0x2c945d280610e5e 0x64425e8b6d01ba)))))))) (q (q (q (q (q (q (q (w 0x1e8428e881c8e5f 0x1c7c3d487b50eba 0x1fac5c8848e91a7 0x274435b885f1266) (w 0xa6c0a588d3173b 0xdcc0b0826f054a 0xcbc21b8a0d0972 0x24cc5d280610636)) (q (w 0x6445b680dd164a 0xcb42b9414b8e5e 0x10ec04c829b004e 0x2e745ae432f876e) (w 0x2d3c18d8279065e 0x64459280610982 0x52c1db843b0132 0x1ee20c8cba501ba))) (q (q (w 0x52a197c7ad11aa 0x1cbc0c884b9146e 0x6444c7814a8323 0x136a0c8c9810297) (w 0x2d6a397c43b04d6 0x1eb63978435174e 0x2e9a469c3991651 0x9c24c7ca71086a)) (q (w 0x3740c88435886a 0x6444c782f500c2 0x1eb403080dd0296 0x52c06e80610322) (w 0x254421a82f48297 0x10da0c8c06101ba 0x374030819111a6 0xbd625a8b828323)))) (q (q (q (w 0x15a415944358296 0x374397814b0567 0x20f430241918322 0x1e643ca87eb0cf6) (w 0x129c0e689330976 0x255c1dd83bf08e2 0x119418d82f516b6 0x2cb450642f588ea)) (q (w 0x1842b382f505e6 0x6440a580dd174a 0x21245c68b8e85e7 0x165436b86d50cfe) (w 0x10d4499832f026e 0x9e45d184650636 0x11d40a582f30322 0x10da0c8c14b0ace))) (q (q (w 0x52e0a581910566 0x6463ac88930e61 0xace1d883bf0ab1 0xbce10c821d0de9) (w 0x10543b142f58f8a 0x219221ac773065f 0x6462cc819111be 0x2d7c2acc32b146d)) (q (w 0x72418146058296 0xc5430284368607 0x1cbe2b486058296 0x12d439784711385) (w 0x278438047ad8c0a 0x261c38d47c5930e 0x234e33f87c58f8a 0x19fc5be89330915))))) (q (q (q (q (w 0x264c18d87b70dae 0xc4c006831b12b6 0x1ede46986ca8627 0x5ac1378279171a) (w 0x1e642578335004a 0x80c2b5813516fa 0x3418d8313047e 0x12ec25881cc91a7)) (q (w 0xefc23888d3039b 0x18439784650636 0x52c3d68aab0c0a 0x234e25d89c28e5f) (w 0x5a397c4750e5d 0x1bc09a8089095e 0x15ac102820300ba 0x3400583130afa))) (q (q (w 0x10ec04c856901be 0x119418a83bf08e2 0x17618d8471039a 0x1720e6c27904dd) (w 0x1eb4555860500c2 0x17623a872f0296 0x12bc09a823916ed 0x1e6400683131386)) (q (w 0x15a423888d30473 0x18140308465077e 0x1743d6814b1556 0x1cbe2b483348627) (w 0x234e305809d0046 0x1acc181c5ab0605 0x8405988d30976 0xc4c305809d0b16)))) (q (q (q (w 0x1814005806100ba 0x159c21b87ad0296 0x1760a583150c0a 0xccc218891b1641) (w 0x17403080dd074a 0x27623887bf0ab2 0x3762728a99118d 0x1cba0a5c3ed00b9)) (q (w 0x27402e83a5096a 0xc562b4809c8627 0xde40b58a610471 0x3425d8021077e) (w 0xc54199833508c6 0x17423283a500c2 0x2742b38313013a 0xc0c13886b28473))) (q (q (w 0x2fc06083350976 0xe9418a84630042 0x274189805d0862 0x1c4a030c23900c2) (w 0x1be43bb87510d46 0x2742b380608473 0x14b43e5406188e2 0x1c6c45b8758813b)) (q (w 0xc4e4ca89f48607 0xc563ae828d0e3d 0xcce0a5806115cd 0xe9403088e31005) (w 0xccc2b3814b00ba 0x26c0b082b080bb 0x5ec3d54061887a 0x294c0bd87a28297)))))) (q (q (q (q (q (w 0x25c2cb892b0296 0x274435a885d107a 0x9457540979356 0x74c08d80ee8297) (w 0xe1459540ef81f6 0x5863ee800e81f7 0xac648d835704e1 0x2c32199c15904dd)) (q (w 0xe6c231433584f2 0x9c421e8b210182 0x30604d88091236 0xd5e21f8373086d) (w 0x13521cdc8970b2d 0x10c61c38319077a 0x20222acc475162d 0xc64007458b96b2))) (q (q (w 0x182e59084388c0b 0xa7421d84d304e9 0xa0c0e8825e89a7 0x165c0ac89208d67) (w 0x1cbe32086d704be 0x1c5c3d6c2150e59 0xe145d08af28fbb 0x1e1a036c40300da)) (q (w 0x19c00745b18b62 0x225e34986d89007 0x1b72469c9e91429 0x10da471c22d045e) (w 0x248645c843f1612 0x24ae38c88bf0ead 0xa3408283e903dd 0x1c043bb83030fd6)))) (q (q (q (w 0xfa649987590e36 0x2dec46384e50669 0x1a3c04b82b91266 0x218c1f4892b0a3a) (w 0x274435b885f1092 0x212449043359356 0x248623283e98d1e 0x2124495851d15f6)) (q (w 0xfca4c3c9d10d6e 0x264e0f7898f8086 0xa34082843f0636 0x1c6c38083030fd6) (w 0x24cc19a89870eb2 0x218c424885f1356 0x205a181c9d10d6e 0x195c184883306ea))) (q (q (w 0x284c24784e70c36 0xb1422f867d066b 0x234446b8b9104b2 0x1c1c089816f0e42) (w 0x1e8c3d58b930ebe 0x217c347868b0606 0x25c4e886b70d7a 0x218204bc933083a)) (q (w 0x1adc4d3851d1242 0x41454341139352 0x217c08986ff0e32 0xcca089c9a90d6e) (w 0x2bd413c84cd05ae 0x28c54388c709ca 0x147442f88490d1e 0x1b544a788d68607))))) (q (q (q (q (w 0x147418183338d0e 0x44e08989330f7e 0xc0e37f8b6b0e31 0x44e3c989330226) (w 0x294c069898d111d 0x223e058844a89cf 0x1fac45c88c70722 0x248642f884908be)) (q (w 0x5da199c51d0665 0xe440be80b1098e 0x2a1c45c88c7103e 0x217c424868f0fd6) (w 0x1bec33e871482ef 0xccc46b859507ee 0x13940bb86870daa 0xf7c499834d0a3a))) (q (q (w 0xc9a0bbc9330606 0x165c50983090cb2 0x1af43458861092a 0xc0e2bb86b5107a) (w 0x130408981770f25 0x20f42734113812e 0x2d1c35a811d023e 0x1c84114857710c2)) (q (w 0x1e8c3d5870702de 0x25e04b82e70226 0x263433e81050669 0x49a089c45f034e) (w 0x177c308804d14be 0x17ac01582c31192 0x117c08986f50df2 0x20ca0b7c1a701a6)))) (q (q (q (w 0xdd426584d109d2 0x190c001c1df0006 0x232430d865707a2 0x284c4e381a5057a) (w 0x5bc377870f0e26 0x217c4d58933083a 0x235c35b868f10c6 0x294c0d3851d15f6)) (q (w 0x1a2c46886b5107a 0x25c2b689d10d7a 0x235c0898a5282df 0x217c347868b107a) (w 0x2d1c35b86bd0d6a 0x1474114857710c2 0xf440e786428227 0x1343258a5f05a6))) (q (q (w 0x287401587d513d6 0x232452980d3034e 0x217c431883d08be 0x23442bb86b70d6a) (w 0x1b7403588b482ef 0x8344d3822b040e 0x6940bb8860834b 0x1be428e88d10232)) (q (w 0x16542e586dc82ef 0x1b644d488b50832 0x1be40bb868b0d7a 0x1c5c28e841d0226) (w 0x24cc0b782e70ada 0xbb2089c791012e 0x17ac2f380c70516 0x2a2c27c86950d2e))))))) (q (q (q (q (q (q (w 0x2c8c0ea80fc82df 0x17ac34a84f90032 0xb1c0b740198452 0x1ad441e88630032) (w 0x17543fa86bf0bae 0x19f41c986bd0d16 0x1adc42f848f063e 0x6608282290aee)) (q (w 0x13450785c303d5 0x13e434a86970bce 0xa7c2c740fd8452 0x5c44eb868d0e8a) (w 0x643ac85b301fa 0x15b41c98777063e 0x1adc42f8863091e 0x41411484df0aee))) (q (q (w 0x1e7438d87010cfa 0x150404b85810226 0xe4418140979266 0x14743be86551172) (w 0x15dc35b884910be 0x195c30d800281fb 0x96c4638b928007 0xf44321800304b2)) (q (w 0x10743ea868f1092 0xc3c40b400383c2 0xb4c0ee825d139a 0xac1e8864b0c86) (w 0x46c08f811d1426 0xc17380d30d1e 0x47c08e851d1192 0x294c069885f0236)))) (q (q (q (w 0xff4188833c8007 0xc2b880fc8227 0x14745a3811d10c2 0x1af434588d70d6e) (w 0x15bc2bb86b5107a 0x1e243758b528007 0x235c09f83f7150e 0x3f6232823111a2)) (q (w 0x17a4187825d09a1 0x197c1698113067a 0x34c01585ef0c96 0xdd432b865c82df) (w 0x205c4f1830f067a 0x5be1fb816f0346 0x231c1c883e5111d 0x1e6432a8a051172))) (q (q (w 0x5de20e885f1092 0x19ec340881b02dd 0x1b5446b8a5301fa 0xd3420e81770d0e) (w 0x874116851d1266 0x19fc543879881fb 0x165416586d7027e 0xc2b780fd0a3a)) (q (w 0x2872001c933069a 0x294c0be83910162 0x195445c88c71562 0x2124345883d150e) (w 0x1adc35e86b510be 0xfdc20086fa81fb 0xfa434388d7066e 0x4fe232851d0e0e))))) (q (q (q (q (w 0x49c08980eb0c85 0xac2f786110cbe 0x294c44e82c501a6 0x1ad4345883d11ae) (w 0x15dc5a386b70d7a 0x15bc09f40d38a3a 0x2c44e28a308227 0x231c40f839102fa)) (q (w 0x19fc4818a870caa 0x1b5434788490dae 0x15bc383413f8b2a 0x14740018113027e) (w 0x1e4404b84c1083a 0xc9427a848a8007 0x46c19e8498812f 0x2a7c5284113800a))) (q (q (w 0x5be0c28abe8237 0x5de18d88f500b9 0x2a72001c0030f25 0x6c454741a3852a) (w 0x6c61bf83aa834b 0x17220eec91f0931 0x197408989d5148a 0x1fec2ef85e3063e)) (q (w 0x212408281a3091e 0x25c50286bd0d16 0x25e23c86b710be 0x217c27a829315dd) (w 0x2a8c2c341139092 0x175c35b88490522 0xe5424541df8d7e 0x2e4c5378b2884b7)))) (q (q (q (w 0x148c4a1425d8572 0x2b743c1411d823a 0xa4e3b98465081a 0x1cb414fc9cf0dcd) (w 0xa4e14984c08597 0x165c0ce81a70281 0x15bc38b419d8352 0x6a60b284d6834f)) (q (w 0x46e42481130235 0x97612e80190e41 0x20f426285990236 0x47423c86b70d6a) (w 0x46e17386bd0d16 0x972169cb2704dd 0x13142cc811b140a 0x1adc42f86b5107a))) (q (q (w 0x1fa208dc2e708f2 0x24ba12ec2a905a6 0x144401284fd0796 0x8b42a088610236) (w 0x13043b982e7154e 0x132208dc2930006 0x9743a089bb0892 0x44c50280970e2e)) (q (w 0xae435b885f1092 0x1e6435a883d0b32 0x1d542bb840d0006 0x13041a682930236) (w 0x25c011899c812f 0xa4c43085110006 0x46e23882ca812f 0x97610e82310f7e)))))) (q (q (q (q (q (w 0x25e37e8773012e 0xa9e59485d3054d 0x13142a08019034d 0x2e2a00cc4790b02) (w 0x1d54421856f1652 0xeaa169c5990572 0x13ec1bf83cb08aa 0x97612e8576861f)) (q (w 0x97435a883d05a5 0xa9a00cc30f0032 0x1cfc41e85990572 0x976553885b0d6a) (w 0x2dc4153c43304e9 0x28c346873f02ca 0x16cc421856f0b1e 0x13ec00c825d0ea2))) (q (q (w 0x1bf427d805d061e 0xa4c00184c1012e 0xa9c26c40198f22 0x2c8204bcb2102ca) (w 0x262c16041a98352 0x14440d48a8d1012 0xc00c84650b2e 0x20d408287168353)) (q (w 0x29bc3cc81130606 0x6a415c85931652 0xc00c83df069a 0x11e435b885f0982) (w 0x8b435e868b023a 0x6a615c8b28823b 0x28c581817b0e19 0x976116885d0ae2)))) (q (q (q (w 0x47412e85931115 0x25a08ec7550032 0x27b417c4097853a 0x25c16081c302ca) (w 0x25e14e84650ae2 0x25c28881a90b2d 0x6408e899f053a 0xae417f411d8006)) (q (w 0x14442a4854b0b2e 0x2c4204bc29d012e 0x8a43aa80970ae2 0x4745538577041a) (w 0x2e5a04bc0030032 0x1b5c42e85770452 0x274204bc019012e 0x25c37e411d8ae2))) (q (q (w 0x209c2b88b38812f 0x834182811c8353 0x6a434086bd0aee 0x182c05982c1016e) (w 0x15342a789731642 0x119404b84df09fe 0xeaa04bc0030032 0xdfc1e5832d089e)) (q (w 0x25c3c841a989fa 0x130400180190352 0x161c0b281cc812f 0x7ba0e6c43f1642) (w 0x1c5c2c38105015e 0x44c50287fb0522 0x1e64431884910be 0x1d542cc82c70faa))))) (q (q (q (q (w 0x1adc35a8523107a 0x15c44e889ab15f6 0xa74594425d8dfa 0xa4a153c7410527) (w 0xae415342d38352 0x97435a883d0b32 0x1c5a153c0a30352 0x15c415385770452)) (q (w 0x13040018019012e 0x166415c82d2854f 0x26a416b8b2885a7 0xa7416986d710ba) (w 0xa9c2b880a30de6 0x640d4809704ba 0x264a14ec4c10006 0xae43ab81cd051a))) (q (q (w 0x218c41e859905a6 0x15dc35b86b51092 0x1c643a181050452 0x1bfc3d185710146) (w 0xc00c805d053a 0x134a0e6c0970982 0x19f4379429d8132 0xa7412e42a78e1a)) (q (w 0x2c8426f8479054e 0x1d5a12ec5710146 0x1c643a18a9b053a 0x28c12e86ff0f46) (w 0x13fc4b98b210ae2 0x6a404b81cd09be 0x15b426080030032 0x2c8416040038032)))) (q (q (w 0x28143e88a5c8033 0x6a608c8202812f 0x2132001c0030f2d 0x43c0cb41cd8136) (w 0x97615081c102ca 0x10d214ec0990879 0x29c2150c0030972 0x6421a42a786fe)) (w 0xc25c80fb09fe 0x58c0cb42d388ca 0x234c3ee410b8216 0x1638aee))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,628948502250169395357303505023),(3,222655534088210),(8,89464975092337560468619289),(12,8670969634171584471212),(15,69827377897575),(21,27179466782),(29,106663500767381),(31,106663500800151),(36,93091900048575593386844185),(46,129758010237125),(48,549711574064342531236320092331),(49,11437373174605322559519),(50,51509836397075922584012077490392727570),(54,71335294326897293026345143),(63,986394983572717723),(71,92367500042293),(72,7018411948854286449054533474811925),(75,563006582632587305),(78,9408924974860211888323),(81,139650057699387),(92,121508518387863),(93,64079857652126527008161928),(96,9298158932676165722259),(99,210015244001311),(100,140203504918718),(102,64684947769262690423537817),(103,623991299749885082857206480954),(105,21103948869597883197385410227470794792),(108,13624737989),(110,4612167939325671415849),(114,229253677752355),(118,1342132618984276011),(119,124825391345871549815398435),(125,132506990764251),(126,113949744572978585444081759),(129,3136257270044453732370),(132,22971509232241996432949276),(133,71335294173751263377039523),(137,229256563843149),(141,120410952089624),(142,1693470570765942905),(155,1080992568865448047),(158,7768757147452601521989079912128572),(159,69517920663846333513973850),(161,413832544966538669154628069132443368849432),(163,7121289991998452179101),(165,138553297895597),(166,1049443179064270998),(168,9408961005855381840073),(174,6369414459848786694579663816376346),(176,986398832467394706),(177,13873068558196384628857),(180,4464382312605236477972),(182,1878054926186668087),(183,11476992165),(185,1342130966160039973),(187,1603409575146987618),(189,126941897095516477280682037),(200,945862965659067162234245341278),(206,115463336817676664395079716),(209,1711436583582212125),(210,96718677547956825762406441),(211,2072628),(212,104465954168871),(216,71335294317890093301997764),(230,1058466323385245843),(238,13208868674097728208934),(239,13909408017268712341533),(252,8633923006041897058458),(254,93696215424967663082061846),(255,7047480482860056608904),(260,1022569605905532881016069742630),(269,210023767326782),(271,7121150361716091158664),(275,208915598319661),(284,579420018538358008603005010004),(286,968380035307593881),(301,1603335349655412804),(302,72846488553432927601795241),(308,968380584794800279),(319,1711436585461260333),(320,11363613216609780801565),(322,13909417057456738754619),(324,11363487114170745593876),(329,8670956115125022998715),(334,999919527357014173),(335,122060220588056),(336,5152346130433387686767033265938553),(339,8707921669113622519971),(340,112163139592373),(341,1751970081485447198),(344,999919526551707802),(345,1153054011597512880),(346,594280738954618922648581677114),(352,8670969634721742938284),(357,122060219531288),(360,115463853326510728799469599),(361,345768095748185427997780801287222417367135),(362,120960977420437),(372,31132348864494847419252744),(376,6491123774564741343056225133461536),(377,864783495552507959),(378,864791195288543289),(393,9371810782839703068731),(394,9150449850652828827709),(395,1071986469458469059),(398,195717969240100),(400,14094141235259371274279),(407,13422764117),(408,8855256880339204530230),(413,31133049908326391303356434),(423,14020088505352482988085),(425,231452701007907),(427,122060488286283),(429,864793395117137981),(432,7822239212209657339963),(434,15503974566),(437,70125519893996081396629640),(444,1062978719642788059),(454,486442641329258546),(455,3431499767861364490268),(461,4686036005156035461182),(462,1067474072664383642),(493,218259165700130),(494,1878060973500547109),(497,881506398395621404264207106084),(500,15385584476995955048555),(504,74962034712087604405026876),(511,13208904694648879726679),(515,122060220735638),(520,14362935417),(521,14362542201),(525,16644636824),(530,20771418766623103065175181218470658098),(531,72845197051658138817970329),(535,1062978719374074029),(536,1062978719374147779),(538,14228717689),(549,3431499767861028945948),(556,139103053717676),(557,544968543952085028),(558,138553297944788),(559,195720250826797),(567,427891448395186206),(578,4612176936078491762716),(593,15571148966),(594,1148545463832092838),(609,216059874009122),(633,963886881375723584),(640,139104127639708),(642,139104396091548),(643,37782326334113491792052260),(644,138554573168874),(645,1071985916682657955),(658,945824577541351404649922805790),(684,140754603090139),(690,237501088940082),(701,14899929291),(709,120960977428627),(727,954868682239582272),(728,1080981572541161584),(736,213859441066002),(738,216058464321554),(739,26374594578),(740,218257487577106),(742,220457182003228),(743,27447902238),(744,4612194985665668808784),(746,3481897),(747,3547457),(748,1148547113099509926),(751,213310356422684),(752,167680623869980),(753,217708402933788),(754,1878059875398467634),(755,222656205258780),(756,233103042428978),(757,26105724958),(758,342298863400632348),(759,26575487006),(760,231453774987314),(761,3547451),(762,954855485818429480),(763,25390246315180194898550802),(765,314473342382876910356147879978),(766,1153058409979633848),(769,128651384184935),(770,909835989534654610),(771,3383643),(774,1148521271623344298),(775,3252519),(777,77077839544019371282710714),(778,4686035996358868475963),(779,1139541563380416668),(780,22971730602180279628218396),(781,3219755),(782,32038969397195177791340562),(783,17614096474918247351157474233877225490),(788,3416379),(790,209465488687166),(791,3449141),(792,4868308201247853055022547970990130),(793,9187518994583979081924),(794,11474167581912007639088),(796,3449143),(797,3547447),(798,3383611),(799,3416411),(801,229254751731762),(803,37479504601416623416770588),(804,14430118086),(806,107605171330660042675683368),(807,15532428756830967447572),(810,1603407919570575428),(811,3219787),(813,3252549),(817,3187019),(818,1720444884026613847),(819,11363640238757300838436),(822,15532644931812305838116),(823,3449173),(824,130857655943341),(825,1058466322244468931),(826,191869879681052),(827,93096586134132991183880316),(828,1071983719337238694),(830,544994935116832809),(831,3449189),(832,3481957),(833,126456051343399),(834,3023207),(836,1603340847884443689),(837,3481959),(838,139103053766828),(839,3416427),(841,3481963),(844,37480832969676653955743772),(845,11363757331797856657449),(847,4169446090902021226537),(849,4169459615445604016169),(850,3481969),(851,129758144553179),(852,227055728476210),(853,9298240007917838893258),(854,8458651263486426340319734364782633),(855,9150449851756030926901),(856,37782916629923850497703956),(857,11585118262331840045098),(860,563016481458847800),(861,1071986469458288813),(864,1080994768224657576),(865,968378385838825619),(867,1603343596932210761),(868,128658296414319),(872,38387564223372722646269993),(873,16644751512),(877,1148550411634155686),(879,109411956125732189210689578),(886,631425591512845717163849801911),(919,1039940968293618399921624801330),(965,1144031967324995710),(982,100063678767157),(987,14057472925446804701252),(989,14362288213),(990,14363033721),(991,16644751572),(992,9150449851756031451193),(993,864791196093849657),(994,13135135721761327120452),(995,13208377722364716572713),(996,118210789040281),(997,1071986469458452675),(998,544989436484976690),(999,4464553463685533065266),(1000,3121509),(1001,11363739320698083385380),(1002,26307051550),(1003,297262866455838738),(1004,3800326546998761340946),(1005,120409812402371),(1006,100067638714425),(1007,14228717637),(1008,127008492937417),(1009,1711436585125814325),(1010,1711436585461358645),(1011,1720444884026351671),(1012,869299194237984922),(1013,881484038617951225741583335492),(1014,140203504926939),(1015,3383607),(1016,3088695),(1017,15532721519394854182953),(1019,1062978719374139562),(1020,1612350796187099174),(1021,216059135492124),(1022,563012083210747952),(1023,1139541013624758459),(1024,121510263562434),(1025,873798943896707223),(1026,11274723365),(1027,3984978655114875707442),(1028,999920078253678739),(1029,98966247743509),(1030,8855473088856519991360),(1031,107603032057855374236033092),(1032,1148557009375576286),(1033,140204713058526),(1034,7859249836836194402440),(1036,1148554810352296158),(1037,3383659),(1038,4612181473215237333045),(1039,1630371791967707210),(1040,1630365194897940522),(1041,1071985917487964323),(1042,102266796671027),(1043,195720318345252),(1044,1720444884227596335),(1045,6235702142578405310600),(1046,1720444882952609847),(1047,229259248156740),(1048,1040449724912951449),(1050,195719982514212),(1051,7084387493899240202298),(1052,126456052383783),(1053,24093073464),(1054,3383679),(1055,4686017992406457630776),(1056,4464364296557258113044),(1058,1148524020133961878),(1059,1400655222199984169),(1060,3416445),(1061,3121529),(1062,129207314866330),(1063,169881123831858),(1064,1603350194404778020),(1065,25569468472),(1066,896282853212880934),(1067,210564597424183),(1068,572023680512041015),(1070,3449209),(1071,3416421),(1072,572023680512278584),(1073,3416373),(1074,9372026958920352137279),(1075,886427939687426135477235540066),(1076,1071984270166909129),(1077,140754603008222),(1078,15347983836291233349664),(1079,1148521271623344282),(1080,1071984270166646953),(1081,869297544769233046),(1082,1612358493171146790),(1083,196819494158374),(1084,1612349146651091017),(1085,1612358493171146822),(1086,14056689230934203318292),(1087,37782326356631489928790036),(1088,139654084739197),(1089,196271349153854),(1090,11585118262331840045082),(1091,1711436585461309493),(1092,1711436585461358651),(1093,1720480623255085166),(1094,13208377722364716834889),(1095,3431499767861029085228),(1096,4058770141606411051078),(1097,1720444882952658999),(1098,3137917),(1099,3137899),(1100,27918278712),(1101,132506722296023),(1103,130857387474983),(1104,118210990366873),(1105,23958855736),(1106,1148550411634417830),(1107,130857454854345),(1108,1153061707239137463),(1109,9445881516150991954096),(1110,1148524020133863590),(1111,70126220762173494508462216),(1112,864790092890742843),(1113,4612167960218540089417),(1115,1711436584052072501),(1116,208915598762076),(1117,13134644792563941941321),(1118,11806208973589176557600),(1119,1711436585058705461),(1120,11437260579666835972118),(1121,14020579443897663463516),(1122,195728774144068),(1123,208915598762044),(1124,195720251088973),(1125,13208332681418425950249),(1126,93694149362605961423241238),(1127,1751948089373245458),(1128,1612358492768493606),(1130,1035896640953155644),(1131,1612358492768493638),(1132,486442641329111076),(1133,1071983718196240547),(1134,140754602934383),(1135,1720444884228071518),(1136,13577312605488510672937),(1137,756688308402659385),(1138,11363464596172608708628),(1139,11584848046354197815322),(1140,1612349146650828835),(1141,7932924203346387214472),(1142,881506398875245757379910189092),(1143,3449191),(1144,3137895),(1145,93090424309049696622772249),(1147,11363487116369903132708),(1148,1612350796187099206),(1149,74962256302719313584382120),(1150,131957099831405),(1151,563016480049299512),(1152,563016481123303480),(1154,210564866080828),(1155,905332385880088645),(1156,3121511),(1157,206716306726965),(1158,1711436584052023349),(1159,93699942342810496584310834),(1160,4612231004564197146677),(1161,1711436585461702748),(1162,1148557008100139191),(1163,1603343596931948585),(1164,1720444884026400827),(1165,104466155413658),(1166,140754602909911),(1167,14899929159),(1168,567629872608401983879714807731429021745205),(1169,1657393389933281360),(1170,38388006873149807222235158),(1171,9408911456361862611126),(1172,13577312604387119996969),(1173,114856439230453770881949798),(1174,11363464597822077575204),(1176,77078319276470424458477755),(1177,15705358435),(1178,6288170956947120013103123057229862),(1179,1148554259388391624),(1180,1080981572541087827),(1181,14094177263506634424379),(1182,11585127268431583174682),(1183,1040437629345521833),(1184,107606351922296704683540516),(1185,196819964190758),(1186,981901272838471763),(1187,129205905424579),(1188,1153058407294894249),(1189,10805797016),(1190,1148548761561784510),(1192,1058450378654703779),(1193,1720444883825385566),(1194,855787295844180133),(1195,855787295844130979),(1196,12080996517),(1197,75264413970655471931408546),(1198,1049456375150223529),(1199,11437233557518980358191),(1200,22971951976621062603735068),(1201,136905372475561),(1202,14020088508102268690485),(1203,14056698240332883968026),(1204,11437481256048577101871),(1205,1711436584051974173),(1206,130307832766626),(1207,114859316620719919984836637),(1208,1148548761762881719),(1209,132507057873052),(1210,15532428756830967447588),(1211,8744815157811736830106),(1212,7416419872882147139732),(1213,77378373745326615895974041),(1214,130857387614374),(1215,923348437818704008),(1216,129207516233947),(1217,9298154425228381888692),(1218,131954281685163),(1220,1153058407294771353),(1223,120960574849045),(1224,115461271264297046370148446),(1227,14966882499),(1228,1085498367583789254),(1229,140202431144134),(1231,139652272439464),(1232,127558315745416),(1233,11437260581316170539046),(1234,139652608213087),(1235,819754099503210553),(1237,864790095776915513),(1238,15348186521916783648809),(1239,210563054059570),(1240,2039932),(1241,1085498367583903945),(1242,1878054926186668085),(1243,25389877335262724433813522),(1244,1612349146919657510),(1245,4685815302932482326556),(1246,1745020),(1247,228706942304350),(1248,11437553315291949621270),(1249,14363033800),(1251,13208440772759499759657),(1252,14056842373115293614154),(1253,968378385838825625),(1255,122060220588185),(1256,1693459025088544889),(1257,125736217911864370571698226),(1260,131956831412335),(1261,1085496718383702214),(1262,1085496718316462281),(1263,1720444882952659003),(1264,1603340845535633449),(1266,1657421977235587152),(1267,10921224623563372568612),(1269,11363577187812761837597),(1271,13577366650333441122352),(1272,122060556427291),(1273,208915598368813),(1274,9371810782839703584831),(1275,1144031967324389459),(1276,140203236450487),(1277,102266125508775),(1278,9372026982009962094644),(1279,131957099847791),(1280,8855473082259450224692),(1281,115158116990236365293019186),(1283,197368914526258),(1284,90069069184355891866329122),(1285,544968544220520489),(1288,1085496718383702182),(1290,16644751560),(1291,131407479136426),(1292,15839617194),(1293,209464213651524),(1295,138554371817629),(1296,8633941017688607113279),(1297,209463542431794),(1298,25692219556208013668950034),(1299,127556839309448),(1300,7084378472408079827080),(1301,34156139193601260115107881),(1302,26106159122),(1303,115463853326510728799469615),(1305,14021128846211247677481),(1306,1720444880804896791),(1308,1121528811856863416),(1309,115457101651563058035015710),(1310,314474552268048828302413512757),(1311,1711436583985127484),(1312,1878054926387961875),(1313,1148550412104114359),(1315,7932969249239876427929),(1316,1148550411768807614),(1317,8191322751511396016295),(1318,113949892610832177403240516),(1319,206716306726967),(1321,1720444883825385534),(1322,1720444882751307807),(1323,3984960626420970070057),(1324,10920765256401179451430),(1325,1085498367583641769),(1326,208915598417965),(1327,1387139475112747028),(1329,11437274093764252966950),(1330,544997684500004920),(1331,11363685296194319745077),(1332,140203504943294),(1333,15532464787827211018276),(1334,63144699026110621330755484294800957490),(1336,1062978718233223331),(1337,8486331036854419472534),(1338,886441843551989962457528729658),(1339,1630365194897940554),(1340,77380144857966264442167465),(1341,107605761446326966176481300),(1342,7010609527556127654055),(1343,32644797429120389653872681),(1344,990912328102273171),(1345,940910601334190783687191593080),(1346,563012082405703748),(1347,195721459228708),(1348,986391685037899923),(1349,11806407135271785529389),(1352,1711436585125814331),(1353,1720444883556638767),(1354,93090424327065744601022489),(1355,1720444884227645487),(1357,563009331411722281),(1359,1711436583582310429),(1360,1769983379275210796),(1362,1747458785142210588),(1363,206716306726953),(1364,6641602579141110317219),(1365,129758144463067),(1366,1720444882952658975),(1367,11216124833512066236456),(1368,1720571878760570927),(1369,11400367093168751435814),(1370,11437233557519181594646),(1371,116561924366499),(1372,1153061708312879291),(1373,855785096552456355),(1374,1071986469458370723),(1376,11437553318590417379366),(1377,1711436585125765173),(1378,93090424327065194845323289),(1379,968374537346662553),(1380,1148520721666203814),(1381,11437553315291949621286),(1382,959351393294139539),(1383,117658147291287),(1384,98967321829435),(1385,986391685037899933),(1386,70125113957525223174865049),(1387,7379562422875380580415),(1388,8560244123836442230920),(1389,29621708139352918076047401),(1390,14899929289),(1391,17114521801),(1392,140754603040990),(1393,140754603040983),(1394,7416455909926107357334),(1395,1135029166586626245),(1396,1135029166586626257),(1398,119860995530845),(1399,195720318345284),(1400,14698602694),(1401,999919527357005970),(1403,4612172461069388365874),(1404,9408961005855918743767),(1406,4058770141606545268804),(1407,1878069771338522683),(1408,4300346259357100267581540548640827),(1409,9372080998817211940988),(1410,130857454854367),(1411,2039860),(1413,4686036005156035239995),(1415,9445854489602808078513),(1417,963869284424654900),(1418,8707709976289488437291),(1419,140754603090142),(1420,15503966423),(1421,111613517856939),(1422,210563859537958),(1423,4464553463685533098037),(1424,121510733455532),(1431,7896071247043240837177),(1432,139101912670395),(1433,140203236507838),(1434,999917328065290387),(1435,869298094726373530),(1437,5030517960476306921193488325591202),(1438,6936804533563641110676),(1439,1148547113099706558),(1440,4612231016109069238325),(1441,563016481458626613),(1442,2974055),(1443,544996034964029478),(1444,777501304935034428973220593690),(1445,117659959255191),(1446,13208949749344904855720),(1448,1711473419906547765),(1449,886441239089080152942978261116),(1450,10201260117),(1451,14363033752),(1456,9150548941394335334556),(1457,76170960522688434302558316),(1458,945894393560822946602307272732),(1459,74962256307203669542961260),(1460,1711466822836781115),(1463,94905288791508336031121434),(1464,1062978718233223341),(1465,12483518613),(1466,8855274894738653503546),(1468,76776087785532469097693352),(1470,138554573144173),(1471,14020390289414376366172),(1472,4464621031424040296501),(1474,1716000116324532292),(1475,9372081025201866506308),(1476,16980574422),(1477,139650460450984),(1478,1711499815500619836),(1480,1135006073419169829),(1482,1720503709039648830),(1484,131406539489499),(1485,15237262836703349227542),(1486,623992510446646178358049579076),(1487,55617081735402543207702664)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2438909,get4 s2438909 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2438909 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21243a0890d0e2d 0x10fc2b881630d6e 0xb4c15080030972 0x1e64232898108ca) (w 0xb4e11385de832f 0x1e4a17ccb690e81 0x1d3a07ec79101fa 0x15c40b143038b5e)) (q (w 0x3f400184650972 0x3f63cc82a1032e 0x1e5a0cbc4ff04b9 0x1f4411340fd81fa) (w 0xa843cb425d88be 0x28544e5841a8543 0xcce2b882a0861f 0xe1c33884710031))) (q (q (w 0x142c50a81cd001e 0x16542cc85110572 0xa8407e80030972 0x1d54523872c839b) (w 0x83438b8225042a 0x21742bb8a150836 0x12e419981cd0dae 0x93418741cd8006)) (q (w 0x277c41687550e5a 0xc25c87410836 0x73407e85990572 0x2b0c26f80fa861f) (w 0x1d043cc85710e2e 0x73418786d51092 0x16520e6c7970542 0x147409f42a18c06)))) (q (q (q (w 0x2ac178413f8ece 0x19541a888d68157 0x1b5c33f88ef0f26 0x3f40e6813f0542) (w 0x1e4420e80030972 0x15b421a40fd8f32 0x1d040e88716827f 0xa8625c813e839b)) (q (w 0xc3e13d822505d5 0xcce55d86c3001d 0x1e5c07e82a10005 0x218c1f186428007) (w 0x74435440fd90be 0x271c07e86868543 0x73c23c81050422 0xd461e98102866b))) (q (q (w 0x2d1a1bac0e70c31 0xc3cd43d18232 0xf4e19b88768007 0xf8e45b843f07e5) (w 0xf963c3801f0f11 0xfde3bc801f0ef9 0x1e443cc801f0f29 0x59c07b43fd8006)) (q (w 0xff61fe879a81ef 0xff2069c0d310c1 0x24ec3a044498ade 0x15dc35a883d089f) (w 0x131e50b8616892b 0x140c22b844912b2 0x1cba264c3fd0d1a 0x134615e827b03a2))))) (q (q (q (q (w 0x10be3468503085d 0x56413d81d10bf5 0x280430b8743044a 0x134e288880d0a2e) (w 0x131e2818985098d 0x4e41bc806d0f7d 0x10bc346850308a2 0x90424a406d87fa)) (q (w 0x42c036814f041a 0x10bc3ca84d3098e 0x12f425f80150892 0xff4346850308ae) (w 0x1e52036c4c90006 0x2b94043437989a6 0x1f04095800f00ce 0x125608c8015168e))) (q (q (w 0x12543ab89190e85 0x89438c449586f2 0x217443a85770eae 0x46424a86d711de) (w 0x12563ca8015029e 0x1ad441e8379089d 0x125410682410aee 0xa940c3818d0fee)) (q (w 0x115c28184c900da 0xc25e84bf0d1a 0x219a036c44907fa 0x5de23c851702ee) (w 0x1a2c152c5430786 0x1adc35e885f0d4a 0x2c4c38943798a2e 0x113c48584f2889f)))) (q (q (q (w 0x2644bb8ad2889f 0x1ac57288ea892b 0x113c10687c10993 0x5422483790aee) (w 0x1e4400184bd097e 0x163c2b684df0f2a 0x1b41fe80030b7a 0x134e0018794889f)) (q (w 0x113c2c6806d1555 0x1a94152406d87fa 0x1b5c36c867f11de 0x3a40d0861c854b) (w 0x21d443d831104be 0x23bc2f8802d0c52 0x2464268800f0daa 0x42c15e827b03a2))) (q (q (w 0x5c426384310e92 0x163c3468457085e 0x13141fe84bf00ba 0x11e43ae84490e3e) (w 0xc3d787a10a2e 0x209c1a8848a8217 0x246436b867f0be2 0x12543bd874903a2)) (q (w 0x140405084570ada 0xff42de810b09be 0x11e43ae84490e3e 0x1b43d787a10a2e) (w 0xd7c302410b8006 0xdfc15381b11502 0x6c602e8b3108aa 0x1884093817311ed)))))) (q (q (q (q (q (w 0x3a40d080070c22 0xc445a4825f0072 0x17c4314887510f6 0x1b5c36a862f11de) (w 0x1d2415e81d11232 0x68628b84790e3e 0x9e40d087ff0361 0x1e843d7875d0216)) (q (w 0x4ec25e84c500da 0x11241fe8003097e 0x1e9c11280d280db 0x4dc3cf875b0e3a) (w 0xde4270879281a7 0x5438b87551216 0x1e4409d834d01a6 0x12f4224806d1266))) (q (q (w 0x1b63cb8003097e 0x21ec0bb83370c91 0x1adc35e885f0d16 0x1c5c10a811a81a7) (w 0x1124069857700e6 0xc25f84bd002a 0xff422887bf09a6 0x21343df40d39556)) (q (w 0x36c0448059016a 0x93400a80d30a02 0x12fc25e83fd00da 0x1194165406d8006) (w 0xa942bb8953042a 0x1e4c38b84e106f2 0x2e2400a80730a2e 0xff422484d300da)))) (q (q (q (w 0x1e4400184bf097a 0x1b64da89be8007 0x1dca001c0030f2d 0x106437340898832) (w 0x15b4069c773016b 0xe3cb800307fa 0x11e441381030915 0xe001879a8217)) (q (w 0x1efc17984730595 0x1a4007411b8aee 0x4de239859c80d3 0x1efa0bbc5ad0ab1) (w 0x153409b897308a6 0x4de001852d01f6 0xa0d0c8b10b09 0x58a09bc1370fda))) (q (q (w 0x1e620b1c9d10972 0x6c6424843f1186 0x22143a288bf0e75 0x22c52482b90e2e) (w 0xae452442a58872 0x1d7c3a5872111ce 0x6c421c808b054a 0x58c35b88490c52)) (q (w 0x15c400185a5026e 0x22425c811a82c7 0x2a443aa4089886a 0x1d043c984e50237) (w 0x1adc42487990363 0xc2d281630112 0x24843a24089826e 0x24b438d41638e1a))))) (q (q (q (q (w 0x68445884e50912 0x218c42f87eb02c6 0x12e44e889ab0d6e 0x58e2b88933142a) (w 0x2242398137083a 0x472152c3df0006 0x1e6208eca150972 0x47435b8849054a)) (q (w 0xc04484730b4a 0xc04484730f7e 0xa9648e8a148113 0x107435b884902c5) (w 0x22448e83df026e 0x22448e811d0006 0x1efa08ec7990006 0xc08e8163923a))) (q (q (w 0x15b40b1411d8112 0x2260018089023a 0x1cdc39081cf121d 0x21243f787931172) (w 0x1f042bb86b70d6a 0x25344b882b90ae2 0x1f6208ec43f0006 0x126432183d707b2)) (q (w 0x1e2419c81cf00c6 0x1d7c3b587370e42 0x1adc42488b90f46 0x1ad43f786bd0d16) (w 0x4dc08e8a14854f 0x152400185a50112 0x3fc30c411d886a 0xe4414a84cf0a3e)))) (q (q (q (w 0x231c272881f150e 0xb2e22f892b0caa 0x190c3ea81230985 0x73c03189690932) (w 0x1e2439b88790672 0xb2c3d1875f0ed6 0x1adc347884910be 0x1ad43f786bd0d16)) (q (w 0x1e4c38b8577054e 0x10dc1b983b50802 0x47412c81371266 0x2242a489710f82) (w 0x10da08ec0030b4a 0x15c421a41238af6 0xfc208ec11d054f 0x1c6c165c759051a))) (q (q (w 0x73c35642f38f56 0x1c843c487370e0e 0x212445c83518f46 0x1af434586b71356) (w 0xd7e4e886b50fde 0x133c0be851f06e9 0x2a1c1f483910162 0x1fac49588c709ca)) (q (w 0x1a3c424885f1266 0x10dc1b989d10d6e 0x1adc4d58351087e 0x1ad43f786bd0d16) (w 0x96456e835f13a2 0x12e4179c97105e6 0x2242d28549023a 0x1efa1a8c003026e))))))) (q (q (q (q (q (q (w 0x4741a8857115ba 0xa9408ec00308ea 0x14d417942a58006 0xc2b68089026e) (w 0xc23a82a50972 0x15c4001811d02c6 0x226001811d02c6 0x22208ec2290d35)) (q (w 0x2263cb800302ee 0x29fa09bc97301f5 0x13520b1c1d70506 0x5de1c280030a76) (w 0x5dc35583a9086d 0x224001853b070a 0xa965b983f282ef 0xbec56e80cd0825))) (q (q (w 0x16fc2cd86ed05ee 0xda400a8412819b 0x168c1d983bd05e7 0x12fc00180cd15ba) (w 0x5dc284805d097a 0x5b439940cd8112 0xef4309416d9272 0x142402e82f282ef)) (q (w 0x5dc29d83b3077a 0x12f4066859d097e 0x168a066c0030112 0xe1433841778dda) (w 0xbde1a0899a85e7 0x3e412f81ad1629 0x7443e9827b061e 0xd4623c8718861f)))) (q (q (q (w 0x187a12dc39104b5 0xbac1768199018a 0x12f456f87be818b 0xc066856d0112) (w 0x6bc28c87fc819b 0x2a4415d89668333 0x1e5a0d7c1d704fa 0x2e421e40cd819a)) (q (w 0x281c46540b9886e 0x247425a89c286bf 0x3342b480cd0b52 0x1ddc28e877e86eb) (w 0x10041da80b886f3 0xd861b0873e8723 0x2c2a1f8c323101d 0x1ddc3bf837909ca))) (q (q (w 0xff63be87510e7e 0x1e0a209c40b0f09 0x104c272851d15fa 0x1dcc3b183230f36) (w 0x234419087288827 0xfa434386d5138e 0x1dfc1bc80a30492 0xc8639f87770df2)) (q (w 0x22421bcc3750f35 0x1e4c272851d123e 0x104c190837907d3 0x33425b8375096a) (w 0xde62b580a28643 0xdd425a83210e7a 0xc863cc80cd096e 0xfa43b38ad714a5))))) (q (q (q (q (w 0x104c0d886c5107a 0xdd425a879b07fa 0x15ac58143e9819a 0xdd425b832107d2) (w 0x3342b48791019a 0xdd61c884028643 0x270a1c8c5f50df5 0xfa606684b506ea)) (q (w 0x20641f484b7133d 0x1da2190c321019a 0xf941fb801f0816 0xf962d588a8803f) (w 0x26b21f4c56b0199 0x5b6381873302da 0x1d321fbc5ab15c1 0xc8c3b643fd96ea))) (q (q (w 0xfa41908b788827 0x1e6400f878a885f 0x10c61d4850e803f 0x12ec1908375003d) (w 0x1cfa00fc0cd085e 0x17c2217c7791602 0x112623c83cd039a 0x112438a81d10c61)) (q (w 0x13ac25d81a10d96 0x10bc3ca87410343 0x10be4e187990976 0x1c743ad81d115b5) (w 0x11e43a389390e06 0xf941ba842e8893 0x7c06683e90642 0x5b42d588dc885f)))) (q (q (q (w 0x5b623c87470892 0x1c4c37c81630e51 0x20e424b44498e7e 0x113e1e686430d0e) (w 0x1c5437d81630e55 0x13ac23c84bb089e 0x6862d581a0889f 0x6842ce8511089d)) (q (w 0x20940b684eb0892 0x5b606684bb056a 0x24d20d0c69f0f55 0x6841fb875f108e) (w 0x1c841e68211023e 0x1df438387890e6e 0x12ec0b6874b0f62 0x7c19080cd1386))) (q (q (w 0xdd41f4842f104a 0x298a00fc0cd0ad2 0x7c3c8416d8c6a 0x68627086d0803f) (w 0x1e0a190c67f104d 0x10f21f4c7630816 0x1a8c3c2442f8772 0x112638a87530df6)) (q (w 0x7e0668567003d 0x33600f82490afd 0x15fa227cb550f05 0xcd43964455803e) (w 0x1e6c38b86fd0f26 0x16d406644898ee6 0x11562da8454819b 0x20e434d82c91565)))))) (q (q (q (q (q (w 0x1e6c38b86fd0e5a 0x93c11f87990e82 0x3360668455041a 0x2974291846d0909) (w 0x222c4ef8b51153e 0x26d42f886d50d96 0xf342b58717039a 0x1e643a087730f06)) (q (w 0x1e6c23c80cd0eaa 0x193c0bd44558f22 0x2332025c2230096 0x83c02f817b0c72) (w 0x1b9c4e7872d0806 0x15ac38b81cd0096 0x1d5413e82bd08aa 0x1e643b987410f36))) (q (q (w 0x17c40bd404b819a 0x2b9c5748370819b 0x11b6440879888ab 0x11b2242c5bb0afd) (w 0x16a42ac404b8096 0x1f9224ac04b0917 0x1c5c23c83cd1446 0x1e543aa81cd0f06)) (q (w 0xdd424a87730f22 0x15fa25ec9b10ad6 0x12c25e84c38b56 0x58c37e44c7803e) (w 0x1e4439684eb0e2e 0x92412782b50f2a 0x12f41f28495098e 0x15fa025c9b10096)))) (q (q (q (w 0x94c2bf416384a2 0xad61ec88ce8493 0xdba1f2c4890f21 0x159c0254489876a) (w 0x12565118b7e8097 0x125a25ec02f02b9 0x2b52090c5190242 0x7843574497849a)) (q (w 0xc4e12c8312898f 0x3ba267c1d116dd 0xfbc16a40ef8906 0x486241812085ab) (w 0x2e120b6c20f02d9 0x16440c8448391fa 0x51e15181468323 0x209a151c0151055))) (q (q (w 0x1efa083c4ef020e 0xf343c144d18096 0x3fc4db44d38ee6 0x139e10788f703d2) (w 0x26820f4c3e103d1 0x270c277c0150976 0x13e61288a3889e7 0x28a27ecb571386)) (q (w 0x11d45ab81e109e6 0xff61fe874a89e7 0x134626884f30e81 0x922279c4790f21) (w 0x93c4a44249896e 0x2c1c26887be849f 0x140e27c8b5689a3 0x54a268c4d10f7d))))) (q (q (q (q (w 0x13943c9451f8272 0x1aa43628b510a87 0x73c396454b9266 0x1dcc3c183cd0a96) (w 0xa3406e454b8f32 0x3763aa87930dfa 0x152a2a7c1cf15ed 0xb8c1588099026e)) (q (w 0x159c2458b0709a2 0xe1414e81368a97 0x1b9c1298aba853b 0xae406080dd02c2) (w 0x1b1441e840f172a 0x13443b98ae7116e 0x207206ecb070ace 0x1e4c21b851d06e6))) (q (q (w 0x3744e1440f887e 0x1e443aa8b07081e 0xa743cd854b0f32 0x1e0c2b3848b09a2) (w 0x254c44a88c681bb 0x1e443aa828d0f26 0x18b45a8454b8f32 0x260c13882b90f32)) (q (w 0x3ec04c84df0876 0x1194268854b026e 0x122c06e879b076e 0x33206ec567160e) (w 0x3360e782c3041e 0x17c41eb83d90fad 0x18e31c81cf00c6 0x4643fc80c90eed)))) (q (q (q (w 0x1ca416e82431592 0x214437c80ff00c6 0x1b2c33f88ef0fe6 0xa3423c81990fca) (w 0x10c2064c4eb0ea2 0x3243bc40fb8296 0x374268876f0eea 0x4de0e78a228193)) (q (w 0xf343ca872d0fca 0xd9c1ff427188f2 0x14441de88ef0af2 0xb744b886cb0b42) (w 0x1e5423c82710fca 0x2ba43aa87830f22 0x324268847515ce 0x1e6406e846d01ba))) (q (q (w 0x512064c5670e2e 0x176c2ef80130202 0x37648d816a8027 0xe72080c68511c1) (w 0x1be2138c50f0862 0x1de43bf87770342 0x76c2e4439d8ea2 0x3262b580c887ff)) (q (w 0x1682218c56708d9 0x10c42d582d908ea 0x322245c0c909a2 0x161a064c48b09fa) (w 0x65415b448b90fa 0x230215bc26f032b 0x1a8c37844d1841e 0x1c2c39887270e66)))))))) (q (q (q (q (q (q (q (w 0x83c10b86ee89fb 0x8e611c8778842f 0x1e4a121c2431291 0x143e3ca87630d8e) (w 0x1c5c3c9840f1165 0x1dcc3aa87990ec6 0x159c2b58471053a 0x103e3c880c90862)) (q (w 0x161a14ec4710539 0x2124431864303d2 0xa34161820f13a6 0x150c2c241e9839e) (w 0x103e207879a8a97 0x103c2acc47115b9 0x105c373440f8192 0x11c4025457b8ec6))) (q (q (w 0x1572025c0c9081e 0x14fc2da81c5096e 0xe941d483c10ce6 0x2642b384630742) (w 0xe041a3843d086e 0x1b0c2388abb001e 0x324025823f05ae 0xea45388134874b)) (q (w 0xa4c012837f0582 0x1dd41f887648527 0x1b2c33f88ef03ba 0x16d418082790a96) (w 0xac44a5811908da 0x1e6410182931266 0x8fc06489cb15ba 0xe9402582d70ace)))) (q (q (q (w 0x7762b580c908e2 0x11b2101c21311e5 0x84e025856712c6 0xa4e064829d0861) (w 0x84c0ee856b07c9 0x258c5c541dd8526 0x15ac0ee804b0862 0x77616c85a08097)) (q (w 0x12c57c85a91239 0x31c176404b8192 0x84e0e78ac48193 0x23da149cb450995) (w 0xff43a1429d8c56 0x6240ca82748563 0x656125857e8313 0x26ba125c1930229))) (q (q (w 0x6843d542c1839e 0x1ee43d8875f0e0e 0xe961da83668343 0xea61dc83b5093d) (w 0x5b21f2c9ff0f35 0x1e9c5108701036a 0x10da0b6c71b0eb2 0x12c4e184af0752)) (q (w 0x586573816087e3 0x58400688010c65 0xecc1f885670182 0x270c2578343114e) (w 0x3060258b190096 0xa642a587df0f6d 0x5863cc8b7d04f2 0x2b9c14cc3490fb5))))) (q (q (q (q (w 0xbfa1f8c04b001e 0x229c4e143fd8af2 0x132c44b8596881f 0x5b60b687308863) (w 0x10da198c33109f9 0x118e353838501f6 0x20240a5898303f1 0x15ac23183f10136)) (q (w 0x12a0fcc04b0ace 0x26c1f8446388c6 0x256a1f8c567087a 0xfc41dc83a9076a) (w 0x30402581f905ae 0xee41da88da83f3 0x52c1368aa887e3 0x9b62b58437087a))) (q (q (w 0x165a265c5391045 0x160c362883d07ca 0x10fc5be879b0f32 0x14fe02583a9086e) (w 0x9b424e849b0781 0x10c2136c04b0962 0x1e543c9847b0a2a 0x14fc3cd826d06e6)) (q (w 0xae4574846316fa 0x7e6060856703f2 0x1c5a136c3850995 0x11ec28a85970582) (w 0x1e6c3ca87930e5a 0x10f41a4807e8863 0x12a429983a9093e 0x1c5a1a4c04b03f2)))) (q (q (q (w 0x118e3aa872d14c6 0xb8c2da8b0f0ab5 0x128c24f8131075e 0x12a406083490a66) (w 0x28aa060c04b03f2 0x1ecc3b0870909d6 0x4f609e859683f3 0x4f439141f983f2)) (q (w 0xb0c0d0413d83f2 0x164c0c841a18ebe 0x68439b41918f16 0x298c3ad41a18f72) (w 0x5b60b685150662 0x27f40b684130f89 0x13fc26b416d827a 0x5b41ce41f982ca))) (q (q (w 0x1ba420b876882db 0xb0c3a743318ef2 0x112420584fd0eda 0x64409e823910ca) (w 0x5b42c286c5107a 0x161436586390cfe 0x255c13c8b7d0342 0x5ac544413d8232)) (q (w 0x3c2c5814b1306 0x5b6284805d0532 0xe9c2c58299001d 0x5b435386ab01f6) (w 0xeec1df849f076e 0x5b6025856b0182 0x9b409882e30279 0x11c41b2856b02da)))))) (q (q (q (q (q (w 0xeec24f84af0962 0x159c02580c1077e 0x37606e8276827b 0x5b61dd83bf093d) (w 0x6463af82c30e6d 0x4f40d0c4a902d9 0x30209ec0c10096 0x4ca11cc04b02da)) (q (w 0x26c0b08365166e 0x4f40608299001e 0x142402e84af0962 0x1e4a14cc04b0472) (w 0x220c1988391122e 0x1c415c80bb0862 0x4c43cd816114fa 0x2c1c2be836508e2))) (q (q (w 0x11942b582990012 0x12c400b813d0182 0x159c0258239095e 0x8fc13583fc802f) (w 0x1374360827105ae 0xefc35382f30266 0x159c2588365076e 0x30409e801702da)) (q (w 0x5c025826d0096 0x2ee4828594802f 0x12c06081a1002d 0x127c1a5840e802f) (w 0x30602580170a7a 0x12c060857910d5 0x30600b8475002e 0x10f2098c12f0945)))) (q (q (q (w 0x21aa09ec16d0752 0x21f41a7416188ea 0x8e626f8aee8343 0x3a135cacf0415) (w 0x9b6579838107e2 0x6860e7828d0341 0x1bf2138c53d124d 0xa663cb87170cfa)) (q (w 0x1ac2171c5691429 0x1ed438f8217062a 0xa340b442178e6a 0x1ea427287b48663) (w 0xb2e45c82ca8693 0xb2e16588b90e35 0x218c42488c30ced 0x9c459a826c869f))) (q (q (w 0x24da138c4730696 0x48c17143818ad2 0x16b42d041238702 0xe7629a89708723) (w 0x155c0c1818d1511 0x26c217843d075a 0xe4616c839087fb 0x102e2b485bf1239)) (q (w 0x103e09184510f31 0x1f0c3c988531171 0xe04205839d081e 0x48c22882e3087e) (w 0x102e171838106ea 0x10041da806104dd 0x2c841c082d90536 0xdd4205812305c6))))) (q (q (q (q (w 0x1e5c2b882e30702 0xa4c44640618ad2 0x48e240851309c6 0xa4e26c81830aad) (w 0x15a41c0856d1261 0xb8a14dc0610a76 0xa6e1c0829b06ea 0x621bac38106e9)) (q (w 0x1841c0852d03f2 0x641ba82e28033 0x16fc2cf40198536 0xda400a84be80c3) (w 0x1ae45b1429b86ce 0xb8e5be89a716ce 0x15a42b68b991261 0xecc14d437588ea))) (q (q (w 0x2e0439b429b877a 0xe063d587b10e42 0xa6a205cadd0da5 0x15a422889310a7a) (w 0x6423a837507da 0x15a400c84750816 0x11d421c82a50537 0xa6c23a8af2854b)) (q (w 0x229c25982e286eb 0x114421f853d02ee 0x6423a8569054a 0x1b4c151829885c7) (w 0x2e41ba803d0806 0x11d400c8569087a 0x11445be84530536 0xf61718933054a)))) (q (q (q (w 0x7c01e83ad0749 0xa6c23a801905c6 0x127a01ec5690f2e 0x15b41dc850900ba) (w 0x11d421b803d076a 0x17424182f880bb 0x10dc1dc81770702 0x2df418d84750ad2)) (q (w 0xfb414d856d007a 0x286c541405d807a 0x1ebc23d84e10ada 0xf418d805d0f52) (w 0xf62b8829b0ad2 0x17626387c30e3d 0xf205cc7ed0079 0x2e4590853b05e6))) (q (q (w 0x85c3ae403d807a 0xa8c12a80828173 0x27441a786b68107 0x1e8452b8704842f) (w 0x95638f87490eba 0x952044c4ab0111 0x131c0d042558692 0x1ed41a4875d0e6a)) (q (w 0x85c12a41a18e3e 0x20e06f8082842f 0xa663698add0031 0xf241d2429b8106) (w 0xb2a152c4370547 0x6843cc85771096 0x5404184c70086 0x2b741b880710e2e))))))) (q (q (q (q (q (q (w 0x114c21f856d0792 0x15a404482a5073a 0x68623a803d0032 0x68404d82a30879) (w 0x15a400c803d0112 0x224152409b88ea 0x11d42b48019007a 0x15a404d82988343)) (q (w 0x11d401e839108ea 0x541a182168137 0x15b41e4837106ce 0x26c2b4803d0112) (w 0x26e00c81a1087e 0x6862b484750531 0x68214cc12f0949 0x16b42ce409b8136))) (q (q (w 0x14d401e42a3807a 0x26e23a809b0546 0xa8e3e18a4d0aed 0xd2439a81cf0171) (w 0x5406782a30e3e 0x1b4c041836f0086 0x2641e48add1696 0x10dc21c83b50752)) (q (w 0x15a401e856d0112 0x96400c809b0636 0xff2041c47512e2 0x2b745a580710312) (w 0x25c401e856d0032 0x114c59083ef0536 0x11d404489710106 0x6404d8569007a)))) (q (q (q (w 0x952041c03d0a6a 0xdbc00a88a7173a 0x15b418d85690112 0xf41e483b50106) (w 0x6423a809b086e 0x15a423a8add0da6 0x80456640b98032 0x85c21984a504da)) (q (w 0xd741b180150782 0x168c06f82df03fe 0x15a401e80890ada 0x20c16a801908ea) (w 0x26c05c8453087e 0x20e01e85350342 0x22ac2a981c30a19 0x2e62d683b90792))) (q (q (w 0x10dc59081c31155 0xcb404185ad0172 0xf4044856d0136 0x15c423a85690032) (w 0xe34104867a8107 0x2e63f680828137 0x25cc1e483850525 0x2e42968b2108a6)) (q (w 0x15a400c803d0112 0x143c3b940198106 0x1c5c48b86fc807b 0x643df40838f26) (w 0x2e613d8a0a8113 0x1d52067c3ad06d5 0x6263a0872d0576 0x1e4c3aa84e5035d))))) (q (q (q (q (w 0x29b20d0c7990e5a 0x6be424862904fa 0x7fe3968a4f0ea9 0x250a0d0c1a10e81) (w 0xd242c14209824a 0x125c0788138842f 0x9b64dc87aa84ab 0x10d2104c5190411)) (q (w 0x1e5c04482f70032 0x9ee00c89c28113 0x6402584751665 0x12bc45342938112) (w 0x64025859b04f6 0x12a13dc2930112 0x586044801902c2 0x5842d5827104f5))) (q (q (w 0x6404480c10096 0x22604581a08033 0x1b82045c85d149d 0x16820b0c6f50462) (w 0x1aec2aa41a185ba 0x643cd423189fe 0x9ee28a8a7684e3 0x112a149c3cf0f1d)) (q (w 0xa5432185e307b6 0x22e4463825b03ca 0x3fc22f884908f6 0x7aa14dc85f150e) (w 0xa8e11581d5008a 0x1c4086812b02a5 0x2cf4013410d801e 0xdb406d839f0552)))) (q (q (q (w 0x93400a897906de 0xbf41008138854b 0x21a4038420182aa 0xdbc02883b310e2) (w 0x542598343054a 0x9c0df82008577 0x80601d83290552 0x34086834115b1)) (q (w 0x80419f836c801b 0x15c03b800d0076 0x93400a805b00a2 0x43c5b0400d8576) (w 0xdc400480670a3e 0xd0419f83af021a 0x25e415280db0ad6 0xaec1268015001a))) (q (q (w 0xf3c1e68780801b 0x1464ae800c8077 0x142001c0190005 0x2b7c23640518ae2) (w 0x14400682bb0972 0x1e843fc87a8801b 0x36c4bc40518f5e 0x19e23b840080af)) (q (w 0x32086c32912fd 0x11dc3df400d8ade 0x12e425984bb08da 0x934042805b1342) (w 0x43e2b7800d002a 0x934042805b0f7d 0x784583800d002a 0x36087800d080e)))))) (q (q (q (q (q (w 0x93400a825502a9 0x43e258813080b7 0x7542e0828b0bbd 0x218c32180e503de) (w 0x95657687988403 0x19b2152c3090679 0x2a92154c10509d6 0xb0c26842bb89da)) (q (w 0xb2e38b87550e5a 0x20da16ac03b1289 0x1dba16fc9f50626 0x27dc00c82d50076) (w 0xb562bd87728077 0x2782171c02108c1 0x26ca179c5830fa2 0x5b420042f78a66))) (q (q (w 0xc261a284af02db 0xc4e01081650c2d 0xca62e889071509 0x35e31180d705e1) (w 0x72a178c22502f5 0xf6c321418f831e 0x604323434981fe 0xd3e0f581e7015a)) (q (w 0x16821aec5ab15c5 0x16621b1c59f077e 0x13220d5c5950356 0x2b42fb436b802a) (w 0x3fc0008a5f03ce 0xdd611b89ca86db 0x26621c0c4ad0265 0xeec201438d8686)))) (q (q (q (w 0x28421c8c06b080a 0x1eba1cfc12f095a 0x64c08843a58a2a 0x34e06987968753) (w 0xf06396882d0e81 0x80a1e6c16704e9 0x145c3324203839e 0xff611d887287db)) (q (w 0x224a205c28d1529 0x14e44be42c18582 0x104e4e48582881f 0xe4c18f85630401) (w 0x1a24247828903d6 0x41423c885f10c6 0x72418241eb8442 0x15602a800e8393))) (q (q (w 0xc4a0e3c1c70aad 0x2ae2100cb710772 0xefc3f043058b56 0xa4e149877e8773) (w 0x1e343b188070ee5 0x10400744178f26 0xd861b0877e8083 0x1e52217c3b709a9)) (q (w 0x2c5a218c79309c2 0x13ac179443388ee 0xa3415486ca85e7 0xbca154c2210fca) (w 0x2c6402542f38646 0x2d5c1a58af08647 0x11c4191443d8096 0x5427784548893))))) (q (q (q (q (w 0x12c421e85671386 0xee443444538096 0x1d044248ac28773 0xc8a22ac9910daa) (w 0x2df43cc845508ca 0x1e6c5838963021e 0x6400b856708a6 0x159c24243238096)) (q (w 0x94c02584b10032 0x12c2998323087a 0x159c044813c887b 0x5c02584b10646) (w 0x12c421e88710032 0x2262b480178096 0x3641d680150911 0x4f6301879a81b3))) (q (q (w 0xed406743238f22 0x55c4c2818f09b6 0x63e1a587c8819f 0x10f60bd828d12e9) (w 0x114e0e7810511b1 0x73c08286a90539 0xfe61fc8598853b 0xfee0fd83fb10ed)) (q (w 0x12a22ac08f160d 0x28940f7445f8ad2 0x16ac16d836288c3 0x11ce29c88a686c7) (w 0x1d0223ac2b90601 0x6443dc411b8236 0x2f405983cc8323 0x1c60048070817b)))) (q (q (q (w 0x27a037c00900dd 0x2c04f40098012 0xb6016800e8017 0x3a029c053001d) (w 0x14dc26a400f812a 0x27e0f08b06812b 0x23520f0c2230815 0x158c07e43cd8926)) (q (w 0x9041b540fd8abe 0x102e162859686d7 0x44c5b244838a36 0xb6c11d82fe890b) (w 0x67e0cf85ea8913 0x3f607f80fd01c9 0x1612124c5a90491 0x2124321885103ca))) (q (q (w 0x2ab20f2c47910be 0xc6c4c7449b88d6 0x284411889fa893b 0x8540e782d08947) (w 0xe2598002894b 0x2e004800b007d 0x8cc16b88730fd2 0x15dc10b4147828e)) (q (w 0x23bc42e884916a6 0x2ae210bc6d70daa 0x2e2a25fc5ad0a62 0x642b580c1002e) (w 0xf261e4836e802f 0x672263c28d0175 0x15a406044c9820a 0x84a268c7410997))))))))) (q (q (q (q (q (q (q (q (w 0x25aa109c1cf109e 0x14c04244db888a 0x13962d4843289c3 0x212064c2c70191) (w 0x2b443a044ed9006 0x8461088b0689df 0x9e4141826f0e81 0xb0c50187e289fb)) (q (w 0x12cc43844ff839e 0xfb447888748a1b 0x13c00084bc87db 0x244c48488f8897b) (w 0x144e24d85ea8a1f 0x135a28cc4b3115d 0xf943f3451f8a56 0x137229fc72d0f36))) (q (q (w 0x59c20383bf076e 0x270a0b3c06b14e6 0x12bc36445558ad2 0x1b243ca455b8f2a) (w 0x15e62b8877c8abb 0x1bf43aa82a90e2d 0x12c43ca809f0f32 0x14543ca457d8aba)) (q (w 0xa0c58345158f36 0xf434086cd0b12 0x2df42ad856904aa 0x15f428a83050e82) (w 0xc163c987990a22 0x159c18289ff04e1 0x14564b28792860b 0x1a0436685830f31)))) (q (q (q (w 0x20c3ca455b84aa 0x15a404f8b7d0ab6 0x27e2b383e50032 0x14442adc34b093d) (w 0x16722bec3050aba 0x16362d5858b960a 0x2c1a2c7c57d0aa9 0x166e3ca85938552)) (q (w 0x1e4c28a847b026d 0x1cb4583878d07aa 0x64288858d0eaa 0x1e5418283e50532) (w 0x27c4d8858f0aba 0x29aa04fc57d0f06 0x7540e9862f08c2 0x2a6c28386cb09ee))) (q (q (w 0x414110828d116e 0xfac01785c68443 0xc7c1bb4305950a 0x1f5432b83050712) (w 0x19bc2cc81ab0196 0x160c362883d0d96 0x23fa0d5c42909d6 0x111447f430584fa)) (q (w 0xf9621186428713 0x118642487e50f29 0x28fc3c6851f0095 0x141e424828307be) (w 0x12c23c83e50ee1 0x141c28f85690eea 0x22140ac84610a86 0xaf445b84df0d66))))) (q (q (q (q (w 0x18a442481d10fc6 0x160412a890c87cb 0xf943aa44619092 0x141e254879487cb) (w 0x137c29584a309ad 0xa0c12c8ac30a96 0x12c42488870a0e 0x2124443879508c2)) (q (w 0x212444387950b6a 0xa404943e587ca 0x9c42b483e48947 0xf962b4827188c2) (w 0x2b0c230c4eb0f29 0x299c1a445079092 0x1cb410a845b0693 0x1f4a2a5c8631486))) (q (q (w 0xa0c0e882250692 0x152c3aa434990c6 0x111429685e30692 0x89c2a183950f2e) (w 0xa0c0e88ac30b0e 0x1e3428383e51092 0x39c26743498032 0x1aca211c42307b6)) (q (w 0x108c1ee417382e6 0x161c561862903a2 0x3b21eec8490506 0x32c35988850946) (w 0xf8402386430126 0x161c561862903a2 0x110442481a30506 0x17e431084bd02ba)))) (q (q (q (w 0x3942e685e70c02 0xe5431481d1044e 0xa0c2c380af1586 0x218c14181ed1092) (w 0x21245618543098a 0x28b4169404783a2 0xe543218047008a 0x21242c380af1586)) (q (w 0x218c0e8828303da 0x17e411385cc808b 0xa0c2c38ac3072a 0x1d402740479092) (w 0x1141f08033008e 0x21242c380af125a 0x218c0e8828303da 0x11141ee85e28067))) (q (q (w 0x5fc1418587072a 0x11601988491586 0x112a023c3e50f2d 0x218c0e8822b0092) (w 0x161c1ca803302fe 0x1264248ac30506 0xf7c023841d0dce 0x2d402486e2809f)) (q (w 0x13e20e8047009e 0x9541ef80490dc9 0x212414185810b0e 0x126023804f008a) (w 0x18841ec83d7000d 0x231c243815d0c86 0x1e0bf86291092 0x24c01480cb02e5)))))) (q (q (q (q (q (w 0x744463815d0072 0x18842e686010c52 0xa0c2c383950bce 0xcc4248ac302fe) (w 0x98c16680928053 0xa400080e704be 0x18042438643008a 0x5fc31481d10b9a)) (q (w 0xa0c2c383950066 0x1e0a014c8491586 0x39c3d689cb000e 0x984267820d0572) (w 0x161c01480a70502 0x212414181d11586 0x124019862910c6 0x1e1a4879b008e))) (q (q (w 0x160c14884f50bcd 0x110c2f340298b0e 0x6da014c029088a 0x4ac5cf40339052) (w 0x3c0134039837e 0x7141268426801f 0x16a4298858a808b 0x12600a80ce808f)) (q (w 0x2d5a027c5370ab5 0x1d6258804f0ad2 0x135a049c5a90b15 0x270c02489590496) (w 0x15a412980930ad6 0x1284096804f00ea 0x12625885370b1a 0x13e1a1834b0aa9)))) (q (q (q (w 0x12c40278539093d 0x1d61a5816c809f 0xffa049c4b914f1 0x12cc1dc40a783b2) (w 0x32e4188434816b 0x1bf2067c533114d 0x237c0d540e5801a 0x160c362883d0c0e)) (q (w 0x11041e784eb0826 0x39410e872c81cf 0x3b62b887bc81cb 0x101203bc0770809) (w 0xd04076407b80f6 0x5b62ac80ec82bb 0x24f413281751411 0xdc01a86210c86))) (q (q (w 0x28bc16880650056 0x75c3f382c91382 0x403240358c52 0xde41786b68003) (w 0x1adc53a80350f35 0x1fbc41e86bd0d16 0x1662032c5770d6a 0x15d43cd85b708ea)) (q (w 0xc042a882fc82e7 0x5d415c821a82eb 0x91c232847702e6 0x15dc35a883d0802) (w 0xd042b780ed01ca 0x2c202417381da 0x1dc0f9417f84e6 0x20b4149864280ef))))) (q (q (q (q (w 0x5fc53a41a383ae 0x61426c89330346 0x100423283b700ee 0x153417d85490682) (w 0x36c396800d048e 0x1af434586b702da 0x15c42bb86b5107a 0x5fe25580e501da)) (q (w 0x100403b81930565 0x91c0e1817f0682 0x23ec200417f81da 0x1dc0c582fe8347) (w 0x11942cc83410572 0x5fc3cd85b70346 0x15d42bb86b5107a 0x3b4072800d048e))) (q (q (w 0x36c0138adf0ade 0x4420b9c0ed02e6 0x1004076417f956e 0x9d417241a382ba) (w 0x62c0c2800b05fa 0x91c0f9816d0042 0x1e41b381f302fe 0x3412389a10762)) (q (w 0x3b40b98adf0ae2 0x3b420281a302ba 0x1ec4d0417f82ba 0x5cc0ae81a302fe) (w 0x1374032407b81da 0x9d41db83bf06ca 0x10ca032c0e30012 0x11dc032415d8b5a)))) (q (q (q (w 0x1cb4072800d00e6 0x8c0b680ed07ea 0x3cc07881a300f6 0x1ec012800d0222) (w 0x72423b85b68047 0x2e1c10b859880cb 0xae41df84d508ee 0xe6403284ab02ea)) (q (w 0xf1c1b4831b074e 0x119403c810d15b2 0x15d403b8401080a 0x5b412a80e5001a) (w 0x9407685710ade 0x91c01181f300f6 0x1e62006c0ed0682 0x3413c825511fe))) (q (q (w 0x15c4072856f02da 0x8e2598472801b 0x135c04f83a50f51 0x14e426e40658a22) (w 0xb74135886e80ef 0x1ee01282e280f3 0xb82072c535038d 0x67c2ef40f18a76)) (q (w 0x17bc307812681e7 0x167407885a0821b 0x2582088c1a101e3 0x2c742cb412792be) (w 0x5ce120897882db 0x5d619683c706e1 0x5fe0a9818b02a9 0x5fc095880309c1))))))) (q (q (q (q (q (q (w 0x5d40138a270656 0x200a0bac0150482 0x9040428a290072 0x123c18d83e28073) (w 0xa340f786670086 0x67e08288408317 0x25e20d1c3430791 0x1e6205fc059017e)) (q (w 0x10fc3df84591222 0x1c5c3aa82250357 0x21fa0e1c57501da 0x1efc07c89bd044a) (w 0x71e2ba80ed0e2e 0x70625c81c102ad 0x1cb43a08b3110dd 0x2ad423c8b1f0f36))) (q (q (w 0x12cc08c879110ea 0x55e1128157029e 0x7340c6898504e9 0x1a2c3f7864302ae) (w 0x1af435a847907aa 0x1e34005807b0d6e 0x12cc00185770f22 0x71c0e08795144e)) (q (w 0x1d54112843f00be 0x10c07687170f06 0x28a41f781c3004a 0x104400a87bf017e) (w 0x21a012c5750da6 0x2fc00a802501be 0x10442ba87bf0da6 0x21e00a8a26804b)))) (q (q (q (w 0x1cb43d6805f1735 0x123c01c80850cf6 0x21c18d832b07de 0x3b438b879108f2) (w 0x11408c87bf017e 0x12e400a81c101f2 0x9420885750da6 0x104400a84b90346)) (q (w 0x231201cc5750da6 0xeb41d9885f09b2 0xd0c0fd836f0c6e 0x73c10a808500be) (w 0x64c08c831b07de 0x5fc513872d030a 0x542598519092e 0x16a022c795037e))) (q (q (w 0x8543e640df82ea 0x3e63c88479039e 0x25520abc5a70911 0x4643a0814f05ae) (w 0x269428b83ed00da 0x3b438b81570f36 0x15d43698411002a 0xf5423c8795037e)) (q (w 0x1b615687830f1a 0xf5403680f90e59 0x37c001878d00f6 0x6fc01c80450f22) (w 0x2fc07687170f06 0x10442ba87bf0da6 0x78c1904025804a 0x13ac2c18af70d96))))) (q (q (q (q (w 0x1e543c884790d72 0xf541b884b90966 0x1e343cc832d0742 0x945908459004e) (w 0x1c5c3c187bf017e 0x1b4c208801501da 0x6aa012c43f0aea 0x941268755041a)) (q (w 0x15d407687170da6 0x249441e83f88073 0x22dc3cd86c50586 0x1c5c3cc807b0032) (w 0x1e0c3aa843f01da 0x218c0c3830e808b 0x1adc50c87410312 0x1e4c28085770402))) (q (q (w 0x1f3c010875508f6 0x83404586410ca6 0x3b438b81cf0eaa 0x114228878d07aa) (w 0x934120872d0072 0x15d43df86d3004a 0x15d45c440258f06 0x268406c84368073)) (q (w 0xc022c015144e 0x942ba86d30822 0x14bc29d846c80db 0x104401c86710046) (w 0xed41d6836e80f7 0x1b4c208801500f6 0xcac4cb407b8aea 0x2aec0a6880314d2)))) (q (q (q (w 0x83410a872d05b6 0x1adc48585770eaa 0x1e4423684eb03ca 0x1ec25c84b30f2a) (w 0x1efc07687170da6 0xe43cc84110aea 0x1e0c036878d07aa 0xca4550862480f7)) (q (w 0x242c19b819b036e 0x1adc47c89b913de 0x1b2414d86870d42 0x12e425987950f22) (w 0x22e3c9847b0dfa 0x15dc10a81750e59 0x843c9829b0d6e 0x1e3403d85430116))) (q (q (w 0x3b438b87bb00da 0x15d43df86d3002a 0xe43cc81710822 0x85404d406d8dfa) (w 0x1e443968aef039e 0x1ee08c812d0256 0x22e001808b0f19 0x17a431d868b07f5)) (q (w 0x13d42ef82b50aca 0x73c10a807b09ee 0x4ac3c8872d08f2 0x1ee08c80e3025a) (w 0x8c09c824109d9 0x54076871700f6 0xcac18d87830dfa 0xcb401380590142)))))) (q (q (q (q (q (w 0x1b4c3df806d0822 0x200c103407b8aea 0x2cc020409b8482 0x12e43ca40418102) (w 0x1f43aa81531682 0x139a059c01501b6 0x1adc431864307ae 0x93413c8755149e)) (q (w 0xfc05989790186 0x1cb40e782150082 0x8c3c884790136 0x540398115005a) (w 0x1c2011c0590142 0x6b4436403f82e6 0x1e543a08427000e 0x1d541ad82251682))) (q (q (w 0x35406d807d017a 0x194445e403f807e 0x1d543968741000e 0x87c12080d5017a) (w 0x5401f80850102 0x9c02c807b0046 0x1b4c3dd832d0656 0x1bf401280ed0e2e)) (q (w 0x1e0c20885750f7e 0x73c198402380da 0x93412087550e5a 0xcfc18c403f841a) (w 0x164013805306fa 0x215440a404187e6 0x1cb410a8015078e 0x464096812b0f22)))) (q (q (q (w 0x73451182f880a7 0x137c1de83d51046 0xc1d588150f1a 0x11e451383c706f6) (w 0x2792001c0150aea 0xfc00381550d42 0x1e5453884eb0e82 0xf0c1e583a3072e)) (q (w 0xc3c884b306e2 0x164013804100a6 0x1c5c01183f30086 0x94369801501da) (w 0x10442ba87bf0dfa 0x15a001c06d0f06 0xc4de4023849a 0x21a001c5750f7e))) (q (q (w 0x1e642a1825d0116 0x3b438b87bb0072 0x1b4c00a80030f26 0xfe20885750dfa) (w 0x15da020ca650f29 0x200c0958153006e 0x12e400a8241010a 0x1f8c09b872c806f)) (q (w 0x15b43cc8543006e 0x12e4022878d07aa 0x8c3aa82250082 0xcb4195802700b2) (w 0x1e4c23d803f0636 0x1bf4012806d0006 0x1e0c36987bf0822 0xe2ba80ed0e2e))))) (q (q (q (q (w 0x50a011c229033d 0x179c3fd86270bba 0x62c1138a3312de 0x217c42488630baa) (w 0x1e642bb86b70d7a 0x15041148073069a 0x10443df86d3020a 0xc2ba80ed0e2e)) (q (w 0x962ba87bf0ada 0x158424684eb1379 0x1c5c11488a3020a 0xc07685750f7e) (w 0x127201bc0250f2a 0x1ae40118491087e 0xdc01c879909d6 0x8a43df81051146))) (q (q (w 0xc2ba80ed0e2e 0x251a001c0250f2a 0x14442124025868e 0x167457681cd0a86) (w 0x1e3423285690ad6 0x1f7a01bc7930032 0x12d43c983cd0ad2 0xe613e84651032)) (q (w 0x1bf40da88dd0ff9 0x119425484b10f2a 0x14540888188807f 0x108436285f304c2) (w 0x1e5424a86a90aca 0x15ac01c8717039a 0xf5401f879109e6 0x1e0c23280190f1a)))) (q (q (q (w 0xe63aa874104fa 0x269400f84b106f1 0x7e23287410072 0xe625885930df9) (w 0x1e5437e81011699 0x48c20f850e807f 0xfc25d87630672 0x144429d879309c6)) (q (w 0x643c6859d0342 0x1e5401c879108ca 0x1e5401c846d0f06 0x132c4d240398b02) (w 0x119400f8039162e 0x65437e401f8eaa 0x73c47787170f8e 0x2bb44898af70d96))) (q (q (w 0x1e441ea85690902 0x14ec3c987830f2a 0x21ac2ce81a10e5a 0x132c23289a50f1a) (w 0x2c1a01cc461003e 0x27ec032403f910a 0xfa020c0fb0296 0x16444d2846513e2)) (q (w 0x18f415e85750082 0x12842b48a910d8a 0x2c2c28889d9003e 0x11843aa87410b02) (w 0x3c43cd403f8072 0x1e4c01c8465007e 0x10e02784ee8083 0x1e6a022c46510d5)))))))) (q (q (q (q (q (q (w 0x120401b403f807e 0x131401f80450f22 0xe43a0827d0082 0x2c5c4d240378eaa) (w 0x22201cc465006e 0x2a6a01cc039098a 0x1d542b587170a86 0xe601c86fd098a)) (q (w 0x147c31b84df15fd 0x8c408c89fb1596 0x83c22f82591422 0x7c396856b0e2e) (w 0x1e4c40c879b134a 0x1d5401b84650072 0x28c1cf845e803f 0x119440c89a50ad6))) (q (q (w 0x222c0d786d4807f 0x1cb400f81d70a22 0x1d5412c82bd007e 0x119440c89a50f36) (w 0x134401c8793006e 0xe43c98819134a 0x22200fc465006e 0x16ec2b4804b073e)) (q (w 0xde00c801f0b02 0x132c01cc4550e81 0xdc01fc0190f36 0x4645088088806f) (w 0x1c5c1f286371582 0xfc25b845f0ad6 0x132c3a080370e5a 0x160400c85bb0f36)))) (q (q (q (w 0x109201bc01f0eaa 0x27c3c6841f08f6 0x7c01b89a50b52 0x1a4c0e78a770f26) (w 0x138c14685150d9a 0x27c3aa87950e2e 0x1cb402487930b52 0x7c01b89a5021e)) (q (w 0xcec24c403f8ad6 0x18c2f8810d03aa 0x1e0c47783d508d2 0x66433f885101fe) (w 0x1c5c3f2828d0d96 0x1d5423c856b0f2a 0x1e3400f89a50b52 0xfc3c8813b006e))) (q (q (w 0x10605b800a807f 0x1bf400f85a90b35 0xdc4d28755007e 0x9ec1ab8582803f) (w 0x19ec340881b0d9a 0x1bf42b58717122e 0x269423287930112 0xde3ca84eb0b22)) (q (w 0x3042b580430095 0x11941fb879b134a 0xdc01fc569003e 0x11942da8b16806f) (w 0x2692021c79b003e 0xfc0218591002e 0xa8438b40178ad2 0x2bb448986c50076))))) (q (q (q (q (w 0x1e5400c847b0ad2 0x7743a0803f0f26 0x5c01b879b0b56 0x5e2b5801f08ca) (w 0x123a00fc537114d 0x43c0254037864e 0x20d41f381ea8077 0x30401d8038807f)) (q (w 0x158402784168073 0x13ac1798a850dfa 0x160438b846d0fbe 0x10742a0876307be) (w 0xee2b585910882 0x22ec37e80490f21 0x1d8c1ef803d0552 0x13c23640438a82))) (q (q (w 0x1b2c33f8043007a 0x1c5c15487e50dfa 0x1d542a083df0b02 0x10f424384fe8087) (w 0xb0c0e7820f03d2 0x1162b587170eaa 0x114024c3910e59 0xfa2022c79b07d2)) (q (w 0x10c3ca804509ca 0x10e1ef82d50ad6 0x63c060853f0e81 0x164401d846d0f1a) (w 0x20f43ca857b0b02 0x1161ef803d0cf6 0xa0c27e82d90e81 0x15ac57687170b12)))) (q (q (q (w 0x564022879b0032 0x1a0440d86cd1042 0x1e5404f803d0cf6 0x150c3c9804307be) (w 0x1e4419a879a807b 0xe44254872d0866 0x258c0b187170dfa 0x10c01e85b50ad6)) (q (w 0xf61f487930af6 0x1161ef84491385 0xec3cd835d1385 0x10c3ca80450f1a) (w 0xd7a01dc3df007a 0x414174847906aa 0x8440e787911072 0x2c1c39684a90dfa))) (q (q (w 0xfa41c8816312c6 0x15ec3b1878d079e 0xec2da83df0fbe 0x17f4025403d8086) (w 0x94401d85b5007a 0xee1ef80430af6 0x1b5428189df0ea9 0x15ac3a0871704e2)) (q (w 0xec00c80c10f36 0xe3201ec3df002e 0x11c3cd80bb0a22 0x13e438b8755051a) (w 0xf45768b550ad6 0x1e0c01d84b507be 0xc1c2e4403d802e 0x17bc0ea82051006)))))) (q (q (q (q (q (w 0xd4c2f882450a16 0xb14365872d027a 0x2ec3a082b9058e 0xa3451e88b70582) (w 0xec27c87550c2a 0x2bb43c684d3002e 0x16443c183df0096 0xf43c88479160e)) (q (w 0x1d5428884c68087 0x2c1c22784f90086 0x12c57680170076 0x1cb2021c03d07be) (w 0x1bf4122828d053a 0x13e44c4857f0eaa 0x16a45838479089e 0xf43c880430f36))) (q (q (w 0xec25a83df09a6 0x1e6c12486fc807b 0xa3423c80cd053a 0x2c1c27c87550092) (w 0x10e25a83b90f22 0x1bf411f82210ea9 0x2bb458382430afe 0xf7c25a83b90096)) (q (w 0x35a022c03b007a 0xc7c08281030b82 0x175c1f581e10512 0x74c0ea866f0c5e) (w 0x22dc24586cb0d9e 0x16d43aa828d0446 0x2bb45838541008a 0xf3c021880b0dce)))) (q (q (q (w 0x12d41dc804b0f1a 0x15ac01d803d07be 0x16d41278804808b 0xa3431587550406) (w 0x1cb40e782130d52 0xf3c02186e7008a 0x12c3c884790f1a 0x12d41ef8b070772)) (q (w 0xbe201ec03b007a 0xf0436a88490ad6 0x1e5427580170072 0x643cd83df0182) (w 0xe601d8309007a 0x1c5a021c3090075 0x1e4c23d856b0a9e 0x13ac01d872d003e))) (q (q (w 0x1e341e7803d0f2a 0x7e1ef803915da 0xaa43aa823f0985 0x15ac14c87170dfa) (w 0xf43ca803b003e 0x7c073879a803f 0xf43ca8043002e 0x17ba00fc0390f1a)) (q (w 0x17240858429011a 0x75418f867f0c0e 0x1b2c362819903a6 0x1f941468af7150a) (w 0x13ac00b83630eaa 0xf3c01e879508f2 0x5c23b8150802f 0x5e01e803b0e2e))))) (q (q (w 0x1e341ef8aed0ad6 0x151c0d9864c8073 0x19ac30483c51252 0x29c33f86a50b82) (w 0xc7c19281d903b6 0x2a1457b86cb0d9a 0xec1a687550b06 0xf43ca847909d6)) (w 0x87 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,51509836397075922584012077490728321048),(1,1753209),(3,229256563482677),(4,119857707450523),(5,119857237680279),(6,7416460412427028340857),(7,7527145383217088184475),(8,89464975092337560468619289),(9,64473561576999749432685049346540142616),(11,5172630998385737715725853468090453),(12,2089179),(15,1121523866067247189),(17,544964695325745172),(18,129207046275267),(20,14943574136288721772588),(21,27179466782),(22,13020446739),(25,945878073062303178507988336680),(26,69293757928318545738027149626932740120),(27,881511234578519723293373120548),(28,77078208460866649714384981),(29,136902620454997),(30,136905371918421),(31,1032549590962364972152597585956),(32,119859452272791),(33,616552172615610818872396628023),(37,136904634491092),(40,108208011521562439939194918),(42,873797844385112213),(45,574473698879504701157432172697),(46,1116998272919437369),(48,77078319276470424458231998),(51,17114521798),(52,968380583385440407),(55,117658684162199),(58,15571149015),(59,129208120066218),(60,77076917053675704140742808),(63,986394983572717723),(65,1603410122285318257),(71,92367500042293),(72,7018411948854286449054533474811925),(73,77380144857966262361792681),(74,1148547663124029642),(75,563006582632587305),(78,9408924974860211888323),(83,218257487749171),(85,53175285961242823747539360430483111965),(90,127008023060649),(92,544971292999589929),(98,29231214808626033813761762493379106538569716686866),(99,210015244001311),(100,115464222261397151128420383),(101,8523364152534212223097),(103,132506722296009),(105,16644735128),(110,1053946778960019610),(114,631422266524083873872883318952),(119,15237474504785585840163),(121,4095519484876188532764),(123,1058448727910678691),(126,1878047777616207907),(131,1603343596663513133),(132,22971509232241996432949276),(134,1992455547536340697118),(137,229256563843149),(141,1711473424000327788),(142,11363757365882918445097),(144,1612350795918204963),(147,51509126458268619621345078602902077468),(152,127558852468905),(159,16980181113),(163,981890834189705397),(166,1049443179064270998),(174,140203907539137),(176,7084306412612870471737),(179,4766935774263393062232304699900057),(180,4464382312605236477972),(182,572017632728301606),(183,11476992165),(187,77078319276470424458477751),(189,126941897095516477280682037),(191,8560118007651766681736),(196,105565600006207),(200,9372081002115880681535),(203,8892389092256921264297),(206,115463336817676664395079716),(208,1153061707239088311),(210,96718677547956825762406441),(211,2072628),(212,104465954168871),(216,1711496514147663997),(239,13909408017268712341533),(242,126035128889809657284673589),(245,126034317106945981642252308),(252,1085498367852109997),(254,93696215424967663082061846),(255,206721072414841),(260,1612350795918270511),(275,208915598319661),(284,195728975388740),(286,968380035307593881),(295,1153058407294967977),(301,195719647174733),(308,968380584794800279),(310,108208159068432950658654246),(317,1630372891680661578),(319,1711436585461260333),(322,13909417057456738754619),(333,1878069771271569461),(335,122060220588056),(337,11363739314099469885459),(338,1468220762355195973),(339,13423255673),(341,1751970081485447198),(344,9372081028507381481530),(347,623993415739049336377846349980),(349,213312839983132),(357,11437846116896015900694),(360,115463853326510728799469599),(367,1144019870952112191),(376,126941897095547263807635509),(378,864791195288543289),(379,132506655056073),(380,1711470125062791276),(385,954873085051215936),(386,4612231004564197171256),(393,1139541563380555949),(394,9150449850652828827709),(395,1071986469458469059),(398,195717969240100),(401,139653682085999),(407,13422764117),(409,7932973754488771240105),(410,38387342839913744695730217),(420,1878141240735129653),(423,51177793126404014430159200165374083108),(424,126455917600820),(432,9371900854832250650687),(434,15503974566),(437,7933005280785607237785),(438,6247190154822971281194417232568344),(442,968378385771700377),(448,8892380109246989394082),(452,4612231004014105788445),(455,3431499767861364490268),(456,14429905049),(461,4686036005156035461182),(462,1148550411030323383),(468,130303403532450),(488,752167665607172152),(489,196825936879654),(493,218259165700130),(504,127007217606819),(510,869297544702009494),(515,122060220735638),(517,1720444884026400815),(519,129208120172710),(525,16644636824),(535,130857723322591),(536,16108044397),(538,14228717689),(549,3431499767861028945948),(553,3984938117768413618217),(557,544968543952085028),(558,138553297944788),(560,16107151469),(561,11437846116896015368230),(566,139654890127590),(567,427891448395186206),(577,1720444884227727407),(578,8458710699116307488826641302667292),(589,1720444882751332383),(594,115463853326546462927396895),(607,1148550411634352315),(612,115463336817676664797782057),(621,1711436583984865309),(640,139104127639708),(642,139104396091548),(644,138554573168874),(645,1071985916682657955),(646,1071983718397567145),(649,14353287334228782489646),(652,69822882502625414641688712),(658,945824577541351404649922805790),(673,15704498285),(700,138550612820052),(728,1080981572541161584),(736,213859441066002),(738,216058464321554),(740,218257487577106),(743,27447902238),(746,3481897),(747,3547457),(748,1148547113099509926),(751,213310356422684),(752,167680623869980),(753,217708402933788),(754,1878059875398467634),(755,222656205258780),(757,26105724958),(758,342298863400632348),(760,231453774987314),(774,1148521271623344298),(781,3219755),(788,3416379),(799,3416411),(801,229254751731762),(813,3252549),(817,3187019),(826,191869879681052),(828,1071983719337238694),(830,544994935116832809),(831,3449189),(833,126456051343399),(836,1603340847884443689),(837,3481959),(839,3416427),(844,37480832969676653955743772),(850,3481969),(852,227055728476210),(860,563016481458847800),(868,128658296414319),(877,1148550411634155686),(879,109411956125732189210689578),(991,16644751572),(996,118210789040281),(997,1071986469458452675),(1002,26307051550),(1003,297262866455838738),(1006,100067638714425),(1009,1711436585125814325),(1011,1720444884026351671),(1015,3383607),(1016,3088695),(1021,216059135492124),(1032,1148557009375576286),(1033,140204713058526),(1041,1071985917487964323),(1042,102266796671027),(1046,1720444882952609847),(1048,1040449724912951449),(1050,195719982514212),(1053,24093073464),(1054,3383679),(1055,4686017992406457630776),(1058,1148524020133961878),(1060,3416445),(1064,1603350194404778020),(1065,25569468472),(1067,210564597424183),(1068,572023680512041015),(1070,3449209),(1071,3416421),(1073,3416373),(1077,140754603008222),(1085,1612358493171146822),(1092,1711436585461358651),(1095,3431499767861029085228),(1097,1720444882952658999),(1100,27918278712),(1101,132506722296023),(1103,130857387474983),(1104,118210990366873),(1106,1148550411634417830),(1110,1148524020133863590),(1123,208915598762044),(1124,195720251088973),(1128,1612358492768493606),(1135,1720444884228071518),(1137,756688308402659385),(1138,11363464596172608708628),(1140,1612349146650828835),(1142,881506398875245757379910189092),(1143,3449191),(1148,1612350796187099206),(1151,563016480049299512),(1152,563016481123303480),(1157,206716306726965),(1162,1148557008100139191),(1164,1720444884026400827),(1169,1657393389933281360),(1177,15705358435),(1183,1040437629345521833),(1184,107606351922296704683540516),(1192,1058450378654703779),(1193,1720444883825385566),(1195,855787295844130979),(1204,11437481256048577101871),(1206,130307832766626),(1208,1148548761762881719),(1213,77378373745326615895974041),(1227,14966882499),(1228,1085498367583789254),(1233,11437260581316170539046),(1244,1612349146919657510),(1245,4685815302932482326556),(1253,968378385838825625),(1255,122060220588185),(1256,1693459025088544889),(1260,131956831412335),(1261,1085496718383702214),(1262,1085496718316462281),(1264,1603340845535633449),(1267,10921224623563372568612),(1269,11363577187812761837597),(1273,208915598368813),(1276,140203236450487),(1290,16644751560),(1292,15839617194),(1295,138554371817629),(1297,209463542431794),(1302,26106159122),(1303,115463853326510728799469615),(1305,14021128846211247677481),(1306,1720444880804896791),(1309,115457101651563058035015710),(1311,1711436583985127484),(1312,1878054926387961875),(1313,1148550412104114359),(1317,8191322751511396016295),(1319,206716306726967),(1321,1720444883825385534),(1322,1720444882751307807),(1324,10920765256401179451430),(1325,1085498367583641769),(1331,11363685296194319745077),(1341,107605761446326966176481300),(1349,11806407135271785529389),(1352,1711436585125814331),(1353,1720444883556638767),(1355,1720444884227645487),(1363,206716306726953),(1367,11216124833512066236456),(1368,1720571878760570927),(1374,1071986469458370723),(1379,968374537346662553),(1380,1148520721666203814),(1390,14899929289),(1391,17114521801),(1393,140754603040983),(1398,119860995530845),(1399,195720318345284),(1420,15503966423),(1421,111613517856939),(1431,7896071247043240837177),(1437,5030517960476306921193488325591202),(1439,1148547113099706558),(1441,563016481458626613),(1443,544996034964029478),(1459,74962256307203669542961260),(1465,12483518613),(1470,138554573144173),(1477,139650460450984),(1478,1711499815500619836),(1480,1135006073419169829)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2438909 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x1c5c229824f0df9 0x1cb4021856b0b56 0x2bb423c83cf0072 0x12c3c8846d0f1a) (w 0xec1ef8581003e 0x7e01e879509d6 0x1c5c00b84530e59 0x12ec37e879509d6)) (q (w 0x2bb401e858108da 0x1e341e7879108f2 0xec00f84af0096 0x25ea00bc56b07be) (w 0xac313401f849a 0x15dc3f881fc8073 0x7da01dc22d023e 0x58201ec125057e))) (q (q (w 0x14ac2ab404391c6 0x11e23b8002808b 0x3a024c04104dd 0x3e0b2837b1636) (w 0x9da025c1cf145d 0x2dc00440418082 0x13e0ae80028013 0x21aa029c5a715c5)) (q (w 0xb6459f40578b4e 0x18e0ea85c880b3 0x1960358477080d 0x60eb80010069) (w 0x4ec12b81a911a1 0x1e6400b8772806b 0xa343aa40178ace 0x255a036c5850e2e)))) (q (q (q (w 0x5a020c0f50082 0x643c640178ad2 0x15e23b805680e3 0x1352030c01700c1) (w 0xf42007c4d7001e 0x1ed4102820b041a 0x9da03dc0170a22 0x9b2004c26f0012)) (q (w 0x83429e87a31076 0xb7410582050232 0x1f600b85110f6a 0x3740b580210015) (w 0x861d885568017 0x1e5a040c0170f7d 0x1ec3d14085802e 0x21742bb808480f7))) (q (q (w 0x1ec2a1806d0d96 0x82c097820d12e2 0xff416e8205046a 0x287c4b682b680f7) (w 0x1ec29a8020810f 0x4ac0438149029a 0x81411a83fd0416 0x2c024402185ba)) (q (w 0x15dc028400b81ba 0x12600b88ef10ba 0x2d1c0ac84cd0f39 0x2e3413c83150c1a) (w 0x1f402486910d96 0x8d45be80610a22 0x46409a83fd0042 0xb74102820d0416))))) (q (q (q (q (w 0x22010c0171266 0x82c00c802101ea 0x20c5b3400985ba 0xefc0308021828e) (w 0x1adc42f8b7d0032 0x814106812f0aee 0x2416e820b010a 0x842df4049802e)) (q (w 0x1adc42f8b7d0032 0x814106812f0aee 0x2416e820b010a 0x8600b80490342) (w 0x25c2024c54300d9 0x2140108531008e 0x1041b240098012 0x6429889710016))) (q (q (w 0x19fc344402185ba 0x9043d087050e3e 0x12403780030d96 0x844b88a4308ee) (w 0x2c0208ac90a86 0x6416e80090f32 0xe72010c535002e 0x8dc0f8807908ee)) (q (w 0x6400580411592 0x86004802105ba 0x18403c83bd00cd 0x840a3823703e2) (w 0x2400580411592 0x20a023c01905ba 0x22b42bb86b710be 0xefc2df81a080a3)))) (q (q (q (w 0x5c16e802100c2 0x22b40288b6680c3 0x845be808500c2 0x2c0208ac9041a) (w 0x11c00c82dd0012 0x1a42044009802e 0x2af423b8383076a 0x8602787548017)) (q (w 0x13ec296842f1021 0x8601080848083 0x1a2023c0030109 0x106c1da83471046) (w 0x11dc56e84010806 0x1462968047002e 0x34a030ca910e81 0x8bc4294069802e))) (q (q (w 0x1e5c3cc86e700c2 0x8426f8051002e 0x293c396406f8082 0x212408d879880f3) (w 0x1ee17380790d6e 0x1e5c03d8477139d 0x137c020802100de 0x146023801700a2)) (q (w 0x1c5a037c2a713a1 0xa9c3a086fd023a 0x1e6403786b710c6 0x229436d879705ce) (w 0x1be00b80410042 0x1ee23b8a4b0b45 0x1f63a083490e2d 0x12b4099807b1429)))))) (q (q (q (q (q (w 0x3d41da89db1332 0x25429684d700de 0x1762037c01700a2 0xd2c44d89710702) (w 0x1bc55e804708ee 0x392037c0510a5a 0x130426c85570306 0x14b41a083b5075e)) (q (w 0x1bc028802105ce 0x1c1a033c067002e 0x5c3da874b0172 0x14b423b897080f7) (w 0x1adc48587168107 0x10d2043c79900fa 0x22600b80d306d6 0x21e043857105ce))) (q (q (w 0x75c32183cf0af1 0x1e4423c874b0e6e 0x643c680790d6e 0x1bc0338085010e) (w 0x6e2045c0410042 0x86431382eb007a 0x1cb4014827d03ae 0x18427b87410312)) (q (w 0x1fbc2eb87910116 0x1adc35a86bf1092 0xb9c00c878d00f2 0x19c04280870276) (w 0x1504020802100de 0x1e6403e889880c3 0x18400b82e700ba 0x19c0208021010e)))) (q (q (q (w 0x149c4744061810a 0x1a2c321803d07b6 0x15dc35a87ef0d7a 0xc7456f8710807b) (w 0xf40ec80a70212 0x13d401485e30d3a 0xa34148828f06a2 0x643c68591098a)) (q (w 0xf203cc84910be 0x73c01485e30d3a 0x110c38b84f714ce 0x131403c8587088a) (w 0x212403688630b22 0x1e4417380190f1a 0x5c173805d0e5a 0x150402e87991132))) (q (q (w 0x1bc020802105ce 0x20c04280670276 0x30a014c01700c2 0x2c01380e100aa) (w 0x1354007826706f6 0x11dc2d18abd09ae 0x65c00c804108ba 0x144030802900ce)) (q (w 0x2e296802105ce 0x144005809d0049 0x1e5c00180290ae2 0x5c2df400b802e) (w 0x6600b8572801f 0x106a010c0170b71 0x5c59d4029802e 0x10600b8176807b))))) (q (q (q (q (w 0x31200bc0170069 0x5fc0e5403581d2 0x1d52028c12f0a32 0x14202ac717044a) (w 0x296a00ac0150966 0x12cc09840518a66 0x186044808080bb 0x1e32025c2150095)) (q (w 0xe1c3c6406786fe 0x1e6238878c80df 0x1e3203ec3850f19 0x115c3c640838132) (w 0x1fe03f878c810f 0x1e32044c4390f19 0x10ec3c6408b886e 0x2560e9836c811b))) (q (q (w 0x28fa019c0330379 0x204a04cc3cf1446 0x4842e7409b88ee 0xcf432e86610b8a) (w 0x7ec29e889e813b 0xf6c2f1405f80be 0x2365b9808c813f 0x22a050c9cf0101)) (q (w 0x1fc04440a386e6 0x714299805a80ff 0x2d4001405b8972 0x2ce03e84d4814f) (w 0x21200fc2af003d 0x146c0db40b78fba 0x14142d9801e8173 0x16c049401f838a)))) (q (q (q (w 0x9e033802680b7 0x1352033c4d503f2 0x14e40594027804e 0x276c1d780448127) (w 0x148c092816c808b 0x1bc26a40bb859e 0x22e03e808a80df 0x1cb205ec3bb0f91)) (q (w 0x1e6c3aa832310b2 0x3062b1842a817f 0x1e4c3c886df0f29 0x1de1f880768187) (w 0x1cb200ac2410029 0x18a062c7551126 0x1404013406383a6 0x33608289e6804f))) (q (q (w 0x1fec15d832515dd 0xbb2069c7d50bd6 0xfa06ac2ef155e 0x120c086403f820a) (w 0x28bc29240d78936 0x36641e87ef0936 0x23b200bc06b002d 0x10d206dc67b0c56)) (q (w 0x18437e40dd816a 0x15dc11680bf01bf 0x37c39640e18eaa 0x118a06fca4f154e) (w 0x19e419740e38ade 0x1fbc00180e30232 0x1cb41618a4f0d6a 0x14442b687730eaa))))))) (q (q (q (q (q (q (w 0x4140d340e38f36 0x2a9c35e85d50282 0x46437e822d036a 0xc21a86790a1a) (w 0x1e542b6875501c6 0x5439640e38a22 0x2a9c52786e70dfa 0x1dcc3aa8419086a)) (q (w 0xc20c829e802b 0x165416184650e5a 0x1ad441e80e30b2e 0x15b43b98755002a) (w 0x1e404440158f36 0xc4c01380870106 0x35c02681ea804f 0xb1c161846f01a6))) (q (q (w 0x20fc2ca840d020e 0x1c5c24180fd168e 0x1dcc3ca879113b2 0x1adc42f86b5107a) (w 0x542b780550aee 0x2143aa856d0f36 0xb2c4e78068802b 0x11bc06886b50fde)) (q (w 0x1361fa84650a42 0x165c16382c508dd 0x20f41fa8755009a 0x15bc02a85770d6a) (w 0x136001856d0f26 0x1ac08c83d30811 0x32c0344083958e 0x1e0c2328b188113)))) (q (q (q (w 0x5a069c04d08ce 0xae4086820b0ade 0x294c549811901d6 0x1794345883d1372) (w 0x38435b86bd0d6a 0x1e4419180bf10b2 0x1dcc3c183cf01a6 0x119c23587550f26)) (q (w 0xa00bc56d009a 0x224c2b6872d0112 0x254c3c886b5107a 0x5c3c986b5107a) (w 0x15b406f40178eaa 0x20a00bc755002e 0x5c3cd404d80f2 0xb4451d4017810a))) (q (q (w 0x22641e87ef0107 0x2af403f808700cd 0x1664288846500de 0x1cb442b84fb0b2e) (w 0xb0c00b80150f36 0x1ad2033c72d0f36 0x1e4452780bb0112 0xb0c033874103ae)) (q (w 0x277439687550432 0x10d4040879b07ea 0x19e00b80150ada 0x1a404080790141) (w 0x19e04280670ada 0x362037c85d03fd 0x1adc35a864308f2 0xf3c0e78a4f0586))))) (q (q (q (q (w 0x1d543b9872d0e2e 0x1e6c05b84c50a82 0x8643aa407f810a 0x15bc03f40878e5a) (w 0x19c00a80170ada 0x1bf401f879080cf 0x1adc42f87730e2e 0x1843aa89d1007f)) (q (w 0x15b421a808113ba 0x15bc0338015002e 0x17c2024015810a 0x1fbc23c8791068a) (w 0x15dc35b86b50c86 0x1cb40e78773079e 0x1c42b68081086a 0x15bc02a80150e2e))) (q (q (w 0x27e401f8576802f 0x5c040875500c2 0x542b7856d00aa 0x11940514015810a) (w 0x36a00bc8df04f6 0x15b4034403f8d52 0x2904188809c80ab 0x1e4423c887b0c86)) (q (w 0x1dcc21a8415016a 0x1a2c35b83f50ada 0x1c5c25281cf0d7a 0x15dc35a87ef107a) (w 0x3409f405f8006 0x5402a805f00cf 0x1fe03c808a80bf 0x2da02fc05f0e59)))) (q (q (q (w 0x15402f808980ce 0xd64009405f802a 0x740a2854713c2 0x191414b81790576) (w 0x8c2f5845b015a 0x16040e784a5020a 0x1adc42f801505ce 0x1fbc35e85d50d4a)) (q (w 0x15dc35a883d152e 0x7603380148027 0x1bf400e80130e2d 0x17c12c80730e5a) (w 0x15400a808900aa 0xfd400040138f2a 0xc16882c90fce 0x20f43f7872d0e82))) (q (q (w 0x20942bb86b70d6a 0x1540398013016e 0x228421a40018ade 0x154000856d0102) (w 0x286403b83a88003 0x43cd401382de 0x5402b80028003 0x27ac0ad401d8002)) (q (w 0xa9432e861b0ff6 0x30c46488f911d2 0x1b241048aef020e 0x18ac34884310f26) (w 0xfd402986870cf6 0x105432186a90be2 0x73c1e784790006 0x1c439687730f22)))))) (q (q (q (q (q (w 0x2dc00080150e2e 0x763ca856d003a 0xb6c2cf83bf1229 0x5400085a7003a) (w 0x76042856f0003 0x212029c8a100b5 0x1a400f8053086a 0x15b400a801d0b66)) (q (w 0x28200fc56d0102 0x1d02029c069017a 0x2e2a02bc79b011e 0x74023809b003e) (w 0x7411e8054803b 0x762b78015008e 0x9642478325069d 0x114c02b867b0c56))) (q (q (w 0xb9c2c084790d52 0x404d80b7002a 0x73c00f86fd020a 0xf3c38b801d0e5a) (w 0x11ec01f40158ee6 0x103a01fc3cf020a 0x15c2958abd0266 0x1e4401f879309f6)) (q (w 0x1c5c3b981cf002a 0x2dc00f86fd0e5a 0x56000809b003a 0xa01fc2f70869) (w 0x14bc0134015802a 0x1dcc19a8790804f 0x7c3c986fd0e2e 0x1540138b8a80ab)))) (q (q (q (w 0x1e6c21a872d05ee 0x54038801d003e 0x2142b680030002 0x5600684348003) (w 0x15bc000401d80d2 0x12c26486f08003 0x23fc0578168803f 0x14ac0594027852a)) (q (w 0x1b9c11e874080ab 0xbc235842c80af 0x1e62011c02306ee 0x400c405b8002) (w 0xb4454b87d48033 0x19d4226405f839e 0x2bc05881ee80cf 0x11fc008803680e7))) (q (q (w 0x5040948005012a 0x16082819d0376 0x1844313865b0dfa 0x13dc27a85e70bc6) (w 0x175441e805b09b6 0x1ad442f884910c6 0xf7c2bb86b70d7a 0xb9c38b84930032)) (q (w 0x12943ea401183ea 0x218c42f8005006f 0x1fbc41e86bd0baa 0x196c30887fb0d6a) (w 0x13d42f386270bc6 0x15dc35b884909b6 0x7c37e807789ee 0x175441e87ef00b6))))) (q (q (q (q (w 0x15dc00886bd0d6a 0x124c00c83df05ce 0x1cc03340118e2e 0xaac2058512803f) (w 0x19e24d86990bbe 0xbb418582c50fad 0x29405481d30182 0x23940f3848f0062)) (q (w 0x7c033828b14ce 0x1adc31f886310be 0x20f424d86bf0bae 0xf200fc5770d6a) (w 0x3dc29584a7062e 0x45c3d582b90232 0x5c42748a8b14b2 0x43af870709be))) (q (q (w 0x17fc01785c88063 0x11fc23e80910856 0xe2c2478a7b0abe 0x6e00d8393072a) (w 0x1d7c54580310321 0x175c00d801f0002 0x217c431863f0baa 0x1adc35e86bf04b2)) (q (w 0x2e443af857700f6 0x641ef87b10e0e 0x6e00080110e2e 0x1bd4002804b00ed) (w 0x1af42ea886310be 0x184435a87ef107a 0x178c32d85e70c4e 0x15dc35b884909b6)))) (q (q (q (w 0x1f5200fc4f709ea 0x7c0bd849b058a 0x212441e84db0ff6 0x15dc35b86b510ba) (w 0x6c27a84f70926 0x1c5c00c83df0022 0x140ce80368023 0x1af42ea8863020a)) (q (w 0x1f8c35a87ef107a 0x179c31386110ff6 0x212411385e30cb6 0x15dc35b885f0886) (w 0xf7c37e8901088a 0x64008805b0926 0x150a002c79b0e2e 0xda008c4df008a))) (q (q (w 0x110c39687fb0096 0x1fbc41e80110b06 0x212411384db0d6a 0x71402884ad0d6e) (w 0x16c38b80050f2a 0x13d416285ec8023 0x1d6c3f1817b0936 0x135200dc22709b6)) (q (w 0x137c2958553075a 0x12b4010806d0092 0x212441e80110036 0x1c5c35b86b510ba) (w 0x15dc000805b000a 0x28cc37e40058f36 0x137c02a85428023 0x4414a844a8037)))))))) (q (q (q (q (q (q (q (w 0x212411380118b0a 0x15dc48086b710be 0x1c5c02d801b07be 0x163ca8019000a) (w 0x1e5425680750005 0xbdc0014005800a 0x151c08280b88037 0x196c1e289411246)) (q (w 0x1fec2f186270cd2 0x13ac35c84430bce 0x1af4352885f1686 0x1adc424827f09b6) (w 0x8c2f5401f8aee 0xc742af8561145a 0x18fc082867d033a 0x1ad441e86bd0baa))) (q (q (w 0x198c2bb86b710be 0x13c422189008043 0x177c01086fc8047 0x9fc275801f0536) (w 0x8c35b884909b6 0x17c396401f8aee 0x9fc17c87fb127e 0x1d54424883d0fde)) (q (w 0x8c22286b70d6a 0x2d0c27586b90aee 0x641ef805b003e 0x1ae200fc0050e2e) (w 0x641ef84eb0022 0x212413f885f003e 0x1402d85770d6e 0x129401c40118e2e)))) (q (q (q (w 0x151c396851b0066 0x1d541c7893f1246 0x13ac5a1813b05f2 0x1fbc2c2829504fe) (w 0x1ad442486a5107a 0x1ae42bb86b70d7a 0x16c00883df09d6 0x6438b8005003e)) (q (w 0x1a744b48528800b 0x49c2a240118bce 0x1e6a008c1cf0022 0x12fc17c4005800a) (w 0x1e5400585430092 0x142bb86b71092 0x265c016401f80b6 0x19f44f08a2d0636))) (q (q (w 0x4439640218dfa 0x2544010813b127e 0xbe43c9805905b2 0xa6c2ef82790eaa) (w 0x8c13f84db0b0a 0x1fbc02d8b4309d6 0x1ad442f88490d4a 0x7c2bb86b70d7a)) (q (w 0x1644249801907be 0x16002871700e2 0x44c24289bb14a9 0xe22008c84913e6) (w 0x1a2c35b8011050e 0x15dc35a883d0d7a 0x16140be848c8023 0x2ac47f401f89ee))))) (q (q (q (q (w 0x121401582910c4e 0x178406a40219562 0x8406382c703be 0x212400f86bf0bae) (w 0x1adc089847910be 0x20f435e868b1562 0x223a010c5770d6a 0x96c07f80b1013e)) (q (w 0x1ae40f288510b0a 0x2124113885f09d6 0x8e23c85770d6e 0x9418d82390f95) (w 0xae0028790804b 0xff410580cd0df9 0xc1c0dd850b04d2 0x179c03186270a5e))) (q (q (w 0x44c17385410bc6 0x1c3a082d71562 0x1fa016c1cf0e5a 0xa5426d88ff087e) (w 0x1af434585d5005a 0x212400f86b5107a 0x15dc35b847910be 0xa8c18685c0805b)) (q (w 0xbe08280ef106a 0x1bf411d80250665 0x57c02b82d7005e 0x1294310852f0e5a) (w 0x190c24285e70bbe 0x1e4c001802d004e 0x218c1ef829b0e82 0x217c424801f0fde)))) (q (q (q (w 0x1adc089800708f2 0x1a2c35a883d1562 0x1e6c00c85770d7a 0x1e02d802b0e2e) (w 0x12143aa82c705e1 0x20f435e868b10ba 0x11e442f801f0d6a 0x962bb86b71092)) (q (w 0x23fc010810500e5 0x1adc43182950eaa 0x1e642a080250aee 0x1c3cd87170002) (w 0x1423680050f22 0xa6c3c940078002 0xf7c2bb86b70f32 0x1c00587170032))) (q (q (w 0x8c3ca40078002 0x1c38b801907be 0x143c880010f32 0x1e0008508800b) (w 0x102007c001001d 0x423640198002 0x2600080088047 0x212000c0010561)) (q (w 0xfc0404005800a 0x141c880b6804b 0x1411586e6804f 0xc0428717004e) (w 0x11043b94005810a 0x12015c583004f 0x1504010402d8ae2 0x600087430e9a)))))) (q (q (q (q (q (w 0x1d04008804d00d1 0x1e6c00286bd0d16 0x16c01685770f22 0x32407982ea805f) (w 0x20f42eb89f31232 0x1afc0ef84471092 0x15dc18286b70d6a 0xce3ba803184fa)) (q (w 0x7201bc2d108dd 0x14017801d805a 0xd840eb80828073 0x28bc01b403d8e52) (w 0x75c41e87ef105a 0x20f451a8484806f 0x1af435a81df0d16 0x15dc04b803b0d6e))) (q (q (w 0x1d0c39d87250002 0xc4393400185be 0x2ac4008803d006e 0x1ad4345883d0fde) (w 0xb41fa85770d7a 0x16c01c800105be 0xcc3ab4011805e 0xb7c01680010022)) (q (w 0x6017805b0072 0x97c13080351345 0x1fbc2eb801f118e 0x217c42486291482) (w 0x1adc35a86bf03be 0x9f40eb80990aee 0x1d343b0873908f2 0xb400087a50efe)))) (q (q (q (w 0xbc02d803905be 0x4602780018006 0x15dc35b88490361 0x16c000800b0022) (w 0x7e01684348023 0x1d043ca88890ea9 0x14ec2178018805f 0xb401584df0a86)) (q (w 0x7c0028071001a 0x15dc35b8849005e 0x602d80110002 0x4008c02d00d1) (w 0x6601680250003 0x11043bf82850e7d 0x24c2d884eb1202 0x400c88310aee))) (q (q (w 0xce03c89ce8063 0xd6002800d008e 0x1d043bf82850ef1 0x15dc4808441006f) (w 0xb40188543006a 0x440028019001a 0x7cc03e808c8063 0x9e400282330026)) (q (w 0x1adc21f88490b0a 0x137c02e85771202 0x1a2000c0310002 0x140168001001a) (w 0x60188019000e 0x2404220802d006d 0xc400084df0aee 0x19400140018032))))) (q (q (q (q (w 0x3400840078022 0x60028001000e 0x15dc35b8849005d 0xb421a80190002) (w 0x15c4029400180b6 0x740024007800a 0x182003c003000e 0x4e0038011805a)) (q (w 0x402182e106e9 0x1c0098003000a 0x1d5411686f88027 0x76597840d0033) (w 0xbe37f822d0ead 0x4c018c0870001 0x22840064007800e 0xc0168435000a))) (q (q (w 0x21140358002801b 0xb400a8005000e 0x2b7c0014013800a 0x4c0144015800e) (w 0x460088013802a 0x4600880130061 0x194181822d0ded 0xb400c8415003a)) (q (w 0x1c000801105ea 0x5401440018026 0x15c403040018002 0x1e42003c005001a) (w 0x9404380118042 0x42009c5410eaa 0x1d540018087016a 0x1e6c2a0800d0276)))) (q (q (q (w 0x1e02d801f000e 0x1212008c0330005 0x1a0c3c881fd01a2 0x224c0ef8013034a) (w 0x1a2c3aa872d0586 0x1ad43f7883d0d7a 0x15dc35b86bf0bae 0xb4008802505ea)) (q (w 0xba008c00d000e 0x1e4c1cd89010a3a 0x272c0b382b90a86 0x8dc00680010006) (w 0x33a002c027000a 0x1601680050956 0x1d543c882910909 0x1a2c41e80c508d6))) (q (q (w 0x1adc35e86b50302 0xbd42bb890111fe 0xb400d8027001a 0x1e6c0038011000a) (w 0x1b2a002c05b003e 0x150c003c02b00de 0x24038802d0023 0x14005800d0002)) (q (w 0x1c4011400580b6 0x14011400b800a 0x2b8c00480108027 0x4016800b0026) (w 0xc0068005001e 0x137c04984308003 0xb406580028013 0x24000400b8002))))))) (q (q (w 0x3740004009800a 0x1fc3c9400f805a 0x1ad4347883d002e 0x3c17a85770d6e) (w 0x34038879b0016 0xc0028795087e 0x3417a89008007 0x240018435014e)) (q (w 0x6016800b0002 0x34003800508c1 0x16c01680010016 0x42802d00d2) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1808 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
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
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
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
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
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
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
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
  intro h44 h48 h50 h52 h58 h59 h61 h64 h103 h112 h114 h122 h123 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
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
  have u72 := (R u103 (R u71 Z303 71) 103)
  have u67 := (R u103 (R u71 Z310 71) 103)
  have u79 := (R u103 (R u71 Z312 71) 103)
  have u87 := (R u103 (R u71 Z313 71) 103)
  have u39 := (R u103 Z1958 103)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3923 u48 48) u112 112)
  have u66 := (R (R Z3924 u48 48) u112 112)
  have u3 := (R (R Z3963 u48 48) u112 112)
  have u8 := (R (R Z3999 u48 48) u112 112)
  have good : Claims4 f s2438909 := ⟨⟨⟨⟨⟨(R u1 Z15 1),Z1365,(R (R (R Z2217 u105 105) u108 108) u123 123),Z3446⟩,⟨(R Z575 u108 108),Z1487,(R u57 Z2499 57),Z3780⟩,⟨Z856,Z1636,Z2787,Z4043⟩,⟨(R u6 Z1077 6),(R u103 Z1889 103),Z3158,Z4123⟩⟩,⟨⟨(R u70 Z277 70),Z1386,Z2280,Z3524⟩,⟨Z633,Z1512,(R (R Z2642 u113 113) u123 123),Z3827⟩,⟨Z911,(R u50 Z1705 50),Z2821,Z4061⟩,⟨(R u7 Z1122 7),(R u70 Z1946 70),(R (R Z3260 u123 123) u125 125),Z4155⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z1409,Z2335,Z3593⟩,⟨(R u70 Z679 70),Z1540,(R Z2697 u114 114),Z3866⟩,⟨(R Z973 u52 52),(R u103 Z1777 103),Z2859,(R (R Z4082 u48 48) u112 112)⟩,⟨Z1202,(R u103 Z2005 103),Z3317,Z1202⟩⟩,⟨⟨Z484,(R Z1451 u61 61),(R Z2379 u112 112),Z3651⟩,⟨(R (R (R Z790 u72 72) u79 79) u112 112),(R (R Z1584 u79 79) u87 87),(R u50 Z2754 50),Z4019⟩,⟨Z1035,Z1837,(R u57 Z2927 57),Z4101⟩,⟨Z1269,Z2124,Z3373,Z1269⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1373 u123 123),(R (R Z2222 u105 105) u123 123),Z3488⟩,⟨(R Z579 u108 108),Z1492,(R u50 Z2560 50),Z3787⟩,⟨(R Z866 u2 2),(R u1 Z1644 1),(R Z2800 u114 114),Z4047⟩,⟨(R u70 Z1093 70),(R u6 Z1912 6),(R (R Z3183 u58 58) u61 61),Z4130⟩⟩,⟨⟨(R u7 Z295 7),Z1390,(R Z2299 u61 61),Z3555⟩,⟨(R u6 Z644 6),Z1518,Z2678,Z3833⟩,⟨(R Z924 u3 3),Z1720,(R Z2832 u39 39),Z4066⟩,⟨(R u7 Z1129 7),(R u70 Z1951 70),Z3295,Z4159⟩⟩,⟨⟨Z433,Z1414,Z2348,Z3610⟩,⟨(R u7 Z695 7),Z1547,Z2713,Z3875⟩,⟨Z982,(R u103 Z1784 103),Z2890,Z4087⟩,⟨(R (R Z1212 u72 72) u87 87),(R u103 Z2043 103),Z3321,(R (R Z1212 u72 72) u87 87)⟩⟩,⟨⟨Z504,Z1457,Z2395,Z3690⟩,⟨(R u1 Z804 1),Z1589,(R u50 Z2760 50),Z4028⟩,⟨(R (R Z1051 u69 69) u87 87),(R Z1847 u108 108),(R u122 (R u121 Z2975 121) 122),Z4109⟩,⟨(R Z1292 u58 58),Z2135,Z3380,(R Z1292 u58 58)⟩⟩⟩,⟨⟨⟨Z161,Z1377,(R u44 Z2231 44),Z3505⟩,⟨(R Z601 u5 5),Z1497,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3805⟩,⟨(R (R Z894 u66 66) u114 114),(R u1 Z1655 1),Z2806,Z4051⟩,⟨(R u70 Z1100 70),(R u6 Z1923 6),Z3211,(R (R Z4141 u48 48) u112 112)⟩⟩,⟨⟨(R u1 Z376 1),Z1395,Z2306,Z3568⟩,⟨(R u6 Z653 6),Z1529,Z2682,Z3841⟩,⟨Z939,(R (R Z1743 u66 66) u114 114),Z2837,Z4072⟩,⟨Z1174,(R u103 (R u71 Z1993 71) 103),Z3303,Z4163⟩⟩,⟨⟨Z450,Z1420,Z2361,Z3615⟩,⟨(R u7 Z704 7),Z1553,(R Z2726 u61 61),Z3880⟩,⟨Z999,(R u44 Z1801 44),Z2903,Z4091⟩,⟨(R u57 Z1223 57),(R u57 Z2072 57),Z3331,(R u57 Z1223 57)⟩⟩,⟨⟨(R (R Z526 u67 67) u79 79),(R (R Z1477 u89 89) u125 125),(R u103 Z2419 103),Z3733⟩,⟨(R u65 Z821 65),(R Z1613 u64 64),Z2767,Z4033⟩,⟨Z1057,(R Z1851 u108 108),(R u122 (R u121 Z2982 121) 122),Z4114⟩,⟨(R u122 Z1308 122),(R u122 Z2163 122),Z3386,(R u122 Z1308 122)⟩⟩⟩,⟨⟨⟨(R u6 Z261 6),Z1382,(R u44 Z2239 44),Z3517⟩,⟨Z616,Z1508,(R (R Z2618 u52 52) u59 59),Z3817⟩,⟨Z898,(R (R Z1687 u105 105) u113 113),Z2813,Z4057⟩,⟨(R u7 Z1113 7),(R u70 Z1938 70),(R (R (R Z3234 u59 59) u61 61) u64 64),(R (R Z4145 u48 48) u112 112)⟩⟩,⟨⟨(R u1 Z386 1),Z1405,(R (R Z2325 u105 105) u125 125),Z3575⟩,⟨(R u70 Z668 70),Z1534,Z2692,Z3860⟩,⟨(R (R Z950 u67 67) u87 87),Z1754,(R u103 Z2844 103),Z4076⟩,⟨(R Z1186 u8 8),(R u103 (R u71 Z2000 71) 103),(R Z3313 u112 112),Z4167⟩⟩,⟨⟨Z460,Z1428,Z2372,Z3633⟩,⟨(R (R Z761 u8 8) u48 48),Z1564,(R Z2750 u125 125),Z3884⟩,⟨Z1004,Z1812,Z2909,Z4097⟩,⟨(R u57 Z1231 57),(R u57 Z2080 57),Z3341,(R u57 Z1231 57)⟩⟩,⟨⟨Z555,Z1481,(R u57 (R u50 Z2490 50) 57),Z3757⟩,⟨Z845,Z1621,Z2777,Z4037⟩,⟨(R u6 Z1071 6),(R u103 Z1880 103),(R u122 Z3089 122),Z4119⟩,⟨(R Z1345 u59 59),(R u44 Z2177 44),Z3417,(R Z1345 u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z1370 u89 89) u123 123),(R (R (R Z2219 u105 105) u108 108) u123 123),Z3469⟩,⟨(R Z576 u108 108),Z1488,(R u57 Z2503 57),Z3783⟩,⟨(R u50 Z858 50),Z1637,Z2788,Z4044⟩,⟨(R u70 Z1086 70),(R u103 Z1890 103),(R (R (R Z3179 u58 58) u61 61) u64 64),(R (R Z4124 u48 48) u112 112)⟩⟩,⟨⟨(R u70 Z278 70),Z1387,Z2283,Z3545⟩,⟨(R u6 Z635 6),Z1513,(R (R Z2644 u113 113) u123 123),Z3828⟩,⟨Z913,(R u50 Z1707 50),Z2824,Z4062⟩,⟨(R u7 Z1124 7),(R u70 Z1947 70),(R (R Z3263 u123 123) u125 125),Z4156⟩⟩,⟨⟨Z421,Z1410,Z2337,Z3596⟩,⟨Z682,Z1541,(R Z2699 u114 114),Z3868⟩,⟨(R Z975 u52 52),(R u103 Z1778 103),(R (R Z2880 u52 52) u64 64),Z4084⟩,⟨Z1204,Z2011,Z3318,Z1204⟩⟩,⟨⟨Z493,(R Z1453 u61 61),(R Z2381 u112 112),Z3661⟩,⟨Z792,(R (R Z1585 u79 79) u87 87),Z2755,Z4021⟩,⟨Z1037,Z1838,(R u57 Z2928 57),(R (R Z4105 u48 48) u112 112)⟩,⟨Z1271,Z2126,Z3375,Z1271⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1374 u89 89) u123 123),(R u44 Z2225 44),Z3491⟩,⟨Z580,Z1493,(R (R (R u50 Z2562 50) u52 52) u58 58),Z3789⟩,⟨Z872,(R u1 Z1647 1),(R Z2801 u114 114),Z4048⟩,⟨(R u70 Z1095 70),(R u6 Z1915 6),(R (R Z3184 u58 58) u64 64),Z4131⟩⟩,⟨⟨(R (R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8) u39 39),Z1391,(R Z2301 u61 61),Z3563⟩,⟨(R u6 Z648 6),Z1519,Z2679,Z3835⟩,⟨Z926,Z1721,Z2833,Z4067⟩,⟨(R u7 Z1130 7),Z1952,Z3297,Z4160⟩⟩,⟨⟨Z437,Z1416,(R Z2351 u48 48),Z3611⟩,⟨(R u7 Z700 7),Z1549,(R Z2721 u61 61),Z3876⟩,⟨Z984,(R u103 Z1789 103),Z2892,Z4088⟩,⟨(R (R Z1213 u72 72) u87 87),Z2049,Z3323,(R (R Z1213 u72 72) u87 87)⟩⟩,⟨⟨Z510,Z1462,Z2398,Z3691⟩,⟨(R u1 Z806 1),(R Z1609 u64 64),(R u50 Z2764 50),Z4030⟩,⟨(R (R Z1053 u69 69) u87 87),Z1848,(R u122 (R u121 Z2976 121) 122),Z4111⟩,⟨(R Z1293 u58 58),(R Z2142 u58 58),Z3382,(R Z1293 u58 58)⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z1378,(R u44 Z2233 44),Z3509⟩,⟨(R Z602 u5 5),Z1499,Z2594,Z3806⟩,⟨(R (R Z895 u66 66) u114 114),(R u65 Z1670 65),Z2807,Z4052⟩,⟨(R u70 Z1102 70),(R u6 Z1924 6),Z3231,(R (R Z4142 u48 48) u112 112)⟩⟩,⟨⟨(R u1 Z377 1),Z1402,Z2311,Z3570⟩,⟨(R u70 Z661 70),Z1530,Z2683,Z3854⟩,⟨(R (R Z945 u67 67) u87 87),(R (R Z1744 u66 66) u114 114),(R u103 Z2838 103),Z4073⟩,⟨Z1178,(R u103 (R u71 Z1994 71) 103),Z3305,Z4164⟩⟩,⟨⟨Z451,Z1421,Z2362,Z3616⟩,⟨(R u7 Z706 7),Z1555,Z2736,Z3881⟩,⟨Z1001,(R u44 Z1804 44),Z2906,Z4092⟩,⟨(R u57 Z1225 57),(R u57 Z2074 57),Z3333,(R u57 Z1225 57)⟩⟩,⟨⟨Z527,(R Z1478 u125 125),Z2420,Z3735⟩,⟨(R u65 Z824 65),Z1615,Z2768,Z4034⟩,⟨(R u6 Z1063 6),Z1852,(R u122 (R Z2998 u114 114) 122),(R (R Z4115 u48 48) u112 112)⟩,⟨(R Z1316 u89 89),(R (R Z2165 u105 105) u108 108),Z3388,(R Z1316 u89 89)⟩⟩⟩,⟨⟨⟨(R u6 Z262 6),Z1383,(R u44 Z2243 44),Z3519⟩,⟨Z625,Z1509,Z2627,Z3823⟩,⟨Z902,Z1693,Z2815,Z4058⟩,⟨(R u7 Z1116 7),(R u70 Z1940 70),Z3246,(R (R Z4146 u48 48) u112 112)⟩⟩,⟨⟨(R u65 Z396 65),Z1406,(R (R Z2327 u105 105) u125 125),Z3579⟩,⟨(R u70 Z670 70),Z1535,Z2693,Z3861⟩,⟨Z951,Z1760,(R u103 Z2846 103),Z4077⟩,⟨(R Z1187 u8 8),(R u103 (R u71 Z2002 71) 103),(R Z3314 u112 112),(R Z1187 u8 8)⟩⟩,⟨⟨Z463,Z1429,Z2374,Z3635⟩,⟨Z777,Z1567,(R (R Z2751 u113 113) u125 125),Z3886⟩,⟨(R Z1025 u5 5),Z1828,Z2910,Z4098⟩,⟨(R u57 Z1232 57),(R u57 Z2081 57),Z3351,(R u57 Z1232 57)⟩⟩,⟨⟨Z558,Z1482,(R u57 (R u50 Z2493 50) 57),Z3775⟩,⟨Z847,Z1623,Z2781,Z4038⟩,⟨(R u6 Z1073 6),(R u103 Z1881 103),(R u122 Z3091 122),Z4120⟩,⟨(R Z1346 u59 59),(R u44 Z2179 44),Z3425,(R Z1346 u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z1371 u89 89) u123 123),(R (R (R Z2220 u105 105) u108 108) u123 123),Z3472⟩,⟨(R Z577 u108 108),Z1490,(R u57 Z2505 57),Z3784⟩,⟨(R u50 Z860 50),Z1639,Z2793,Z4045⟩,⟨(R u70 Z1089 70),(R u103 Z1892 103),(R (R (R Z3180 u58 58) u61 61) u64 64),Z4127⟩⟩,⟨⟨(R u70 Z279 70),Z1388,Z2287,Z3546⟩,⟨(R u6 Z638 6),Z1516,(R Z2645 u123 123),Z3829⟩,⟨Z916,(R u50 Z1710 50),(R Z2829 u39 39),Z4063⟩,⟨(R u7 Z1126 7),(R u70 Z1949 70),Z3292,Z4157⟩⟩,⟨⟨Z424,Z1411,Z2339,Z3598⟩,⟨(R u7 Z688 7),Z1543,Z2700,Z3873⟩,⟨(R Z977 u52 52),Z1780,(R (R Z2881 u52 52) u64 64),Z4085⟩,⟨Z1207,(R (R (R Z2033 u8 8) u39 39) u48 48),Z3319,Z1207⟩⟩,⟨⟨(R Z496 u3 3),(R Z1454 u61 61),Z2382,Z3663⟩,⟨(R u1 Z795 1),(R (R Z1586 u79 79) u87 87),(R u50 Z2758 50),Z4023⟩,⟨Z1039,Z1841,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z4107⟩,⟨Z1274,(R u44 Z2128 44),Z3376,Z1274⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1375,(R u44 Z2226 44),Z3495⟩,⟨Z584,Z1494,(R (R (R u50 Z2563 50) u52 52) u58 58),Z3801⟩,⟨Z873,(R u1 Z1649 1),(R Z2804 u114 114),Z4049⟩,⟨(R u70 Z1097 70),(R u6 Z1918 6),(R u122 Z3202 122),(R (R Z4132 u48 48) u112 112)⟩⟩,⟨⟨Z368,Z1393,(R Z2302 u61 61),Z3564⟩,⟨(R u6 Z650 6),Z1522,Z2680,Z3837⟩,⟨Z928,Z1730,Z2834,(R (R Z4069 u48 48) u112 112)⟩,⟨Z1163,(R u103 (R u71 Z1988 71) 103),Z3299,Z4161⟩⟩,⟨⟨Z440,Z1418,(R Z2355 u48 48),Z3613⟩,⟨(R u7 Z701 7),Z1550,(R Z2722 u61 61),Z3877⟩,⟨Z986,Z1799,Z2896,Z4089⟩,⟨(R (R Z1214 u72 72) u87 87),(R u57 Z2067 57),Z3325,(R (R Z1214 u72 72) u87 87)⟩⟩,⟨⟨Z516,Z1468,Z2401,Z3696⟩,⟨(R u1 Z811 1),(R Z1610 u64 64),(R u50 Z2765 50),Z4031⟩,⟨(R (R Z1054 u69 69) u87 87),(R Z1849 u108 108),(R u122 (R u121 Z2978 121) 122),Z4112⟩,⟨(R Z1294 u58 58),(R u122 Z2160 122),Z3384,(R Z1294 u58 58)⟩⟩⟩,⟨⟨⟨Z187,Z1379,(R u44 Z2237 44),Z3512⟩,⟨Z612,Z1500,(R (R Z2615 u52 52) u59 59),Z3810⟩,⟨(R (R Z896 u66 66) u114 114),(R u65 Z1673 65),Z2808,Z4053⟩,⟨(R u70 Z1103 70),(R u6 Z1925 6),(R (R (R Z3232 u59 59) u61 61) u64 64),(R (R Z4143 u48 48) u112 112)⟩⟩,⟨⟨(R u1 Z379 1),Z1403,Z2317,Z3572⟩,⟨(R u70 Z664 70),Z1532,Z2690,Z3858⟩,⟨(R (R Z947 u67 67) u87 87),(R (R Z1745 u66 66) u114 114),(R u103 Z2840 103),Z4074⟩,⟨Z1181,(R u103 (R u71 Z1997 71) 103),Z3308,Z4165⟩⟩,⟨⟨Z453,Z1423,Z2363,Z3619⟩,⟨Z739,Z1558,(R (R Z2747 u113 113) u125 125),Z3882⟩,⟨Z1002,(R u44 Z1808 44),Z2907,(R (R Z4094 u48 48) u112 112)⟩,⟨(R u57 Z1226 57),(R u57 Z2076 57),Z3335,(R u57 Z1226 57)⟩⟩,⟨⟨(R u44 Z543 44),(R (R Z1479 u89 89) u125 125),(R u103 Z2422 103),Z3746⟩,⟨(R u65 Z830 65),Z1618,(R u50 Z2770 50),Z4035⟩,⟨(R u6 Z1065 6),(R (R Z1874 u5 5) u39 39),Z3052,Z4117⟩,⟨Z1322,Z2170,Z3390,Z1322⟩⟩⟩,⟨⟨⟨(R u6 Z263 6),Z1384,Z2276,Z3521⟩,⟨(R (R Z627 u69 69) u79 79),Z1510,Z2630,Z3824⟩,⟨Z905,(R u50 Z1696 50),Z2817,Z4059⟩,⟨(R u7 Z1118 7),(R u70 Z1941 70),(R (R Z3258 u123 123) u125 125),Z4153⟩⟩,⟨⟨(R u65 Z399 65),Z1407,(R (R Z2328 u105 105) u125 125),Z3589⟩,⟨(R u70 Z673 70),Z1538,(R Z2694 u114 114),Z3862⟩,⟨Z952,(R (R Z1768 u3 3) u39 39),(R u103 Z2849 103),Z4078⟩,⟨(R Z1189 u8 8),(R u103 (R u71 Z2003 71) 103),(R Z3315 u112 112),(R Z1189 u8 8)⟩⟩,⟨⟨(R Z472 u66 66),Z1439,(R Z2376 u112 112),Z3644⟩,⟨(R (R (R Z787 u72 72) u79 79) u112 112),Z1573,(R (R Z2752 u113 113) u125 125),Z4015⟩,⟨(R Z1027 u5 5),Z1829,Z2911,Z4099⟩,⟨(R u57 Z1235 57),(R u57 Z2083 57),Z3352,(R u57 Z1235 57)⟩⟩,⟨⟨Z559,Z1485,(R u57 (R u50 Z2496 50) 57),Z3776⟩,⟨(R u50 Z849 50),Z1634,Z2782,(R (R Z4040 u48 48) u112 112)⟩,⟨(R u6 Z1074 6),Z1884,(R u122 Z3093 122),Z4121⟩,⟨(R Z1347 u59 59),Z2181,Z3441,(R Z1347 u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R Z1372 u89 89) u123 123),(R (R Z2221 u108 108) u123 123),Z3477⟩,⟨(R Z578 u108 108),Z1491,(R u50 Z2548 50),Z3786⟩,⟨(R u50 Z863 50),Z1640,Z2794,Z4046⟩,⟨(R u70 Z1091 70),Z1895,(R (R (R Z3181 u58 58) u61 61) u64 64),Z4128⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1389,(R Z2297 u61 61),Z3550⟩,⟨(R u6 Z642 6),Z1517,(R (R Z2646 u113 113) u123 123),Z3830⟩,⟨(R Z919 u3 3),(R Z1715 u2 2),(R Z2830 u39 39),Z4064⟩,⟨(R u7 Z1127 7),(R u70 Z1950 70),Z3294,Z4158⟩⟩,⟨⟨Z431,Z1413,Z2346,Z3602⟩,⟨(R u7 Z694 7),Z1544,Z2707,Z3874⟩,⟨Z978,(R u103 Z1783 103),(R (R Z2885 u52 52) u64 64),Z4086⟩,⟨(R (R Z1210 u72 72) u87 87),(R u103 Z2038 103),Z3320,(R (R Z1210 u72 72) u87 87)⟩⟩,⟨⟨Z503,Z1456,Z2394,Z3689⟩,⟨(R u1 Z798 1),Z1587,(R u50 Z2759 50),(R (R Z4024 u48 48) u112 112)⟩,⟨Z1048,(R Z1846 u108 108),(R u122 (R u121 Z2973 121) 122),Z4108⟩,⟨(R Z1291 u58 58),(R u44 Z2132 44),Z3378,(R Z1291 u58 58)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z1376,(R u44 Z2227 44),Z3501⟩,⟨Z599,Z1496,(R (R (R u50 Z2565 50) u52 52) u58 58),Z3803⟩,⟨Z882,(R u1 Z1653 1),(R Z2805 u114 114),Z4050⟩,⟨(R u70 Z1099 70),(R u6 Z1920 6),(R Z3208 u125 125),Z4139⟩⟩,⟨⟨(R u1 Z373 1),Z1394,Z2304,Z3566⟩,⟨(R u6 Z651 6),Z1523,Z2681,Z3839⟩,⟨Z933,(R (R Z1742 u66 66) u114 114),(R u103 Z2835 103),Z4071⟩,⟨Z1172,(R u103 (R u71 Z1991 71) 103),Z3301,Z4162⟩⟩,⟨⟨(R Z443 u2 2),Z1419,Z2360,Z3614⟩,⟨(R u7 Z703 7),Z1552,(R Z2725 u61 61),Z3879⟩,⟨Z998,Z1800,Z2898,Z4090⟩,⟨(R u57 Z1220 57),(R u57 Z2070 57),Z3328,(R u57 Z1220 57)⟩⟩,⟨⟨(R (R Z522 u67 67) u79 79),(R (R Z1476 u89 89) u125 125),(R (R Z2404 u39 39) u48 48),Z3710⟩,⟨Z814,(R Z1612 u64 64),(R u50 Z2766 50),Z4032⟩,⟨(R (R Z1056 u69 69) u87 87),(R Z1850 u108 108),(R u122 (R u121 Z2979 121) 122),Z4113⟩,⟨(R Z1295 u58 58),Z2161,Z3385,(R Z1295 u58 58)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z1380,(R u44 Z2238 44),Z3515⟩,⟨Z613,Z1505,(R (R Z2616 u52 52) u59 59),Z3816⟩,⟨(R (R Z897 u66 66) u114 114),(R u65 Z1679 65),Z2811,(R (R Z4055 u48 48) u112 112)⟩,⟨Z1105,(R u70 Z1935 70),(R (R (R Z3233 u59 59) u61 61) u64 64),(R (R Z4144 u48 48) u112 112)⟩⟩,⟨⟨(R u1 Z383 1),Z1404,(R (R Z2323 u105 105) u125 125),Z3574⟩,⟨(R u70 Z667 70),Z1533,Z2691,Z3859⟩,⟨(R (R Z949 u67 67) u87 87),Z1746,Z2843,Z4075⟩,⟨(R Z1184 u8 8),(R u103 (R u71 Z1999 71) 103),(R Z3311 u112 112),Z4166⟩⟩,⟨⟨Z459,Z1427,Z2365,Z3620⟩,⟨Z751,Z1561,(R (R Z2748 u113 113) u125 125),Z3883⟩,⟨Z1003,(R u44 Z1810 44),Z2908,Z4096⟩,⟨(R u57 Z1229 57),(R u57 Z2078 57),Z3339,(R u57 Z1229 57)⟩⟩,⟨⟨Z554,(R (R Z1480 u89 89) u125 125),(R u103 Z2425 103),Z3756⟩,⟨(R (R Z840 u89 89) u113 113),Z1620,(R u50 Z2771 50),Z4036⟩,⟨(R u6 Z1067 6),(R (R Z1875 u5 5) u39 39),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z4118⟩,⟨(R Z1344 u59 59),(R u44 Z2175 44),Z3415,(R Z1344 u59 59)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z1385,Z2278,Z3522⟩,⟨(R (R Z628 u69 69) u79 79),Z1511,(R (R Z2641 u113 113) u123 123),Z3826⟩,⟨Z907,(R u50 Z1701 50),Z2819,Z4060⟩,⟨(R u7 Z1120 7),(R u70 Z1944 70),(R (R Z3259 u123 123) u125 125),Z4154⟩⟩,⟨⟨(R u65 Z405 65),Z1408,Z2329,Z3591⟩,⟨(R u70 Z674 70),Z1539,(R Z2695 u114 114),Z3864⟩,⟨Z953,(R u103 Z1773 103),(R Z2854 u87 87),Z4079⟩,⟨Z1200,(R u103 (R u71 Z2004 71) 103),(R Z3316 u112 112),Z1200⟩⟩,⟨⟨Z474,(R Z1450 u61 61),(R Z2378 u112 112),Z3645⟩,⟨(R (R (R Z789 u72 72) u79 79) u112 112),(R (R Z1581 u79 79) u87 87),Z2753,Z4017⟩,⟨(R Z1028 u5 5),Z1831,(R u57 Z2926 57),Z4100⟩,⟨Z1237,Z2117,Z3372,Z1237⟩⟩,⟨⟨Z574,Z1486,(R u57 (R u50 Z2497 50) 57),Z3778⟩,⟨(R u50 Z854 50),Z1635,Z2783,Z4042⟩,⟨(R u6 Z1076 6),Z1886,(R (R Z3103 u108 108) u123 123),Z4122⟩,⟨Z1354,Z2185,Z3445,Z1354⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
