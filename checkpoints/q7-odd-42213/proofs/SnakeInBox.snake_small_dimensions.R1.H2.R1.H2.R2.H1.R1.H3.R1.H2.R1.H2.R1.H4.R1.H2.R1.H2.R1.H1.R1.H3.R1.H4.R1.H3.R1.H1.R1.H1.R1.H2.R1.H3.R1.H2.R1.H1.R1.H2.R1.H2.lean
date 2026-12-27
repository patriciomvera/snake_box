import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1
import Mathlib
namespace Q7.Orbit003456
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 20 z).toNat + (adjacent 36 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 20) +
      (l.filter w.contains).countP (adjacent 36) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 20 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 36 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 20, 36, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 20, 36, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 20 (by decide)
  have h2 := bound 36 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit003456
namespace Q7.Orbit003456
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
    (ports : Ports p a b c d e len = [0, 20, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit003456
namespace Cert003456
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
end Cert003456
namespace Cert003456
open Q7.Orbit003456
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 20, 36, 56]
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
end Cert003456
namespace Q7.Orbit003456
open Cert003456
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
end Q7.Orbit003456
namespace Q7.Orbit003456
open Cert003456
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
end Q7.Orbit003456
namespace Q7.Orbit003456
open Cert003456

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 20 36 56 = [0, 0, 3, 4, 5, 6] := by decide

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
end Q7.Orbit003456

namespace Q7.Orbit003456
open Cert003456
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 20, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit003456


open Q7.Orbit003456 Cert003456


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
private def s2737339 : Store4 := (node (node (node (node (node (lf 155653) (lf 69823216607263) (lf 1153061709118554302) (lf 16108052592)) (node (lf 1286173) (lf 1818822) (lf 3408193) (lf 1286173)) (node (lf 57727649128487) (lf 127008761233574) (lf 3473791) (lf 57727649128487)) (node (lf 1387172460461703204) (lf 974965) (lf 17046683683) (lf 1387172460461703204))) (node (node (lf 1140924423) (lf 680003) (lf 1157564758855909600) (lf 1140924423)) (node (lf 6509830175) (lf 53332555702301) (lf 3211615) (lf 6509830175)) (node (lf 1925295) (lf 876643) (lf 98966515908636) (lf 1925295)) (node (lf 828762948696850582) (lf 8121131061) (lf 123157382692916) (lf 828762948696850582))) (node (node (lf 1237139) (lf 15705260238) (lf 3490077) (lf 1237139)) (node (lf 1351843) (lf 123710025097375) (lf 3539303) (lf 1351843)) (node (lf 16040468655) (lf 131957302050988) (lf 100066161770526) (lf 16040468655)) (node (lf 1548349) (lf 2056315) (lf 136351656640566) (lf 1548349))) (node (node (lf 12282159251) (lf 13893165199) (lf 3178801) (lf 12282159251)) (node (lf 56628003282983) (lf 140752589553824) (lf 3424633) (lf 56628003282983)) (node (lf 1080961229026328744) (lf 62129856946257) (lf 1335363) (lf 1080961229026328744)) (node (lf 139100905971869) (lf 14020088509751603462204) (lf 136354475212896) (lf 139100905971869)))) (node (node (node (lf 1335443) (lf 140200551833759) (lf 141304359002361) (lf 16913358972)) (node (lf 10478164998020239958028) (lf 14899789974) (lf 3547567) (lf 10478164998020239958028)) (node (lf 10920940892388331913224) (lf 66527500755045) (lf 10939924496) (lf 10920940892388331913224)) (node (lf 12685090997) (lf 1007735) (lf 11274838056) (lf 12685090997))) (node (node (lf 9731907719) (lf 1695943) (lf 3350935) (lf 9731907719)) (node (lf 2214830097) (lf 69825498701915) (lf 3490145) (lf 2214830097)) (node (lf 1417261) (lf 1925347) (lf 10469802012) (lf 1417261)) (node (lf 136901614297269) (lf 8523817079) (lf 15772057652) (lf 136901614297269))) (node (node (lf 12013756563) (lf 7315496973) (lf 3227943) (lf 12013756563)) (node (lf 1351717) (lf 17114587343) (lf 3375473) (lf 1351717)) (node (lf 3288719401) (lf 69826572574799) (lf 126454441230366) (lf 3288719401)) (node (lf 68723570860061) (lf 8523833435) (lf 819267) (lf 68723570860061))) (node (node (lf 819742003734659206) (lf 62128917192781) (lf 3473717) (lf 819742003734659206)) (node (lf 56628540203047) (lf 13134604257418583777378) (lf 3187075) (lf 56628540203047)) (node (lf 3557187603) (lf 62129722499121) (lf 1335396) (lf 3557187603)) (node (lf 4228341815) (lf 139105000063164) (lf 1925220) (lf 4228341815)))) (node (node (node (lf 1543577607) (lf 1144019320927797406) (lf 141304358969569) (lf 138554572243056)) (node (lf 86441664369572614550798358) (lf 6241869907) (lf 3195211) (lf 86441664369572614550798358)) (node (lf 828759099802173576) (lf 66527500754985) (lf 126453501706256) (lf 828759099802173576)) (node (lf 1499191) (lf 1007667) (lf 11275165736) (lf 1499191))) (node (node (lf 15944059559941) (lf 15503777927) (lf 3383707) (lf 15944059559941)) (node (lf 123705863954589) (lf 69825364353055) (lf 3391845) (lf 123705863954589)) (node (lf 7315267629) (lf 62129722662989) (lf 131951865233436) (lf 7315267629)) (node (lf 136351858475176) (lf 8523800631) (lf 139650057355316) (lf 136351858475176))) (node (node (lf 12080873618) (lf 6375989319) (lf 3457321) (lf 12080873618)) (node (lf 55528894341157) (lf 1843297) (lf 3482023) (lf 55528894341157)) (node (lf 3288670225) (lf 110620845065368920025317422) (lf 138549069316126) (lf 3288670225)) (node (lf 4094009373) (lf 16980598971) (lf 16643981379) (lf 4094009373))) (node (node (lf 1269787) (lf 14027448465) (lf 3408183) (lf 1269787)) (node (lf 100616656707719) (lf 13134604257418583777316) (lf 3416479) (lf 100616656707719)) (node (lf 12550840499) (lf 13577312604388730732592) (lf 1335403) (lf 12550840499)) (node (lf 8523341879) (lf 14093884496544902529118) (lf 17046683748) (lf 8523341879)))) (node (node (node (lf 11208417415) (lf 175926021685280) (lf 141304224686305) (lf 139654889193596)) (node (lf 1318945) (lf 137453853434010) (lf 3227987) (lf 1318945)) (node (lf 1532077) (lf 66528037642281) (lf 86871887822876) (lf 1532077)) (node (lf 11437512780695877238806) (lf 1859763) (lf 138549740404776) (lf 11437512780695877238806))) (node (node (lf 1187857) (lf 745551) (lf 3408153) (lf 1187857)) (node (lf 303139) (lf 123710025195679) (lf 3359079) (lf 303139)) (node (lf 3288719399) (lf 68726792429645) (lf 10603487262) (lf 3288719399)) (node (lf 4228341787) (lf 2097401) (lf 126456051843126) (lf 4228341787))) (node (node (lf 2080563207) (lf 7449731087) (lf 3244331) (lf 2080563207)) (node (lf 98967322140834) (lf 141302345490641) (lf 3539315) (lf 98967322140834)) (node (lf 132503030849705) (lf 140203907735727) (lf 12080021539) (lf 132503030849705)) (node (lf 95509714816837451367415836) (lf 14020088513050675347548) (lf 126458870415456) (lf 95509714816837451367415836))) (node (node (lf 10404369013426366930962) (lf 16174948497) (lf 3522871) (lf 10404369013426366930962)) (node (lf 8486322024707362447522) (lf 108203214755541699262988326) (lf 3359103) (lf 8486322024707362447522)) (node (lf 1482805) (lf 141303419117745) (lf 16643981347) (lf 1482805)) (node (lf 34638576148511) (lf 14093884494345342271550) (lf 136354877866086) (lf 34638576148511))))) (node (node (node (node (lf 286739) (lf 96114251522628260181950494) (lf 1153061709118423230) (lf 16643981419)) (node (lf 51131384569883) (lf 1818774) (lf 3440961) (lf 51131384569883)) (node (lf 10920940892388331929636) (lf 130857387475110) (lf 3506559) (lf 10920940892388331929636)) (node (lf 1387172460931489828) (lf 1007733) (lf 17046986878) (lf 1387172460931489828))) (node (node (lf 2751537159) (lf 811075) (lf 3227907) (lf 2751537159)) (node (lf 2214830097) (lf 68725987057693) (lf 3318163) (lf 2214830097)) (node (lf 1532067) (lf 1007723) (lf 100066027552796) (lf 1532067)) (node (lf 855785096552431766) (lf 8389566565) (lf 12080414772) (lf 855785096552431766))) (node (node (lf 1269907) (lf 6241787981) (lf 3359007) (lf 1269907)) (node (lf 1368227) (lf 140202833862815) (lf 3342701) (lf 1368227)) (node (lf 16040452263) (lf 1957999) (lf 10603749406) (lf 16040452263)) (node (lf 4094124085) (lf 8523849851) (lf 138550679928886) (lf 4094124085))) (node (node (lf 10671546503) (lf 16040845519) (lf 3375413) (lf 10671546503)) (node (lf 30239321546759) (lf 1859683) (lf 3449251) (lf 30239321546759)) (node (lf 1466419) (lf 62129856946225) (lf 15033172003) (lf 1466419)) (node (lf 139100905906333) (lf 140754468946156) (lf 138553498501216) (lf 139100905906333)))) (node (node (node (lf 10872832134) (lf 860289795624386718) (lf 141304359002353) (lf 17046683755)) (node (lf 1302559) (lf 991329) (lf 3211591) (lf 1302559)) (node (lf 101716168335497) (lf 57731273498665) (lf 98965710602256) (lf 101716168335497)) (node (lf 12416622757) (lf 974947) (lf 123156577386536) (lf 12416622757))) (node (node (lf 11342520455) (lf 15503843527) (lf 3416479) (lf 11342520455)) (node (lf 6509830173) (lf 53332689936415) (lf 3514795) (lf 6509830173)) (node (lf 3288703013) (lf 2056427) (lf 126454307012636) (lf 3288703013)) (node (lf 136901614297257) (lf 8121147495) (lf 131953475846196) (lf 136901614297257))) (node (node (lf 1286291) (lf 6376005711) (lf 3375401) (lf 1286291)) (node (lf 55528357437477) (lf 14966972575) (lf 3408241) (lf 55528357437477)) (node (lf 7583703087) (lf 69826572574767) (lf 15771877406) (lf 7583703087)) (node (lf 4094074925) (lf 8523833403) (lf 15435874371) (lf 4094074925))) (node (node (lf 270359) (lf 12396716465226540220432) (lf 3506485) (lf 270359)) (node (lf 88858040197222780681601030) (lf 107598678076773038304280612) (lf 3219847) (lf 88858040197222780681601030)) (node (lf 3959873587) (lf 13577312605488510992464) (lf 15435874339) (lf 3959873587)) (node (lf 8523341883) (lf 140754468831420) (lf 16107044964) (lf 8523341883)))) (node (node (node (lf 4765048839) (lf 4228358193) (lf 141304358904033) (lf 139654083887216)) (node (lf 86441664369572614550765582) (lf 6241869851) (lf 3293515) (lf 86441664369572614550765582)) (node (lf 10994736881380318609442) (lf 66528037642341) (lf 15771762704) (lf 10994736881380318609442)) (node (lf 11437260579116744491030) (lf 811059) (lf 15771959336) (lf 11437260579116744491030))) (node (node (lf 9887797121270329483268) (lf 15503777927) (lf 3293453) (lf 9887797121270329483268)) (node (lf 123705863954577) (lf 12913153249393756454942) (lf 3424613) (lf 123705863954577)) (node (lf 7315234829) (lf 62129722662957) (lf 136349911810076) (lf 7315234829)) (node (lf 136351858458792) (lf 7986798647) (lf 12214362166) (lf 136351858458792))) (node (node (lf 1237015) (lf 7449731143) (lf 3522857) (lf 1237015)) (node (lf 55528894275589) (lf 6510338129) (lf 3539313) (lf 55528894275589)) (node (lf 7583703081) (lf 110621361574202983892762670) (lf 139648580960286) (lf 7583703081)) (node (lf 8389107757) (lf 17114816731) (lf 16912449603) (lf 8389107757))) (node (node (lf 17044376608787) (lf 123709085573265) (lf 3424567) (lf 17044376608787)) (node (lf 127005875314855) (lf 1892455) (lf 3441021) (lf 127005875314855)) (node (lf 12148170899) (lf 141303419363537) (lf 1925283) (lf 12148170899)) (node (lf 4228243487) (lf 14093884496544902529086) (lf 15435915366) (lf 4228243487)))) (node (node (node (lf 13355901063) (lf 175926021586976) (lf 141303956250849) (lf 13355901063)) (node (lf 2214846493) (lf 68725987057755) (lf 3211609) (lf 2214846493)) (node (lf 1925293) (lf 1925227) (lf 10469269532) (lf 1925293)) (node (lf 11437512784544503480342) (lf 16779067570) (lf 139649252048936) (lf 11437512784544503480342))) (node (node (lf 44533509398543) (lf 12175328519692063703106) (lf 3522841) (lf 44533509398543)) (node (lf 319523) (lf 15101321423) (lf 3408231) (lf 319523)) (node (lf 4228259887) (lf 68726792429613) (lf 10940039198) (lf 4228259887)) (node (lf 12819341499) (lf 17181909176) (lf 12214689846) (lf 12819341499))) (node (node (lf 3691241495) (lf 14966989007) (lf 3260715) (lf 3691241495)) (node (lf 98967590576290) (lf 140752589668560) (lf 3252619) (lf 98967590576290)) (node (lf 132503030833321) (lf 140203773452495) (lf 12080930868) (lf 132503030833321)) (node (lf 139100906021045) (lf 14020088513050675347516) (lf 15033262176) (lf 139100906021045))) (node (node (lf 10404369013426501148690) (lf 132506252353681) (lf 3277117) (lf 10404369013426501148690)) (node (lf 8486322024707295297670) (lf 108203214782563297027211302) (lf 3383707) (lf 8486322024707295297670)) (node (lf 1387141674136125476) (lf 1153054011731837136) (lf 16644333688) (lf 1387141674136125476)) (node (lf 69823216705567) (lf 141304358985967) (lf 138553901154406) (lf 69823216705567))))) (node (node (node (node (lf 9518817198302440767492) (lf 140200551866551) (lf 1153061708313116862) (lf 16644923512)) (node (lf 51131384602653) (lf 1622166) (lf 3473729) (lf 51131384602653)) (node (lf 10920940888539839889416) (lf 1071983720075411622) (lf 3539327) (lf 10920940888539839889416)) (node (lf 12416622771) (lf 958563) (lf 98967321215016) (lf 12416622771))) (node (node (lf 2751537157) (lf 1630279) (lf 3252619) (lf 2751537157)) (node (lf 270365) (lf 12839366271999406604316) (lf 3375457) (lf 270365)) (node (lf 1925307) (lf 1941739) (lf 10469531676) (lf 1925307)) (node (lf 855784546461073558) (lf 8389566517) (lf 126455917625396) (lf 855784546461073558))) (node (node (lf 1466515) (lf 7315529805) (lf 3490079) (lf 1466515)) (node (lf 1466531) (lf 17114587355) (lf 3285391) (lf 1466531)) (node (lf 16040583343) (lf 69826572574823) (lf 123155906297886) (lf 16040583343)) (node (lf 4094124061) (lf 8389615707) (lf 139650191573046) (lf 4094124061))) (node (node (lf 12282224791) (lf 1712209) (lf 3391797) (lf 12282224791)) (node (lf 56628540153895) (lf 6913040483) (lf 3473785) (lf 56628540153895)) (node (lf 3691421747) (lf 62129856913457) (lf 15033720928) (lf 3691421747)) (node (lf 1135011022429847708) (lf 1153060609606910140) (lf 139653010145376) (lf 1135011022429847708)))) (node (node (node (lf 2483101701) (lf 1144019321196298398) (lf 141304359002337) (lf 17047576702)) (node (lf 34636696870935) (lf 23086432352) (lf 3227975) (lf 34636696870935)) (node (lf 828759099802173604) (lf 66528037642343) (lf 100065222246416) (lf 828759099802173604)) (node (lf 12685058213) (lf 974899) (lf 11275108392) (lf 12685058213))) (node (node (lf 11342585993) (lf 1892551) (lf 3514795) (lf 11342585993)) (node (lf 270353) (lf 69825498701855) (lf 3539297) (lf 270353)) (node (lf 4094042157) (lf 1941613) (lf 10469859356) (lf 4094042157)) (node (lf 136901614280873) (lf 8121147447) (lf 136351522422836) (lf 136901614280873))) (node (node (lf 1482899) (lf 7449747535) (lf 3408169) (lf 1482899)) (node (lf 55528894308389) (lf 17114587295) (lf 3441009) (lf 55528894308389)) (node (lf 3288703017) (lf 69826438291535) (lf 131951999451166) (lf 3288703017)) (node (lf 4094074909) (lf 17114833147) (lf 1925187) (lf 4094074909))) (node (node (lf 270345) (lf 15101206735) (lf 3522869) (lf 270345)) (node (lf 88859811084653856798556166) (lf 13134604255219359170596) (lf 3375485) (lf 88859811084653856798556166)) (node (lf 3691405331) (lf 13577312605488510992432) (lf 15436374118) (lf 3691405331)) (node (lf 4228309039) (lf 2089087) (lf 16643981412) (lf 4228309039)))) (node (node (node (lf 10134560903) (lf 4094042145) (lf 141304224751857) (lf 138555109113976)) (node (lf 8191210140627843104918) (lf 16846151899) (lf 3342667) (lf 8191210140627843104918)) (node (lf 1433773) (lf 62129454227497) (lf 136349106503696) (lf 1433773)) (node (lf 11437512784544503578662) (lf 111830139851395718072385586) (lf 131952670539816) (lf 11437512784544503578662))) (node (node (lf 9961593105863934074886) (lf 1630345) (lf 3293455) (lf 9961593105863934074886)) (node (lf 123705863938193) (lf 15101321435) (lf 3457381) (lf 123705863938193)) (node (lf 15906218149) (lf 68727060930637) (lf 138548935098396) (lf 15906218149)) (node (lf 4228358203) (lf 2039929) (lf 123157516910646) (lf 4228358203))) (node (node (lf 2080563219) (lf 5302181903) (lf 3162411) (lf 2080563219)) (node (lf 99517413531813) (lf 6510321697) (lf 3359091) (lf 99517413531813)) (node (lf 7583703057) (lf 132507192058063) (lf 11274616867) (lf 7583703057)) (node (lf 8389107741) (lf 9372081034554964132026) (lf 17046683715) (lf 8389107741))) (node (node (lf 32437673631771) (lf 16175079633) (lf 3473719) (lf 32437673631771)) (node (lf 127004935774343) (lf 108203214782563847118798918) (lf 3506557) (lf 127004935774343)) (node (lf 12282388627) (lf 132507191877809) (lf 16107044899) (lf 12282388627)) (node (lf 8523341871) (lf 14093884496544902398014) (lf 15772467302) (lf 8523341871)))) (node (node (node (lf 13356032135) (lf 175925887369248) (lf 1157564759124410592) (lf 13356032135)) (node (lf 2214846493) (lf 68725718605853) (lf 3293529) (lf 2214846493)) (node (lf 1433763) (lf 893035) (lf 10940022812) (lf 1433763)) (node (lf 101717107859607) (lf 8389599349) (lf 100067638165556) (lf 101717107859607))) (node (node (lf 26939175837705) (lf 1794255) (lf 3277083) (lf 26939175837705)) (node (lf 417827) (lf 17114603743) (lf 3424615) (lf 417827)) (node (lf 3288719375) (lf 110016824881924623630434348) (lf 92369580261406) (lf 3288719375)) (node (lf 12550824091) (lf 2039992) (lf 15772074038) (lf 12550824091))) (node (node (lf 3691175943) (lf 16040730831) (lf 3309867) (lf 3691175943)) (node (lf 1368103) (lf 123709957996704) (lf 3375481) (lf 1368103)) (node (lf 132503030800529) (lf 9372026984762365821102) (lf 12214255651) (lf 132503030800529)) (node (lf 139100906021021) (lf 14020088513050675216444) (lf 15772418144) (lf 139100906021021))) (node (node (lf 120407194837147) (lf 1080987069898670224) (lf 3277119) (lf 120407194837147)) (node (lf 1384489) (lf 130857387704518) (lf 3408255) (lf 1384489)) (node (lf 11363716799950764785700) (lf 1085498367919390896) (lf 16912449571) (lf 11363716799950764785700)) (node (lf 34638307647519) (lf 141304358887647) (lf 139653412798566) (lf 34638307647519))))) (node (node (node (node (lf 1335431) (lf 140200551833775) (lf 1148555359906676926) (lf 16912449643)) (node (lf 10478164998020239958042) (lf 14899789974) (lf 3522881) (lf 10478164998020239958042)) (node (lf 10920940892388331929608) (lf 62129454243941) (lf 9663963152) (lf 10920940892388331929608)) (node (lf 12685058227) (lf 958515) (lf 100066832859176) (lf 12685058227))) (node (node (lf 2751602697) (lf 1468216364241534982) (lf 3326211) (lf 2751602697)) (node (lf 6509830173) (lf 1826911) (lf 3408225) (lf 6509830173)) (node (lf 1053944579064430754) (lf 1958123) (lf 123155772080156) (lf 1053944579064430754)) (node (lf 101717107974313) (lf 7852564533) (lf 12080472116) (lf 101717107974313))) (node (node (lf 12013723795) (lf 7315628109) (lf 3522847) (lf 12013723795)) (node (lf 1859747) (lf 14967070879) (lf 3342703) (lf 1859747)) (node (lf 1450033) (lf 62129856897071) (lf 10604019742) (lf 1450033)) (node (lf 8389107771) (lf 8389615675) (lf 15033172035) (lf 8389107771))) (node (node (lf 12282159239) (lf 62128917192783) (lf 3424565) (lf 12282159239)) (node (lf 56627600613383) (lf 128658297348258) (lf 3539321) (lf 56627600613383)) (node (lf 3959857203) (lf 62129722695729) (lf 819235) (lf 3959857203)) (node (lf 1564735) (lf 140754468946108) (lf 15435874404) (lf 1564735)))) (node (node (node (lf 1105927) (lf 1144019321196232862) (lf 141304358969585) (lf 136355548954736)) (node (lf 52231030431771) (lf 1794139) (lf 3342663) (lf 52231030431771)) (node (lf 792726454291169416) (lf 62129454243881) (lf 123154966773776) (lf 792726454291169416)) (node (lf 846777897163571364) (lf 1007715) (lf 126455112319016) (lf 846777897163571364))) (node (node (lf 92368641532038) (lf 1630343) (lf 3547567) (lf 92368641532038)) (node (lf 794657) (lf 69825364451359) (lf 3375461) (lf 794657)) (node (lf 3288702989) (lf 68727060930661) (lf 15771861020) (lf 3288702989)) (node (lf 101717040857256) (lf 8523800679) (lf 138550545711156) (lf 101717040857256))) (node (node (lf 1482909) (lf 5436465167) (lf 3424553) (lf 1482909)) (node (lf 55528088969221) (lf 9371954918371161129118) (lf 3457393) (lf 55528088969221)) (node (lf 7583703085) (lf 69826438291503) (lf 136350046027806) (lf 7583703085)) (node (lf 8389107765) (lf 16980599003) (lf 16107044931) (lf 8389107765))) (node (node (lf 153933775552520) (lf 16174948559) (lf 3359031) (lf 153933775552520)) (node (lf 127005338443943) (lf 13134604257418382426148) (lf 3391869) (lf 127005338443943)) (node (lf 12282405043) (lf 13577312605488242360368) (lf 1925155) (lf 12282405043)) (node (lf 4228309023) (lf 69826438225983) (lf 16912449636) (lf 4228309023)))) (node (node (node (lf 13355786375) (lf 175926021685296) (lf 141304224751841) (lf 139654620758136)) (node (lf 8191210140627843072142) (lf 14967070875) (lf 3293521) (lf 8191210140627843072142)) (node (lf 1417379) (lf 66527500738601) (lf 138548129792016) (lf 1417379)) (node (lf 11437512784544503578646) (lf 2056419) (lf 136350717116456) (lf 11437512784544503578646))) (node (node (lf 927837191354310790) (lf 13960265864) (lf 3375385) (lf 927837191354310790)) (node (lf 1335331) (lf 140202833862875) (lf 3539301) (lf 1335331)) (node (lf 15906349229) (lf 68727060930605) (lf 139648446742556) (lf 15906349229)) (node (lf 4094124083) (lf 1693419988264583272) (lf 12214632502) (lf 4094124083))) (node (node (lf 3691175955) (lf 7449862223) (lf 3195179) (lf 3691175955)) (node (lf 94569275629730) (lf 12986944728738600452128) (lf 3391859) (lf 94569275629730)) (node (lf 91882494582086001678942224) (lf 132507192058031) (lf 11275624488) (lf 91882494582086001678942224)) (node (lf 68723570810909) (lf 2072701) (lf 15033204832) (lf 68723570810909))) (node (node (lf 50029859676187) (lf 15101206673) (lf 3506487) (lf 50029859676187)) (node (lf 6715398561535624495238) (lf 108203214782563847118798886) (lf 3539325) (lf 6715398561535624495238)) (node (lf 6863008549520194945170) (lf 141303419347153) (lf 16107462768) (lf 6863008549520194945170)) (node (lf 8523341855) (lf 14093884496544365527102) (lf 131956831289446) (lf 8523341855)))) (node (node (node (lf 1122313) (lf 581699) (lf 1157564759124345056) (lf 1122313)) (node (lf 270367) (lf 68725987057741) (lf 3244381) (lf 270367)) (node (lf 1532079) (lf 909419) (lf 92369446043676) (lf 1532079)) (node (lf 855785096552530086) (lf 8121131109) (lf 12080144436) (lf 855785096552530086))) (node (node (lf 7674638256168252850312) (lf 1925339) (lf 3293467) (lf 7674638256168252850312)) (node (lf 811043) (lf 15101321375) (lf 3457383) (lf 811043)) (node (lf 7449485359) (lf 139104396091565) (lf 98966650126366) (lf 7449485359)) (node (lf 9224227824150620029082) (lf 17181909176) (lf 131953610063926) (lf 9224227824150620029082))) (node (node (lf 10671546515) (lf 16040714439) (lf 3326251) (lf 10671546515)) (node (lf 30239724216359) (lf 1153045214564843680) (lf 3408249) (lf 30239724216359)) (node (lf 797232803100295312) (lf 1974385) (lf 12215148598) (lf 797232803100295312)) (node (lf 139100905971885) (lf 14020088513050138345532) (lf 131956428636256) (lf 139100905971885))) (node (node (lf 120407060603027) (lf 1522266157645053970) (lf 3375425) (lf 120407060603027)) (node (lf 26940786663433) (lf 130857387704486) (lf 3441023) (lf 26940786663433)) (node (lf 1387172460931489842) (lf 1153054011597390000) (lf 16912769148) (lf 1387172460931489842)) (node (lf 69823216672799) (lf 1153061709118554334) (lf 16107044971) (lf 69823216672799))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27430dc1ef0431 0x187e1e183f48c3b 0x12c2310c3b103fe 0x188e26584b189e2) (w 0x11ba312c2c90501 0xab4310462789f6 0x18ae27884ee8c53 0x65a316c34507e5)) (q (w 0x902317c3f50722 0x65a160c2c10572 0xf341f1463182ca 0x18d627d84f88c67) (w 0x18de15d8229050d 0xef231cc62b0995 0xb9417a463b835a 0x13e427d84dc8c7b))) (q (q (w 0x190627884808c7f 0xf9a248c4eb0921 0x13ec2524643879a 0x13541ca464589f2) (w 0x10241dc44318862 0x17942f185e109ab 0x119e27184668c8f 0x1192254c4ab0951)) (q (w 0x8b414246498c82 0x193615f82828c97 0xa1a1f2c3cd07c9 0x1946166864f845e) (w 0x11fa329c1f107e9 0x1034321465589f6 0x196618485d68caf 0x11fa32dc4fb09d9)))) (q (q (q (w 0x86c0ca865d8c4e 0x19860b281808cbf 0x5ea331c32d07d1 0x13220bdc183070e) (w 0xdbc25c818389f6 0x10b621684408ccb 0x8ec22e84a30925 0x8bc00544418226)) (q (w 0x44c214845e8ccf 0x119427884de88bf 0x19ae1c982ec8cd3 0x191616b86450c41) (w 0x2a336c4f108c9 0x8bc142466f8af6 0x81610281268ce3 0x87232ac65509f1))) (q (q (w 0x138c27046738c92 0xedc33ac48309c3 0x193a33cc21b0cef 0x13ec25c467b856a) (w 0xfd233fc4af0cfb 0xf3c14c43c98792 0x117622e81128d03 0xfcc0c1c18309f1)) (q (w 0x1fe03f82988d07 0x1a161d786550c59 0x11940cb842b08e1 0xeb41d0866102ca) (w 0x1a2629d800a8d0f 0x13ca345c65d0431 0xf740bf846788ce 0x1a361d282a303ae))))) (q (q (q (q (w 0x5ec233c46707b9 0x54c339817a8d1f 0xb541ee4673819a 0x13ec23f84ed0432) (w 0x7c41d8819508de 0x7c40ca42d58786 0x7c434581948d23 0x1904277468b8762)) (q (w 0x120a349c2190c83 0x5f234ac44f09c6 0xe940eb82a308ce 0x2840fb821a8d2f) (w 0x1a6e1e683fe8d33 0x13fc239c4e308e5 0x1a7e1fa81950d3b 0x1422c84db0845))) (q (q (w 0x1a8e0ef81268d43 0x1a8a227c4e3089d 0x7c432f41db83b6 0x1f414c465f8762) (w 0x1a961d886908d47 0x652353c1f10435 0x5940ca46a98726 0x49a356c3b10d57)) (q (w 0x109a0eec1dd03c6 0xf041fa41e38852 0x10a60668102884f 0xe6a356c1f10d59) (w 0x3240c046af879e 0x1ace34983dc8d63 0x5fc35ac6490431 0x1ae632083da8d6f)))) (q (q (q (w 0x1aee0e783a5043a 0x1af60e7833707b5 0x10ea35fc36307b5 0xcbc35d443b885e) (w 0xdc01f46c182a6 0x10942118004806f 0x108e22f84c6807f 0x114a212c16f031d)) (q (w 0x10bc23c4453885e 0x10be217846c88f3 0x44a236c6a10225 0xe3c174445988b2) (w 0x1b0e32083e08d43 0x1842267c4d1099d 0x184a362c409081e 0x1b1e3628619082a))) (q (q (w 0x5da226c4b10899 0x16c0cd40498092 0xe441fa46c98762 0x1b22348c6910d97) (w 0x120410e46c983fe 0x114626884508d9b 0x100203ec07d0481 0xe340c946cf879a)) (q (w 0x54c35d41938336 0x5fc1c883dc8337 0x10ac23284ef0da3 0x11960ba839a8857) (w 0xe9427a846b0da1 0x112e27d844a89df 0x1ad40be446f88de 0x8ec24884a089eb)))))) (q (q (q (q (q (w 0x86c32e81928923 0x254130807c8943 0xb7203ec2c1012e 0x6bc1de4095857e) (w 0x754052821c812f 0xb061c582e884c3 0xbaa1c5c4fb095d 0x1a0c1b646b58726)) (q (w 0x1b461a283f08d07 0x1b4e03a80770881 0xdba1c5c38b09f1 0x13fa0c1c3f10306) (w 0xad414044f989c6 0x1b5e03082848dab 0xbdc1ed865b0971 0x196e1d182e5065e))) (q (q (w 0x4640b880d7031d 0x5c612f835c81af 0x97e1a6834f0881 0x12f41b684e30999) (w 0xd1432d434d85ee 0xcbc1a6434f8786 0xdb21a6c2e5068a 0x138c25944cd8c46)) (q (w 0x13e627c84bc8967 0x12fa0c1c3c30305 0x196e17c84bf89a2 0x12e216fc2bf05bd) (w 0xcbc1ed444b8896 0x12d626884b48973 0x17aa002c1e30009 0x8120f1c319062e)))) (q (q (q (w 0xb9417b4205840e 0x13461a2836c840f 0xbe2243c489090d 0xf041f446d985ca) (w 0xf0c1ee46db865a 0x1b7e33f82ec8dbb 0x12f2370c275046d 0xd2436944bd89c6)) (q (w 0x111e244844689c7 0x148a244c2310dc1 0x86a371c5c303aa 0x30c07c46e5890e) (w 0x5de062817681f3 0x3da1eac32b07a9 0x30c07d40f78186 0xd76193835c81f7))) (q (q (w 0x3621a0c3250681 0x30406d40d98182 0x1260de804881b7 0xcf20b8c32702e1) (w 0x2ec07541bd863a 0x3b605d80ec81d7 0x89a13fc22104fd 0xc7c1a94227843e)) (q (w 0xd4618f8350867b 0x19421a9c3a10cc1 0xebc316465180c6 0x1b9e1d483f48cc3) (w 0xef2329c3b10ca5 0x2c403e46e98356 0x35e09180d680fb 0xd3a1a6c3070699))))) (q (q (q (q (w 0xec434f434f860e 0x97e18f825e8d3f 0x44a22ac4550225 0x116c089445788ae) (w 0x116e249823a8227 0x9fa11dc4950475 0x135c1ca427f8932 0xe5626c83948927)) (q (w 0x124a221c4fb0885 0x12ac222449389e2 0x11562748454888b 0x112222bc4eb08ad) (w 0x136c246444989b6 0x9fe26d827e891b 0x10ca089c4c50225 0x128c21a44338946))) (q (q (w 0x10fe251843e886b 0x127224ac4a3092d 0x128c22d44978946 0x12662b9824088b7) (w 0xb9a24ec5730015 0x31402442e7818e 0x128e05b800a8093 0x2a255c5710015)) (q (w 0x31c00544c58ac2 0x13662ab800a89af 0x2a26dc5690015 0x160c00544e98afe) (w 0x13c62bb800a89d7 0x2a27dc55f0015 0x1594005455f8ada 0x1bb62ad800a8dd7)))) (q (q (q (w 0x2a284c5090015 0xebc1a646ef8a3a 0xd3e1d7834e869b 0x5f2378c6770439) (w 0x19e2335c0cd0cd6 0x73c29a46f383ee 0x59c23646f5839a 0x12c433546f782d2)) (q (w 0x902335c3a70cda 0x12c417546f98c0a 0x1b0410e838f0902 0xc541d380cd065e) (w 0x12cc35a817c8d83 0xf6c27b84f3085e 0xe940668315065e 0x12e61d184b88d6b))) (q (q (w 0x1bee1a0813707cd 0x5941db866902fd 0xedc33a82188cd3 0x169237ec1f70ceb) (w 0x171237fc5ab068a 0x19e2380c1f703de 0xc4c309467982aa 0xc4c2fb47038be2)) (q (w 0x75429047058612 0x1bec1f14707839e 0xe7c1d085a28df7 0x1c2e1e686fa8e13) (w 0xbaa079c0f305fd 0x5f41c78469096a 0x3341d383150d6a 0xb1437c470d865e))))))) (q (q (q (q (q (q (w 0xfaa388c2c90e1f 0x73c36047138682 0x1c32360c0af02a6 0xfca35ac6b50722) (w 0xe5c1e083050686 0x1c361e58652860b 0x18438ac0670cdd 0x1c6602082848e2f)) (q (w 0x12c431586a10971 0xe8c18a821d0902 0x14ca38dc153065e 0x1c7e0ea871d809e) (w 0x11b2390c0af0e35 0x100a073c0e101ce 0x15c01f4723879a 0xd1407282f68e4b))) (q (q (w 0xaa41e4472785ca 0x99c134823a8553 0xf26198836a8477 0x872394c0e5040d) (w 0xc7c1b6472b82a6 0x2e4081472d863a 0xb1c351472f8176 0x8c00246a3879e)) (q (w 0x15c0cb4731804a 0x37c22f800502d6 0x41c06780cb01c6 0x5b40cb47338212) (w 0x1cc4399405780ae 0xc542f6473180ae 0x44c23d47338632 0x19414141d983b2)))) (q (q (q (w 0x1cd607282f888f7 0x1cde0ff82ad07f1 0x1c7239cc04d0989 0x114c398473b814e) (w 0x14c317473188f2 0xec41408285054e 0x1c9e1d887268e7b 0x199a312c2290c49)) (q (w 0xb1414c82810086 0xf342bd86250df2 0xb2c16386f88e7f 0x1d0e03282830e83) (w 0x1d1639f81f10c2d 0x1d1e11482cb0501 0x8ec14787498df2 0x15e439987450e62))) (q (q (w 0xec42f685d10c06 0x8ea147c73f0c2e 0x7fc048873100ee 0x111c147854f00b6) (w 0x174430185790e66 0xec402785330bda 0xa3e169873f0c2e 0xf2c22f80cb05d5)) (q (w 0xd2c11d8383071e 0x1cdc15483f506c2 0xa043a0854f03fe 0x141439385f9045a) (w 0xb4c14784b70982 0x174430185790e66 0x1cfc30b83b10bda 0x8bc02f800a851f))))) (q (q (q (q (w 0x1d042bd82810506 0xd14332872686c3 0xccc19884e28ccb 0x1404267837106de) (w 0x1b2439e809101be 0xa140298479088e 0x138e0ff8281054e 0x14141b886db07e9)) (q (w 0xa9c0ff84e309a6 0x8b41b082810a9e 0xec414786650bf2 0x174430185790e66) (w 0x13c299873b0bda 0xbd2147c73f0c2e 0x17e41728345075e 0xa121b0c225045a))) (q (q (w 0xd84269c6d70e2a 0x153c0fb86e50982 0x185c14785c10e86 0x1cec2f687330e7e) (w 0x7c439e428f8516 0x138c26985c089c7 0x18d439f861706c2 0x87423f86270cfa)) (q (w 0x704057828b0bda 0x652147c733051e 0x183412043618722 0xb941a282f489a7) (w 0x2fc175856689c7 0x17439246658172 0x1b6e116852a80bb 0xf3417381730735)))) (q (q (q (w 0x8bc2fe85f500d2 0x5ce1408283045a 0x65a372c06709d5 0x18c327471580b6) (w 0x1cdc12c86d28e4b 0x111427f80930122 0x7fc1d8847708e6 0x18d421b4259855a)) (q (w 0x3fc1c8806f07ea 0xa8412c86c9032e 0xab40ff805b0762 0xa8631a862e84b3) (w 0x11ce25684a508f2 0xba2147c153051d 0x88c2e485d3065e 0x1cc61e184b8895b))) (q (q (w 0x19c2399c32307b1 0xf1c1ee473b80c6 0x13433741c98392 0xa023a5c22f0e8b) (w 0x185c387c6250e1e 0xcbc38f83e08e9b 0x18c337471f8746 0x1c5c2e0474f80be)) (q (w 0xa143a7854f0c52 0x13b431a874b0e9a 0xa2c30a85ed0e3e 0xa8c38e4717851e) (w 0xa2c30a87170e3b 0x4fc1f9428f851e 0x8b4140413f8276 0x4c609881bc8e2f)))))) (q (q (q (q (q (w 0xbe20dec04f0a6d 0x4e40c9471f8726 0xc74399474b8276 0x2ec05c81048e67) (w 0x1d3625a84e4820b 0xba2098c2450261 0xc7c1f8424585ca 0xf2c37347518646)) (q (w 0x4f4049475383d6 0x8b417e413d8276 0x1b661d586d88eab 0x4b619d812d07b5) (w 0xf6a3abc1eb0431 0x13c28c47598d42 0x33c01281088eb7 0x4261d58206819f))) (q (q (w 0x6923aec04f0a45 0xf2c1f9475f80ca 0x1d8602d81988797 0x77e0ef833f07c9) (w 0x76a06bc0d7024d 0x71c3ab433f86b2 0x5240a6845c87cb 0x80e23e82028eaf)) (q (w 0x11f610d8695020d 0x5441bf82790a29 0x8bc140437f828e 0xa9c026866f0d2b) (w 0x1d9603382848ec7 0x1d163a28767845e 0xdfa387c22f0e1d 0x18ac10d83d9065a)))) (q (q (q (w 0x194c28284fd090e 0x185c20e83c303e2 0x1704026866f0e1e 0xe8c38e87630e8a) (w 0x183c2f682d107ae 0x8621bfc28b051e 0xcfc321441d890e 0x102c0ef82050d9e)) (q (w 0xcfe30a86050af6 0x1a6a06bc1db01ad 0x77c06b83590e22 0x1854302857b0816) (w 0xfda06bc33f0362 0x19540d8c3f90712 0xf441f441db8436 0x5240a6825883bf))) (q (q (w 0xcfe27c81b084b3 0xd663a78741050d 0x9e41e8c029046d 0xfe60a8851507ef) (w 0x11fc150c6270541 0x153c02d83f90436 0x134337822f06b2 0x1d142e083b103e2)) (q (w 0xdfc06b86170ec6 0xa3c145860f01fa 0xa3e1d9872881af 0xfd21bfc44b020d) (w 0x8b411b43f98c6a 0x1c7613786f88c87 0x1ca6364869d0c51 0x18a4282843b00dd))))) (q (q (q (q (w 0x35e05780d68877 0x7c4349c6930db9 0x86c07f86c88e8b 0xc0a07fc48708f2) (w 0x754359435786ae 0x1ae410c46b38546 0xd5411583028d73 0x41422682ec8d93)) (q (w 0xfca226c0b9017e 0x18d434847638762 0x1da620783b88d23 0x1dae1d183c30d65) (w 0x150a3b6c6350c3d 0xbe23b7c5d5059a 0xb941d980e506fe 0x3040c7437f8616))) (q (q (w 0x894144418f818a 0x1dc602786ee8513 0x13c3b880630a31 0x1dd611482408ee7) (w 0x1cf239ac3b30e69 0x18d43938549045a 0x86c23f86270cfa 0x1aca393c55303e2)) (q (w 0x1dde1d183c303e2 0x105420785510aa6 0x1dee0ea87208ef3 0x1dec2a884090e4d) (w 0x1de42a6831502a6 0x6a42a385410eb6 0x35c20781bc8e4f 0x9ac24a845c8ef3)))) (q (q (q (w 0x5ac19c833b049e 0x24c39983d905ae 0x111c31584a9032e 0x141427e850308f2) (w 0x1ca431080bb01be 0x16c15683a30786 0x10ea127c3b103fe 0x14d4310850501fe)) (q (w 0x13c0ff805b055a 0x10543bc875d04d7 0x10ee06b87270352 0x37c13384230679) (w 0x64c1b8836d01ca 0x11fc2428627099e 0xcbc0e381d30436 0x14c4390831502a6))) (q (q (w 0x7bc027852d0a36 0x13c29a40df80b6 0x37c0278528867b 0x6f4204875d067a) (w 0x18d436d873c81bf 0x76c23f83450c4e 0x14c40f781530436 0x37c156804f0a46)) (q (w 0x1c9c0d4843b01bf 0x189c0cb433d81ae 0xe441c4842388fe 0x7541d186b30432) (w 0x1b1c0f7805b0877 0x103c1af85c50be2 0x170c380876a892b 0xa8c127452d8b6e)))))))) (q (q (q (q (q (q (q (w 0x16c07f806e849f 0x1a8432940ff83fe 0x4c407f84b70a0a 0xab40e2845f0986) (w 0x4c60a68149049e 0x4c2150c3b10541 0x9341a881318616 0x96422f82d7098e)) (q (w 0x93c303857d0ba6 0x5240e881c5094a 0xe0c1d887370436 0x187407f85050ca6) (w 0x7fc150843708fe 0x17ba127c2ad00b6 0x11fc30e824f03aa 0x7fc02d82ad0542))) (q (q (w 0x105420784950a5a 0x1dec2df424f86be 0x1b1224ac5b70b86 0xc0a21dc5eb0876) (w 0x130e116871707fa 0x130c2fd877b0bcd 0x189c0c980dd01ca 0x10ec0a9821b08fe)) (q (w 0x10ee02d840903de 0x1252350c04d0015 0x6a412784090876 0x8c065846c8d8b) (w 0x11f4081807500e6 0xc0c02980dd0122 0x113c11680cf050a 0x11fc24185b90886)))) (q (q (q (w 0x86c1a183450696 0xab418a815303b6 0x16cc2dd855d0e02 0x8e2e285b70b7e) (w 0x9341a883830261 0xb5c26387370ca6 0x52412c845f0a0a 0x86c0e281d101fe)) (q (w 0x11fc21b84a50c3a 0x184c15683b10542 0x17ac2e785ff0aea 0xdba03ac1ef00b6) (w 0x1cc1a180050476 0x8b4048830300ee 0x17540b985fd054e 0xab415040738e5a))) (q (q (w 0x33c039407783de 0x38c03b85f1062a 0x64c05d80dd01ca 0x110c313844f099e) (w 0x86c23f8483090a 0x16c0f7807502a6 0x1d61d8847280e7 0x1b1420f80730045)) (q (w 0xb4439381a9049e 0x1dca039c0d7067a 0x13a426d84f10ef6 0x1de045828300be) (w 0x74c19b86c30439 0x3fe320821c81c7 0x1da098c22d050d 0x103c16686510812))))) (q (q (q (q (w 0x52603980d700ef 0x5ce026873b09f5 0x71603980d70352 0x13a20e8c04d0ee1) (w 0x13426d84eb0eee 0x93e39d81d1049b 0x2c06286af0931 0xcf6026825989ae)) (q (w 0x93e3a3873b049e 0x3da150c1f10541 0xd4618082fd0286 0x1cc0a4824f0389) (w 0x102424a80de80e7 0xba0a4c0d7081e 0x105401141c5802a 0x5242e2875d0a5a))) (q (q (w 0x8e06b81a90a82 0x37e20780df0eb5 0x15220a4c27d046d 0x54421d854706fe) (w 0x8b4112840f004e 0xa140e2814886ff 0x103c31280df06fe 0x37e01c80fd05a2)) (q (w 0x6f63ad826b0379 0x8fc14a82e70735 0xdcc1678303030a 0x5400c823704de) (w 0x9341178281050a 0x37c1688415037a 0x96c11b41bd8352 0xb9a0a4c2810292)))) (q (q (q (w 0x8a419e41c58652 0x522017c02f0292 0xbc1178285002a 0xb4406f81bd083e) (w 0x8c01c81a901fa 0x93a011c07301ae 0x6a4011817300ee 0x394250402381ae)) (q (w 0x35c01183bc805f 0xf0c342821a8047 0x35c01183b88073 0x8bc03382868047) (w 0x8e057802280e7 0x1de15681f703b5 0x8da06bc1a90779 0x10541dc40df844a))) (q (q (w 0x5ce12e835c8293 0x6f602d81ef032d 0x24a11fc013044d 0xa02126c05b03de) (w 0x7bc0c9424f858a 0x124c27e426b80b6 0xcf620b83ba85cf 0x836106811f0421)) (q (w 0x84619783c30d05 0x16521bfc4cf06dd 0x6c221dc58d0626 0x7dc1568443868a) (w 0x11ce02684d888db 0x24224ac3af0da1 0x13e41f940838106 0xb9418382ea8943)))))) (q (q (q (q (q (w 0x2ec05e8194894b 0x131e0e786b4832b 0x141422381ff0121 0x86a296c629055a) (w 0x10c262468383de 0x85c35f83f2898b 0x10c424084fd09da 0x8840b281cf0926)) (q (w 0x124e0f883c30446 0xba2342c27505b5 0xc4c35fc3b70e9a 0xb72361c223073e) (w 0x1b4605a86c584ee 0x171a361c32f0d85 0x8ac17e47218516 0xb721adc35b0e4f))) (q (q (w 0xeda394c2bb04da 0x10bc0bf472d89be 0x1cf621784b68e67 0xa123adc2ef0302) (w 0x105c1dc476b8452 0x1dce0b287148ee3 0x194a211c4230431 0xf0c17387778786)) (q (w 0xaf42ea83b105cf 0x5941118221054e 0x106c1dc4779874a 0x26413282dc8ef7) (w 0x121c265821b06e2 0xcbc25684b70962 0x12b62e985c90746 0x86c04f82bf0a85)))) (q (q (q (w 0x6b4243858902a6 0x1de43bb859f0a0a 0x132e15385d303e2 0xee23b9c1ff0ee5) (w 0x111423b477d8822 0x27c23bc1ef0122 0x150a3bfc05b04d6 0xa9c072877f0e76)) (q (w 0x16c23b81bc8eff 0x11dc173876e88ef 0xe943bc85c7015e 0xa9c111822102ca) (w 0x1dbe31d859e85cf 0x1c43bf858905ce 0xcfc17a42e78d2a 0x173c2ea834503e2))) (q (q (w 0xee43bcc4150812 0x17223bfc223043e 0xee420a85cf060e 0x1dfe2d982a70efe) (w 0x1de6111821f0ef1 0x1a54173877f0ba5 0xa12173c4c50b66 0x98c167477f8032)) (q (w 0x6414b830307fa 0xee4142869500c6 0x132c2ea47818466 0x1a542e784170822) (w 0x1e043bd83b9077a 0x16cc17387818b96 0xecc3c042e7898a 0xb9e26285b305ce))))) (q (q (q (q (w 0x12b2249c3a50925 0x7c42e483150996 0x7c40cb44ad82a6 0xe940bf44cb82ca) (w 0xa2c2e8478182ca 0x1a54262478385ce 0xe442818652898b 0x7bc0488477088a)) (q (w 0x150c2ea805b013e 0x131415382bf057a 0xb9c2e883ad00e2 0x1c63c185c70b66) (w 0x7c43308383076d 0x29410c42e7875a 0x11de15f8724888b 0x7bc262c09f0431))) (q (q (w 0x19f426e83b68a07 0x18dc33d82408f07 0x19ec00a82368cf7 0x173413a8739045e) (w 0x1ce62e682408cf7 0x172a3c2c2b50d01 0x189438b85d509c6 0x19f43c282410576)) (q (w 0x1b0c1db85d309ba 0xeb403885cd043e 0x1724189839f0b66 0x1ce233dc67b0b9e) (w 0xa02361c2b50576 0x1e1e15d87858452 0x2a340c6810e71 0x75c292804b0d2a)))) (q (q (q (w 0xf04218846302fe 0x88c11085610532 0x1e1c36187390742 0xeb433d859f02ca) (w 0x174a292c0710b66 0x1e1c36185250d02 0xec4249407180e2 0x106c2ea85d30b9e)) (q (w 0xb72249c411082e 0xee42e845258162 0x12b42c4456180e2 0x167c2e783bd035a) (w 0x106c20885d50926 0x17442b084170b66 0x73c1f0407180e2 0x12b60e7817c8927))) (q (q (w 0x1dba2b0c0230b11 0xd8c2c482e9074e 0x197c1b2822302a6 0xc0c2e480dd015e) (w 0x12bc28281b10686 0xa9c0cb82a108f2 0x192c38b822d00a6 0xec40b280710b8e)) (q (w 0xee420485d503e2 0x14c0cb45898b66 0x130415384790506 0x87c18384e30ef2) (w 0x10242ea81f10762 0xee42c485cb0b92 0x12da10fc5b302ca 0xcbc18382e90e66))))))) (q (q (q (q (q (q (w 0x59411181cf0b92 0x87c2e983a50b66 0x189416287388b13 0x16242e5841f0e2e) (w 0xee41af8071043e 0x171c31d8560843f 0x87c2cf856180e2 0xe943998394843f)) (q (w 0x174c1d883c3039e 0xee43b484150baa 0x8842b0859f02ca 0x87c2e785b30446) (w 0x17440388720843f 0x8ac11b4071843e 0x8860558218843f 0x18ca111c1e70349))) (q (q (w 0x1d341db4395881a 0x16260e782188ac3 0x65a2d9c14106b9 0x77a2e3c3870702) (w 0x9020efc12703ba 0x81436745c984da 0x4dc0dd81268b97 0x5da0ddc3e707c6)) (q (w 0x5fa0c2c045030a 0x11bc39745cf8dee 0x16040a983150d4a 0x2ec20d84110aea) (w 0x8c2b1446f817a 0x15540d4855d08de 0xe0c329446f835a 0x2e405e84ac8bab)))) (q (q (q (w 0xda416b44ad874a 0x19ee032853886d3 0x15e2340c7670945 0x13425146c38516) (w 0x69c0b781a101e2 0x10403384a28d9f 0x862367c6cf0def 0xc5c2b34721813a)) (q (w 0x1b3c2aa80d70af2 0x1ce614585628e67 0x15aa3a6c1530ae9 0x2ec112822d0db2) (w 0x2e411b86df0edf 0x1ce236fc39f017e 0x35c2bc86df04ee 0x112c08246df8e66))) (q (q (w 0xa425186d70ede 0x35c2bc86df003e 0x41639986cf0aaa 0x41428380270899) (w 0x35c2bc8567073e 0x9e39986cf0aaa 0x16040f382bd0e45 0x2f405d86a5032a)) (q (w 0xa9c38b4105875a 0xe0c2b58653089b 0x13741d683b705ce 0x1a9423c85050c4e) (w 0x159a173c0bb017a 0x15d42c082e70626 0x105c20c840d0af2 0x1222173c0270aba))))) (q (q (q (q (w 0x15ac2ba84a30056 0xc24189804d0aaa 0xbb2244c567062e 0x12c42448567073e) (w 0x2fc05c810508e2 0x416013855d05ce 0x4142bc82e70771 0xb9e2bc8739020b)) (q (w 0x2ec35246cf8772 0x19740ca46df817a 0x6b436147338436 0x1de41de82e68ef3) (w 0x1cca173c1050ac6 0x15d40f88153015e 0x15e420484150b02 0x157417385550516))) (q (q (w 0x1b3c0828563004e 0xb9e19f82f6820b 0xec42bc84090b01 0x15743678105075a) (w 0x11bc2b34105804e 0x1a741f9433f8772 0xcfe19f83bc88df 0x15bc16382cb0481)) (q (w 0x1cce15384948d9f 0x10141a1828905f5 0x101616680bf0176 0x15d4186828905f1) (w 0x2fc05d84050826 0x157419f8579075a 0x4c2144c2cd004e 0x1ce4144856b059a)))) (q (q (q (w 0x1604029853903ce 0x1b7c0cc826b032a 0x139c26e84790cfa 0x15e41d680bd0176) (w 0x4c6013855d067e 0xedc14584890ac5 0x15f41ce83ad0262 0x157419f8579020a)) (q (w 0x3bc1ab4027804e 0x159c197866481df 0x156433684ac820b 0x12b42ac4131804e) (w 0xe940824195804e 0xc4c082c0270ab2 0xc641db41998ace 0xbe63a6872e8513))) (q (q (w 0x1a7c33683830301 0x2ec35281f108e2 0x9c2ac80b9017a 0xcb41778566867f) (w 0x10160fb821886af 0x98c15b856f0481 0x4dc10285cb0e46 0x15bc05b86570c66)) (q (w 0x146c0258680826f 0xf0c16a86970aba 0x158c2c083a5039e 0x105420d840f0afa) (w 0x156405c80bd0176 0xa0a102c3b9004e 0x7dc29c80650d9e 0x16042b180af0436)))))) (q (q (q (q (q (w 0x12141dc8409082e 0x9c0d7872f08a2 0x8142ba815301fa 0x159a15bc1950afa) (w 0x15d415b82d5862a 0xbe215bc3bd040a 0xadc2348451040a 0xade102857505aa)) (q (w 0x11fc17783670435 0x27c23886270962 0x1b3c29c81ef04d6 0xe9c183856b0e2e) (w 0x2fc05c80bb0ace 0x8142ba80270ab2 0xadc2aa86e90aba 0xbbe153869485ab))) (q (q (w 0x146c025833f0946 0x158c057868b039a 0x11c4098857d082e 0x156405e80bb0d5a) (w 0x1ba42ae83b9004e 0x412098c2b70aaa 0x15f42568469096a 0xee409885810812)) (q (w 0x8142ba80270ab2 0x89432d410585aa 0x9ec16f413188ea 0x2a404e85070a72) (w 0x15640e682190132 0x8b40774205804e 0xc5c2ba856b0aaa 0x137c1db83130612)))) (q (q (q (w 0x7040ee817d0cda 0x2e42b780b7017a 0x156408285790742 0x1d6a05bc567004e) (w 0x159c05b83eb065a 0xe8405f80b9017a 0x9c2ac81050af2 0xa2c09b8562816f)) (q (w 0x15742c081050af2 0x15e405b83ad0752 0x1c6402840b7820a 0x9c05b856f0eea) (w 0x41436140b7879e 0x2fc1ab83e281df 0xe840c08469096a 0x2e405e81050af2))) (q (q (w 0x15f40138559016e 0x9d415e82da816f 0x159a09bc0ef0ac6 0xeac1db81dd8612) (w 0x137c01385590742 0x4142bc81950cda 0x19ec32542b7816e 0x127c152820503ee)) (q (w 0x1574123829104fe 0x1b7c36e83db0862 0xc05e83a90786 0x15640e783a1017e) (w 0x12042318627004e 0x65421784f70cda 0x158c05b81050af2 0xe15b856b01de))))) (q (q (q (q (w 0xe00181370b01 0x139c05fc42f0301 0x15e41d080b9017a 0x4de0138559020a) (w 0x1dbc2c082bd0501 0x12bc1db867d0752 0xe842b381990626 0xc2ba80270ab2)) (q (w 0x158c0828579016e 0x15aa001c13701de 0xedc37b864b03ba 0x15741d4866d09be) (w 0x60423186270d4a 0x2ec05e80b90742 0x4142bc80270ab2 0x11a425a8198804f))) (q (q (w 0x104c2be8575032a 0x15e41458563081a 0x9c2c08003020a 0x9e18486d88007) (w 0x1cda05bc3090211 0xc1c27140b98762 0x2f61d1812c8177 0x19a2077c09f0499)) (q (w 0x10343854105875a 0x4b605586b28213 0x1bf203bc0a100ed 0xea437941378752) (w 0x6661d18758832b 0xa3a071c14f01c5 0xebc05d41dd8616 0x4161d081048177)))) (q (q (q (w 0x8162cb802d0a29 0x91e2cb802b0cdd 0xbb2126c3af05cd 0x9fe17280cd074e) (w 0xbb205fc165017d 0xc2c1d380bf096e 0xbb205fc0cd05ca 0xa3e1d381810e7a)) (q (w 0x902148c6a905ed 0xeb42e242a58bd2 0xfec1cd42b78752 0xb7e01d82d685ab) (w 0x1b52173c63f076d 0xc36942f9845a 0x97e001825e867f 0x12073c00301cd))) (q (q (w 0xc01f40058006 0xd5e001845c807f 0x11621f5c00308bd 0xc22a44318006) (w 0x115e001845688ab 0x1102089c0030225 0xc3ab44418006 0x76600181d888b3)) (q (w 0x173a02ec00300b9 0x7dc26240038006 0x1d9c02084d888bb 0x122602584d888bf) (w 0x1ada24fc38d0d95 0xfd41c1849f0142 0x1ada251c1f7055a 0xab424f84a30702))))))))) (q (q (q (q (q (q (q (q (w 0x1412251c1f70142 0x7dc251841d883a 0xc1c12640a18142 0x3aa126c2e5068a) (w 0x902075c4310892 0x18414144a38bba 0x6060668180895b 0xc02212c1a70849)) (q (w 0x1872262c0f50466 0x138e0f781970cba 0x6fe1cb8399037d 0xc9c17f801d05f9) (w 0x39435543978652 0x39402d81928733 0x146e1e1862c8a0f 0x1102108c3450421))) (q (q (w 0x3940834337866e 0xca4195839a820f 0xc9c3aa453982de 0xfa430445558652) (w 0x10e021800a8ab3 0x152c0cac09f0329 0x51c15e82bf0c1a 0x158e0e786088abb)) (q (w 0xf8e192832b07c5 0x3ce194832701e5 0x139c26e84790d21 0x7dc04f821a8acf) (w 0x7040e785588ad7 0x101a2acc3250656 0x101a2b7c60d059a 0x15d6193832b057a)))) (q (q (q (w 0x7bc0f8856f0a95 0x15be193832b03ce 0x16f22bcc22f0d41 0x704212857d8ade) (w 0x121c0a386f10436 0x17d41d583b709ce 0x13c29744258aaa 0x32421280a50b03)) (q (w 0xedc26f84b105da 0x17d418482e50756 0xbb62f4839f0aaa 0x11ea212c3090bd1) (w 0x27c2ee854b0aba 0x85c2b785bd0516 0xedc37884e7090e 0xeac0a38559084a))) (q (q (w 0x16a41d085550bea 0x6ac10542ed85da 0x10041ff83bf0586 0x484193832b0822) (w 0x15bc35b420b824a 0x5941d281cf077f 0x6b42de85a9015e 0x82c2ee83bd0356)) (q (w 0xbb430284d50c12 0xffe37485bc8417 0x8422aec649042d 0x18ec3024211860e) (w 0xb4c1bf45cb85da 0x2bc10d81db090a 0x51c1dc84170bba 0x18242aa85f5068a))))) (q (q (q (q (w 0xebc0a38211060e 0x82c30685550bea 0x5fa169c2ed0c0a 0xffc0b281490ac6) (w 0x2b410d84810cda 0xb4c300815d0a26 0xe9c1768605028e 0xffa0aec5cb0b52)) (q (w 0x5742f442d383e2 0x1814105860d05a6 0x8c2ee415d85da 0x5840d783b90836) (w 0x164c0c881210236 0x5a4073420b877a 0x5f4067810302ce 0x120c19d866d089e))) (q (q (w 0x33410e86bb0902 0xf0c0e783a50616 0x177430485e9015e 0x173418d841b082a) (w 0x164c2aa85f5028e 0x16a4090811b02c2 0xef40d483b9019f 0x39e0ae820b0b7a)) (q (w 0xebc072871f0d49 0x137433e84e708f2 0x89c002848e82d3 0x44006816d04a6) (w 0x5a4081819307e6 0x3940f881070d4a 0x139c22984790786 0xe741db84dd0c6a)))) (q (q (q (w 0x2a002c3af0622 0x692006c6d707ee 0x12b40ba82bf041e 0x1274092812100c2) (w 0xfb42b9800d045e 0x106430480050b7a 0xc940af827b06f6 0x48408d8161064e)) (q (w 0x164c07386050bba 0x51c2aa85f502ba 0x5bc0d940058b9a 0x17a2006c1a50346) (w 0x1940064011873e 0x86c0f381f10b7a 0x121c34c854b015e 0x51c00883b709ce))) (q (q (w 0x5742c98311075e 0x39c30285550bea 0x104c1bd4005800a 0x36192832704f6) (w 0x34073c28b0bb9 0x57c0b080050c1a 0x36090811b02ba 0x1814207827906f5)) (q (w 0x584002860d001a 0xc9c08d815d02be 0xeda002c3250242 0xb0c203400d873e) (w 0xcac0f384008207 0x1b410d415f864e 0x189c228847f020e 0x1b6072819308ea)))))) (q (q (q (q (q (w 0x127200ec01d0efd 0xeac1db41078dae 0x19f426e85550bea 0x3ec0838225004e) (w 0x4421285e9003a 0x155400280dd0bea 0xef430240118242 0x6a406740278022)) (q (w 0x1814207860d004e 0x3e408d81610022 0x1554002812102ba 0x441dc8604800b) (w 0x112c1034005800a 0xe5c07b40118852 0xca4090832705fe 0x6b40118592804f))) (q (q (w 0xef420b85dd019f 0x4940c240f78772 0x3e4232849c81f3 0xca4195839b0e76) (w 0x1564050854b077a 0x3dc2d484090c1a 0x3de1dc84170bba 0xe940e7816502fd)) (q (w 0x146c282842f01f7 0x374356410783e2 0xc9c07982ff0b7a 0x33c1de411b8652) (w 0xee420885dd019f 0x16f40b283be8243 0x73c36085930356 0x18241d181210b52)))) (q (q (q (w 0x103c30083bd01ee 0xee420885dd015e 0xa6c12f41218bd2 0xb5c10e80bd0672) (w 0x120427b82f505d6 0x7ac33e84b50952 0x11a4235866d085e 0x8940be84f508c6)) (q (w 0xa1418580cd054e 0x6ac03285930506 0x152c1cd816301f2 0x33c2d481cf0142) (w 0x173419583a305ca 0x2bc30483c3077a 0xca43aa85f5075e 0x107c1be82650c1a))) (q (q (w 0xee409080f705a2 0x17a41928327000a 0x17d40a98210817b 0x9c2c983b103e2) (w 0x18240d481ad0b7a 0x48430683bd01ee 0x2f42ee841b0c02 0x41c2fa40278772)) (q (w 0x11e42de811b0762 0x12e42c984f70356 0x9c2d481cf0d6a 0x48430683c3077a) (w 0x106c30080f70c12 0x17a41dc80bd0bba 0xdb41098660804f 0x18ac26485010972))))) (q (q (q (q (w 0xcbc25d867d097e 0x110205ec3c3068a 0x5f2067c3330662 0x41a07bc0cd074e) (w 0x195410b40f9875e 0x16f2083c3af0a36 0x9d4073411b8a72 0x14192832706fa)) (q (w 0x1630080270c0a 0xc9419581e107d1 0x294335852f0b52 0x54c1db86f109be) (w 0xfa42f481c1073e 0xea418c83250656 0x39e0138605000a 0x12e42d481d50b01))) (q (q (w 0x18ac1e185e9098e 0xea41ce828909be 0x182401386050b26 0x39e002859301ce) (w 0xe52090c15306e1 0x39c3068125864a 0x40e104810282bb 0x131c036811b0b51)) (q (w 0x14c0f385f502a6 0xa0c2f484070e2e 0xc64193832b057a 0x1824073860d0b26) (w 0x9c302800502ba 0x9c302828b0bba 0x39e07985f480db 0x10340af40f3861a)))) (q (q (q (w 0x9c07986048237 0x1932079c06d000a 0x7dc2a5815d80ca 0x16f42ba815f8c1a) (w 0x19da0b0c1e70ade 0xe7c18982170752 0x10342f481c10c1a 0xc9419583e307d2)) (q (w 0x58400280270c0a 0x16f20b0c6090bba 0x46e2b7811b02be 0x117404c80950a95) (w 0xedc27384870432 0x17a40e0839f0626 0x144c08d827707d2 0x14192832b02aa))) (q (q (w 0x1814092860d0752 0x18242ee8161004e 0xc9c19581028237 0x4961e184948207) (w 0x137431a849501cd 0x18341d483c3076e 0x177403681e70aea 0x1814002811b073a)) (q (w 0x187a036c0f3004e 0x39e1ce83a905ce 0x183415e84ad0939 0x3cc036876701ce) (w 0x9c302811b0bba 0xe6a079c57d00db 0xa0c029819702c6 0x18141d683290656))))))) (q (q (q (q (q (q (w 0x53c10b415f804e 0xc343aa85f482c3 0x18140b4c329064e 0xaf40af416d804e) (w 0x39c273860d08f2 0xeb4079816d076e 0x46c1ce806d0b7a 0x1401386050bba)) (q (w 0x1b601386050516 0x1272079c0af0b11 0xe6a08dc4ad0d2a 0x16f408285a9030e) (w 0xcac1f481c10236 0x9c3028329064a 0x5a4304806d054e 0x46e00280270c0a))) (q (q (w 0xcd41ec824306d5 0x139426784df0c56 0x16f42b7815e82db 0x11e403682a70a72) (w 0xe741d483b709ce 0x5f601386050236 0xedc273847902bd 0x79c29c85bd075a)) (q (w 0xa9c0be860d0aea 0x181408d839d00da 0x5fa0afc5dd004e 0x9c302811b073a) (w 0x7ec0b6844082fb 0x173418d83ef0402 0x9c3028005073a 0xabc158811b0786)))) (q (q (q (w 0x1c5c2fa416d80da 0x1942a5816d0a36 0x1403682a70506 0x46c01386050752) (w 0x5f2036c4dd0c6a 0x1b42de8165039e 0x137c217862b0d7a 0xea41e183b709ce)) (q (w 0x1814002811b073a 0x1b60af85a9004e 0x13841db838d02f9 0xe7424084830cda) (w 0x46c0e780270c0a 0x16f20b6c15f0b52 0x27c2a58103020a 0x79c0e7816d0432))) (q (q (w 0x16a4036860d0aea 0x181408d85dd02be 0x9c302828b004e 0x9c302800502d2) (w 0x9e1c782f6800b 0xd5a036c0db021d 0xdba065c45b0196 0x19e2081c2570496)) (q (w 0xcec1ed4105815a 0x30c0cf411b83a6 0x10642d5415f818a 0x1409341698b42) (w 0x1f6002807c824f 0x1dd20b6c0050481 0x140dd417d800a 0x61e00285c8830b))))) (q (q (q (q (w 0xd5a002c00503bd 0x147a0cfc1c30396 0x9b424c41bb83aa 0x78619782f083bf) (w 0x43c0ac815b024d 0x56631c84b8824f 0x65c0adc39107e5 0xd1c07482f683f7)) (q (w 0x82619a83368403 0x110a105c4f90885 0x214041420f83ee 0x2161e783e68107) (w 0x175a0f1c1e30875 0x179a108c5df0626 0x1c9a109c5eb061a 0xf3c1f4422786aa))) (q (q (w 0xfc40f5825e8483 0x18d4329424387ea 0x94e26684a48497 0x9fa12bc0a50ce5) (w 0x2c404a425f8616 0x9fe1d884ca84f7 0x2f2144c30d09a1 0xebc28d40bd860e)) (q (w 0xb9e1d9839885a7 0x124a0f0c3a303c1 0xecc10042ed874a 0xbc61d885668403) (w 0x33a104c31d0411 0xc2c00840cf863a 0x94e18382528023 0x12121c3af0485)))) (q (q (q (w 0xc242fe40058682 0xc242d243198be2 0x19642ec431b8b46 0x84e3828212864b) (w 0x15dc189c3130ad1 0xca636383b8864f 0x1bea195c7710bad 0x1dc42d04331879e)) (q (w 0x80e0898202866f 0x1b219cc3cf0df1 0x12c376406d822a 0xd1e025866e8677) (w 0xd5623c850507e9 0x6f20c0c3a70301 0x9740b6436b82ca 0x3de2ae80f684bb))) (q (q (w 0xdee06280c70735 0x5ea1bec4630301 0x9bc11b437f8e7a 0xe5613682da871b) (w 0x156a1cbc04100a1 0x294293418f831e 0x87e138821e8733 0x11821d6c1cd0e41)) (q (w 0x161a1dfc15708aa 0x1b321ecc59b03e2 0x73c35c43e38cd6 0x181c0cd85fe87df) (w 0xc8c18e8409081e 0x2bc06b85a70772 0xa2c30186e90b22 0x12aa0cdc60b0b76)))))) (q (q (q (q (q (w 0xaf4039c4ad00e6 0x182c2dd819b0bb6 0x1ce03985ba8337 0xc7604f81f707dd) (w 0xfbe15d82b502d9 0x19c255407380e6 0xa2c2ed43f580c2 0x7dc0d843ff80e6)) (q (w 0x164408081da8803 0x6840d281ab03ce 0x12f417d82f501ba 0x12b4153875109fe) (w 0xebc1fa84ab02ea 0x894116822f0be6 0x4060578321063e 0x40436b87670955))) (q (q (w 0x1cc2ed83ff0c06 0xb5a039c5bb0336 0x106c30841018556 0xae416e419b8bc6) (w 0xce1248032834b 0x1bea124c3b10ee5 0xaae16d83cf04ea 0xae62a9861b0b89)) (q (w 0xaaa17dc2bb0729 0xe0c1f042ab856a 0x184005432187be 0xb041db439580ce) (w 0xb061cf84e10966 0xf6c25883890e59 0xb04279839f0332 0xb0613483c88333)))) (q (q (q (w 0x2821e4c3f908fd 0x73c05043db839a 0x85e0e7821687bf 0xf8606180c70601) (w 0xb140b643f5845a 0xf341bd43f98592 0xace24882b287ff 0x962203c3d306f5)) (q (w 0x8a600380090452 0x103e16382cb0931 0x7dc27d875f0a75 0x1c062800903e2) (w 0x156a062c1e70186 0xa2c337442583a2 0x91433f80ba8853 0xa042af8225060e))) (q (q (w 0x160c1ea82950e2e 0xe8c09180070012 0x12621eac57f065e 0xdec1ea8625080e) (w 0xf56003800909b6 0x54c21dc34500ed 0x1ba417e84d90abe 0x1264344806904c6)) (q (w 0xa1414083cf081e 0xffc114837b0b06 0xf5406380070012 0x8a600380090852) (w 0x8fe17b823f05e9 0x75429d80b10a39 0x26410d821d03de 0x10440b883e08133))))) (q (q (q (q (w 0x8a42b2811d06be 0x13c0f241718772 0x156c0918117031e 0x30c0b882fe8247) (w 0x189c1354171818e 0x264161847f0d12 0x1c00482e105b6 0x160c208840703be)) (q (w 0x13ec0a980e5069a 0x48c0d681a909b2 0x5c42af82290aca 0x5e42bf80070012) (w 0xf0c0ac836c8133 0x48e1978307068a 0x3ac31a81e70795 0x4c27681ab02be))) (q (q (w 0x12e427d8139029e 0x3e41a781230c7a 0x2f41a283af0786 0x5c42af83070ae2) (w 0x242638557039e 0x1df42c140bd800e 0x1bb41148565017a 0x1c004857f0132)) (q (w 0x73c0ea84248133 0x2642b440bd800e 0x26611485650ee2 0x3e6378839f0ad1) (w 0x3e4091c1c10e25 0x1bbc052811706be 0x264337830d0756 0x1c4a09cc0070012)))) (q (q (q (w 0x6240864159822e 0x564060c0c30182 0x4e40a381530aae 0x8b4182410d86be) (w 0x31410c847f0c6a 0xffc1bd85830752 0x19bc37780a50186 0x30e00380090132)) (q (w 0xd7c086856d0246 0x11342b6410d822e 0xf0406286610dce 0x137431a834107d2) (w 0x136c193839f076e 0x160c1d4811706be 0x43404c866f081a 0x2400382290aca))) (q (q (w 0x54c0608556822f 0x157c18680f9028e 0x29408b81c10186 0x43420685830752) (w 0x26433782290aca 0x30600480070dde 0x30e26d832f0331 0x1c00480990cde)) (q (w 0x15fc0ea835f064e 0x1bbc04c866f0182 0x872060c009000e 0x19ba07cc155015a) (w 0x1c00480990626 0x30602780c0821b 0x30437681cf0185 0x19bc1ff857f021a)))))))) (q (q (q (q (q (q (q (w 0x30e00380090132 0xb405a8729006d 0x1474284855704ee 0xeb433c814702a6) (w 0x22c04f819503ee 0x121c1148565023a 0xea408683b709ce 0x1bb41d080c30b06)) (q (w 0x2404c866f0182 0x2cc04a4037800e 0x414284808b84ee 0xea408682290aca) (w 0x1bb41d080c30b06 0x2404c866f0182 0x31401b853b000e 0x108a01bc0c30b06))) (q (q (w 0x2a04ac165039e 0x50c1ae4099806e 0x8fa060c30105fa 0xaec34a40c3891a) (w 0x43615a8694820b 0x16c208bc6410e55 0x47630b83bd0316 0xa0a091c17901b1)) (q (w 0x73c27a4139858e 0x54c10b4143874a 0x1c040b2814282b3 0x17c09c41438b8a) (w 0x1cec3a384eb09a6 0x17c03184ea82bf 0xb94183828e82e3 0x1ba42e285f102ca)))) (q (q (q (w 0x66608a835c831f 0x8cc18180db04c6 0x1a5400e818f0bfa 0x1054363804b09d6) (w 0xee41eb81790192 0xee20c7c1230c2e 0x1ba40a141a9883e 0x3240c78619013e)) (q (w 0x50e2a981230c2e 0x1ba42a9809b0571 0x7340bd866d0902 0x57c0a185370192) (w 0x26e30b811d0246 0x1b9208ec78709a5 0x1a54275412380c2 0x47608e82b50082))) (q (q (w 0x4742f2802301b1 0xa2c04d411d8b36 0x13ac1f7864e8287 0x50c2f280d9009a) (w 0xad414140d9823a 0x179415a817c823b 0x26c14282830516 0x57e172828e8287)) (q (w 0x11243b080ed0612 0x118c09484310c4e 0x59406d81f903fa 0x3240bc868706a6) (w 0x18642b081e081b7 0x5b2076c613073e 0xfa41e781298f0e 0x1794370834101da))))) (q (q (q (q (w 0x3262f880c90516 0x44411b83750605 0x63406487030632 0x36c2d880d50316) (w 0x3c00d8019002a 0x171415b855309d6 0x14c1ca81710082 0x26c30585830286)) (q (w 0x6e06c80fd0be2 0x87204dc1d702f5 0x57a054c1d50152 0xa2c30b40c9819a) (w 0x6ba06cc3bd01ab 0x3f40bc80d90322 0x11a425a825e81b7 0x17f4091864a81db))) (q (q (w 0x18640e7817b01da 0x33414586170292 0x36e06d85c50be2 0x1a32076c1710509) (w 0x11429b839b0782 0x8b40e284eb0096 0x7bc2a9873b01da 0x73c0b280af0d6e)) (q (w 0x52437486190b8a 0x36c2cd828b0c2e 0x35206dc5f1074e 0x8c2cd40d5835a) (w 0x36406d85b101aa 0x59405286b681ab 0x36e1cb811c81b3 0x76a076c3150b45)))) (q (q (q (w 0x2b42d8834303e2 0x142c261830302aa 0x16741dc802d0216 0x44611683bd0356) (w 0xc0c2d9806d02e5 0x93c02080990032 0x44411b825b02da 0xc1c2d2864b045a)) (q (w 0x661af82a70b46 0x1a5414180410015 0x16120a1c55b0247 0x660a1801901da) (w 0x772076c1f1020d 0xb5a083c3af0942 0x13542d7415f80ea 0xa840ce859c8317))) (q (q (w 0x86c1a1847f0606 0x14c0fb82ad00ee 0xbd41128284831b 0x30e0618430831f) (w 0x3941d88361020d 0x41e0ee84c108f2 0xf2c1b680e1019d 0x19f431a84cf040e)) (q (w 0x11fc24282af0562 0x27c0fb821b03b6 0xa120cec153075e 0xa0c16381dd82fa) (w 0x6bc0f0c06503bf 0x16840c6864a83cb 0x16c42d78771045a 0xcda0c6c09f0316)))))) (q (q (q (q (q (w 0x18d40c685a508da 0x27c0fb821b08fe 0x16ac0a981e50a7e 0x62c2d885af0292) (w 0x7620f2c3bd0b0a 0x2ec0b58255067e 0xb0438a80ef0122 0x11e422384bd0432)) (q (w 0x53c0a5847f0992 0xab4150850509fe 0x167c02d80b900ee 0x2bc0f883b10b4e) (w 0x1bb203bc307068a 0x3be0ef873b00be 0x3d41a08135021d 0xb3c020800b0482))) (q (q (w 0x44411b814704b6 0x8b438b864b031a 0x16ac2ad80770b4a 0x11fc10c81c10292) (w 0x14fc02d82ad0542 0x1ba42ce81f101de 0x2bc1de818b0b62 0x7942d787710b42)) (q (w 0xa8423f40778b46 0x11e425e829081df 0x4a617c81288223 0x14842b585250a7d) (w 0x1414132848704c2 0x1bfc03b81250306 0x169418783af06be 0x1492092c58502a6)))) (q (q (q (w 0x1404267836f04ca 0x1694187835f0dfe 0x4d629f858502a6 0x1674032807d050d) (w 0xb4a03ec1e703e2 0x169403b807d026a 0xa7436e407d8a7e 0x40c1c283350566)) (q (w 0x133c032818f06da 0x12142ce867d0c56 0x984076847f0902 0x14fc03e85210e0e) (w 0x1dc16885a70b3e 0xc3c1d7835f0dfe 0x4942c281530b4a 0x27c0fb803880fb))) (q (q (w 0x169403b815300fa 0x4ac25240398b0a 0x1f61cf83330512 0x1692076c3070489) (w 0x496112822d0176 0xfcc282811109fd 0xbe40b641118762 0x4d6094831a8257)) (q (w 0xa0c0c1c2950735 0x1682022c041008a 0x191209ac28b026a 0x7c43b1418b855a) (w 0x63e14585ac831b 0x16b20ecc37707d1 0x7961eb8077026a 0x5b20fcc2ad0801))))) (q (q (q (q (w 0xaaa0fec2c70596 0xa02103c5a102d2 0x1e0c0924217854e 0x1c242d181e5042e) (w 0xf5c03b85ad0752 0x14fc032864a824b 0x137431a81b103ee 0x1c240f283a9076e)) (q (w 0xf5c03b85ad024a 0x3ac07e81b28453 0x1f406e80130346 0x8a42d280b705ea) (w 0x7d41c7853f00ca 0xfc43a981e703ee 0x19f431a84cf0362 0x137c26e84e50962))) (q (q (w 0x7942d38191076e 0x16b41d487090b46 0x1f609283d700ee 0x7c41db863f0361) (w 0x794092807d0b3a 0x1dc2d683a90e12 0x374181407d87ae 0x1bfc116834305e2)) (q (w 0xedc2ce81f100fa 0x1c241af81e50752 0x85c1eb80770b5a 0xd7c03e86ff045a) (w 0x1f432586fe816f 0x19c04c407d86be 0x1f605b807d00c2 0x16b414581090b41)))) (q (q (q (w 0x16c41af83d700ee 0x1dc0c7407d80fa 0xbec0b640b787ae 0x1f40b482070213) (w 0xa1203ec0b70b42 0x4d407340b78466 0xa3416f803481cf 0x125c03c82390526)) (q (w 0x4f41ab8435087e 0x24c04881d503a6 0x86410d83e500ae 0x141423f8479088e) (w 0x27c3bb82a100ea 0x169c1d881ff01ce 0x1674007807d0b5e 0x18c29f80530ece))) (q (q (w 0x3e34a82a70ce2 0x3c01ac3f90b61 0x4a420f400f8d2a 0xfb403b83d70772) (w 0xe4c00c82f480fb 0x13fc23c84bd032e 0x16740f8818d0a0a 0xe411280530dd2)) (q (w 0x16ac1e182810506 0x1dc1eb83b9083e 0x16941d786ff07da 0xfb420f83ef00fa) (w 0x661dc807707ae 0x7dc096833b0a41 0xf0c00781fd0a7e 0xee400c841b0b42))))))) (q (q (q (q (q (w 0x50c03b85a30746 0x3c19d4019831e 0x10c14c400f8a42 0x5b41cb86368073) (w 0x10e04080190b42 0x1684021808101b5 0x3e01a800f0032 0x100c0c281450d35)) (q (w 0x48a00cc40b079a 0x192a007c55b001e 0x13e405d4035872a 0x16401f4043841e) (w 0x264278403f80aa 0xde01b857680ab 0xb6a02cc1510151 0x1de15e82750826))) (q (q (w 0x322019c1330065 0xe9418e407d8616 0x2a607784048123 0x3260db81b5032d) (w 0x2940f8841d0319 0x5b415a86c481b7 0xaec16e40e7816a 0x2d605a80e704e6)) (q (w 0x1692073c2ab0211 0x1dc42fc83a1009e 0x17e4109819481df 0x10342fe80ef0ee2) (w 0x39c20c85f702aa 0xb7205ac0b50a22 0x152405886a3030e 0xee2058c3ef016a)))) (q (q (q (w 0x1b4428b40b58336 0x189c23f856b02aa 0x39e1d88165037a 0x5b409c805f0131) (w 0x1842077c6110e4a 0x39e1f7877b01ce 0x1bd41f780ef0aa2 0x2b428b40ef8ef6)) (q (w 0x4e4029808b0846 0x14d4073855102da 0xe9c3c280ef01b2 0x7c41d881650bde) (w 0x1df430c40e787de 0x6ac2e180e701df 0x19342a840e78b32 0x11e428081fa8213))) (q (q (w 0x4960f884c1097e 0x16ba099c1650d6d 0x16641de81ad01ce 0x2b40aa86a681cf) (w 0x4f616880b4826b 0x426029805b0211 0x42415082a70245 0x14d4052821b08fe)) (q (w 0x6bc2bf8153009e 0x7c407380fd0322 0xb4405a83bd01de 0x3be1a28106816b) (w 0x41e238866d0301 0x17bc0ce815d0aa1 0x170c2e9830f068a 0x4f43be8619016a))))) (q (q (q (q (w 0x15fc01a40e781ce 0x17ea084c0b50b86 0x11f2073c10901ce 0x5bc0d0410982a2) (w 0x50e0ff862e827b 0xe7c18482e50d7d 0x55631182e8828b 0x5120b4c23107a1)) (q (w 0x5ac21141458756 0xfe420f416b838e 0x6061dc828102df 0x74c0a680ff0235) (w 0x7c411040ff8746 0x53612882f48237 0x5b20c2c04d09d1 0x1e02082c10d020a))) (q (q (w 0x9fc238810d8cda 0xb1c1524187839e 0x12c02a418f8596 0x59408382e6832b) (w 0x15402f8282832f 0xb1403f86668337 0x1a74310407f87a6 0xb14141419d8492)) (q (w 0x1b5c3b280548343 0x1b5c08e817c8347 0xad434241b380c2 0x178a0dac7870932) (w 0xd0c0fc41b781ce 0x3d439d83030a82 0x10dc31a87190132 0x6641a041c7845a)))) (q (q (w 0x70407a82410606 0x150438c80a10132 0x8dc12d816d058e 0x14c0e3806f003e) (w 0x1714325822d0e2e 0x16d405785bf09aa 0x1ba41de81ad001e 0x1894127816c8333)) (q (w 0x66420f822d038f 0x6940b641998772 0xb413b82370456 0x121c07c850d0166) (w 0x1cc404884f70a82 0x16fc2db832f0786 0x170c0d6800f039e 0x24637481990ee2))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,51177630859696522518938014279056539652),(2,9335133460876657705117),(6,1693419988264484965),(7,1474612),(8,292187098531873319065309487142),(12,1148557009375445154),(13,17047003262),(14,1368199),(17,12147499049),(19,108203399286036679835312166),(23,31132127499066211769253910),(25,1207024624592855044),(26,15503646882),(27,1966243),(28,1126021967331475590),(31,1787965338030366724),(33,38387564200851427920756767),(34,15168397459),(36,100067639189659),(42,16107323526),(43,1396180759832092691),(44,1441220602986995729),(46,1787965339640979460),(54,6641620596288465977480),(56,1491011),(57,876598),(58,13023973324872827199510),(59,17114734817),(62,463926290513543209),(63,1148538314858709149),(65,708130115659372115451963482134),(66,140754468692156),(69,15100797073),(72,75264487748599276800827446),(74,37783285573811974187515926),(75,136901412946088),(76,9798991985),(77,1387177408263913501),(80,572010483016966175),(84,38386863030896550052356118),(88,1139537164662710374),(90,1135044010395533367),(91,15503376519),(92,14093884489946423025695),(93,13208440776058035019846),(94,10939768893),(95,463926290647785513),(96,9372026980363782439110),(97,487303957775049238314561796904098508161068),(98,10939785279),(100,11437512783995016241174),(101,17614319690372888063741565640026431525),(103,279807395833728110513388732462),(106,139654150996065),(107,16711606453),(108,4279923881266553200669),(109,4686022494353931821085),(111,13959757895),(113,4612208498112744235040),(115,138555177050236),(117,262460819745340580137078677510),(118,13134604260167631298661),(119,38387564200851425773150249),(121,1441220606745362485),(123,30527664611779644701933609),(125,169333179736117),(127,4612235513110284541984),(128,106389051208812818512216095),(129,13577312602189103489072),(130,1843335),(131,1400675013006606377),(132,31434358890913976117501960),(134,1878069768117215285),(136,314473646274736963220564008998),(137,1806001728584532012),(139,1715933584461996064),(141,11806488217657130016797),(142,15101288598),(144,13577312604388730732585),(145,1818786),(146,13245334266954702577686),(147,72844643581776435227148424),(148,1892577),(149,15503990990),(150,4612235521360111583261),(152,94001324810660692282327078),(153,4279923881266553200672),(154,1441221707330674705),(155,38387859407305049414828063),(156,14698143894),(158,828762948898177174),(159,14093884496544902029359),(161,945879886451055134942964211734),(162,66527702081637),(164,16980582641),(166,886400735498763035597200941135),(170,13614219603335032119394),(172,11806479219254102499369),(173,14093884494345342009395),(174,15100993695),(175,2576106208444534829790038247866390),(176,1441214007326769197),(180,127007552839815),(181,37783285573814173344989206),(182,1786062),(183,1157563658807279839),(184,139648648274046),(185,1144046262788169902),(187,837769598330101906),(189,169328817643556),(190,1786055),(192,1135044011402985670),(193,124259781009586),(194,138550612902012),(195,572025875844210710),(197,314474552489432272435614580767),(198,1720444884832075831),(199,14966579300),(201,1396149973036613654),(202,16107413638),(203,3800484176835083935785),(204,9187559539626552401974),(205,131956294803590),(206,4686035996356385349663),(207,1819512527668027438),(208,17114554518),(209,16107749559),(212,1144052860529279200),(216,1720444884026638398),(217,15100993683),(218,140753663434915),(219,138555176222816),(221,756690507694317608),(222,1396180759362289695),(223,1022421581635739802),(226,1884387),(227,2089158),(228,14020088509750529450013),(232,12147802140),(236,9482766002047562686652),(237,4685968442362444513312),(238,1786006),(239,1302678),(240,1499295),(241,131952670613609),(254,1826975),(256,108203030288100962167349295),(257,311992928758686608703401328670),(258,1116968032187777040),(260,309519165997544756919495245870),(261,13245334264205454065726),(262,139650796011678),(264,1080987063992262752),(271,127007485730952),(273,824256599484973119),(275,132506655146191),(285,123314603042287727034376258),(287,886463599936557923641494093902),(288,139104060399804),(289,7748194942240954539450896461873196),(291,1116972981131608104),(292,1396185707164639263),(293,1860056473280430135),(294,38387564200851427920691238),(295,17114554566),(297,287236245327382478658266857508),(299,4169419057209629024285),(300,139102046535814),(302,16040804561),(303,1603338098971156521),(304,175930249445405),(317,123709018071197),(319,1396185707164639254),(327,3837377684773578096676),(336,1860056471401062422),(340,14093884494344469831742),(362,1157565308007628978),(374,1711436585126035509),(375,1106015),(380,15503991003),(400,1711436585126035516),(402,1035951067718557792),(404,136897654390896),(405,139104931840096),(408,140754468864219),(412,1139548711078707320),(414,139104932864184),(415,2150128559605231334346751075393563),(416,16108069036),(419,136349979033720),(424,8523413684433464918150),(425,1387175209375014948),(426,11474446838078146068542),(428,136352730701944),(429,140203236540623),(430,1144046262788145326),(436,871543943833138935718927015968),(437,1396180759362314271),(446,1855538575371026473),(447,196266852524068),(453,3137893),(454,132505044304008),(458,12282249367),(459,12080873623),(460,123155772080161),(479,277330607474187983474303238160),(484,11843381719552337100862),(485,14093884494345342009403),(492,1144014372185038888),(493,572010482547023901),(495,572025878662783007),(497,31435797822528365793714208),(498,1441221708136013856),(501,1842030525603495980),(506,1892515),(507,132504439890055),(508,2089183),(514,1441221703773716511),(529,35665599345142918205931542),(531,14094442945647475408958),(533,15385147571205036277813),(534,3514653),(535,3547445),(536,1783483730447679532),(537,3318029),(541,4685981958111477760031),(543,3318043),(545,14093884491596093440062),(546,175926021685277),(547,3547423),(554,1751958533056086060),(555,1769972931565568044),(556,1819512527466668073),(558,175930383761439),(559,100616589467688),(563,11400650854583918886972),(567,11474446838078146199614),(569,99517077700648),(571,15100797063),(572,3547447),(573,14899667103),(580,92369513922600),(587,3318105),(591,1720444882952634419),(593,123159933730912),(600,3416421),(601,3449189),(604,14020088513050473963580),(607,3481959),(609,141304358822054),(610,127008760995975),(611,563012082606710825),(615,3481969),(617,139652608147582),(618,17114833145),(619,15234908294),(621,9798991972),(625,35665525535645875176710166),(628,138548264091772),(629,139647775719550),(631,1927609366165815349),(637,100065357119542),(641,175925887426591),(643,11437445230550092947487),(644,80274013601808),(662,314474552489265612859512143894),(687,126453636186214),(700,13356146850),(729,1144046262788145329),(739,1396180210076278806),(746,1720444884496400439),(782,1441184869798633501),(786,2089167),(787,3383607),(788,14093884498192760234015),(792,11437512784544503603222),(794,3383679),(797,16711590057),(800,3121473),(801,15503851656),(803,1008875594086023264),(805,1892502),(808,17114062983),(809,1720444884831944759),(814,2629943),(815,4685720720192743718944),(816,14093884496544566927422),(817,139104999669869),(819,13355991186),(822,3416373),(823,136349240836216),(826,36574359997418663529906208),(833,1441182120549810207),(836,86871217586206),(839,37783433390979285176983588),(841,38388006981251042155921440),(842,1818759),(846,3137847),(848,12148031622),(849,139102919057565),(850,1396185707164614694),(851,1441221703438303264),(854,1396185707164639270),(855,139103389311154),(856,1387199402724466738),(859,4279923881266418958368),(867,1157562001888608368),(868,132506654990502),(877,109411876782108),(878,14020097521899197399100),(881,1135007172124975158),(884,16711606441),(885,123155101302880),(890,138548934582325),(892,136354073264248),(893,140754468946160),(896,139650191056927),(902,1720444882952609847),(903,140204376645752),(904,140204377366648),(906,11437512784544503578655),(907,1892574),(908,1622163),(909,4612194980714644840480),(910,1117025213370474616),(914,14899470471),(917,1441214007192395808),(921,14094316844858177626215),(922,108202698242201285109932073),(925,1302663),(927,140204713115768),(928,136354408423544),(929,136351724068984),(930,38388006981251042021662752),(931,1695903),(932,136354072879224),(933,1396146124343336982),(935,136350113390712),(938,15973802210),(942,100067705274396),(946,13289054343),(947,1499271),(948,17114800369),(949,1695894),(950,15237582630764162039870),(952,16980582625),(957,16712081633),(958,17114800353),(960,1387177408733831221),(963,1843407)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2737339,get4 s2737339 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2737339 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x664048877d0b89 0x982048c3bd0dd2 0x1b8c29184b90c82 0x26602580988167) (w 0x161c07cc023035d 0x2ca0d2c0910333 0x17140a983c3009e 0x6942da877d035e)) (q (w 0x161c2df85b707ae 0x3e42da40b38122 0x170c04885870ee2 0x5e40d740918166) (w 0x24604883bc8167 0x3a07cc063016d 0xdc01a40d781ae 0x8c00740918122))) (q (q (w 0x70c0f580f6834b 0x73412b40f782ce 0x16d42b2803482cf 0x7943bd809083cb) (w 0x79e137816c83cb 0x5b4364810b0331 0xef40f281e70c86 0x1d7400741998122)) (q (w 0x150438083df025a 0x79438b8199058e 0x17141e185b70746 0x170a0ccc0910ed2) (w 0x24604881990292 0x24604883f50069 0x43c18181270b65 0x70407a84c5037e)))) (q (q (q (w 0x7bc38c86b70016 0x8342a980af052e 0xb640b884d30bca 0x160c0c8823704b6) (w 0xe9c04881650772 0x6c2f8863b001e 0x49e116864b0e2e 0x49c015871909d5)) (q (w 0x1340d74127845a 0x2441de81270322 0x594066828e8333 0x179418a82e3034a) (w 0x9c413b86130182 0x244118816907ee 0x2c093859b0be2 0x9f20b4c1990b06))) (q (q (w 0x107c13785e501aa 0x9f412d8716837f 0x2c11882370292 0x6fc0b485830332) (w 0x5a40058231046e 0x5a62c181990772 0xcbc17181550241 0x184c06083a3062a)) (q (w 0x1dc43bd826d016a 0x8c411b826502d2 0x17c42c180910016 0x2d60cc81270b36) (w 0x13ac090c0150c95 0x5aa05ac199016a 0x97411b412783d2 0xa9c2ea41558606))))) (q (q (q (q (w 0x5ae0f7842282d3 0x14c0d8869d04fd 0x7c41408285054e 0x8b418183430333) (w 0x9a406541bf8122 0xe0c1c7837105d6 0xaa4329870d019e 0xd2431a84b1099e)) (q (w 0x1204242831f0696 0x1c410d81db08fe 0x7c41d881530322 0x33e0dd85988197) (w 0x1da402a801d0985 0x48411b41bb8772 0xc0a0f2c2310243 0x79e13e8373003a))) (q (q (w 0x79c1fb871b0bbd 0x8c42c581d503ca 0x3741c3865e83cb 0xd74258830305d2) (w 0xd0435381150902 0x54c18a82e3065a 0xf3c2ef80c107d2 0x6dc323814909aa)) (q (w 0x175c118852703ca 0x8f40058189009e 0x1341dc8091076a 0x18ec2c583bd0aca) (w 0x7400a81548183 0x13437580c10c96 0x29402785268183 0x13437582310182)))) (q (q (q (w 0x141422380828183 0x11fc0d882d70c3a 0xf64150834300ea 0xa9c29e8303016a) (w 0x1cec00e81bb00a6 0x8c28f864b0e2e 0x2440c88265009e 0x484057804d0c76)) (q (w 0x135c1a840238182 0x64431d804d0046 0x3c094822d0122 0x3060e680d88047) (w 0x7411983430605 0x48c153800b0362 0x36605a8149006e 0x7c435284790a0a))) (q (q (w 0x2440b28409016a 0x4561dc804b0046 0xc0c0b9814100d9 0x1540158231046e) (w 0x45406e83bd035e 0x8c0bc80910322 0xee4204804b0292 0x41e083824880db)) (q (w 0xb8c1b1836505d1 0x3743aa84af0cbe 0x6fc15383430542 0x192c38b819900a6) (w 0x7c406085310db6 0x2d4057816505e6 0xe9c03683b90812 0x1b604880230292)))))) (q (q (q (q (q (w 0x37628284790491 0x12c07c80d90a8a 0x7c406085270132 0x105c20485df016a) (w 0x2441d3806d0772 0x14a2036c1490046 0x3d42118099039a 0x192c0df81af00a6)) (q (w 0x17ac05781f1077a 0x8c0bc81650322 0x2d41d8832b0292 0x1b404883b90812) (w 0x42c1b9823680db 0x6bc11682fd0602 0x8c0bc80910322 0xa6206cc3bd0772))) (q (q (w 0xfec16a83fd0092 0x5e40c8841f0eaa 0x36403680910046 0x107a024c16d0772) (w 0xee4024822706b6 0x42c0d7404980da 0x98c12d8303046e 0x24401181790322)) (q (w 0x1b61168281077a 0x104005801d037d 0x1b40b6824f016a 0x31c011822d0c96) (w 0x1b40b640238092 0x3a011c02305f2 0xcbc0764049835a 0x7c404a406d8746)))) (q (q (q (w 0x5940f886b68123 0xccc0688252812b 0xf3c01c40b5829e 0x2e606e80b88073) (w 0x1372063c28b0b15 0x161c1cf83b70542 0x14c1ca858d03c6 0x155c1408285054e)) (q (w 0x71c2cd83a906be 0x3761af81a281b3 0xba40ed808306d1 0x1114052853d0b16) (w 0x41417283070b8e 0x11e4223851f0e76 0x141402784730b1a 0x110c23f84af001e))) (q (q (w 0xf6403a82a10332 0x166c1a280dd0b0e 0xa141538053038e 0x165c01182810b1e) (w 0xa8203ac22501b2 0x33c222847f05de 0x3c239804f0a3e 0xec41eb805b0122)) (q (w 0x3a041c09f03fe 0x15e4007404f809e 0x19b43c081c7014b 0x166c2ab85030902) (w 0x73c02740838106 0x20c067c3d7019e 0x3660d081dc8107 0x11fa06ec3a50855))))) (q (q (q (q (w 0x11740fb80ed8eda 0xa9c0b682c70a7a 0x163c1d782830ed6 0xab407640f98046) (w 0x3a076c45d03ee 0x19423985870122 0x14c076853d00c6 0x8c2c783af01f2)) (q (w 0x25a031c0cf015e 0xa0c34a806508e6 0x117c2c34065859a 0x166c032853d0106) (w 0x166c06c859900c6 0x1ada031c59900c6 0x73409680ab0722 0x5e40bb4065874a))) (q (q (w 0x1460bc80508107 0x3a026c04d001d 0x11cc0074091834e 0x33e0e8800e812f) (w 0xe5a06cc6a1001d 0x4f400740ed82f2 0x3e0c2800e81f3 0x3a6074814b0cbd)) (q (w 0x1202085c153005d 0x9a08ac72b01ba 0x5414240278712 0x4dc05e800a8243) (w 0x4a604f83a30612 0x13a420c81b50015 0x13ac3bd866f0252 0x1a242af805500ee)))) (q (q (q (w 0x6cc3b3815d09b6 0x48a094c7870256 0x5b417c82b50ada 0x4740ee412b8f0e) (w 0x1a60828069023b 0x10408e41378252 0xc2405e86748083 0xe8c0b8866f018a)) (q (w 0x1dc3bd83b30146 0x15427d8509001e 0x33c06c825909b6 0x22c23b812b0252) (w 0x14415f82830f0e 0x9ea007c041026e 0x414034805504ea 0x3e094800f0096))) (q (q (w 0x1060b281cd0845 0x9a034c1f101dd 0xd1423a8111097e 0x372013c1f10d5a) (w 0x1ba03bc1d70546 0x3c063408b811a 0x5f41628038811b 0x155c051c1c7045e)) (q (w 0x7f401c816c818f 0x33e2ab87470e76 0x122404b83db0a3d 0x3c2c580c70b36) (w 0x163204bc0cf0a7a 0x16542cd80750086 0x8c2c78149018e 0x1a5415380cf0a7a))))))) (q (q (q (q (q (q (w 0x1d60468597012e 0x1d4031800f0b15 0x3aa031c08d0b2e 0xf2420240138026) (w 0x122c11f407583ee 0xf2c1f98457071e 0xe0c125408d875e 0x52c009409788fe)) (q (w 0x75c15183208027 0xb2c16384a2818f 0x8bc01c817c819f 0x3ae19c83e68073) (w 0x3be1d883550c61 0x416057809f0a89 0x143a088c0af0731 0x1ba4031411d815e))) (q (q (w 0x4ae00785e48253 0x1baa042c085059d 0x19bc09bc28b001e 0x25209ec0550292) (w 0x12427581cf015e 0x1ba427d83bd0ed2 0x50600786eb00aa 0x12dc21780bd02f5)) (q (w 0x18c0d2825f019a 0x3c37583a30282 0x15ec011855f09b6 0x15fa05ec00b026e) (w 0x15ec02a80bd0292 0x13a202ac00b026e 0xafc06740bd827a 0x2b6056811c819f)))) (q (q (q (w 0x49204fc09f0d05 0xe9c05a411d8762 0x4961d88142816b 0x18a09bc1ab00c5) (w 0xac031402d805a 0x24604880628057 0x18a07ac0f500c5 0x12403140f181e2)) (q (w 0x18e08780628093 0x2a059c0fd0165 0x2e05e8693018a 0xefa05ec0490779) (w 0x99c08040c5827e 0x4063b3834681fb 0x11e4124810f8b82 0x4f61ed85330a0a))) (q (q (w 0x149a09fc1cb02c1 0x7c40cb41418096 0x139c21783528287 0x33418b839f076e) (w 0x128a0aac3a90bae 0x17940aec625049e 0x33c2da8545033a 0x1c5c11682a7072a)) (q (w 0xa2c2b283250c96 0x5d40c1817c82c3 0xa0c3758285038a 0x1d9c2b28395006a) (w 0x1fe03f824e82e3 0x5ce2b286250946 0xef2099c1ef0265 0x5de0c881758166))))) (q (q (q (q (w 0x5f425182c9050d 0xcfc04341798342 0x51c031409d813a 0x8c407a830282f7) (w 0x60e333828481eb 0x2962b280a502b9 0x5e2090c22f0241 0x296052817301da)) (q (w 0x1c94143805f0dd5 0x18d40ad871480bf 0x7fc27384dd08f2 0xe0c23785c682b7) (w 0x7fc02d815b076e 0x159439280d882b7 0xebc0ad8545019e 0xc3405285e5068a))) (q (q (w 0x11e431a812481b3 0x151400684e709ba 0xd7c06785d70422 0x179401185e10752) (w 0xa9c3258053014a 0x5c42da400d8e2e 0x128c0be838c824b 0xa9c10580ba82b7)) (q (w 0x5761428283044a 0x12fc13c80df0e69 0x64c0a884750a1e 0x124072830b005e) (w 0x35c2da81f1077a 0x176417280a50bca 0x1241dd402f8046 0xbc2ef841f0216)))) (q (q (q (w 0x16d40f880230bb2 0xbe05285e501ae 0x9e40c98131046d 0x12420f80e50616) (w 0xbc05683bd0772 0x8c2ec83af05ca 0x179406b85b503e2 0x2f2017c5d7014a)) (q (w 0x5242ef85d700d2 0x16d401185d9005e 0xbe05285e501ae 0x1794034815b0bbd) (w 0x175c01185d9014a 0x14c02d85450272 0x2f406b85b5005e 0xf3c3318144805f))) (q (q (w 0xe7c33a81c102b6 0x3642ef85d7064a 0x2942f283a903e2 0xbcc01785e10222) (w 0xf3c0ec80848093 0x190c0e0815b04de 0x14c2ef85450152 0x192c00682a7019e)) (q (w 0x179402485d90e2e 0x4440b885b5014a 0x15418b80f4801b 0xd0c02685d7064a) (w 0xe740ea80db0cea 0x44400685e30786 0x16d40f883a90a4e 0x179401785e102e2)))))) (q (q (q (q (q (w 0x1ada006c04f014a 0x14c31a828302d2 0xec410c842308fe 0x59405285e503e2) (w 0x125c146402f801a 0x5242ef80e9033e 0x176c01781cf0bc6 0x340b280a50bca)) (q (w 0xbe2f080230bb2 0xc1c08182010119 0xe3c0bf82150bae 0x4fc33084430706) (w 0x178c0a485df068a 0x133c23f850501f6 0x189c23c866d097e 0x1ac318847108ea))) (q (q (w 0x178401185d9005e 0x17940f883b10bb6 0xbe0068165014a 0x1a8c0be80cf00bd) (w 0x41408881870bc6 0x3405285e500d6 0x137419283b68093 0xa1c02986310c4e)) (q (w 0xec42b287170072 0xe8405285e503e2 0xc9202fc02f001a 0x1bac1a1815501ea) (w 0x141402583b70362 0xa8423c852709ba 0x151402d836b0082 0xec402f82a7019e)))) (q (q (q (w 0xe8405285e503e2 0x17e024802f001a 0x178c0e781610ce9 0xbc1d0804900be) (w 0x2942f283b103e2 0x152006c125001a 0x33c091402f8096 0x8d414240498aca)) (q (w 0x104017852680bf 0x7dc01185d9075e 0x41402985e50a8a 0x12402f80610b6a) (w 0x3409086eb014a 0xa9c28284268083 0x71414084790736 0x10405e82350a0e))) (q (q (w 0x17c03080470b6a 0x1bac024854503ee 0x8c2ec83af0242 0x10600680a50bca) (w 0x502023c04d0dd5 0xb40568095039a 0x179400686eb02aa 0x178402383a1014a)) (q (w 0x422016c1250082 0x394188850f015a 0x16d40f8802b0052 0x2dc00b85d90eca) (w 0x1042f0802d002a 0x3400f80a50bca 0xc3c0728026801b 0x3c403380f8802b))))) (q (q (q (q (w 0xdc05140178122 0x240038054803f 0x26145800c800f 0x1fc0be4027801e) (w 0x3f404e4029800e 0x13bc0f984a7085a 0xa8c0e7806501ba 0xc7c0c68072805b)) (q (w 0x88c24f40378646 0x13542e2404182c6 0x1c4400c40478b82 0xddc0754019800e) (w 0x12638e826f0482 0xe9c04a82370382 0x12c12386670b82 0x6430b81010bda))) (q (q (w 0x186057805f800e 0x184034c01f0c2d 0x14c15380ee80d7 0xf04142869503e2) (w 0x12c37d86670b82 0x1c30780990202 0x1ac1f680858842 0x524030c2d100c2)) (q (w 0x6f432e809e80d7 0x154c0b283b3028e 0x11c2fe801b00c6 0x8c00f81290e76) (w 0x12046c121003a 0x1abc0418119023e 0x71411b825b02da 0x12c0908129045e)))) (q (q (q (w 0x1ac0118123005e 0xd62002c00700c2 0x153c030c7410072 0x14cc00c861707b6) (w 0xe04271406b800e 0x7340b2813300b6 0x1a603580688107 0x10842a783310e91)) (q (w 0x1ac03483ed07b6 0x17b2034c53305a2 0x1a2035c5f9060e 0x7140224069800a) (w 0x3b4028876b02da 0x16fc1d38094808b 0x25c04a40518bd6 0x112048c1cd0236))) (q (q (w 0x1403480458046 0x1a602d816a800b 0x185c04bc70f068d 0x1430a82a30a66) (w 0xe940e78094813b 0x1d9c017409f815e 0x27404f810e8147 0x1430a82a30a66)) (q (w 0x189403f86f8813b 0x1c050807f8c2e 0x48c0b783b8813f 0x1a2054c00705a2) (w 0x272034c1650766 0x872054c0050152 0x1204090801d02f6 0x12c057866d00aa)))))))) (q (q (q (q (q (q (q (w 0x14dc00d85c501f6 0x73c1de8769026e 0x194c08684fc8037 0xa8c00d80a8815b) (w 0x1cec02a401b813a 0x148c2a0804b016f 0x4a415380ad019f 0x1c1e181cf0246)) (q (w 0x274151801b07be 0x118c35880628037 0x14c11b82a106f2 0x1541428121003a) (w 0x24429a804b0cce 0x17bc2e183a702ca 0xee409482a70d8e 0x1c057835f0246))) (q (q (w 0x274054801b00c7 0x12c0c14005800a 0x14cc04f854f0e9e 0x97a00dc007039e) (w 0x1712048c0cd06fe 0xf7c09985370146 0x90a04ec3a5039e 0xf0c12f80ff0716)) (q (w 0x154c2a485430a8e 0xa9c1fc809d03fa 0x2bc00380230246 0xa8c14f829b0036) (w 0xa841be401b800a 0x17b42e0805302ca 0x1cfc30b81010c96 0x6c30a8005054e)))) (q (q (q (w 0x17e438b85f90a66 0x17b405f85c0813b 0x14299809d0202 0x204076864a813b) (w 0x17e404885ec813f 0x1404e81cd013e 0x2bc06585b8813b 0xc5401180990ece)) (q (w 0x73405583e2813f 0x17f418a809f0a56 0x48c00f82a70bce 0x1c01185f702a6) (w 0x6c2fd8005013f 0x17ec0a4809d0046 0x2a604e80230036 0x1d9c2f780bf0b85))) (q (q (w 0x102437d40ab832a 0x2fc2e240ad879a 0x65405687670be2 0x10ec3b380ce815b) (w 0x16fa00ac153002a 0x543b385eb017e 0x2ac0568081032a 0x27400d8005008a)) (q (w 0xd7c19440158152 0x12bc31a80408103 0x1f412f8067003a 0x50c15380550b86) (w 0x52400381230096 0x6c04e80150102 0x17ba00ec0a9000a 0x27400a80418292))))) (q (q (q (q (w 0x24200ec01d0036 0x7402081490dea 0x2a404e801b000a 0x3c0064005802a) (w 0x1c0304005800a 0xecc10080c2802b 0x13cc259806c8037 0x17e42f6832f018e)) (q (w 0x31c19785ec803b 0x75c3c0842f09ee 0xe9423387808083 0x7c042861680c3) (w 0x73c3a2807e80cf 0x17b41d380670c2a 0x1c2f080af000a 0x73c1d2874480cf))) (q (q (w 0x153c3a185c080db 0x2bc03ec3db012a 0x1fe0e685ed074e 0x10400e80350b81) (w 0x1fc30b801f0c2a 0x65200ec0070c1e 0x14cc03385c10ece 0x185a00ec5e1003a)) (q (w 0x17b41d380af00fa 0x80a01ac1cd0bc2 0xc4037805d007e 0x11542308157007a) (w 0x4ec0dc812f0862 0x10b413080870112 0x1dc27784810872 0xfb400c861500ca)))) (q (q (q (w 0x180c00281cd006a 0xd7c2f080af0ba2 0x12c0054031803a 0x73c3a285c10ece) (w 0x25c30b805f0c2a 0x1400e80310a66 0x17842f683a7015e 0x185c0e6807c8017)) (q (w 0x1784053801d0032 0x6629985ed074e 0x4012808b00f5 0x1164219843f0066) (w 0xf14032805904c2 0x2240e480c707ba 0x10bc21684f7010e 0x26c27784810872))) (q (q (w 0x6430a81d700ee 0x29c2f683a7019a 0x178430180050a66 0x5430a40018016) (w 0x1405185c100da 0x127c08385c0802b 0x7dc156813d0202 0x17b430b80150a9e)) (q (w 0x2c2f080af012e 0x1c09140018002 0x5600386668017 0x2003c0070071) (w 0xab40af4001801e 0x1b7432081588033 0x1b7200ec1cf03ee 0xe9405781cf022e)))))) (q (q (q (q (q (w 0x14c08e80ba804b 0x7c40cc815d044a 0xf0c0304031868a 0x1df40064033839e) (w 0x660ff8018806b 0xe629883db0a99 0x6602982650031 0x1cec14282370a92)) (q (w 0xbc02580150056 0xe9c060852b0046 0x17f405781f10bce 0xf600280010046) (w 0x1c05c818f0a8d 0x1e1a280310332 0xc639d80990089 0x20c29b808d005d))) (q (q (w 0x405780310aa6 0x6a4006803d000e 0x70c00940078002 0x28421d8043049a) (w 0x150405a82ad03ee 0xd1403980310b6e 0x16d401181290b72 0x6a40008129008e)) (q (w 0x1e0078001000e 0xa1411b80190a99 0xbc117802b0e76 0x64402881cd0a62) (w 0x177c3098005015e 0x4a42df4013800e 0x3c00080070026 0x4e0148180800f)))) (q (q (q (w 0x4a005c2cd0015 0x1542009c4d50efa 0x8c2fd80690016 0x2e26a80130dea) (w 0xd8c16b814d0bcd 0xd9c11d832f0412 0x13dc10e83eb05da 0xe3c1e283c703da)) (q (w 0x129c25d83890646 0x18435b842f0902 0x1c40b280fb01ba 0xe9405780e30322) (w 0x1bd401180af0016 0x1df405284d50026 0x2e0008007000a 0x6626a81290b85))) (q (q (w 0xb4047826905ad 0x21c0a581b90406 0x1204253842d043a 0x148c032807709de) (w 0xfb4094801300e2 0x2bc07181cf00e6 0x1df40528019074a 0x400380050016)) (q (w 0xb34328819a8017 0x4a42df80690a9a 0x177c30880af039e 0x1df426a800b0bee) (w 0x1e0008023000e 0x2e19e84c701cd 0x54c21d80310a81 0x4e01185bf0b72))))) (q (q (q (q (w 0x6631a873308f5 0x8c012809f0bf5 0xa60188546804b 0x1d9c01880990a31) (w 0x54c21d802902ce 0x960bb8013004a 0x1d9c0f0802f0071 0x5dc0028013004a)) (q (w 0x14da009c001000e 0x17142f881670146 0x1c0bb80130c26 0x2c2db40138002) (w 0x14aa005c0b30b6a 0x17642f380b102ce 0xa61958000804b 0x38422b849b0519))) (q (q (w 0xa407b80b50022 0x8c01283af068a 0x4c0a9817700e6 0x13b2008c001000e) (w 0x179c36e85470032 0x131c0e783c3003a 0x2c00881b7074a 0x1c0bb8023000a)) (q (w 0x177a005c0130002 0x4ac009800b001e 0x73c08a400b8026 0x59c04c85348023) (w 0x242009c6110bde 0x442fb85eb039e 0x8c00f87670026 0x2c01a8175015e)))) (q (q (q (w 0x1e0008005000e 0x17f42dc80330bf5 0x460a480628017 0x84037805303bd) (w 0x34421780c50006 0x16dc34784f701a6 0xf0c36e83e5006e 0x4ec06a8033075e)) (q (w 0x10e427e80f3043a 0x2bc1af80dd0902 0x4a40a4800b00e2 0x440e783a50046) (w 0x1b403485528007 0xf7c2a04013839e 0xc00880130b8a 0x52401181290016))) (q (q (w 0x1dec0064003815e 0x2ca001c0030017 0x14d2008c3bd03c2 0x18642a883db005e) (w 0x33434740138ece 0xe941ef83c30a8e 0x4400980d5039e 0xc0a483bd0166)) (q (w 0x400380050016 0x9c00080070ed2 0x1d2001c0bd0003 0x40274005855a) (w 0x2e000804c800f 0x5a008c0010349 0xec42e040018002 0xa2c30a40138752))))))) (q (q (q (q (w 0xec14d818a802f 0x118421e815700f2 0x1d2c04984550226 0x11e422386a700ae) (w 0xa8428281d308fe 0x14096852d024e 0x16c1d182ad0c52 0x180c2f6854f03e2)) (q (w 0x4c1e180090b82 0x12411b4005815e 0x7040058015048e 0xab4150847f0a06) (w 0x1704307854f00b6 0x4400280170012 0x2c05b4005801a 0x152002c005002b))) (q (q (w 0x44000800b8016 0x1600680050003 0x32404982550035 0x4742828479088e) (w 0xd1417284430086 0x17b430185f900d6 0x4b4299401983e2 0x5c00383c30746)) (q (w 0x81400c821f01d6 0x440f885ed0026 0x1a9c0a781350a2a 0x11fc28181c1015e) (w 0x170402d82ad0542 0x108400480150a9e 0x3400283ed06be 0x14000800c800b)))) (w 0x3c00680110006 0x185c387800a8003 0x4400180270002 0xf001a))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h28 h32 h44 h64 h76 h100 h106 h107 h110 h116 h122 h123
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u105 := (R u121 (R u107 (R u106 Z2093 106) 107) 121)
  have u98 := (R (R (R (R u106 (R Z2164 u105 105) 106) u108 108) u110 110) u122 122)
  have u74 := (R (R (R (R u106 (R Z2166 u105 105) 106) u108 108) u110 110) u122 122)
  have u66 := (R u98 (R u74 (R u65 Z70 65) 74) 98)
  have u10 := (R u74 Z459 74)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have u34 := (R u98 Z1712 98)
  have u102 := (R u106 (R u100 (R u98 Z1749 98) 100) 106)
  have u114 := (R u106 (R u100 (R u98 Z1752 98) 100) 106)
  have good : Claims4 f s2737339 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1573,(R Z3259 u123 123),Z4155⟩,⟨Z671,(R (R (R u107 (R Z2217 u105 105) 107) u108 108) u123 123),Z3615,Z671⟩,⟨Z996,(R (R Z2644 u116 116) u123 123),Z3884,Z996⟩,⟨(R (R Z1312 u10 10) u28 28),(R u57 Z2914 57),Z4015,(R (R Z1312 u10 10) u28 28)⟩⟩,⟨⟨(R u12 Z146 12),(R u37 (R u1 Z1677 1) 37),(R Z3315 u96 96),(R u12 Z146 12)⟩,⟨(R u32 Z787 32),Z2344,Z3752,(R u32 Z787 32)⟩,⟨(R u85 Z1068 85),(R u37 (R u21 Z2719 21) 37),Z3944,(R u85 Z1068 85)⟩,⟨(R Z1391 u123 123),(R u57 Z2950 57),Z4041,(R Z1391 u123 123)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102),Z3456,(R u74 (R u65 Z434 65) 74)⟩,⟨(R u85 (R u65 Z862 65) 85),Z2417,Z3792,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 Z1159 85),(R (R Z2802 u102 102) u114 114),Z3965,(R u85 Z1159 85)⟩,⟨Z1500,Z3105,Z4062,Z1500⟩⟩,⟨⟨(R u107 Z554 107),(R u101 Z1997 101),Z3545,(R u107 Z554 107)⟩,⟨Z943,(R (R Z2487 u108 108) u110 110),Z3860,Z943⟩,⟨(R Z1230 u96 96),Z2862,Z3991,(R Z1230 u96 96)⟩,⟨Z1545,(R Z3184 u64 64),Z4138,Z1545⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1598,Z3291,Z4159⟩,⟨(R Z697 u10 10),(R (R u107 (R Z2222 u105 105) 107) u123 123),Z3620,(R Z697 u10 10)⟩,⟨(R Z1015 u28 28),Z2649,Z3899,(R Z1015 u28 28)⟩,⟨(R u74 Z1326 74),(R u57 Z2919 57),Z4020,(R u74 Z1326 74)⟩⟩,⟨⟨(R u100 Z174 100),(R u107 (R u100 Z1796 100) 107),Z3328,(R u100 Z174 100)⟩,⟨(R u32 Z791 32),Z2385,Z3762,(R u32 Z791 32)⟩,⟨Z1076,(R u101 (R u85 Z2745 85) 101),(R Z3953 u114 114),Z1076⟩,⟨Z1424,(R u57 Z3000 57),Z4045,Z1424⟩⟩,⟨⟨(R u65 Z449 65),(R u37 Z1915 37),Z3501,(R u65 Z449 65)⟩,⟨Z883,(R u107 Z2425 107),Z3826,Z883⟩,⟨(R u32 Z1187 32),Z2814,Z3974,(R u32 Z1187 32)⟩,⟨Z1510,(R u57 Z3117 57),(R Z4087 u114 114),Z1510⟩⟩,⟨⟨(R Z559 u76 76),Z2025,Z3568,(R Z559 u76 76)⟩,⟨Z954,(R Z2562 u34 34),Z3866,Z954⟩,⟨(R u57 Z1245 57),Z2875,(R Z4002 u114 114),(R u57 Z1245 57)⟩,⟨(R u32 Z1554 32),(R (R Z3209 u110 110) u122 122),(R Z4143 u114 114),(R u32 Z1554 32)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z1604 u96 96),Z3296,Z4163⟩,⟨Z747,(R u37 Z2281 37),Z3663,Z747⟩,⟨(R Z1040 u116 116),Z2656,Z3911,(R Z1040 u116 116)⟩,⟨Z1341,(R u57 Z2925 57),Z4028,Z1341⟩⟩,⟨⟨Z258,(R u100 Z1801 100),Z3341,Z258⟩,⟨Z807,Z2402,Z3776,Z807⟩,⟨(R u21 Z1080 21),Z2765,Z3957,(R u21 Z1080 21)⟩,⟨(R (R Z1445 u76 76) u96 96),(R u57 Z3012 57),Z4049,(R (R Z1445 u76 76) u96 96)⟩⟩,⟨⟨(R (R u74 (R Z506 u66 66) 74) u76 76),(R u37 Z1969 37),Z3512,(R (R u74 (R Z506 u66 66) 74) u76 76)⟩,⟨Z901,Z2435,Z3830,Z901⟩,⟨(R u32 Z1199 32),Z2829,Z3979,(R u32 Z1199 32)⟩,⟨(R u32 Z1514 32),(R u121 Z3138 121),Z4097,(R u32 Z1514 32)⟩⟩,⟨⟨Z618,(R u100 Z2044 100),Z3574,Z618⟩,⟨Z970,(R Z2567 u34 34),Z3875,Z970⟩,⟨(R u121 Z1268 121),(R Z2885 u64 64),Z4007,(R u121 Z1268 121)⟩,⟨(R u32 Z1560 32),(R Z3232 u64 64),(R Z4147 u114 114),(R u32 Z1560 32)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R u32 (R Z1629 u28 28) 32) u64 64),Z3304,Z4167⟩,⟨Z777,(R (R Z2325 u105 105) u110 110),Z3701,Z777⟩,⟨(R u85 Z1062 85),Z2665,Z3940,(R u85 Z1062 85)⟩,⟨(R Z1365 u28 28),(R u121 Z2943 121),Z4032,(R Z1365 u28 28)⟩⟩,⟨⟨Z353,(R u37 Z1879 37),Z3433,Z353⟩,⟨(R u21 (R u1 Z836 1) 21),Z2412,Z3784,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u21 Z1130 21),Z2770,Z3961,(R u21 Z1130 21)⟩,⟨(R u21 Z1461 21),(R (R (R (R Z3099 u108 108) u116 116) u122 122) u123 123),Z4058,(R u21 Z1461 21)⟩⟩,⟨⟨(R u12 Z517 12),(R u37 Z1974 37),Z3521,(R u12 Z517 12)⟩,⟨(R (R Z933 u66 66) u114 114),Z2469,Z3841,(R (R Z933 u66 66) u114 114)⟩,⟨Z1215,Z2841,Z3983,Z1215⟩,⟨Z1525,(R Z3179 u64 64),Z4134,Z1525⟩⟩,⟨⟨(R Z643 u5 5),(R u100 Z2056 100),Z3579,(R Z643 u5 5)⟩,⟨Z984,Z2618,Z3880,Z984⟩,⟨Z1288,Z2905,Z4011,Z1288⟩,⟨Z1565,(R Z3236 u64 64),Z4151,Z1565⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z1579,(R Z3260 u123 123),Z4156⟩,⟨Z681,(R (R (R u107 (R Z2219 u105 105) 107) u108 108) u123 123),Z3616,Z681⟩,⟨(R Z1011 u28 28),(R (R Z2645 u116 116) u123 123),Z3885,(R Z1011 u28 28)⟩,⟨(R (R Z1314 u10 10) u28 28),(R u57 Z2915 57),Z4016,(R (R Z1314 u10 10) u28 28)⟩⟩,⟨⟨(R u12 Z149 12),(R u37 (R u1 Z1678 1) 37),Z3321,(R u12 Z149 12)⟩,⟨(R u12 Z788 12),Z2345,Z3756,(R u12 Z788 12)⟩,⟨(R u85 Z1069 85),(R u37 (R u21 Z2720 21) 37),Z3945,(R u85 Z1069 85)⟩,⟨(R Z1392 u123 123),(R u57 Z2951 57),(R Z4042 u114 114),(R Z1392 u123 123)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R u37 Z1907 37),Z3460,(R u74 (R u65 Z437 65) 74)⟩,⟨(R u85 (R u65 Z868 65) 85),Z2418,Z3817,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u85 Z1168 85),Z2806,Z3967,(R u85 Z1168 85)⟩,⟨(R u32 Z1501 32),(R u57 Z3106 57),Z4063,(R u32 Z1501 32)⟩⟩,⟨⟨(R u107 Z556 107),(R u101 Z1998 101),Z3563,(R u107 Z556 107)⟩,⟨Z944,Z2488,Z3861,Z944⟩,⟨Z1235,Z2863,Z3999,Z1235⟩,⟨Z1546,(R (R Z3205 u110 110) u122 122),Z4139,Z1546⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),(R Z1600 u96 96),Z3292,Z4160⟩,⟨Z724,(R u44 (R u12 Z2242 12) 44),Z3644,Z724⟩,⟨Z1023,Z2651,Z3901,Z1023⟩,⟨(R u74 Z1328 74),(R u57 Z2920 57),Z4025,(R u74 Z1328 74)⟩⟩,⟨⟨(R u100 Z177 100),(R u100 Z1797 100),Z3331,(R u100 Z177 100)⟩,⟨(R u32 Z793 32),Z2391,Z3763,(R u32 Z793 32)⟩,⟨(R u21 Z1077 21),(R u101 (R u85 Z2746 85) 101),Z3954,(R u21 Z1077 21)⟩,⟨Z1429,(R u57 Z3001 57),Z4046,Z1429⟩⟩,⟨⟨(R u106 (R u74 Z492 74) 106),(R u37 Z1960 37),Z3508,(R u106 (R u74 Z492 74) 106)⟩,⟨Z896,(R u107 Z2426 107),Z3827,Z896⟩,⟨(R u32 Z1191 32),Z2815,Z3976,(R u32 Z1191 32)⟩,⟨(R u32 Z1511 32),(R u57 Z3118 57),Z4089,(R u32 Z1511 32)⟩⟩,⟨⟨(R u44 (R u12 Z572 12) 44),(R Z2034 u36 36),Z3569,(R u44 (R u12 Z572 12) 44)⟩,⟨Z957,Z2563,Z3868,Z957⟩,⟨(R u57 Z1248 57),(R Z2880 u64 64),Z4003,(R u57 Z1248 57)⟩,⟨(R u32 Z1557 32),(R (R Z3210 u110 110) u122 122),(R Z4144 u114 114),(R u32 Z1557 32)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u32 Z1608 32),Z3298,Z4164⟩,⟨Z749,(R u37 Z2285 37),Z3668,Z749⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2658,Z3913,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R Z1362 u28 28),(R u57 Z2927 57),Z4029,(R Z1362 u28 28)⟩⟩,⟨⟨(R Z270 u5 5),(R u107 Z1811 107),Z3378,(R Z270 u5 5)⟩,⟨Z812,(R Z2404 u43 43),Z3778,Z812⟩,⟨(R u21 Z1086 21),Z2766,Z3958,(R u21 Z1086 21)⟩,⟨(R (R Z1446 u76 76) u96 96),(R u57 Z3014 57),Z4051,(R (R Z1446 u76 76) u96 96)⟩⟩,⟨⟨Z512,(R u37 Z1970 37),Z3515,Z512⟩,⟨Z903,(R u44 Z2440 44),Z3832,Z903⟩,⟨(R u32 Z1200 32),Z2832,Z3980,(R u32 Z1200 32)⟩,⟨(R u32 Z1515 32),(R u121 Z3143 121),Z4099,(R u32 Z1515 32)⟩⟩,⟨⟨Z619,Z2046,Z3575,Z619⟩,⟨Z971,Z2594,Z3876,Z971⟩,⟨(R u121 Z1271 121),Z2893,Z4008,(R u121 Z1271 121)⟩,⟨(R u32 Z1561 32),(R Z3233 u64 64),Z4148,(R u32 Z1561 32)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R u32 (R Z1631 u28 28) 32) u64 64),Z3307,(R u65 Z129 65)⟩,⟨(R u12 Z778 12),Z2332,Z3726,(R u12 Z778 12)⟩,⟨(R u85 Z1064 85),Z2700,Z3941,(R u85 Z1064 85)⟩,⟨(R Z1366 u28 28),(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123),Z4033,(R Z1366 u28 28)⟩⟩,⟨⟨Z363,(R u37 (R Z1888 u5 5) 37),Z3439,Z363⟩,⟨(R u21 (R u1 Z842 1) 21),(R u107 Z2413 107),Z3786,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u21 Z1131 21),Z2771,Z3962,(R u21 Z1131 21)⟩,⟨(R u85 Z1475 85),(R (R (R Z3101 u108 108) u122 122) u123 123),Z4059,(R u85 Z1475 85)⟩⟩,⟨⟨(R u12 Z518 12),(R u101 Z1986 101),Z3522,(R u12 Z518 12)⟩,⟨(R (R Z934 u66 66) u114 114),(R (R Z2482 u108 108) u110 110),Z3854,(R (R Z934 u66 66) u114 114)⟩,⟨Z1221,Z2849,Z3984,Z1221⟩,⟨Z1533,(R Z3180 u64 64),Z4135,Z1533⟩⟩,⟨⟨(R Z644 u5 5),Z2057,Z3602,(R Z644 u5 5)⟩,⟨Z988,Z2620,Z3881,Z988⟩,⟨(R (R Z1309 u10 10) u28 28),(R Z2906 u116 116),Z4012,(R (R Z1309 u10 10) u28 28)⟩,⟨Z1569,Z3239,Z4152,Z1569⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1592,(R Z3262 u123 123),Z4157⟩,⟨Z687,(R (R (R u107 (R Z2220 u105 105) 107) u108 108) u123 123),Z3617,Z687⟩,⟨(R Z1013 u28 28),(R Z2646 u123 123),Z3886,(R Z1013 u28 28)⟩,⟨(R u74 Z1317 74),(R u57 Z2916 57),Z4017,(R u74 Z1317 74)⟩⟩,⟨⟨(R u12 Z155 12),Z1765,Z3322,(R u12 Z155 12)⟩,⟨(R u32 (R u12 Z789 12) 32),(R Z2351 u42 42),Z3758,(R u32 (R u12 Z789 12) 32)⟩,⟨(R u85 Z1073 85),(R u101 (R u85 Z2736 85) 101),Z3947,(R u85 Z1073 85)⟩,⟨(R Z1393 u123 123),(R u57 Z2953 57),Z4043,(R Z1393 u123 123)⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),(R u37 Z1908 37),Z3465,(R u74 (R u65 Z440 65) 74)⟩,⟨(R u85 (R u65 Z873 65) 85),(R u107 Z2420 107),Z3823,(R u85 (R u65 Z873 65) 85)⟩,⟨(R u85 Z1170 85),Z2811,Z3972,(R u85 Z1170 85)⟩,⟨(R u32 Z1503 32),(R u57 Z3111 57),Z4064,(R u32 Z1503 32)⟩⟩,⟨⟨(R u107 Z557 107),Z2011,Z3564,(R u107 Z557 107)⟩,⟨Z945,(R u57 Z2490 57),Z3862,Z945⟩,⟨(R u57 Z1239 57),Z2866,Z4000,(R u57 Z1239 57)⟩,⟨(R Z1550 u96 96),(R Z3206 u122 122),Z4140,(R Z1550 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z1602 u96 96),Z3293,Z4161⟩,⟨Z736,(R u44 (R (R (R Z2244 u36 36) u42 42) u43 43) 44),Z3645,Z736⟩,⟨(R Z1037 u116 116),Z2652,Z3902,(R Z1037 u116 116)⟩,⟨(R u74 Z1331 74),(R u57 Z2922 57),(R Z4026 u114 114),(R u74 Z1331 74)⟩⟩,⟨⟨(R u100 Z186 100),(R u107 (R u100 Z1799 100) 107),Z3337,(R u100 Z186 100)⟩,⟨(R u32 (R u12 Z794 12) 32),Z2392,Z3764,(R u32 (R u12 Z794 12) 32)⟩,⟨(R u21 Z1078 21),Z2753,Z3955,(R u21 Z1078 21)⟩,⟨Z1435,(R u57 Z3003 57),Z4047,Z1435⟩⟩,⟨⟨(R u106 (R u74 Z495 74) 106),(R u37 Z1961 37),Z3509,(R u106 (R u74 Z495 74) 106)⟩,⟨Z898,(R u107 Z2427 107),Z3828,Z898⟩,⟨(R u32 Z1193 32),Z2823,Z3977,(R u32 Z1193 32)⟩,⟨(R u32 Z1512 32),(R u121 Z3132 121),Z4092,(R u32 Z1512 32)⟩⟩,⟨⟨(R u44 (R u12 Z583 12) 44),(R u100 Z2042 100),Z3570,(R u44 (R u12 Z583 12) 44)⟩,⟨Z959,(R Z2565 u34 34),Z3873,Z959⟩,⟨(R u57 Z1251 57),(R Z2881 u64 64),Z4004,(R u57 Z1251 57)⟩,⟨(R u32 Z1558 32),Z3211,(R Z4145 u114 114),(R u32 Z1558 32)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u32 Z1620 32),Z3301,Z4165⟩,⟨Z773,(R u101 Z2316 101),Z3670,Z773⟩,⟨(R u85 Z1060 85),Z2660,Z3915,(R u85 Z1060 85)⟩,⟨(R Z1363 u28 28),(R u57 Z2929 57),Z4030,(R Z1363 u28 28)⟩⟩,⟨⟨(R Z323 u5 5),(R u100 (R u98 Z1848 98) 100),Z3388,(R Z323 u5 5)⟩,⟨Z818,(R u107 Z2409 107),Z3780,Z818⟩,⟨(R u85 Z1109 85),Z2767,Z3959,(R u85 Z1109 85)⟩,⟨(R u21 Z1449 21),Z3052,Z4056,(R u21 Z1449 21)⟩⟩,⟨⟨(R u12 Z513 12),(R u37 Z1971 37),Z3517,(R u12 Z513 12)⟩,⟨Z920,(R u44 Z2448 44),Z3833,Z920⟩,⟨(R u32 Z1202 32),Z2838,Z3981,(R u32 Z1202 32)⟩,⟨(R u32 Z1516 32),Z3155,Z4101,(R u32 Z1516 32)⟩⟩,⟨⟨Z621,(R u100 Z2054 100),Z3577,Z621⟩,⟨Z972,Z2615,Z3878,Z972⟩,⟨(R u121 Z1277 121),Z2895,Z4009,(R u121 Z1277 121)⟩,⟨(R u32 Z1562 32),(R Z3234 u64 64),Z4149,(R u32 Z1562 32)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R u32 (R Z1632 u28 28) 32) u64 64),(R Z3313 u96 96),(R u65 Z130 65)⟩,⟨(R u32 Z780 32),Z2339,Z3730,(R u32 Z780 32)⟩,⟨(R u85 Z1065 85),(R u37 (R u21 Z2710 21) 37),Z3942,(R u85 Z1065 85)⟩,⟨Z1375,(R u57 Z2947 57),Z4034,Z1375⟩⟩,⟨⟨Z365,(R u101 Z1895 101),Z3446,Z365⟩,⟨(R u21 (R u1 Z847 1) 21),(R u107 Z2414 107),Z3787,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u21 Z1132 21),Z2777,Z3963,(R u21 Z1132 21)⟩,⟨(R u85 Z1490 85),(R (R (R (R Z3102 u108 108) u116 116) u122 122) u123 123),Z4060,(R u85 Z1490 85)⟩⟩,⟨⟨(R u12 Z520 12),(R u101 Z1987 101),Z3524,(R u12 Z520 12)⟩,⟨Z936,(R (R Z2483 u108 108) u110 110),Z3858,Z936⟩,⟨Z1227,Z2856,Z3985,Z1227⟩,⟨Z1536,(R Z3181 u64 64),Z4136,Z1536⟩⟩,⟨⟨Z648,(R Z2061 u102 102),Z3610,Z648⟩,⟨Z989,(R (R Z2641 u116 116) u123 123),Z3882,Z989⟩,⟨(R Z1310 u28 28),(R Z2908 u116 116),Z4013,(R Z1310 u28 28)⟩,⟨Z1570,Z3245,Z4153,Z1570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1597,(R Z3263 u123 123),Z4158⟩,⟨(R Z694 u10 10),(R (R (R u107 Z2221 107) u108 108) u123 123),Z3619,(R Z694 u10 10)⟩,⟨(R Z1014 u28 28),Z2648,Z3898,(R Z1014 u28 28)⟩,⟨(R u74 Z1320 74),(R u57 Z2918 57),Z4018,(R u74 Z1320 74)⟩⟩,⟨⟨(R u12 Z158 12),(R (R Z1787 u36 36) u43 43),Z3327,(R u12 Z158 12)⟩,⟨(R u12 Z790 12),Z2382,Z3759,(R u12 Z790 12)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 (R u85 Z2742 85) 101),Z3952,(R u85 (R Z1075 u69 69) 85)⟩,⟨Z1422,(R u57 Z2955 57),Z4044,Z1422⟩⟩,⟨⟨(R u65 Z446 65),(R u37 Z1913 37),Z3467,(R u65 Z446 65)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u107 Z2421 107),Z3825,(R u85 (R u65 Z875 65) 85)⟩,⟨Z1182,Z2813,(R Z3973 u114 114),Z1182⟩,⟨(R u32 Z1504 32),(R u57 Z3112 57),Z4085,(R u32 Z1504 32)⟩⟩,⟨⟨(R u107 Z558 107),Z2019,Z3566,(R u107 Z558 107)⟩,⟨Z946,(R (R Z2537 u97 97) u114 114),Z3864,Z946⟩,⟨(R u57 Z1242 57),Z2872,(R Z4001 u114 114),(R u57 Z1242 57)⟩,⟨Z1553,(R (R Z3207 u110 110) u122 122),(R Z4141 u114 114),Z1553⟩⟩⟩,⟨⟨⟨Z88,(R Z1603 u96 96),Z3295,Z4162⟩,⟨Z740,Z2276,Z3651,Z740⟩,⟨(R Z1038 u116 116),Z2654,Z3909,(R Z1038 u116 116)⟩,⟨(R Z1336 u122 122),(R u57 Z2923 57),Z4027,(R Z1336 u122 122)⟩⟩,⟨⟨(R (R Z188 u66 66) u76 76),(R u107 (R u100 Z1800 100) 107),Z3339,(R (R Z188 u66 66) u76 76)⟩,⟨(R u32 (R u12 Z796 12) 32),Z2398,Z3775,(R u32 (R u12 Z796 12) 32)⟩,⟨(R u21 Z1079 21),Z2764,Z3956,(R u21 Z1079 21)⟩,⟨(R (R Z1441 u76 76) u96 96),(R u57 Z3010 57),Z4048,(R (R Z1441 u76 76) u96 96)⟩⟩,⟨⟨(R u106 (R u74 Z504 74) 106),(R u37 Z1962 37),Z3510,(R u106 (R u74 Z504 74) 106)⟩,⟨Z899,Z2432,Z3829,Z899⟩,⟨(R u32 Z1197 32),Z2824,Z3978,(R u32 Z1197 32)⟩,⟨(R u32 Z1513 32),(R u121 Z3137 121),Z4095,(R u32 Z1513 32)⟩⟩,⟨⟨(R (R u12 (R Z586 u10 10) 12) u28 28),(R u100 Z2043 100),Z3572,(R (R u12 (R Z586 u10 10) 12) u28 28)⟩,⟨Z969,(R Z2566 u34 34),Z3874,Z969⟩,⟨(R u121 Z1265 121),(R Z2884 u64 64),Z4006,(R u121 Z1265 121)⟩,⟨(R u32 Z1559 32),Z3231,(R Z4146 u114 114),(R u32 Z1559 32)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R u32 (R Z1628 u28 28) 32) u64 64),Z3302,Z4166⟩,⟨Z775,(R u101 Z2317 101),Z3694,Z775⟩,⟨(R u85 Z1061 85),Z2662,Z3916,(R u85 Z1061 85)⟩,⟨(R Z1364 u28 28),(R u121 Z2939 121),Z4031,(R Z1364 u28 28)⟩⟩,⟨⟨(R Z352 u69 69),(R (R (R u100 Z1869 100) u108 108) u116 116),Z3432,(R Z352 u69 69)⟩,⟨Z830,Z2411,Z3783,Z830⟩,⟨(R u85 Z1111 85),Z2768,Z3960,(R u85 Z1111 85)⟩,⟨(R u21 Z1452 21),(R (R Z3074 u28 28) u64 64),(R Z4057 u114 114),(R u21 Z1452 21)⟩⟩,⟨⟨(R u12 Z515 12),(R u37 Z1972 37),Z3519,(R u12 Z515 12)⟩,⟨(R (R Z932 u66 66) u114 114),(R Z2459 u64 64),Z3835,(R (R Z932 u66 66) u114 114)⟩,⟨Z1205,Z2839,Z3982,Z1205⟩,⟨Z1519,Z3158,(R Z4133 u114 114),Z1519⟩⟩,⟨⟨Z622,(R u100 Z2055 100),Z3578,Z622⟩,⟨Z983,Z2616,Z3879,Z983⟩,⟨Z1282,Z2899,Z4010,Z1282⟩,⟨(R u32 Z1563 32),(R Z3235 u64 64),Z4150,(R u32 Z1563 32)⟩⟩⟩,⟨⟨⟨Z141,(R u37 (R u1 Z1672 1) 37),(R Z3314 u96 96),Z141⟩,⟨(R u32 (R u12 Z783 12) 32),Z2343,Z3745,(R u32 (R u12 Z783 12) 32)⟩,⟨(R u85 Z1066 85),(R u37 (R u21 Z2716 21) 37),Z3943,(R u85 Z1066 85)⟩,⟨(R Z1389 u123 123),(R u57 Z2948 57),Z4036,(R Z1389 u123 123)⟩⟩,⟨⟨Z404,(R u101 Z1901 101),Z3447,Z404⟩,⟨(R u21 (R u1 Z849 1) 21),(R u107 Z2415 107),Z3789,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u21 Z1133 21),Z2794,Z3964,(R u21 Z1133 21)⟩,⟨Z1496,(R (R (R Z3103 u108 108) u116 116) u123 123),Z4061,Z1496⟩⟩,⟨⟨(R u107 Z551 107),(R u101 Z1996 101),Z3525,(R u107 Z551 107)⟩,⟨Z941,(R Z2486 u108 108),Z3859,Z941⟩,⟨(R Z1229 u96 96),Z2859,Z3986,(R Z1229 u96 96)⟩,⟨Z1544,(R Z3182 u64 64),Z4137,Z1544⟩⟩,⟨⟨Z651,(R (R Z2086 u42 42) u43 43),Z3614,Z651⟩,⟨Z995,(R (R Z2642 u116 116) u123 123),Z3883,Z995⟩,⟨(R (R Z1311 u10 10) u28 28),(R Z2911 u116 116),Z4014,(R (R Z1311 u10 10) u28 28)⟩,⟨Z1572,(R Z3258 u123 123),Z4154,Z1572⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
