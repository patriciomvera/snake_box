import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1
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
private def s2614020 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17047249022) (lf 57349) (lf 57349)) (lf 1433647) (lf 7449747535) (lf 2056371)) (node (lf 92918464454789) (lf 12416508055) (lf 119311441748119) (lf 2089209)) (node (lf 5838659591) (lf 9298023808194401697948) (lf 778319) (lf 3277139)) (node (lf 6641602578041397330052) (lf 56630687883271) (lf 16712016041) (lf 15435874339))) (node (node (node (lf 1089541) (lf 126458199326806) (lf 1089541) (lf 1089541)) (lf 35737416622121) (lf 5436448841) (lf 16712130775)) (node (lf 97317584773261) (lf 16711622825) (lf 136903762026697) (lf 3178761)) (node (lf 51131384569877) (lf 17114325167) (lf 753744) (lf 3187075)) (node (lf 1384489) (lf 1646665) (lf 1639370194860736556) (lf 109962437656616))) (node (node (node (lf 1543577607) (lf 17047576702) (lf 1543577607) (lf 1543577607)) (lf 11879653521) (lf 14430150867) (lf 8523833435)) (node (lf 12013723795) (lf 9224227824150620029082) (lf 16846119067) (lf 3227943)) (node (lf 34086605471758) (lf 1597507) (lf 61029942616135) (lf 10469269532)) (node (lf 8560118009301034123400) (lf 8560262142083443769480) (lf 17114718415) (lf 12080472116))) (node (node (lf 7305658333200028598407) (lf 32988906012692) (lf 121510599237829) (lf 16980598973)) (node (lf 46732801122309) (lf 95509714830349899919622172) (lf 139103053766869) (lf 3350935)) (node (lf 1859747) (lf 14295834821) (lf 66527500755017) (lf 11274616867)) (node (lf 1053944579064430754) (lf 5436448837) (lf 1007667) (lf 13422362691)))) (node (node (node (node (lf 548883) (lf 13422649416) (lf 548883) (lf 548883)) (lf 7449485359) (lf 7449862223) (lf 9224480056518695862450)) (node (lf 86321394720901) (lf 16577257623) (lf 119311441649815) (lf 2072769)) (node (lf 117657878806662) (lf 4362592315) (lf 6376054863) (lf 3342685)) (node (lf 10846892702916925472774) (lf 118211393167559) (lf 136904835670185) (lf 1335403))) (node (node (node (lf 2483200005) (lf 138552827412566) (lf 2483200005) (lf 2483200005)) (lf 35737416572945) (lf 14027448521) (lf 2089207)) (node (lf 7674638256168252850316) (lf 1531963) (lf 136354006204616) (lf 3178773)) (node (lf 88521223397525) (lf 35738289143856) (lf 15906660549) (lf 10939924496)) (node (lf 468400752277356552) (lf 57729796874249) (lf 16980484301) (lf 11275165736))) (node (node (lf 4764917767) (lf 3959857203) (lf 14430134419) (lf 16980598971)) (node (lf 1220629) (lf 68723839311931) (lf 8389369947) (lf 3195179)) (node (lf 51681207435278) (lf 811075) (lf 495453140528414790) (lf 105563585773596)) (node (lf 385059) (lf 12175328519692063703106) (lf 131407143362735) (lf 139650057355316))) (node (node (lf 4899020807) (lf 103916265447589) (lf 9003002018649834406036) (lf 69827176546398)) (node (lf 117110136283283) (lf 103916399665309) (lf 121510330736797) (lf 3342661)) (node (lf 10773096719422698307588) (lf 117111747289221) (lf 1908967) (lf 12885426211)) (node (lf 7315267629) (lf 6241755205) (lf 67076786634802) (lf 14362001475)))) (node (node (node (node (lf 1335429) (lf 139651399532616) (lf 1335429) (lf 1335429)) (lf 12819243183) (lf 16040714439) (lf 2072821)) (node (lf 918828892453707908) (lf 1107986675349635222) (lf 8191327264458147414166) (lf 3187075)) (node (lf 180232) (lf 8523358271) (lf 140202699579599) (lf 3309933)) (node (lf 127005338443943) (lf 118210990497927) (lf 876643) (lf 16912449571))) (node (node (node (lf 10000343173) (lf 136354877866086) (lf 10000343173) (lf 10000343173)) (lf 12953460911) (lf 14027399313) (lf 2039929)) (node (lf 1543675923) (lf 4228341811) (lf 8255152219) (lf 3244315)) (node (lf 121508719763613) (lf 12953575609) (lf 15906414757) (lf 9664225296)) (node (lf 101716168335497) (lf 468418346611146760) (lf 69826438291535) (lf 139649252048936))) (node (node (lf 11208302727) (lf 12550840499) (lf 51132995510293) (lf 9372081034554964132026)) (node (lf 46732801122323) (lf 35738221977629) (lf 8389369941) (lf 3326251)) (node (lf 1335331) (lf 1859779) (lf 128108608413863) (lf 116558702215196)) (node (lf 1433773) (lf 1925325) (lf 1958065) (lf 116561118134336))) (node (node (lf 4899020805) (lf 9002857885867424759972) (lf 1761367) (lf 17114816751)) (node (lf 117110136283269) (lf 106115557138589) (lf 1826911) (lf 3162443)) (node (lf 11611218085) (lf 1630279) (lf 16712016103) (lf 1335363)) (node (lf 11879686309) (lf 14832771277) (lf 2007251) (lf 876611)))) (node (node (node (node (lf 1597575) (lf 15772319828) (lf 1597575) (lf 1597575)) (lf 16040583343) (lf 8781650092566125265038) (lf 2007221)) (node (lf 113811198713999) (lf 12416622761) (lf 9076798001593970114710) (lf 3260675)) (node (lf 120407060603027) (lf 12953575611) (lf 6376104017) (lf 3285391)) (node (lf 11745419399) (lf 127008023044231) (lf 1925347) (lf 98967321215016))) (node (node (node (lf 13221666949) (lf 16644923512) (lf 13221666949) (lf 13221666949)) (lf 12953460909) (lf 5704933395) (lf 2056315)) (node (lf 10134659219) (lf 12819325083) (lf 14832853147) (lf 3227941)) (node (lf 8117414155484147122316) (lf 12953559217) (lf 1099005867595432100) (lf 15771762704)) (node (lf 6789194545579406164104) (lf 8560262142083443769540) (lf 13503584176538449985582) (lf 109963242962996))) (node (node (lf 13355835527) (lf 12550824083) (lf 50583239688212) (lf 68727664902236)) (node (lf 3556941829) (lf 68723839311901) (lf 8389369885) (lf 3277107)) (node (lf 811043) (lf 11953832472922519257092) (lf 9076870068535266394278) (lf 15771861020)) (node (lf 1532079) (lf 1794243) (lf 1908913) (lf 15772155968))) (node (node (lf 4899282953) (lf 9002857885867424645268) (lf 51682885648406) (lf 17114587327)) (node (lf 188435) (lf 139100905971885) (lf 6376054863) (lf 3293515)) (node (lf 99517413499013) (lf 47833655336967) (lf 2040041) (lf 14227767331)) (node (lf 15906218149) (lf 8707854109071898083468) (lf 2023635) (lf 16644595832))))) (node (node (node (node (node (lf 286727) (lf 116561655005256) (lf 286727) (lf 286727)) (lf 3288719399) (lf 5436465167) (lf 1859795)) (node (lf 110510650499205) (lf 12819259559) (lf 122610110881991) (lf 17114800321)) (node (lf 5838659603) (lf 9298023808194401632412) (lf 1040479) (lf 3178845)) (node (lf 1368103) (lf 98530627489893313900199942) (lf 15638012073) (lf 15436374118))) (node (node (node (lf 1409359877) (lf 14362173526) (lf 1409359877) (lf 1409359877)) (lf 35737416622097) (lf 5436448785) (lf 2040055)) (node (lf 6493974569610265067656) (lf 106115288703145) (lf 119311374647496) (lf 3211529)) (node (lf 414347110381682700) (lf 1144019871287689390) (lf 1859683) (lf 3219847)) (node (lf 468400752277372964) (lf 57729796874311) (lf 2072813) (lf 116559507521576))) (node (node (node (lf 2617319431) (lf 138555109113976) (lf 2617319431) (lf 2617319431)) (lf 12953460881) (lf 14698586323) (lf 8523833403)) (node (lf 14161207443) (lf 1548349) (lf 9224371956933029675162) (lf 3309863)) (node (lf 51678791516174) (lf 565315) (lf 61029808365639) (lf 10940022812)) (node (lf 8560118009301034107016) (lf 8560262142083443753096) (lf 17114718383) (lf 15772057652))) (node (node (lf 1122313) (lf 29140413874196) (lf 121510599237781) (lf 16980484285)) (node (lf 83418980840616371454885892) (lf 95509714816837451367415836) (lf 121510733455517) (lf 3178821)) (node (lf 1351717) (lf 117111478853765) (lf 66527500754985) (lf 11275624488)) (node (lf 1417261) (lf 6241787981) (lf 811091) (lf 13423370312)))) (node (node (node (node (lf 9518817198302440767492) (lf 15772221512) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 4228243495) (lf 14027448519) (lf 2040053)) (node (lf 95118293082253) (lf 855785096216887446) (lf 135804653068487) (lf 2040001)) (node (lf 1543675913) (lf 69823350956091) (lf 8523604055) (lf 3318163)) (node (lf 10847144907794593103878) (lf 127007486189767) (lf 1925227) (lf 1925283))) (node (node (node (lf 4630683653) (lf 139652339056726) (lf 4630683653) (lf 4630683653)) (lf 11215841098488869093392) (lf 14027448465) (lf 16577781975)) (node (lf 7674638256168252850312) (lf 4228358203) (lf 1794139) (lf 3227925)) (node (lf 103914654638235) (lf 4362584124) (lf 15906660517) (lf 92368640737296)) (node (lf 97318121824421) (lf 468418346611163204) (lf 16980484269) (lf 15771959336))) (node (node (lf 4765048839) (lf 3557187603) (lf 14698569875) (lf 17114816731)) (node (lf 1946329107) (lf 68723570860085) (lf 6241869853) (lf 3244331)) (node (lf 106113677893777) (lf 1614019) (lf 495453140528414758) (lf 10469531676)) (node (lf 876591) (lf 1695949) (lf 9372022478413690945710) (lf 12885450816))) (node (node (lf 40134925950983) (lf 101716973625493) (lf 9002984002601856041108) (lf 69827176546366)) (node (lf 99516339626117) (lf 139100906021045) (lf 139103053717661) (lf 3227975)) (node (lf 10773132750418740527108) (lf 13758931077) (lf 16712016103) (lf 12886237248)) (node (lf 4094009381) (lf 7315497029) (lf 2023669) (lf 14362894422)))) (node (node (node (node (lf 1597573) (lf 117661971955796) (lf 1597573) (lf 1597573)) (lf 12819226791) (lf 13893165199) (lf 16980549845)) (node (lf 1171471) (lf 1107989974287171734) (lf 9076798002144061571222) (lf 3195139)) (node (lf 163848) (lf 8523341883) (lf 139652943790294) (lf 3342701)) (node (lf 11342766215) (lf 127007083520135) (lf 1007723) (lf 16912769148))) (node (node (node (lf 11074084997) (lf 138553901154406) (lf 11074084997) (lf 11074084997)) (lf 11879702673) (lf 1728595) (lf 16712114361)) (node (lf 1812111379) (lf 12819341499) (lf 6376087579) (lf 3293467)) (node (lf 6936696433977169445004) (lf 12953575601) (lf 1099008067021586628) (lf 13087408144)) (node (lf 101716705222821) (lf 119310502125765) (lf 69826438291503) (lf 105565196386356))) (node (node (lf 13355786375) (lf 12148170899) (lf 50583239802948) (lf 2072701)) (node (lf 1946329093) (lf 68723839311925) (lf 6241820701) (lf 3178801)) (node (lf 303139) (lf 1613893) (lf 127008828350631) (lf 117658213859356)) (node (lf 1417379) (lf 1695939) (lf 1941713) (lf 117660629778496))) (node (node (lf 2751602697) (lf 9002857885867424759956) (lf 52232641470535) (lf 17114816703)) (node (lf 810733704834072708) (lf 139101174472885) (lf 6376087639) (lf 3195211)) (node (lf 99517145063557) (lf 47834058006599) (lf 15638257865) (lf 1597603)) (node (lf 12685025453) (lf 14832738501) (lf 2007219) (lf 1925187)))) (node (node (node (node (lf 1335443) (lf 136353669906516) (lf 1335443) (lf 1335443)) (lf 16040452239) (lf 1712209) (lf 16443416757)) (node (lf 113261375774854) (lf 16711622837) (lf 119311441764553) (lf 3293443)) (node (lf 120409073885339) (lf 12953575599) (lf 6308986960) (lf 3309935)) (node (lf 15503581351) (lf 7896134315035445444742) (lf 2056427) (lf 105564391079976))) (node (node (node (lf 13221798021) (lf 16912449643) (lf 13221798021) (lf 13221798021)) (lf 11879686289) (lf 6107619411) (lf 8523849851)) (node (lf 12013707411) (lf 16845889723) (lf 16846151899) (lf 3309861)) (node (lf 8117414157133615890572) (lf 12953526449) (lf 1099008066618687652) (lf 136349106503696)) (node (lf 8560118009301034123428) (lf 7969930299079227113608) (lf 17114718439) (lf 116560312827956))) (node (node (lf 11208417415) (lf 1482805) (lf 121510599237843) (lf 68727664902204)) (node (lf 5704425477) (lf 68723570810925) (lf 68725718556749) (lf 3178813)) (node (lf 1351843) (lf 11953868503918561476612) (lf 9076843046387410583718) (lf 136349911810076)) (node (lf 1925295) (lf 1925339) (lf 1071986469257216176) (lf 136352327729216))) (node (node (lf 79791760605864921497911300) (lf 12416606375) (lf 47834259308566) (lf 9408965512754617893054)) (node (lf 5838659603) (lf 139100905971869) (lf 8523604055) (lf 3342667)) (node (lf 12148121765) (lf 56629748359175) (lf 1908937) (lf 14228414548)) (node (lf 12684992653) (lf 1695823) (lf 2023603) (lf 16912449603))))) (node (node (node (node (node (lf 548871) (lf 117661166649416) (lf 548871) (lf 548871)) (lf 4228259887) (lf 6375989319) (lf 1859763)) (node (lf 110512261111941) (lf 12819161239) (lf 135804653084887) (lf 2089153)) (node (lf 14429642899) (lf 9298023808193998979228) (lf 69825364451415) (lf 3277149)) (node (lf 56628003282983) (lf 98531217785703672605851654) (lf 16712016041) (lf 876579))) (node (node (node (lf 2483101701) (lf 15772336214) (lf 2483101701) (lf 2483101701)) (lf 35737416605737) (lf 5436416017) (lf 17114783975)) (node (lf 7674566190327676371080) (lf 136901614280873) (lf 136354006221012) (lf 3293455)) (node (lf 414364153013288980) (lf 1581121) (lf 1892579) (lf 85771570872336)) (node (lf 468396903785332744) (lf 44535120453641) (lf 1941709) (lf 117659019165736))) (node (node (node (lf 4764803079) (lf 139654620758136) (lf 4764803079) (lf 4764803079)) (lf 7084346957107568115856) (lf 14295916691) (lf 17114833147)) (node (lf 14161240211) (lf 35738222026805) (lf 1810525) (lf 3326247)) (node (lf 51681207468054) (lf 581699) (lf 56631493189671) (lf 92369446043676)) (node (lf 385069) (lf 647245) (lf 16040714415) (lf 136351522422836))) (node (node (lf 1140924423) (lf 32988905898004) (lf 9003002018649834406084) (lf 9335178535360133824700)) (node (lf 99516339626131) (lf 106115557187765) (lf 139103053766813) (lf 3227973)) (node (lf 29140078370853) (lf 13490495621) (lf 57731273269289) (lf 12080021539)) (node (lf 3288703013) (lf 7315529805) (lf 811059) (lf 14227767363)))) (node (node (node (node (lf 1106053) (lf 136352864600136) (lf 1106053) (lf 1106053)) (lf 7449468967) (lf 14966989007) (lf 16712114389)) (node (lf 112710479126669) (lf 1107989974287270054) (lf 122609976533143) (lf 139654890193088)) (node (lf 180244) (lf 4362592303) (lf 8523604047) (lf 3178861)) (node (lf 11745435815) (lf 113812943986823) (lf 893035) (lf 16643981347))) (node (node (node (lf 4630814725) (lf 15435915366) (lf 4630814725) (lf 4630814725)) (lf 106114751783081) (lf 14027432137) (lf 2023655)) (node (lf 7674638256168252833928) (lf 4094124083) (lf 6376104027) (lf 3277077)) (node (lf 103914386186381) (lf 4362584112) (lf 15235326117) (lf 98965710602256)) (node (lf 101716168335525) (lf 468414498119122952) (lf 16980484269) (lf 136350717116456))) (node (node (lf 9597689991) (lf 11289668610479358230546) (lf 8043744303020015894674) (lf 17114816699)) (node (lf 3556941843) (lf 68723570860061) (lf 68725718605909) (lf 3260715)) (node (lf 12886220956) (lf 1630403) (lf 468430992672604198) (lf 13087506460)) (node (lf 876603) (lf 1679555) (lf 1958125) (lf 13087801408))) (node (node (lf 1140924421) (lf 103915996881045) (lf 9003002017000365523092) (lf 69827176415294)) (node (lf 117108525670533) (lf 139100906021021) (lf 139103053652125) (lf 3293511)) (node (lf 99517413531813) (lf 14295801989) (lf 15638257865) (lf 548899)) (node (lf 7315234853) (lf 7315628109) (lf 2056437) (lf 15435874371)))) (node (node (node (node (lf 1204359) (lf 126458065109076) (lf 1204359) (lf 1204359)) (lf 11745419407) (lf 16040845519) (lf 16980549813)) (node (lf 9961593105863934074886) (lf 1107989973884518550) (lf 9076770979996205891734) (lf 3227907)) (node (lf 10404369013426366930962) (lf 8523341871) (lf 139652943790286) (lf 3211631)) (node (lf 15503532199) (lf 127008023109831) (lf 1941739) (lf 17046683683))) (node (node (node (lf 11074117765) (lf 139653412798566) (lf 11074117765) (lf 11074117765)) (lf 106114751766697) (lf 5839167571) (lf 16711884985)) (node (lf 3422724115) (lf 12685107355) (lf 14967087323) (lf 3178789)) (node (lf 8117288054694580748428) (lf 12953575585) (lf 1099008067021586596) (lf 109960827043856)) (node (lf 97318121808009) (lf 119310502125705) (lf 69826438094895) (lf 12080144436))) (node (node (lf 10134610055) (lf 1532083) (lf 50583239802900) (lf 68727731888189)) (node (lf 3557007381) (lf 35738221912093) (lf 8389369933) (lf 3211569)) (node (lf 319523) (lf 46734412161093) (lf 131407143297191) (lf 126454307012636)) (node (lf 1532077) (lf 1794255) (lf 1941681) (lf 126456722931776))) (node (node (lf 4899086345) (lf 9002839869819446395028) (lf 52232641372183) (lf 17114783983)) (node (lf 954862087049461892) (lf 106115557073053) (lf 8523604059) (lf 3244363)) (node (lf 12148088997) (lf 56630151028807) (lf 15638257833) (lf 13422362659)) (node (lf 12684992677) (lf 15906480325) (lf 2056439) (lf 1597547)))) (node (node (node (node (lf 1597587) (lf 138552693194836) (lf 1597587) (lf 1597587)) (lf 8781505959783715618958) (lf 5436465225) (lf 17114800375)) (node (lf 1187857) (lf 12953526441) (lf 136903762043093) (lf 3326211)) (node (lf 119859250946194) (lf 17114341567) (lf 770140) (lf 3342703)) (node (lf 15503515783) (lf 8486430125394151096454) (lf 1941613) (lf 11274838056))) (node (node (node (lf 7231862348606289805445) (lf 16913358972) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 106114751733905) (lf 5839151123) (lf 8389615707)) (node (lf 14161191059) (lf 12550824091) (lf 14967070875) (lf 3326245)) (node (lf 6375563287) (lf 12953526433) (lf 1099008067021340836) (lf 138548129792016)) (node (lf 8560081976655523119240) (lf 8560226109437932765320) (lf 16040911055) (lf 117659824472116))) (node (node (lf 13355901063) (lf 33538661720085) (lf 119311307530389) (lf 68727664771132)) (node (lf 5704687637) (lf 68723570810909) (lf 68725718556701) (lf 3277117)) (node (lf 1368227) (lf 117111747322053) (lf 9076870068535266164902) (lf 138548935098396)) (node (lf 1532067) (lf 1053962173398220994) (lf 1007715) (lf 138551351017536))) (node (node (lf 110510650499207) (lf 12819308711) (lf 51682885550102) (lf 2089213)) (node (lf 188423) (lf 139100905906333) (lf 778327) (lf 3178833)) (node (lf 11611185285) (lf 56630687948871) (lf 1908905) (lf 14362001443)) (node (lf 15906349229) (lf 5436465223) (lf 2056419) (lf 16913031292))))) (node (node (node (node (node (lf 286739) (lf 126457259802696) (lf 286739) (lf 286739)) (lf 3288719375) (lf 7449731143) (lf 1728691)) (node (lf 900812293645844612) (lf 16577454231) (lf 122610110881943) (lf 2072825)) (node (lf 14429642887) (lf 1564735) (lf 6376087639) (lf 3293533)) (node (lf 56627600613383) (lf 98531217821735768159698950) (lf 15638012073) (lf 1925155))) (node (node (node (lf 4630585349) (lf 136353804124246) (lf 4630585349) (lf 4630585349)) (lf 35737416605713) (lf 12396576851988690042896) (lf 17114783959)) (node (lf 7674638247921714299016) (lf 1116998273120764072) (lf 136354006221000) (lf 3326223)) (node (lf 414364153013239820) (lf 35738356260913) (lf 15638225093) (lf 9663963152)) (node (lf 468400752277372936) (lf 44535120437257) (lf 1941677) (lf 126455112319016))) (node (node (node (lf 2617434119) (lf 139654889193596) (lf 2617434119) (lf 2617434119)) (lf 1466419) (lf 14698602707) (lf 16980599003)) (node (lf 7748434236364146507923) (lf 35738222026781) (lf 6241869909) (lf 3162411)) (node (lf 51681207468046) (lf 680003) (lf 61029808136231) (lf 98966515908636)) (node (lf 483373) (lf 647235) (lf 140203773452463) (lf 138550545711156))) (node (node (lf 2751537159) (lf 103915996995749) (lf 8117540287063797563540) (lf 2089087)) (node (lf 117108525670547) (lf 106115557187741) (lf 139103053717709) (lf 3293509)) (node (lf 29139809902597) (lf 14295867589) (lf 66527500509225) (lf 12080930868)) (node (lf 4094042157) (lf 5436448781) (lf 679987) (lf 14228676692)))) (node (node (node (node (lf 1204357) (lf 138551887888456) (lf 1204357) (lf 1204357)) (lf 7449600047) (lf 14966972615) (lf 16712114357)) (node (lf 918828891648401540) (lf 1107989974287270038) (lf 9076798002144061571270) (lf 3162371)) (node (lf 1476558856) (lf 69823350956079) (lf 140202699612375) (lf 3244397)) (node (lf 96218610196615) (lf 127008023060679) (lf 909419) (lf 16644333688))) (node (node (node (lf 9463472261) (lf 15772467302) (lf 9463472261) (lf 9463472261)) (lf 11879702697) (lf 14027432081) (lf 2023639)) (node (lf 1204243) (lf 4094124059) (lf 6241869907) (lf 3293461)) (node (lf 88521223348365) (lf 4362567728) (lf 15637979301) (lf 105562780467216)) (node (lf 128104984289447) (lf 468418346611163144) (lf 1957999) (lf 138549740404776))) (node (node (lf 10134560903) (lf 1482931) (lf 1744981) (lf 16846119099)) (node (lf 5704425491) (lf 35738221977645) (lf 6241820749) (lf 3309867)) (node (lf 12886220944) (lf 1728707) (lf 495453140528185382) (lf 109961632350236)) (node (lf 10994736881380318609442) (lf 1794253) (lf 1958121) (lf 109964048269376))) (node (node (lf 2751537157) (lf 6936804533563976614036) (lf 9003002018649834291348) (lf 69826371108926)) (node (lf 117110136348821) (lf 106115557138605) (lf 1135028616763637916) (lf 3342663)) (node (lf 95119098552453) (lf 7822338331541218279556) (lf 15638257833) (lf 1597475)) (node (lf 7315365933) (lf 14027432133) (lf 2007267) (lf 15436636262)))) (node (node (node (node (lf 1335431) (lf 14227955796) (lf 1335431) (lf 1335431)) (lf 16040452263) (lf 16040714383) (lf 2007253)) (node (lf 96216999387271) (lf 12953526453) (lf 9076798002144061472918) (lf 3252619)) (node (lf 102814874558611) (lf 11732696719620923932718) (lf 139652943757518) (lf 3244399)) (node (lf 127004935774343) (lf 118211393151111) (lf 1958123) (lf 17046986878))) (node (node (node (lf 11074183301) (lf 16643981419) (lf 11074183301) (lf 11074183301)) (lf 11879686313) (lf 6107603027) (lf 9187586568371679461560)) (node (lf 5570224147) (lf 16845873339) (lf 16846135515) (lf 3195173)) (node (lf 8117414157133615939732) (lf 12953559225) (lf 1062977070576468132) (lf 117657408552976)) (node (lf 101716168319113) (lf 119311039013061) (lf 13503516619794991923246) (lf 13087703092))) (node (node (lf 11208351879) (lf 1466515) (lf 46734747664404) (lf 68726792364093)) (node (lf 5704491029) (lf 68723839311917) (lf 6241755165) (lf 3227955)) (node (lf 417827) (lf 46734143692805) (lf 9076870068535266394310) (lf 10469859356)) (node (lf 1925293) (lf 1925327) (lf 1908945) (lf 12885778496))) (node (node (lf 40134926016521) (lf 9002857884217955877012) (lf 51682885648454) (lf 17114718399)) (node (lf 1237015) (lf 103915996946589) (lf 778331) (lf 3260747)) (node (lf 11342749829) (lf 56630687899719) (lf 128108608430249) (lf 13423108168)) (node (lf 11611185293) (lf 15906611405) (lf 2023651) (lf 16643981379)))) (node (node (node (node (lf 873787397950718084) (lf 139652204838996) (lf 873787397950718084) (lf 873787397950718084)) (lf 1450033) (lf 5436465169) (lf 16712130791)) (node (lf 44531361898505) (lf 16711688377) (lf 136903762043081) (lf 3350935)) (node (lf 1286173) (lf 17114325179) (lf 770128) (lf 3252619)) (node (lf 8486285992611741450374) (lf 8486466157489704943750) (lf 68726792233005) (lf 13087604776))) (node (node (node (lf 1105927) (lf 17046683755) (lf 1105927) (lf 1105927)) (lf 12953460905) (lf 102157552558725185994768402) (lf 8389615675)) (node (lf 10403111059) (lf 16845856923) (lf 14698569883) (lf 3162407)) (node (lf 6375858199) (lf 7121298999747529801888) (lf 1892455) (lf 139647641436176)) (node (lf 8560118005452542083208) (lf 8560262138234951729288) (lf 16040911023) (lf 126455917625396))) (node (node (lf 13356032135) (lf 32988906012708) (lf 117112149942421) (lf 68726725247036)) (node (lf 29139004465157) (lf 95507501207548606221221916) (lf 105181121517887267174711324) (lf 3211583)) (node (lf 1466531) (lf 13758963909) (lf 1908841) (lf 139648446742556)) (node (lf 1925307) (lf 1679437) (lf 1007699) (lf 139650862661696))) (node (node (lf 110512261111943) (lf 12819308695) (lf 119311441748167) (lf 17114833089)) (node (lf 712727) (lf 9298023808194401697964) (lf 8523604047) (lf 3293521)) (node (lf 12148056197) (lf 56630151012359) (lf 16712016073) (lf 14362632278)) (node (lf 8707709976289488437388) (lf 6376005711) (lf 2056403) (lf 17046683715))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xa4a424c37708ed 0x432145c28b0bf6 0x17cc13c429381ba 0x93c147426f84de) (w 0x212e31d866c84f3 0x4ca426c43508f1 0x114a427c1f503ee 0x19b2428c6590bbe)) (q (w 0x13f423e48538bbe 0x215e06e826090ab 0x21663138511091d 0x2a42dc5650759) (w 0xa5242ec06700de 0x17bc29e485f842e 0x18142ac45378a6e 0x5d413b453d8bf6))) (q (q (w 0x4ec15a811c8bf7 0x1d40884861826a 0x21962f3847890c7 0x11a401c80e7003d) (w 0x17c4233486788ca 0x17fc234446788de 0x21a6313849288df 0x125a435c63b0cb9)) (q (w 0x11aa248c4910bf2 0x21b6078849786c6 0x2152437c0d504c1 0x168c3e3485581fe) (w 0x21ce0ba81be90e3 0x1f143dc84a10f75 0x1f3c25087d090eb 0x1c8c37948778fb6)))) (q (q (q (w 0x1861c8806090f3 0x125243dc62f051d 0x177c334487d871e 0x22061ae846490ff) (w 0x119a11ac23503c1 0x1c2c37c488386ba 0x22160e783c90d9e 0x221e2cb85c303c1)) (q (w 0x9ca444c1930521 0x7a445c0e904a6 0xe4400f488d81d2 0x2246183828e911f) (w 0x1b460e7869f0da1 0xe4431b85f10929 0x18a414748938c42 0x225e3098468912b))) (q (q (w 0x13a41ee489989d6 0x1fe400f489b89c6 0x18b42ae47f98f1e 0x227e0c6828a913b) (w 0x223a450c31f03c1 0x1904336488f869a 0x17e430382909147 0x229e3148290914b)) (q (w 0x73a454c5e708ad 0x10442e546cf8d9e 0x112c08c84c29157 0x22be3178290915b) (w 0x22c62c3823f0381 0x22ce26c82dd0cb9 0x223244dc89b10cd 0xfdc1ee488d81e2))))) (q (q (q (q (w 0xdc23584670886 0x14e40d681f90302 0x20940ae83610a66 0x22d630f860d0c6e) (w 0x13a41ae80ed08cd 0x110c22283dd003e 0x13a444148b79136 0x22ee1b0846a9173)) (q (w 0x22f620d80630785 0x176a45fc4c50cb9 0x1192460c41b0b4a 0x182c31b48c386ce) (w 0x231e1b08538918b 0xf0a464c64f0c11 0x982465c35d085a 0x13ec23b48cd8bce))) (q (q (w 0x234627e8476919f 0x124c01c80b9003d 0x12dc25d846508d2 0xb4c32e48d38882) (w 0xf2443c871491ab 0x226a46bc5b710f3 0x5741a6839b0882 0x58c29a48d980be)) (q (w 0xcb246ec1a311b7 0x1c7c34a48df8622 0x238e00586cb11c3 0x1bc434886e306b5) (w 0xbe40f048e58792 0x23a6262846c91cf 0x9cc473c2eb11cd 0x238647086f491d7)))) (q (q (q (w 0x196a476c3c90016 0xaec32848ef8b3a 0x23c612b8609051e 0x9d2470c8e10791) (w 0x140c28f48f3849e 0x23de0bd827091eb 0xbb617682fd03c1 0x26a47cc1750a69)) (q (w 0x1a7c34e409b842a 0x1a7e12980c68d3b 0x182247dc0e5003d 0x23fe32788fd84aa) (w 0x1b8c1ac4901888e 0xf2437889038d22 0x241e12a81e0920b 0x1822484c63b0cb1))) (q (q (w 0xd4c29c490b8c8e 0x243e0b18262921b 0x782488c21f065d 0xb4c19749138c9a) (w 0x245e07f8110922b 0x246e3cc891980f2 0x148248ec0f70221 0x167432c491f8836)) (q (w 0x2a491c5351243 0x248a34ac6970d2a 0x17840b186978c16 0x1344169826104ca) (w 0x249630585329247 0x14da493c5e708a9 0x2492494c59d02c6 0x1344495c6590b3a)))))) (q (q (q (q (q (w 0xfdc299492d8c76 0x249e4938262925f 0x1472498c29b0f91 0x1cc08849338a06) (w 0xec1f7836e926b 0x232249bc5350bb6 0x7841ee8939888e 0x24ee2ca85a70b4a)) (q (w 0x9ec49d89370a65 0x24f6227815d0336 0xa6c0f8803b0301 0x24f42ea85350a66) (w 0x24f6319815d0c3e 0x24f249fc6d10e39 0x154c2aa8551069a 0x24f60ca8395071e))) (q (q (w 0x14da4a0c3eb0cb1 0x1c342d049438356 0x25161e486f10d22 0x1d3a4a3c41b0bb5) (w 0xa3a4a4c74500f2 0x241e0ae819b120e 0x66c48382831275 0xa0e2ca85a702ba)) (q (w 0x24de30589371249 0xdbc1e783d111e1 0x249429a803b003e 0x11fc141c28311e3) (w 0xd3430586370912 0x154402f815d0c3e 0x113c1ca838f0aa6 0x116249dc6670ca6)))) (q (q (q (w 0x93c138494b8192 0x95415d8608929b 0x66c0ae81e1120e 0x25460c881e0929f) (w 0x23c249dc93d1275 0x18dc244847f0c16 0x73a478c34d0c16 0x5ec4a648e391c6)) (q (w 0x57414d88f0927b 0xa6c47948f180be 0x23c634088f091e7 0x94c30486390cb1) (w 0xd340bf801f0892 0x1674305805f02ba 0xdbc01c88f292a7 0x23c44a9853907ea))) (q (q (w 0x23c63058653069a 0x248c4a9c68b0fbd 0x2432491c7c901ba 0x1784130490d82c6) (w 0x235646a82d301ba 0x1822491c6811245 0x248a4aac64d04b2 0x154430f893b11e2)) (q (w 0x13441c7844f0aa6 0x1b2e36581ce91e3 0x248e22a85df0cb1 0xf2249dc0790759) (w 0xb940f046f58dea 0xbdc17481e092af 0x256e2ef865c92b3 0x1a1c423495d88a6))))) (q (q (q (q (w 0x168c29a495f8d02 0x258e454826292c3 0x9ca4b2c03704e5 0x374131496783ea) (w 0x25ae14d894c92d3 0x1caa4b6c5ad0cc9 0x9e24b7c07900ea 0x16b429a49718536)) (q (w 0x25d62f0866c92e7 0x1a46348868f0015 0x1f1c4bbc0dd0225 0x25ee03c829b12f3) (w 0x11fc0ae861f0505 0x25ec141c6370912 0xd340ca87af0c16 0x154c2a8805f0c3e))) (q (q (w 0x257c3338395089e 0x23c4343838f101e 0x9cc01b88fa88ff 0x93c14d895912d6) (w 0x2c481868e91e3 0x23ee1b888548d1f 0x1472481c47f1052 0x3dc23e497b89a6)) (q (w 0x244e2cd891292fb 0x25a24bfc4d10a39 0x24b24c0c15302ae 0xa7c31b84a30766) (w 0x113c2a985510c3e 0x1f4c341882b0c16 0x11fc47d84d111aa 0x24b6278851c8d07)))) (q (q (q (w 0xecc22a85df1255 0x187c14d86370946 0x134422785530aa2 0x23ec34187bd0c16) (w 0x23c21d9c47f1206 0x35c3a9815d0336 0x209434187bd0766 0x17c1a6860b11f6)) (q (w 0xb021d9c90308fe 0x324086447f84aa 0xece34383b28d07 0x1f4a478c8551055) (w 0x3fc08648fb853e 0x16dc185893e9207 0x24ae334866d041e 0x20aa49fc3110655))) (q (q (w 0x93c475498389fa 0x128431b48eb82ba 0x11140bf801e930b 0xdb429c49878c12) (w 0x78415b89869313 0x1274250839b07ae 0x23cc31b827303ea 0x22340cd829b049e)) (q (w 0x17c0ae861f069a 0x223630785530aa2 0x187c1a6829b0505 0x183c2a9855100be) (w 0x204c3408395071e 0xecc446837110aa 0x36408942838d0e 0x24ac200851e911b))))))) (q (q (q (q (q (q (w 0x14fc3348915044a 0x1a2c3e888170ef2 0x13ec340881f0c76 0x6543d18681103e) (w 0xecc40e82830f76 0xd3449b492b8d0e 0x23be16988ee926f 0x207c31d868b0fa2)) (q (w 0x244449b49878d02 0x1a2c3e882d3130e 0x1eec2a985550aa2 0xe3c343881d0506) (w 0xece1d9892b1026 0x226e3ec889b0e91 0xd341cd84a1116d 0x22de306805f02ba))) (q (q (w 0x1972495c4fd0a3d 0x261e13089378bc2 0x18244c5c24704c1 0x23624c6c4430c96) (w 0x183445b838f093a 0x6ae0d58534916f 0x233a46cc0cd0219 0x18ec459498f8bce)) (q (w 0xdc442a87d29323 0x35408949938d16 0x226c4cbc079132b 0xe5424e84410f9e) (w 0x1a2c3cd8993071e 0x183402f815d069a 0x119a44dc1950766 0x2464407499386da)))) (q (q (q (w 0x20a40ca87af0716 0xd841e149998d0e 0x18c039873d0862 0x1d7406a84a10226) (w 0xd344cc88b70736 0x20f41d9855100be 0x266634381950f5e 0x22dc03c89950eb9)) (q (w 0x26641c78395101e 0xecc343883d0f5e 0x13144614999832a 0x166c46983dd0a3a) (w 0x9ec249860909e2 0x127422086370502 0x57430f834d072a 0x18342a9855100be))) (q (q (w 0x22fc23248c38766 0x234e31c85ff06ba 0x12dc4cdc36108c9 0xe6c25088d307ba) (w 0xb4c306805f069a 0x1d12469c5ff0b36 0x219c3a9874f1232 0x219e02f815d069a)) (q (w 0x183443382d3117d 0x754339865090cf 0x17fc2cd894f051e 0x3dc08648bf8c02) (w 0x219c31a88bf129f 0x17fc30685530c3e 0x234c1c583d50c72 0x65444d89991186))))) (q (q (q (q (w 0x4da433c6870766 0x9144a481390142 0x19440ea82bf056e 0x167408886810bb6) (w 0xc9432e865b098a 0xb4c07b86390b36 0xafc063801e8143 0x166c340865106da)) (q (w 0x18d423586010bfe 0x219c06480a1117e 0x234c1ea840b0716 0x57430f834d0bfe) (w 0x154c2aa855100be 0x6541d9860d0d0e 0x230c44d89990336 0x916281884a8143))) (q (q (w 0xdc447886358622 0x984064846c90cf 0x26641ca8866917f 0x13ec3d848678d02) (w 0x95c30448d38f4a 0x246c3dc48f1888a 0xe5414188670f7a 0x1a2c3d948678716)) (q (w 0x65414188671136 0xd34461839a90cf 0x1192461c05f10ce 0x192c1ee835d125e) (w 0x13ec3e4867b0bfe 0x1f0c30684a109e2 0x22dc3a384d90a3a 0x154c1a687bd0f86)))) (q (q (q (w 0xe3c43382830aaa 0x230c250863704fa 0xecc30685510c3e 0x1ffc470885c9237) (w 0x2634469883f0f2a 0x13e41e1835d07ba 0x3ec25983e70836 0x49c290851d00c6)) (q (w 0x2644089810d024a 0xd3406a84d9116a 0xa841c782830aa6 0x18dc433889b05a6) (w 0x154430f88c30942 0x49648d83b30c1a 0x10cc46786810ebd 0x49405087530c12))) (q (q (w 0xe3c2a98371116e 0x128431b886704f6 0x18342a8861f1186 0x2102050c91b0766) (w 0x182421988cf0d02 0xdc4050859b104a 0x18dc13d838f0aa6 0x154430f88c30942)) (q (w 0x1f1a050c3b30c1a 0x1a1c14180a11332 0x49622084928143 0x49e15f82bd0c11) (w 0xbfa13dc4fd0a39 0xc7c33d4283856a 0x8a419742b58c9a 0xafe2ef8476857b)))))) (q (q (q (q (q (w 0x255a17fc4fd12fd 0x5fc13a43b385de 0xc040ea83048967 0xc160b182648603) (w 0x154629c83f50a69 0x19b22a9c44108d5 0x2176285864d8622 0x18da433c60d1309)) (q (w 0x69a44dc60d093a 0x142c23e48b580f2 0x178c2a448b786ee 0x137422a48c388f6) (w 0x246e0bd81e091c3 0x24be0e881d50645 0x187c2b585250ab5 0x3c00681089293))) (q (q (w 0x26162f9828c92af 0x2596127896512d5 0x4144c6c4490929 0x4143fc49998c5e) (w 0xbcc41e83b2933b 0xb9c17a81e0933f 0x26861a9853a85eb 0xa4248dc3191235)) (q (w 0x1fe24d1c05d00be 0x9cc4a680b9006e 0x16cc44249a5849e 0x178c2a649a78b62) (w 0x26ae29285589353 0x22941478213033d 0x60c2a548a58c0e 0x26be297846a935b)))) (q (q (q (w 0x23124d8c3071095 0xa324d9c61f0ad6 0xddc23e49b58336 0x26e626e886a936f) (w 0x26ee314831d0519 0x201a4dec6191279 0x14ea4dfc5670ac6 0x142c42549c18b3a)) (q (w 0x2716029855a9387 0x271e2f7860504e9 0x156234ec69d0015 0x18ac2ad49c98c4a) (w 0x12ca4e5c5250ad2 0xacc19144b38c32 0x228619088a0939b 0xa324e7c1d90605))) (q (q (w 0x84c1484217842e 0x26d24e8c24f04f2 0x18b413c49b58c5a 0x9e44e889cc93a7) (w 0x259e4b38274939b 0x26e24eac2b70c11 0xc1c14649d785b2 0x276e450827893b3)) (q (w 0x21724eec6390cc9 0x2734139485d8c76 0x18a44ed49cd849e 0xc74314827893b7) (w 0x16941af853293bf 0x278e292855693c3 0x26a4f2c63b0cd5 0x166c328409b80ae))))) (q (q (q (q (w 0x172e2cb85ca8ca3 0xe721cfc34d073d 0xd341cd439d869a 0x11361a7844c8737) (w 0x67a1b7c34b06dd 0x56c0c0419f82ba 0x22ae2cb88aa8303 0x25c24b5c60f12d5)) (q (w 0x183c47949718c46 0x226e310889a91e7 0x16824efc29713bd 0x5540c445a18b1a) (w 0x62e0aa818a8313 0x10fa126c1570499 0xd0c1ad443f868e 0xd661a1835886b7))) (q (q (w 0xe1a1c1c3450705 0xd141c24387868a 0x16e62c785b8870b 0x5a22dbc58f0b6d) (w 0x54c0b5416982a6 0x231e30b88c682d7 0x25924b9c61112e5 0x185c4c449658536)) (q (w 0x224e24f88929313 0x261245bc0ff116d 0x18b448349858bd6 0x22962fc88a4920f) (w 0x23aa4f3c4d90a39 0x163c4d348eb8c2a 0x1a6e34d800a934f 0x2a349c6930015)))) (q (q (q (w 0x1b1c0e7400b8d32 0x1b1e36481ce8d33 0x9320e7c6cd039d 0x1b6412646c98dae) (w 0x1b3637883c8849b 0xf2236bc6f30791 0x1be41e446d98dee 0xf2637d83c88de3)) (q (w 0x1afa21fc701087d 0x1c8434c46bf8e42 0x1b3639086cc8d33 0x1a4a35bc7230d6d) (w 0x1c8c36346938e46 0x1b5e39186d68d8f 0x1ae2355c71f0d55 0x1c7c36046b98e3e))) (q (q (w 0x1b9638f86e48d83 0x1b22375c71f0dd5 0x1c6400546c98e3e 0x73e38c81ce8017) (w 0x1a9236cc7190db1 0x1c2c35746a58e16 0x1ace38586b28d5f 0x1bb2373c70b0dcd)) (q (w 0x1c2c37f46ed8e16 0x1bde38587068de7 0x1bc234dc70b0d35 0x1b8435346f18e16) (w 0x1af637086bc8d4f 0x7a362c6e10d89 0xd3c00f43d387a6 0xd2e1a5801e869f)))))))) (q (q (q (q (q (q (q (w 0x7a370c76f003d 0xd0400f46f98fea 0xd361a6801e8683 0x7a1a8c351003d) (w 0xf6400f43cd879a 0x1bee3cf801e87b3 0x7a37fc7e3003d 0x1f3400f47018fce)) (q (w 0x1c2e3fe801e8e0f 0x7a38cc801003d 0x1fbc00f471f8fd6 0x1c8e3db801e8e43) (w 0x7a399c733003d 0x741ee401f8e9a 0x1d363b983dc803b 0xf72009c01307b9))) (q (q (w 0x1e2c3a640198032 0x1b860a886e087bb 0xd0237cc7890df1 0x5841a843418ee2) (w 0x1d36307896486a3 0x1bfa37dc7630df5 0x1dec38046ff8eee 0x1c1e3b587068e03)) (q (w 0x1c62385c7930e15 0x1dfc38f47198f2e 0x1c863c187208e3f 0x1cca391c7670e45) (w 0x1d0c00f47298e52 0x1cce483828a803f 0x1d723b7c9c10cbd 0x238a3b9c2d105a6)))) (q (q (q (w 0x59c3c5c24b0492 0x1fe23cfc26504c2 0x20e40098019003a 0x1f36316855a8f6f) (w 0x228444a47e3832a 0x1fae168893e8fcf 0x1fbe3dc83770f7d 0x11f421e83790d29)) (q (w 0x141c37847f588f2 0x5cc13a45098a12 0x20060ca85588ffb 0x18a42be85250b76) (w 0x259601b8270920f 0x23b621c843711d9 0x238a4f4c8a904c1 0x228a471c185030e))) (q (q (w 0x39438048a389ea 0x27b6069811293d7 0x68a4f7c4f70a39 0x114a4f8c15502a6) (w 0x13d428e49f3898e 0x27ba4fbc4c713eb 0x3e408649f9898e 0xa5c4a649fb819e)) (q (w 0x27fe28787b693fb 0xb8e17181cf0db9 0x27d2005c00b0d59 0x3bc23446ad8996) (w 0x21624fac61509d6 0x139c44048598712 0x2806065869a9103 0x4c00c801d0e0d))))) (q (q (q (q (w 0x281604480ac9407 0x210400980190e31 0x282614b828e940f 0x442505c3130cd9) (w 0x283e0338a0d81fa 0x23a2508c0790221 0x41c38c48e98192 0x285626885209427)) (q (w 0x16342c9865b1075 0xb7e36d82de942f 0x196236dc0c908d1 0x126c2344a198b26) (w 0x197250ec0ef1437 0xb361668a1f8c7e 0x21b2510c6270cf5 0x41c4ce486d8c36))) (q (q (w 0x814104866a933b 0xd1c1a184529447 0x814104866e944b 0x28a61278276944f) (w 0x1bf2515c6990da5 0x123a37ec4270d9a 0x9ca516c62b071e 0x124a517c24f052e)) (q (w 0x1b2a518c4410936 0x28d61588a338d92 0x28de08381050e15 0x69250cc58d1431) (w 0x197a51cc15502a6 0xb2450f4a3b83ce 0x2e00580e2947b 0x44a51fc0490a99)))) (q (q (q (w 0x1522520c06f01b6 0x29162028a438812 0x291e30a82f3145d 0x1bd251fc047147d) (w 0xbcc4a64a49883a 0x137a525c2970c2a 0x1a5438280cf0196 0x1f2a526c6f50db2)) (q (w 0x286a527c7fb0d12 0x163c3344a1b8882 0x190c3364a518b26 0x1a243ef4a538616) (w 0x211a52bc67d14ab 0x295e52b87dd0d0a 0x81e10282070291 0x155a52cc4310bb5))) (q (q (w 0x16ec2b98a5b871e 0x297e220846c94bb 0xeba530c4310779 0x10043344a6380f2) (w 0xcaa532c4ff0a3e 0x110450e4a678616 0x93c5044a1d8c36 0x29a6058800a9413)) (q (w 0xd2a535c4030a3d 0x1e40894a6d8076 0xb24184832a94df 0x29ce21283b094e3) (w 0x69253ac19b0529 0x168432c4a778052 0x28ee0f48a3a94f3 0x297a53dc5bb0cf5)))))) (q (q (q (q (q (w 0x126c43e4a7d86a6 0x18bc504487d8882 0x2a06078870a94ff 0x267e1798793133d) (w 0x2a0e31385bb0ab9 0x2a1622080ef08d9 0x1242536c15b14d9 0x2a2607b8a8789e2)) (q (w 0x2a1a501c7d91405 0x18e433d4a8786e2 0x2a3638b85b69517 0xcb2547c2430e7d) (w 0x741a64a91861a 0xf841f288509527 0x2a5e38e85b6952b 0x16ae04585ab03fd))) (q (q (w 0x1b3a533c2c914cd 0x156254cc221044a 0x1c7a54dc5bf0336 0x209400e80130032) (w 0x12643018556953b 0x2a7e2b9838f0b76 0xa14550c5fd0cf5 0x16ec5418a9f0aae)) (q (w 0x124a142c38f0c56 0x1252541c62f133a 0x2a7e3178391020e 0x1edc216835d0775) (w 0x123c24a850f009e 0xe44220862710b2 0x2a9622084989547 0x2212553c1830349)))) (q (q (q (w 0x10dc2294aa994a6 0x48e1f381229557 0x28ba1f3c6490cc9 0x2ab630d82f101de) (w 0x28b2142c5730509 0x1242516c49b0882 0x10b43db4aaf86e2 0x135c37e4ab18852)) (q (w 0x140c4234ab38996 0x27ec5208694956b 0xd4c1d64ab7941e 0x2aee00c8a6c9573) (w 0x2af626c82d90cb9 0x2afe27f84f50de1 0x2b0627f84f50de9 0x281a21bc43713e5))) (q (q (w 0x14724f9c841003a 0x12742344a07898a 0x4fc0884ac38882 0x2b1e208867a958b) (w 0x782564c4230a41 0x9c2118c2390462 0x1262565c15f02b6 0x2b3e07b8acd86e2)) (q (w 0x2b4607780f1003d 0x2a4e1c483911525 0x21b2569c0e90699 0x3a45684ad58882) (w 0x2b5e074846a95a3 0xeea4b2c96504e5 0x11241a74ad9809e 0x2b7631d866895b7))))) (q (q (q (q (w 0x2b7e077895904e5 0x147a539c07514e5 0x2b8620e83ab080a 0x290a548c2231521) (w 0x28943f24a4386ea 0x2916522851e95c7 0x1c42572c04b0705 0x2b9e2d083590dce)) (q (w 0x6f2515ca2b0455 0xff42a44ae980c6 0x29165228aeb8802 0xd141a183ab0fc1) (w 0x2ac01780a895db 0x2bc6113832e95df 0xa32579c5010a3d 0x143c2474af5831a))) (q (q (w 0x29763138a5c95ef 0x2862ab80a10ab1 0xb4c32d461d8c3a 0x103c246839a95f3) (w 0xaec328448d80ba 0x109428f46738ce6 0x2ac017809095f7 0x3dc1454afd8152)) (q (w 0x2c06207839e95ff 0x2662581c60d08d5 0x13c423b4b05871e 0x271602889c4960f) (w 0x11aa4e0c6191381 0x140c4f34b098c2e 0x2c362bc86369617 0x2c3e249840f0739)))) (q (q (q (w 0x2c463d085610f4d 0xef2589c3710aad 0x17dc29c4b158836 0x110c2364b178bd6) (w 0x60c4d488489633 0x26dc18380f70516 0x26a61bb85611096 0x2c6e2d3817b0a69)) (q (w 0x14d258ec41b0155 0x14944924b1f8a4a 0x86410b4b218ad6 0x2c8e07884b2842f) (w 0x2522592c4410929 0x16c0cf4b27833a 0x15ac29280a09653 0x37422a4b2b8c3e))) (q (q (w 0x3ec080869c965b 0x2cbe37a83c90fea 0x1192598c0550211 0x127c31b4b338882) (w 0x3ac2594b358afe 0x23de17788f6966f 0x2c9249ec2f71279 0x13cc28e4b39820e)) (q (w 0x28ec1974b3b8992 0x37422b4a3b85ae 0x114a59ec343068e 0xd0c1a387fb09a2) (w 0x186413b4b3f8d12 0x2d0e29286089683 0x18ec2f44b458c16 0x119401c8468968f))))))) (q (q (q (q (q (q (w 0x1cc25a5c60d1693 0x18c03a81c1047a 0x2d3e2688a24969b 0x9bc139825314d9) (w 0x2d4e06a810c96a3 0x3bc1788b5108d9 0x35c269845896a3 0x2d5e30b846896ab)) (q (w 0x2d66076836308cd 0x233a5adc38b0aad 0x296a5aec347068a 0x4c1a04b5f8c56) (w 0x159c1d64b61803a 0x2d961a1834516c7 0x2d925b3c1f90301 0x18644b24b6580f2))) (q (q (w 0x184c275866496d3 0x2db635c816896d7 0x12525b7c14b0155 0x124a5b8c493081e) (w 0x11aa5b9c621093a 0xcb25bac46907e6 0x16bc2a44b778452 0x123c02e849296f3)) (q (w 0x1884220849d16f7 0x18c12081bc96fb 0x2e061b7853896ff 0x14ca5c1c05b0929) (w 0x185c45d4b8586c2 0x126c30988809177 0x10a41e148818882 0x1f9459e87b4970f)))) (q (q (q (w 0x11a25c4c6130c2a 0x645b04b8b888a 0x149429c4b618fe6 0xd0c1a283ac971b) (w 0x2e461b083b8971f 0x2e4e1a48347168d 0x2e56315838f0ab9 0x2d125cbc44716f5)) (q (w 0xb4c12f4b458c3e 0x2e6e5b287e09733 0x2e762be857b0f3a 0x28ae3f8876d1455) (w 0xe24214857b1721 0x2e8622088ba973f 0x2cca5d1c39d091d 0xc1c14a4b3386c2))) (q (q (w 0x2e9e2238492974b 0x14ca5d4c6030a65 0x17c4301853916ce 0xd1c1a288d08be3) (w 0x2eb631782949757 0x14525d7c1950521 0x18bc0924bb1879e 0x2ece2628664824b)) (q (w 0x9d21f7c3ef0bb5 0x62a5dac24f0c32 0x7dc0c04bb78d82 0x112c08c80c69773) (w 0x1fb42b0854c8233 0xd241a28183032a 0xcac1568a329777 0x243f8876d146a))))) (q (q (q (q (w 0xd1446887e8855b 0x193c4784a33868e 0xd9c53681e116c2 0x1dc429a853302e2) (w 0x2d8251ac6170fe6 0x169c2d281e111fe 0xe541cc85bf146a 0x149430b89cb0ab2)) (q (w 0x110431787f30ee2 0x1e7447fc1950aea 0x168c3464a3596ca 0x199c5ce8b618bb6) (w 0x624362871d0b72 0x9042d7820d0836 0x1cc42a4854d15da 0x1fb42b08b8f00ea))) (q (q (w 0x1f845b2879d146a 0x141e383450936 0x28cc19286310692 0xa640ba8bb4878f) (w 0x6a40398730946b 0xab42ed82250466 0x14cc2f481e1076e 0x19942fe86390c92)) (q (w 0x1fcc3b88b9d0b46 0x58c57184c50692 0x1fec17d827702f6 0x1e745b287e1169e) (w 0x32406b874b146a 0x93c1a3834308ae 0x1f9459e87b50c32 0x15240c285af078e)))) (q (q (q (w 0x28d43ce85630a9a 0x2cf43da8349068a 0x1f941a184570192 0x9da156c347078e) (w 0x93c5c48ae385f6 0x192408b82c095db 0x5ec0bf81e10682 0x25644758aed04fa)) (q (w 0x2d3c0cd819d0ff6 0x1f842b6838f0ab6 0x149451a879d16ca 0x35c3a582ad0fda) (w 0x1ed412784570192 0x18bc1e387e5167a 0xd1c3f987711466 0x15845c742ad8686))) (q (q (w 0x23fc2be87ed169a 0xa745d58bbb0fd2 0xab43e58b650f3a 0x126c42a87e8878f) (w 0xf1e1a283c70fc2 0x1f2c1e38b3f0fc9 0x149452e42ad855a 0x23ae169832a878f)) (q (w 0x2b6a47fc0830775 0x18ac24884930732 0x5d412882709467 0x8b6116823495b7) (w 0x11ea11ac62d0519 0x18942ab4aed886a 0xfb425683c8967f 0x21f6315887c969b)))))) (q (q (q (q (q (w 0x157247ec62d11f9 0x6022aec5bb0c4a 0x8340c44b898076 0x1f8a5cec5490a9a) (w 0xbb41f34bbb8a4a 0x13444ae43e783c2 0xd401781b8977b 0xdc01881b8805f)) (q (w 0x1e2e3c58260977f 0x2bda599c6171665 0x197257bc627088e 0x3fc23c4bc185b6) (w 0x2eea5e2c4351787 0x7b432f4bbb8ade 0xe125e3c2db04be 0x55c5cc4bc987fa))) (q (q (w 0x13ec4264bcb82a6 0x188c30789cc909b 0x2f3e5e58764979b 0x1e525e8c4330bd1) (w 0x2f2c3c84bd38d02 0x214c23c4bcb8d0e 0x2f5e285831117ab 0x158c5ecca350ec1)) (q (w 0x41425986e097b7 0x2f76127877d020e 0x44406480f71799 0x199c03c829b0226) (w 0x13ec23c4bcd864a 0x1dd45e68bd897bf 0x147426284690942 0x2f3627d860f01de)))) (q (q (q (w 0x10cc5e689e70e81 0x1de427d879117be 0x26c44b8484d909a 0x1a1c3c8884d01ee) (w 0x2e4370484d89f6 0x3244a749b184e6 0x2f7e1bb854c979b 0x284251cc0791471)) (q (w 0x2f345ec8be181ee 0x1df44268bd297b3 0x1dd42bf8637093e 0xa6c311860f17b2) (w 0x2f4e3458768909b 0xd4c29b484d909a 0xecc195876897b3 0x27443c381510586))) (q (q (w 0x25c4183829b0c46 0x3245374be3909a 0x2f9e20d88f497cb 0x4be055812f014d) (w 0x4bc5f4c21f0659 0x1b84028805717ce 0x1d845bb872701ca 0x1d34138829102ea)) (q (w 0x183c1278be304e6 0x5444ed8795060e 0x25c43c3829b0c46 0xb641954057909a) (w 0xc1c0bd80570e82 0x2f8c13886870f22 0x25c414d860f049e 0x246c3b44057909a))))) (q (q (q (q (w 0x27440a8897100ae 0x9c43c38623109a 0xa6c127860f17c6 0x5640aa8bde80af) (w 0x28e42be8760825f 0x1d362af857b0eea 0x1ff630d80f10ff9 0x2b52426c1071111)) (q (w 0x25944d848898936 0x259626289dc9237 0x9c430a89d70f21 0xc6415987950ed2) (w 0xc7e14c824f063e 0x70c4b8c0630225 0x78430c827103e6 0x1de43a08175063e))) (q (q (w 0x1e1c0a880e901ca 0x9e44e880c90e9a 0x2da24d8c299049e 0x70c18f81e103e6) (w 0x3ac01887790e82 0x26c437087fd02e6 0xa444e882790326 0x1d34127878702a2)) (q (w 0xc40df431f8532 0x253c18f49b182e6 0x13c439431f8192 0x2e414489b10dc2) (w 0xa2618f82990e9a 0x9c41d9831b113d 0x93c3c3815102ea 0xa2418f85eb0532)))) (q (q (q (w 0x87c03181c28513 0x3243a6832f0226 0x9c416182890ed2 0xa64127831f0bd6) (w 0xa2607f8bd684e3 0x2d1a138c17504e1 0x18543bc8791086a 0xc7e0ac81570c36)) (q (w 0x11b2138c2711469 0x21ac3ba84c506c2 0x26e43bc87611472 0x291c17887910e82) (w 0x1e542fc827110e7 0x17ac13982c30c52 0x18b43c08bdb049e 0x1da24d8c0570f1a))) (q (q (w 0x1e544d889b98512 0x26c6317877d0c52 0x10c42ed85310779 0x18c3ba83710e4e) (w 0x69451c854d0452 0x5640a9815513e2 0x21cc3b449d78ec2 0xb0c138874d13ae)) (q (w 0x21ce02b878d17b6 0xc843ca850b17a9 0x13c423c49dd860e 0x2f744e84ad58cf6) (w 0x66c4d54b479362 0x85c4eb87689357 0x26c44f8821f0e9a 0x93c13a82710ec2))))))))) (q (q (q (q (q (q (q (q (w 0x18ec5e8887293af 0x291c3c886850f2a 0x55c139827513ae 0x27c410f824f042e) (w 0x26c4138876102b2 0x1e5421a8ad490e7 0x17b430d831f0ef2 0x93c10b821310e6)) (q (w 0x2d1c4d889d101ee 0x275e4ee828c90e7 0x275c0cd88730f01 0x26c44e880f7049e) (w 0x26ac3c04873968e 0x26c410b88730ac6 0x1d3402b878d049e 0x26aa439c2710ec2))) (q (q (w 0x1d34127862d042e 0x1c9c52c8774842f 0x27445e688729363 0x16bc598821c93af) (w 0x2e44f8854b043e 0x21cc0ac8155050e 0x1d8410b87810ac6 0x1e344eb862f04e2)) (q (w 0xc6c4dc428780ae 0x18a43ca82870516 0xa1e4eb862f0efa 0xd4c1b88a610e4d) (w 0x18c03989b98eea 0x69451c84570a9a 0x5640a98155086a 0x3a437049dd8ac6)))) (q (q (q (w 0x6644ee877901e2 0x275c317877d050e 0x21cc06482170f02 0x1d843a680570f1a) (w 0x253c14a421784e2 0xa243ca86290642 0x3c407486e10332 0x32414b8769049e)) (q (w 0x18c4dc4287842e 0x28e422b854d0452 0x1de421a89f1034a 0x54c0aa8563050e) (w 0x9c43b0874d02b2 0x85c06482970ed2 0x26aa143c0570f1a 0x1e04190c62d0b7e))) (q (q (w 0xa1e3a6828710e7 0x1dd44dcc38f1395 0x1d3419049d78ace 0xe0c37587168643) (w 0x15342a584070b72 0xc0aa86671472 0x1e342b181c902b2 0xe138876100ae)) (q (w 0x16bc393843116c1 0x152c10f82290eea 0x5640aa89f11472 0xc3c685630ed2) (w 0x1d8402b82970e9a 0xa1c190878104e2 0xc3c041c9842e 0x26c2143c3210007))))) (q (q (q (q (w 0x27c451c821f0452 0x9c43b0874d0b46 0xa1c34682970ed2 0x1e040e4878d17b6) (w 0x15c10b82970642 0x5640aa854b0b5e 0x724190878117b6 0x1de2143c0570f1a)) (q (w 0xd8425243219742 0x1c9c21883bd0782 0x1534114806306e2 0x54c0aa89f1034a) (w 0x1dd41c1c47102b2 0x1d843a68bdb1472 0x1da414381c904e2 0x15c3c68217052e))) (q (q (w 0x720e4c74d10e6 0x29b41af84491216 0x85e2d185350a66 0xa1e31d85030cd1) (w 0x16bc2de82170f22 0x29740ce85570f2a 0x18b43c389d7071e 0x1dd42b187810a4a)) (q (w 0x131449043c18ace 0x13ec33444a58a66 0x26c63ca88738c76 0x724ebc5af0b76) (w 0x169437081e10c9e 0x231c299817f02f6 0x17a421a877906c2 0x1e1c0a881570c72)))) (q (q (q (w 0x67430c81c902b2 0x14942ab838b0ab2 0x159c3ba862d0e9a 0x15c3c685630f02) (w 0x23424eec2710ec2 0xdc44ee86090866 0x149431689d70aae 0xf043be85630f02)) (q (w 0x1d3413887610c32 0x277612780570f1a 0x192421a8bb308a5 0xd4c1b081e10ef2) (w 0x168c29a853302f6 0x1df44ee879111ce 0x93c3c381510782 0x14943a686190392))) (q (q (w 0x159c3ba85630f02 0x15c3c682710ec2 0x16c30c891a8783 0xecc14b824f1376) (w 0x27760a881c90f0e 0xc7c523c683145d 0x7243c383b301ee 0x27764ee879502a2)) (q (w 0x1e5243fc87f08f1 0x10c42ed85bb0512 0x27743b483830f02 0x1dd44f8821f0e9a) (w 0x69403987271472 0x1d841e0815302aa 0x147252cc05704e2 0x1854473866912ca)))))) (q (q (q (q (q (w 0x1e1c0a8868d09f6 0x16ec3ca85af0392 0x1cc39384310bb6 0x87c0a98155034a) (w 0x1da41c1878113e2 0x1d841e08a390eea 0x259602b874d04e2 0x147c28e8ab30e81)) (q (w 0x18b40a58781148a 0x19b41838279067e 0x87c3c2876d02b2 0x1cc3938a3913e2) (w 0xf040a98155034a 0xecc14b82710ec2 0x1e540a881c90f0e 0x281c3324a6193be))) (q (q (w 0x18e431d831f0f22 0x277c3ca84fb14c2 0x54452c89650766 0x147a4b2c1c90f0e) (w 0x27f41b88531162a 0x29842ef831f119e 0x27744ef879509f6 0x1d343c381510766)) (q (w 0x28e43ba80630392 0xf040a98155034a 0xc7e4b282710ec2 0x277631d85a30f21) (w 0x10cc30489130d19 0xad43ca4a5982a2 0x17a423b863b09e2 0x275c2ab837114b2)))) (q (q (q (w 0x168c29281e10f22 0x1e0431686190b4e 0x259418f87690706 0x5643c3815102ae) (w 0x1dd40e4874d049e 0x1d841e080571472 0xf1c00142b584e2 0x28e43ba89dd0f2a)) (q (w 0xad43be82710ec2 0x41c48d40038782 0xc7e0f083191412 0x18bc12789fd03f2) (w 0x7243c383b3052e 0x13443bc438382a2 0x131416c8741143a 0x168c3c886590cb6))) (q (q (w 0xc30c83830ed2 0xf0451c87750b3a 0xad43be82710ec2 0x67410b868c8007) (w 0x149452e85bd1396 0x1e0210bc62f071e 0x176c2d782170a96 0x5643c381550862)) (q (w 0x5ec18f4217843e 0x85c14b83b313fa 0x93c3c381510c32 0xf040e4874d00ae) (w 0xad43be80030c5e 0x28e403987750e4e 0x54c0aa89f1034a 0xe1e082710ec2))))) (q (q (q (q (w 0x1b8202bc0730225 0x5460098019003a 0x22ea0e4c17b12e5 0x1de410bc4410936) (w 0x180c46342718eea 0xc7e2928a5a856b 0xdba1c1c6d9087d 0xb9456d43c187ea)) (q (w 0xe6a172c2a30c32 0x4ba48dc5590822 0xc5e749658ac2 0x14724ebcbd312e7) (w 0x14943c0854d08e6 0x131432c859d0a66 0x55430b836108da 0x542239c43302b2))) (q (q (w 0x27763c384e909c6 0x3240ac84730bd1 0x1d940a9815704c6 0x1de43ba874d0006) (w 0xd8430b846c93e3 0x1a142d789b094b3 0x158c3b0823f0bb6 0xd8429985250f02)) (q (w 0x10a432c859d0c2e 0x27c452c84c513ba 0x1da40ac85e90866 0x3543a080c912e6) (w 0x1d940a9815704c6 0x1e343ba874d0006 0xe6a4d8c77913ae 0x15640e085bd138a)))) (q (q (q (w 0x14940ca8bbb047e 0x15842b387810ec2 0xa2a4e2c3a10abe 0x18c02e81c10666) (w 0xd4c20883ad0736 0x2eec236855906e2 0x6541d086170a4a 0x15624f8c78d138a)) (q (w 0x27742928bbb0822 0x1e040ca856f13e2 0x271451c812f0ec2 0x17a421984711362) (w 0x3244b9876902b2 0x1e3413180d50e82 0x54c0ab877913ae 0x1292097c0030eca))) (q (q (w 0x1dd43a68a5906c2 0x17dc316878112ca 0x98c064812f0bd6 0x1de40a989d70f1a) (w 0xc3b285e90866 0x1292097c15702b2 0x185c1b08a590a4a 0x159c2b187750f02)) (q (w 0x11cc3ba44a58abe 0x98c06484a51472 0x17a4219829f0f1a 0x55c0ac80030eca) (w 0xa743b081530ef2 0x1d344b98769025e 0xa7e0648262825f 0x11ce4b986850ed1))))))) (q (q (q (q (q (q (w 0x177c07f84fd08f1 0x5dc0e1412f825e 0x18762dd861c894b 0x1d3631182a10c6d) (w 0x259600189810ec9 0x55c131412f825e 0x26c6001876502a6 0x17a24e2c4fb0a39)) (q (w 0x5640ab843b0c82 0x27c61f184de93af 0x29941fe85df119d 0xf8c38186cd14b7) (w 0x3544eb851f13e2 0x1e143b684fb1362 0xc3b28965025e 0x18b44d549d7938a))) (q (q (w 0x298620d851e9357 0x1e444eb867d0f29 0x15c430e412f825e 0xc5e587648c3b) (w 0x1d362c2874c93af 0x5424ebc9d717a5 0xec1b741518f0e 0x2ace4c087788f0f)) (q (w 0x2b56001876509d6 0x1e4251cc5671471 0x2eea56dc4730cfa 0x191c1b38151072a) (w 0x2b542d1866514be 0x2c5630b812f0efa 0x6ec12b80330dc1 0xe6424482910382)))) (q (q (q (w 0x18ac14e8bbb032a 0x8fc598c12f0efa 0x1e0456d8b150d1a 0x97c161855f0ac2) (w 0x1d044c087790192 0x28e43b0826301aa 0x54c0ab89d70f1a 0x1a325a3c0030eca)) (q (w 0x251a598c9d71662 0x15bc59849478b5e 0x28e43b0868d047e 0x176a598c9d70f1a) (w 0x18ec32c859d123e 0x1354264838296c3 0x101c2d7857d16c2 0x2cc43c0854d0a96))) (q (q (w 0x1a3431d823f0bd2 0x56400381550f22 0x26040ab87850eda 0xc3b28a390ec2) (w 0x1e343ca8b47025e 0x10ac2ed400793ae 0x152c32385af02a2 0xd9c120878116d6)) (q (w 0x1c9c2be8b150b46 0x184c52f835314e6 0x5640aa800715aa 0x1d04064825f0586) (w 0x54c0ab826301aa 0x28e43b089810ef2 0xc3b289d70f1a 0x2b6c5a3812f0efa))))) (q (q (q (q (w 0x5462398790800f 0x1c3ba849b1565 0xc3b2812f0efa 0x4bc138877c800f) (w 0x11a41ca89dc84e3 0x110400386171776 0x2d221c1c12f0efa 0x2d843708617098a)) (q (w 0xdc42d789991672 0x1e042b0854d0a96 0x1de422082710706 0x26c43a080c901ba) (w 0x1c0ac81551166 0x1e34097877d0c5e 0x18ec001876513ae 0x2b5444b41558f22))) (q (q (w 0x32406a874102aa 0x25943bc84411362 0x4bc3be80030eca 0x5562be823f000e) (w 0x11044b988990f21 0x259406a87790e82 0x1c097877d0192 0xc3b281550ed2)) (q (w 0x25943bc41559362 0x566097877d0882 0x3543a0889902a1 0x1e5400389b10192) (w 0xc3b2815902aa 0x1d820a8c9650ef2 0x275c3c681511472 0x1dd44b2832082a3)))) (q (q (q (w 0x55c13180c902a2 0x1c097877d02a6 0x2b0a001c0030eca 0x11045b940078c1a) (w 0x54624d8b32825f 0x2820a9c61b1509 0x186449e40a18c3e 0x55e3178b3882ab)) (q (w 0x2e7a0acc62f1099 0x16345a642718936 0xe0e24d8aa28643 0x2d42239c61b15bd) (w 0x189453d46e18c36 0x144c1ea85168e4f 0x145e26d8a948a27 0x1d063d6807f0ff1))) (q (q (w 0xf223b0c0b91319 0x28023b2c4c7099e 0x2aea3b4c00301a6 0x26fc588476d803a) (w 0x61c03381a48eeb 0x1a3e001868e8ef3 0x1df621e80fb08f5 0x16040dd478186ee)) (q (w 0x1e361bb85488f0b 0x6223c8c6290c11 0x3ec23c40438086 0x21361bb847a8f2b) (w 0x126244bc0f115a5 0x114a459c627088e 0x5aa49ec4db1282 0x140c4c1496583ca)))))) (q (q (q (q (q (w 0x19d4338860892e7 0x1c9426c873c8ce3 0x4c00e87288ceb 0x17ea392c7390032) (w 0xb5c32e45fb849e 0x13c02984909303 0x23fe1b188fe9307 0x263632085050cd1)) (q (w 0x26c607f850b10fd 0x141e07f850708f1 0x215a1c2c6ef0709 0x180c23646ef8492) (w 0xf8c28e49d78bde 0xc4d349dd8a3e 0x1e7e001879e934f 0x1a42471c00311c5))) (q (q (w 0xc34946918006 0x23b600188ec8d27 0x1a5234ec0030d39 0xc34d46958006) (w 0x1b3e00186ce8d37 0x1b2a368c0030da1 0xc34c46cb8006 0x1b1e00186c68d33)) (q (w 0x1fd20e7c003039d 0xc55447f58006 0x221600188849403 0xb8a51cc0031531) (w 0xc55b42e38006 0x29360018a4c94f7 0x29a2005c0030015 0xc5974a698006)))) (q (q (q (w 0xe001878a950b 0x1bea3c5c41d1109 0x64c0e04a9581ce 0x2a8e343881c9533) (w 0x27c4382c6d90e09 0xc7e2b6831e9553 0x51605880b30289 0xde42db86950e2d)) (q (w 0xde642488cf080e 0x89e37e82271109 0x1562559c53d0521 0x2ade29281950ade) (w 0x2aee40784250e79 0x176a09cc11d0271 0x1a82561c1f903e2 0x622350c07b0d22))) (q (q (w 0xf22569c6cb0d82 0x4142494ad58d3a 0x6ea56dc4490c5e 0x254256fc1c10066) (w 0xe74248495182ba 0x5f429b4b119466 0x940f2800282fb 0x43408982650202)) (q (w 0x2cbe07e8694962b 0xa644a64b318d96 0x65c1cc855a9667 0x13cc37a41978c56) (w 0x8242db4b3989f2 0x2d36450867a968f 0x2eba5a8c35515a9 0xa643fe4b618c5a))))) (q (q (q (q (w 0x2dce2858bc28ffb 0x14d25cfc23f0f55 0x16541e885330f0e 0x159c5cf47878b32) (w 0x2ade3168ab69743 0x2e125d7c4d108a9 0x16642ca86170ada 0x2f0e4b9884a970b)) (q (w 0x16642cb862d1001 0x15a42ac48018ade 0x156402f85569797 0x2e7a5e6c5990b2e) (w 0x185c2994b9f8ac6 0x2f3e2cc859506c2 0x6a41d881631341 0x1dc21285990b2a))) (q (q (w 0x28ba03bc3611016 0x206426884590192 0x14d41a98b8900ee 0x176419c883d0a66) (w 0x16540eb821f0d12 0x90c39287ab0b32 0x2e7c1e883db07ae 0x43a03bc68b1072)) (q (w 0x60c146433981ba 0x14dc1a9845887a3 0xf440d1816304ba 0xcec42084d110d6) (w 0x206441e86850bb2 0x186430b86110f86 0x2e7c03b85eb0be6 0x165410f868b1072)))) (q (q (q (w 0x2cd203bc7ab0666 0x1e1a1e8c6210c16 0x2e8a392c60b1136 0x26863108b7d0882) (w 0x2cd61468b29051d 0x93c5048b290519 0x2e7e2f585349653 0x166c220862f0c11)) (q (w 0x186c1278ba38b32 0x2f4e09f810c97a3 0x20ba03bc23f00ed 0x165c05080770ad6) (w 0x2f5603b882f0b32 0x11dc21a8b851031 0x1664316855697af 0x2f7645a87aa97b7))) (q (q (w 0xe125efc16317b1 0x15a441743858d3a 0xa541b8897c97c7 0x20f45b5875892fb) (w 0x58c5cf855897d7 0x1e40d381a90306 0x87c5d0823f0f56 0x20e42cc85950b2e)) (q (w 0x176403b882f17aa 0x2e865e78818973f 0x2f3e03b862d105d 0x91c2f988db12d1) (w 0x3dc504828f0f86 0x16545c2881915da 0x155c1b88b5f104a 0xcec5e785990b2e)))))))) (q (q (q (q (q (q (q (w 0x17645cf880b0666 0x14ca03bc077105e 0x75c199c5351712 0x28219dc5990b2a) (w 0x206246dc5990b2e 0x10cc21a86090c36 0x2f6a5c2c5990b36 0x16545ec4b9f8b2e)) (q (w 0x202c2b388b4979f 0xc1c1964bd5871e 0x87c46f884097b3 0xe6a5edc0770fb2) (w 0xf5c23884fd17ae 0xf5e3128bcd06e2 0x60c1eb8bd51049 0x2e7c5ed86250ab2))) (q (q (w 0x16642cb88db1072 0xf5e2b487ab043e 0x236e2cc859511f1 0x1f621ebc80107ad) (w 0x1f64188807717d2 0xb4c5f548f980ee 0x16542cd82c305a2 0x1dc48887d8973f)) (q (w 0x2f3606e84589223 0x14cc3328353098a 0x2e7c41e88190c22 0x166c48882c305a6) (w 0x1dc3ec85990b2a 0x2e7e127828c9223 0x1f0c5eac61911b5 0x37448149119222)))) (q (q (q (w 0xb1416786d097af 0x2fa6429884897b7 0x23525f5c6330675 0xa6c5f54bed89a2) (w 0x1c96392882497d7 0x14d25f7c31113c9 0x13c43264bf18c2e 0x2fce1b283bc8c9b)) (q (w 0xcea5fac2d71109 0xa525fbc5f3049e 0x2fdc5fcc30701ee 0x87c03c832d0222) (w 0x1eac47c88410c52 0x244603b87d91222 0x1dc3ec821f17b1 0x202c4bf8ba097ef))) (q (q (w 0x2fdc33d84f11743 0x19f441e859b0c52 0x23e442089110b2e 0x2fde2bd880a9223) (w 0x1962488c5d91221 0x6a25fdc63d099a 0x2240524bfd80f2 0x2bfe1838afe814b)) (q (w 0x2ffe0cf805f02ad 0x6aa5c1c05f1705 0x24442cc8595035e 0x2f74600c6170357) (w 0x20bc10f880b0ac2 0x300e488818307ae 0x20f25ffc49b17fd 0x13f433e85d91742))))) (q (q (q (q (w 0x20941d088f91082 0xf5c4888c0317fe 0xe7247ccc0103b6 0x6bc4a14ba180be) (w 0x2ffe06e89e89287 0x60c10f81af17b9 0x20bc40585611222 0x58c12f41af87ae)) (q (w 0x19745de85e1179e 0x1f0c41e84d105a6 0x6bc3c386190c22 0x1dc3ec88f91032) (w 0x15341bf8904835f 0xfac2ee863d0d1e 0x197432f802b01a2 0x162c1698987177a))) (q (q (w 0x20bc48881830fe6 0x1f640d783a107ae 0x23e440c84d100ee 0x186446e87aa86ff) (w 0x87c2cc859517aa 0xcea46ec9110306 0xdfc41e86110356 0x6bc2bd88dd0f86)) (q (w 0x20f41698bbc86ff 0x250c3e1861106a6 0x158c3d58bd50356 0x16540d7857b06fe) (w 0x20641eb882f1222 0x6be03b87d911f2 0x20e21bfc25d065d 0x6ae0d581af0c16)))) (q (q (q (w 0x1f643438bed1079 0x1de03b81af1072 0x11c42ec88930e49 0xa6c1278609089a) (w 0x113c03b87c30c1e 0x542cc83db0b36 0x6ac311819f00b6 0x20e41eb891103b6)) (q (w 0x159445a4077835e 0x60c10f88671016 0x20642ec882f0c46 0x20e41eb891100ee) (w 0x2fac0d587ab035e 0x6ac0d788390bb2 0x6ae31d865a80ef 0x6be14d82a10675))) (q (q (w 0x1b0a19dc2d3127d 0x13ec53043d78d36 0x165c44d88250bb6 0x176642080770b2a) (w 0x17643c383b70bb5 0x16642ca8597124a 0x188c31b868100ee 0x18cc0d743b78c16)) (q (w 0x13244d341af876e 0x21242f1878c876f 0x6be2bc81ae8bb3 0x912319c0590739) (w 0x2f9c2ed4725860e 0x1e1e2ca859700ee 0x1e3603c8371075d 0x2102449c4fb1351)))))) (q (q (q (q (q (w 0x1e1e3ec86850f0e 0x33416582db11c5 0x694131825f0042 0x162c0eb81630302) (w 0x75e3e187ab0fe6 0x59c45ac0cd15a9 0x21ac12f82610992 0xdec0a5833f0586)) (q (w 0xeb439c8421083a 0x14ec1a98a730762 0x2cd412385f303ae 0x76c44988250c5e) (w 0x1fcc2cc85950b16 0x1f0c3d5807900ee 0x6bc41c87250a7e 0x237630b8ba28e73))) (q (q (w 0x237440c84d11659 0x115246ec2470bce 0x3741aa835711da 0x14ec30b881909a2) (w 0xd4c41288dd03ae 0xec41bd837706ea 0x16642ca858b14c6 0x1f0c3d580790fe6)) (q (w 0x13244d3866883af 0x19a246ec63b0a32 0x1c4434c8abf0b66 0x237432c85a10e1a) (w 0x1fcc2c582cb05b6 0x23c408e48dd8c76 0x209430b81370c5e 0x44c54288190192)))) (q (q (q (w 0x146426484d1111a 0x107446e886b098a 0xcf419b81d70842 0xf6c0ef859b0e72) (w 0x1e43f985990b16 0x1f0c4c887590f56 0x1a144208689107a 0x97a0ebc57d0abe)) (q (w 0x75c5f141df8492 0x20920ebc7d90f0e 0xa5c59488930c5e 0x6bc41c81db0e4a) (w 0x1f6434288410a7e 0x1e1c2be81d717c6 0x75e3ec8689107a 0x76e27f85b10cd1))) (q (q (w 0x75e3c381d717ed 0x209425386db1629 0x19ec2f585f90c4e 0xcbc1958307040a) (w 0x162c2cb859b05a6 0xcde0d783a10fe6 0xcdc3e1861b11b5 0x1a3428f84f1098a)) (q (w 0x134440c83250ca6 0x29a219ec1af0a42 0x1b6e1bd83db8056 0x298c08881130762) (w 0xcdc19e87ab00f2 0x131426884d91032 0x106c28f852109e2 0x1fcc2ca85970bb6))))) (q (q (q (q (w 0xc94329868d00ee 0x6bc41c81d70ac2 0x162c1848b30866f 0x1ba41ad433d8fe6) (w 0x2c419e47398d3a 0x89444681110226 0x8142be87ab00f2 0x75c169832f0656)) (q (w 0x134426c86da867b 0x1fcc2908a630762 0x1e40d788390ac2 0x13445e888188db7) (w 0x1c4c53c47878f86 0x88444286d10c7a 0x13c433d8307065a 0x1e1c28e8a3b147a))) (q (q (w 0x162c2cb859b0c4e 0x2e14424458b8fe6 0x2094314824f09fa 0x1b6c210841d0b16) (w 0x1eac03c81110226 0xcdc19e87c30afa 0x75c19286530d1a 0x106c3c64337835e)) (q (w 0x16542cb85db167e 0x20e42b380770b32 0x20043d58569035e 0xc943468337105e) (w 0xcde0d781d70ca6 0x1c3219ec4cd1555 0xc1c475458b8d32 0x287433d87c30b33)))) (q (q (q (w 0x1b6e2cb859b0c4e 0x20923c3c57b0bb5 0x20643ac86db1256 0x131426884d909e2) (w 0x1b6e40585210a3e 0x165c36d841b0f0d 0x1a3440580770b2a 0xcdc0d78653064a)) (q (w 0xfa4290407783ae 0x24fa0d7c4210762 0x147426286650586 0x16542cd86110a06) (w 0x20f40eb867d1082 0x184c50d407780ee 0x1a434986d483af 0x1b2a19bc22b00e2))) (q (q (w 0x1e41d8459594f6 0xc7e315831e8763 0x165e07d81010d39 0x166e31f82cb0cb5) (w 0xcaa36dc4cf0a41 0xc2c3674759860e 0x10d449e4787861e 0x1eae07689928f1b)) (q (w 0x22123e1c5dd0a95 0x135456447d98802 0x82c107854a8fe7 0x202e10188849003) (w 0x231a40cc41b0775 0x131429048258af6 0x20e63088534905f 0x165c34e838108f5))))))) (q (q (q (q (q (q (w 0x21062038adc907b 0x6940d482030315 0x11ec02581a48317 0x19a2025c10100ce) (w 0x196a449c6650c72 0x17d42ad48db8c7e 0x23e627e8bc491bb 0x24460d28965034d)) (q (w 0x1f5a49ec2890f61 0x26462c6859315f2 0x1b724c9c2d104c9 0x17a20e7c2e1039e) (w 0x277c42342e18a86 0x1b760ce855a8a87 0xc6418d815d03c1 0x26a603b828f0522))) (q (q (w 0x6a250dc02314ed 0x992530c0230052 0x282a53bc165059e 0x19041e44a0b8c86) (w 0x2aae337866d080e 0x19b2564c1e90351 0x2cfa321c6430556 0x2c562b485bb0a4a)) (q (w 0x1bd2594c6290529 0x14da596c4db099a 0x77a598c5a30af6 0xc3436541df8596) (w 0xb541974b3f8612 0xfa43474b85844a 0x1962347c45508ae 0x19f43e34ba38bc2)))) (q (q (q (w 0x2ee25e7c7c9178b 0x6142a74035806a 0x14942dd8bca9773 0x15a42994bcb8c4a) (w 0x2f565e587be97a3 0x16b40c04bdd8f92 0x2f8e0c18bca8b5b 0x18445e8c52517a1)) (q (w 0x7825f5c7bf10e2 0x1dc39941e180ee 0xbb603b82ec8e67 0xeca4acc07712b1) (w 0x1dc17a43b380ee 0x228603b88a085eb 0x276a473c07711cd 0x1dc3f349db80ee))) (q (q (w 0x4e03b80128fcf 0x7200cc0770031 0x1dc239401d80ee 0x8c603b823088e7) (w 0x8b2549c0771525 0x1dc1f3422d80ee 0x1db603b876c87cf 0x25425a6c0771699)) (q (w 0x286441d407780ee 0x1e5c5e5878292a3 0x4c391478382ba 0xb7e34c82de97ef) (w 0x1c82600c01d0e15 0x300e009801d0032 0x2fda602c18d0765 0x14d25fbc01d0032))))) (q (q (q (q (w 0x30260b88c078b4e 0x15f40dd4c0b8afa 0x5c42d38536981b 0xb0c3b74c0f8afa) (w 0x4c00e86fa8edf 0xf6044803c9823 0x97a609c2d30cbd 0x15bc5c64c158bc2)) (q (w 0x4c00c8c00971b 0xb1416786ce9803 0x306616c8744982f 0x9d260dcc150cb9) (w 0x2cca60ec15f02b6 0xb241954b3382ea 0x30860648902983f 0x44257ac8a115e9))) (q (q (w 0x8dc0f04c2380ca 0x3fc5a94c25845e 0x2cce30c8b32984f 0x2062614cbbb1069) (w 0x2066089851f00c6 0x4c00e8019003d 0x57c0ae88a69857 0x304600c8c10914f)) (q (w 0x30a218cc31903c1 0x1f8a614c37106ee 0x8d2616cb610c0a 0x292c3c94235832a) (w 0xc6c18c4c2f82b6 0x30c62be81c08633 0x1a725a8c35716a1 0x2412619c0cf01b6)))) (q (q (q (w 0x7b412f49058686 0x19ac5a38328986b 0xca65118328986f 0x19ba616c5751859) (w 0x1b0437a4c39934e 0x9840f581689877 0x30fe1f183aa987b 0x60c0ca854b1059)) (q (w 0x240a620c5910b1e 0x246c2ad40b5816a 0xf5e1eb80429237 0x93c4b389a91399) (w 0xb7e0f782de9887 0x2282622c0b90211 0xc6444f4c4782da 0x312e2df85589893))) (q (q (w 0x31362d1857d0a69 0x2ce21f9c3f306dd 0x16bc2ac4c4f8d2a 0x2c4c1d64c518cd6) (w 0xe41e04b138b5e 0x1fe21e0c5390a6a 0x30bc3b54c538326 0x16941af8536985f)) (q (w 0x315e2928c4c98ab 0xca262cc5250c39 0x102c1cf4329861e 0x14da62dc3bf0786) (w 0x31762c1817706ca 0x27a262fc85d1089 0x268c1a64c61805a 0x23162c088c498c7)))))) (q (q (q (q (q (w 0x2cfa632c58b0b41 0x1a5459f4b6d96da 0x56c0ae81ba98cf 0x1f8c1da81c098d3) (w 0xdf456a47e3832a 0x1a243ed4c6b8702 0x98c167816898db 0x2a443674c6f84c2)) (q (w 0x31ce012826498e3 0x31ba63ac425075d 0x56c6264c778bca 0x31ee161826498f3) (w 0x4325a8c34316a1 0x27644ba4c7d81ae 0x16b429c49d9848e 0x14e22d6c6110a66))) (q (q (w 0x258263fc36502fe 0x171c2ac49618c22 0x18640ba8c569903 0x2cf4125868e98af) (w 0x78403b8c808d1f 0x18b455940778c4a 0x320651c88de9567 0x19925adc5bd16b5)) (q (w 0x1eb2641c64709ca 0x2a6c0f04c858d0e 0x32262fe8649190f 0x44258fc569163d) (w 0xc443374c8b80ce 0x171e2e389aa991b 0x2ede1868bb7167d 0xb0406284bf0899)))) (q (q (q (w 0x69a062c25511fa 0x143c45942c180d6 0x1ff612787fc897f 0x3132459c57b18a9) (w 0x58463c4c4d8c22 0x31e630c8c7e98ab 0x2d6a54dc62d1535 0xd1c4764b5b8ae6)) (q (w 0x141e21d850691db 0x26825a6c6291699 0x194c5f549a1893a 0xe161a2838497d7) (w 0x31aa3f1c5770fc5 0xd145554c6b868a 0x31563088c549557 0x239a555ca511555))) (q (q (w 0xe341de4c7f82ba 0x324603a8112991f 0x324e2fa86010529 0x253264ac5fd0cc9) (w 0x98a64bc8e702da 0x18c1de4c9982ce 0x35c3a14c9b8222 0x1ec42b18834993b)) (q (w 0x17dc302828e993f 0xa54183866e9943 0x156c44e86050b5e 0x233c23c837101ee) (w 0x11da651c4fb0c5a 0x16ec4e445418a82 0x27260ae81610f2e 0x6400e801306a1))))) (q (q (q (q (w 0x23461b888d0994b 0x2ccc0ba86630a6d 0x329e1fe86fc8cc7 0x147a654c0730e75) (w 0x92c1314cab874a 0x32be07d810c995b 0x11da658c1010219 0x1bb43788bc9095e)) (q (w 0x12bc08084788ddb 0x2032257c6f10dda 0x111444c46ed94de 0xdc2334bc981ce) (w 0x32d61b689891967 0x2a1465bc43b119d 0x32e6038841d074a 0x147a65dc2c51471))) (q (q (w 0x3b409d4cbd94b6 0x15b44634cbf8112 0x139c3db4cc18a4a 0x8440f04cc389c2) (w 0x331620e8a848423 0x13ac27084e71855 0x4345fc832a9857 0x44c10f8ae8998f)) (q (w 0x331a574c305065e 0x2622663c2d11316 0x25f2664c52502ee 0xc1c2d7889d0a7a) (w 0x328c2ef88530cd2 0x28a4bec62d09f6 0xb54367412d825a 0x15bc4be4ca3858e)))) (q (q (q (w 0x924130497d832a 0x333607387229997 0xcba667c0e70ff1 0x3346167826503ca) (w 0x17d42fe863918a1 0x6400e834a98a3 0x334e1b6836707ba 0x11da66ac2890fa1)) (q (w 0x2a3266bc345068e 0x11f443f87f5080e 0x2a3603481108feb 0x21fc20380450709) (w 0x33406c810b08fa 0xc3c1bc4cd989f6 0x2a1421d898d1146 0x147c4ee8379883a))) (q (q (w 0x335c52887490e9e 0xc1c5554cdb89f6 0x3dc2cb828f13ba 0x181c21988cf08f2) (w 0x129c66b8cdb1132 0x36406a80c908e2 0x245a555c4fb019a 0x14fc55583a119b2)) (q (w 0x13ec1bc4aab8c5a 0xa9c5558cd486f3 0x1a2448188f912fa 0x2aae1f083ac92fb) (w 0x2a32645c1011915 0x10ec37e4a8d8202 0x24d423c887f080e 0x1eca66ac4fb08fa)))))))))) (q (q (q (q (w 0x214a4bec97d0512 0x1fd443f8479041e 0x21fe344897c8feb 0x147a1bfc37f0351) (w 0x13ec52881af06f2 0x21fe343887e86f3 0xcbc195830b1471 0x3366456801c92fb)) (q (w 0x277402283fd1499 0x141c13d81110a3e 0x1ffc4b980ff10aa 0x194c33e8471107e) (w 0x336e48180d910fe 0x1f2266ec4e717ed 0x21fc66d8cdf8cfa 0x33762708cdc90ff))) (q (q (w 0x2922670c43b08f1 0x29264ee851f0d5a 0x2a5a671c0c908cd 0xc643994a978da2) (w 0x339e3088b1e99cb 0xd842bd8ba91175 0x11925d4c6130b46 0x33a630984e10886)) (q (w 0x33ae2fc86070519 0x3ca676c0c90225 0xf741a74cef8172 0x33c626b852087bb) (w 0x8841964cf38842 0x33de069859699eb 0xf2437e806d0d39 0x44c6578cb119f3)))) (w 0x147c4ee86ad01aa 0xcb189f6 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,2150098844208105591415719610859524),(3,1121517267924459668),(5,207993875794555023565875363844),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(23,6789194545579405975685),(26,98967322140813),(30,59243416400319521383055493),(33,1324083581899038729),(37,3837314625581896466439),(43,2751627281),(48,64987179143083960426365063),(59,631419546256495266526410383522),(77,13825794191),(80,1121527164670107874),(82,62870046285209169761992837),(90,5838888979),(98,5071206585475893846513996392792251),(140,8080475631340185878675),(145,3394565743465518546964),(146,999917878962200726),(147,9076897086833086128283),(150,467994533489602041545992814728),(151,1121518367436087446),(156,544759510679549845812714553484),(162,51681207427091),(168,120960709206217),(169,8117535783463230546077),(170,101167217877149),(171,972895731307823239),(172,968375086901174407),(180,1315075283132653572),(181,1315079681447600132),(190,1062977068563013765),(192,810742502202318980),(196,1324083581899038726),(197,88859885123832280323784710),(203,8560329705974398263431),(207,1035923583082487942),(213,69827377856572),(215,57179772624904),(228,1139538264241643693),(231,307041168638452088749129302044),(235,9335043411426850447508),(237,69827176489039),(239,68723436593188),(240,102266259734690),(259,51680335224854),(264,860289795288826018),(267,118211795820692),(275,144294679032498808326202026140991415001134),(278,869296994543542434),(280,106115355779234),(282,1040435979876712617),(290,8523849790),(294,1801471740275482642),(311,846777897163456660),(312,118211795869897),(316,1107989974287294614),(317,753751),(321,9298023808193998979227),(322,1148544913472413897),(323,8523849838),(324,8523538497),(325,104465954029718),(329,5704687638),(335,81917173448740),(342,14563614787),(346,1044952225699930276),(350,35738154770449),(351,67626274054214),(352,3837251556495415623687),(358,68725651234845),(367,269902967459890680502558244892),(368,4501505510174121058354),(369,307041168527758110209454997532),(370,106115422920873),(374,1139514621251829917),(378,869298643609600157),(383,8389320789),(384,1135012671898681500),(386,90713736257556),(396,106115691282594),(399,130857387614409),(400,15053034108739421585474),(404,572024227247915055),(409,73753182904654541010337960),(411,1480779323962796200058799742124041),(412,46732801130504),(413,69827377504309),(414,68725584339012),(416,80273342496835),(421,887298196832829572),(422,896305396087570564),(423,950348591616016516),(424,124804368744580),(428,1459208065542299652),(429,1459212463857246212),(439,954875284611965060),(444,2576123537488763601464736817938436),(447,31434469625427112065409032),(449,77078171553884201188122744),(450,30830486416546749686530052),(451,12027736550504854511622),(461,963883583378350214),(462,1035941177416278150),(463,1035945575865442438),(472,468418346611146793),(473,869298644079460514),(475,2576175538225075431371720677081132),(480,73753035303672658330419349),(483,140203236450505),(484,15053020595190753755202),(486,923326993851793540),(488,136903627710648),(489,932334193106534532),(491,163421989308510940700633776132),(492,986377388634980484),(493,207994783005536658841307095046),(494,65894242622850078675615876),(499,626471413061253001856599474333),(503,8781713156154913759408),(505,995412079304810628),(539,6107603012),(543,14757800630218742456338),(550,981902380739747986),(563,990910679573102740),(567,9261364524272049627284),(569,64382089111547529435299997),(575,1126004373065261210),(582,122608969900183),(584,999917878962077846),(587,73752444949314405024301189),(594,8560118009301033877637),(599,551275048751903001356574278560723528908866),(601,828761849185075333),(607,1148538315932745878),(643,745559),(644,14942340133497879494722),(649,17047478486),(651,68725181653069),(667,129757942939812),(670,1071984270166614182),(672,4095650118955552137298),(673,9298028307393566195836),(680,1099005867595505828),(681,9002984003701568995476),(686,1148545463832068262),(709,1643872141999194156),(714,32039670463549668084514857),(715,1842020080779714564),(716,105011749593141),(717,68726724976693),(720,200118431744044),(725,76471494859125663271723153),(726,76473118397796776538341508),(731,1648378493358686254),(732,1648386740299874350),(739,140203303690415),(741,1144045712428351662),(748,4058752127208505663561),(760,8560239617486827618436),(765,1098981675319500948),(782,140204444541154),(793,1035941177416278159),(794,8523849793),(801,69825297096763),(806,122604070322241),(808,1144052860663316666),(817,1139538262228377769),(824,9408938487307757568178),(825,138555311210687),(826,1134992877668769808),(833,1220630),(839,210474592314386612064247398404),(840,1751936540138848260),(841,1769950938648330244),(842,1787965337157812228),(843,75264192578164551486226524),(844,1751958533056086060),(845,1823994134176776196),(846,1842008532686258180),(847,7748447747163028619411),(848,178283314408939000453610389508),(850,3318031),(851,3350799),(853,3252501),(854,8523571229),(855,3318037),(857,3318043),(859,3219749),(860,3252517),(862,3350821),(863,3186983),(864,3252519),(866,3350823),(867,1769972931565568044),(868,1787960941393371154),(869,1783483730447679532),(870,14352044320389790793794),(871,1819512527466643500),(872,1842030525603495980),(875,14499618272979467206722),(876,14794766178158820032578),(877,5704908877),(878,9076843046387410583687),(880,544758000333963606812479692934),(882,3252549),(883,3318085),(885,3252551),(886,1117002666804060180),(887,46733271195701),(888,14942340130748496445506),(889,3318097),(890,14610298737421724516418),(891,3318109),(892,80273342496875),(893,756685010740740136),(894,262470492148165809933201719312),(895,900800198816596040),(896,954843394345042004),(898,12876304794493026664514),(899,864771401797632064),(901,1134987379439861884),(908,1143994578694602878),(911,963850593599782998),(912,1035908187637710950),(913,810728206269186100),(914,12818833533),(915,1148555359436914878),(916,657604719426961424),(921,1040435979876663446),(924,25390246427791075900964868),(928,74960817064825511073480744),(934,136905573990569),(940,12818325564),(944,9076770979995400183955),(946,15053020596840490975298),(948,1823994134915096582),(950,981897982156251301),(951,73752813807623138194727004),(953,1134992872366907445),(954,1035937876733272169),(956,468430988847120391),(958,5839044627),(960,56630687899667),(961,10939777126),(962,9187307307807158878372),(963,14905541226988472623148),(965,2150158271677700514482395692777516),(966,563017029469773901),(968,9408965511654300860594),(970,51682885648403),(975,2150098844208105591415721020260358),(981,990910679572783237),(987,1117012568181407864),(993,554003234286264358),(998,1044962122311188646),(1004,2251609936497483573855380341899308),(1009,69823804988457783964074153),(1011,9408668237791386419350),(1013,69823350874141),(1015,8486403092793753395252),(1017,8389238801),(1018,314467601055266502029913276420),(1020,1116972980930379896),(1022,117110136447109),(1024,468430992672546863),(1029,2150158270771006118241827769647143),(1036,7969898772232433025044),(1042,124259109773476),(1047,1810512),(1052,1139540463667921060),(1054,123616465476733269268643844),(1056,572025878461669447),(1060,463922444504809545),(1061,69827377741886),(1062,463918595878494230),(1063,6383316631413488566420),(1064,563009333223923780),(1065,69825297276990),(1066,712774),(1067,46733271146546),(1068,9408812373322977894601),(1069,3800358080444436389896),(1070,69827377684545),(1071,9076874549041592393878),(1072,66498963579883003948712076),(1073,4899127313),(1074,51682885394454),(1075,9187586561773334503608),(1076,9408839395470833500310),(1077,69827377725500),(1078,7969952822025367494789),(1079,32988906012701),(1080,130304208502836),(1081,69827377872983),(1082,8006697641899207491636),(1083,8006751685094735937600),(1084,13540387581146570522690),(1085,968378385838784662),(1086,1040449725718405270),(1087,139103724535895),(1088,1139528917520589001),(1089,8117540287063462060180),(1090,262470492037476332793191841836),(1091,1148549309102653602),(1092,968391031363379333),(1093,9002970478057333629075),(1094,3556835333),(1095,7933005284632488460420),(1096,1107986675349504063),(1097,626471413061253009550160543838),(1098,1148522370933604502),(1099,7859209291242790887558),(1100,9335025395928627650708),(1101,1121523864994226360),(1102,1071984270166769830),(1103,855785096015585430),(1104,140200551743650),(1105,8523571262),(1106,69521019982594984262156422),(1107,140200081907862),(1108,46733808001044),(1109,1144045712428294318),(1110,9224371956933029240979),(1111,968375086901149846),(1112,7416460413525734768776),(1113,13758963876),(1114,2150158270771006118239077111218180),(1115,69825901289545),(1116,7969952819276588228756),(1117,972894631594893460),(1118,8560262138234816569353),(1119,604181237950603217833564741682),(1120,1071984268421759057),(1121,4058752127208035762198),(1122,1121531561642492073),(1123,1044959372659728548),(1124,74357940935341590908985522),(1125,8560262144832491298952),(1126,45633759518740),(1127,69824827506758),(1128,13355376722),(1129,1144031964371345448),(1130,563000536660975669),(1131,274854729019115366590001463342),(1132,3556950035),(1133,68726724984891),(1134,9261310487124506099878),(1135,8523358256),(1136,562996688168656916),(1137,2150190453584585897409895756611588),(1138,262470492258846274375257702404),(1139,1139514621721690274),(1140,9002970490152766119957),(1141,68723839320117),(1142,32039670540121858879045636),(1143,1067421839351357493),(1144,9224480056518695886995),(1145,136901345706132),(1146,1040464),(1147,9002880403865561612461),(1148,712789),(1149,1121513967375269952),(1150,9224471042172615540923),(1151,65289853509024612403519621),(1152,9076897086833690337467),(1153,712724),(1154,32039854985043498058162180),(1155,17114652841),(1156,69827377856604),(1157,76473634987712128990462130),(1158,1099005867594391589),(1159,90713266470932),(1160,88255421988844984502124548),(1161,1148555905367113890),(1162,68723839246384),(1163,712712),(1164,5839069225),(1165,609136625549358436973267959942),(1166,1237000),(1167,1712220),(1168,130300517498972),(1169,563009333223923732),(1170,1121526065158439108),(1171,414377898519330836),(1172,127556503052325),(1173,712784),(1174,1826908),(1175,139650863194285),(1176,1144051206965936180),(1177,1040476),(1178,2751643665),(1179,68725651243059),(1180,74357940935341591244529842),(1181,468414498119122985),(1182,1144006670167842856),(1183,8523358268),(1184,563017029805252677),(1185,1062957276078612647),(1186,32947139699609123953328172),(1187,1062977067220328529),(1188,136904701427878),(1189,81919790981188),(1190,1098981675520925860),(1191,1237012),(1192,16912310364),(1193,139654687866944),(1194,77078097897519442973646995),(1195,14362534021),(1196,851279847053607069),(1197,68725651431484),(1198,563000536661000252),(1199,16711139452),(1200,139103792021668),(1201,382843355278901268),(1202,1315079681783144452),(1203,9002839869819446468756),(1204,46732801359908),(1205,136901815607460),(1206,9335178535359059820717),(1207,92368641007625),(1208,1122324),(1209,17047404639),(1210,69825297104947),(1211,5704687624),(1212,1135006070466060296),(1213,6308929565),(1214,14905541226988472598569),(1215,8389378133),(1216,563017029805154349),(1217,999917878961578119),(1218,134702926594214),(1219,563000534983155732),(1220,1044959372659425413),(1221,98410317651988),(1222,69826371084375),(1223,69824827408435),(1224,105561505751093),(1225,292763115253374996),(1226,3557007368),(1227,40135731519517),(1228,118761685827731),(1229,9003002018649834406089),(1230,1117010915222388856),(1231,869298644079460476),(1232,75264118773201901591314632),(1233,1107994922089595015),(1234,614092010897349642291787120760),(1235,314470321470415540720478142508),(1236,9076667380160198443158),(1237,130857454854319),(1238,752161617890566242),(1239,73753072152125359902728340),(1240,8523726935),(1241,136904701575352),(1242,1040435979876712623),(1243,463922444504735766),(1244,127008023060646),(1245,1148524020201046182),(1246,103366442524845),(1247,1035937873579024425),(1248,1017921280073302125),(1249,69827377684542),(1250,8523579479),(1251,1022418282630906004),(1252,127558852305022),(1253,127008023036070),(1254,628947897897755379608933548180),(1255,9298023808193663434908),(1256,1107986675551035542),(1257,1040435979876737174),(1258,74357940935336641697374386),(1259,1022438075987951764),(1260,9076626837864524267571),(1261,9408668239440653861014),(1262,770125),(1263,140200686035094),(1264,1099005867595505865),(1265,1108016365787996358),(1266,69827377872958),(1267,8389378077),(1268,382843355748802580),(1269,64079746868077093224218708),(1270,1946222597),(1271,753755),(1272,105181121517887267174752284),(1273,1144034165945630846),(1274,9335025395928627847325),(1275,8523571285),(1276,745557),(1277,696339),(1278,1098984424568430756),(1279,77078171589914098054824056),(1280,21103644601263457654040081686669410348),(1281,981897982156210240),(1282,62870636594536924620849285),(1283,1810526),(1284,1107991623957389462),(1285,8523595835),(1286,65543),(1287,335879),(1288,4899282966),(1289,9371914346387263750270),(1290,8389304400),(1291,16912310332),(1292,8389484636),(1293,468396903785209861),(1294,8117535783463566090397),(1295,68725651243067),(1296,9408965508355497582782),(1297,69827176046639),(1298,6174711875),(1299,69825296998447),(1300,1098981675319459988),(1301,20251647521559262446026768),(1302,1040453574143418569),(1303,1098984424568430740),(1304,9076798001594171465878),(1305,69823657410009289765077124),(1306,12148088980),(1307,1135025313731870844),(1308,14905446628855839596585),(1309,68725651284013),(1310,68725651284027),(1311,468430992672219143),(1312,5704589317),(1313,3837386691975651647561),(1314,57181517660239),(1315,1098984424568430614),(1316,119688342092276252969287709),(1317,139101174407332),(1318,20605184100368234123130393486312914948),(1319,8322048064),(1320,8523702366),(1321,69825297129531),(1322,139654956302400),(1323,8456732736),(1324,990909030104375444),(1325,69824827498575),(1326,1148544913740849353),(1327,9003002018100078477460),(1328,468400752277233669),(1329,468418346611163177),(1330,8523825231),(1331,69827377504315),(1332,207993875794555024665588318212),(1333,6308880399),(1334,108312969494662),(1335,4899282964),(1336,8389140539),(1337,57179504148497),(1338,9076838520244573429910),(1339,292763115857453076),(1340,13429792702690358820908),(1341,218258762907689),(1342,9003002018100078084165),(1343,968380035508904086),(1344,76170185763930494244798588),(1345,74961592143371466978656376),(1346,2150168177918503742550628840783876),(1347,972895727079120967),(1348,972895730300346391),(1349,9408947493956987895931),(1350,5839069191),(1351,1144020420103487504),(1352,4362461201),(1353,65894390187793823386845316),(1354,64381498707634834069553192),(1355,33551602663459632861003820),(1356,8560118009301033877639),(1357,127558852821167),(1358,981902380337037398),(1359,972895731106521223),(1360,9408947493957323702462),(1361,136903425753172),(1362,9076798001594171441302),(1363,752158315127275528),(1364,20605184100368234344513846969725632540),(1365,3837287601237500936200),(1366,117110941851805),(1367,999917878961684551),(1368,1117012568382709880),(1369,8781695141205238923414),(1370,139654889177183),(1371,15973802153),(1372,887266306096152584),(1373,1135017066924834897),(1374,68727664549917),(1375,14942434715137905098818),(1376,14610393321811133169730),(1377,1071984268623061157),(1378,6375858184),(1379,77078245480477032680317118),(1380,4021858607171692167176),(1381,1098981675520925859),(1382,9076798001593969721415),(1383,9076798001593969074199),(1384,959366236432547868),(1385,32038674249289998237229062),(1386,262470492037476332790507159556),(1387,73752444949314404689027219),(1388,65289669010057028514799751),(1389,122060287959187),(1390,69827377872990),(1391,8560118009301034123397),(1392,57179906842692),(1393,76473560916982665657426068),(1394,12027664488512367419431),(1395,4021732521227411881988),(1396,70123933284778682259775508),(1397,468430992672694351),(1398,47834460635158),(1399,7674638256168252850309),(1400,35738154803217),(1401,655439),(1402,631423775762653795970396266658),(1403,1148538315999994054),(1404,563017030878896181),(1405,6308831249),(1406,515044718053547161499015979150),(1407,101166210342935),(1408,1035950524204638342),(1409,9187451443338951557268),(1410,1040450275608436883),(1411,122601385640006),(1412,972894631594852500),(1413,8523849757),(1414,1121531563521802424),(1415,4990042280206309504225034221305990),(1416,4503229787095005882048728666259588),(1417,4990047236500343851761466708885512),(1418,17114652870),(1419,135805256892580),(1420,9003002020299101733012),(1421,1099005867595309229),(1422,6493974569610265034833),(1423,134156258173092),(1424,136905037242564),(1425,959367887847833733),(1426,9076770979996407218326),(1427,136904701427847),(1428,1148522370530853014),(1429,16712057063),(1430,119688268305299409180672066),(1431,1787965337493454852),(1432,139101711401124),(1433,12617949353),(1434,74357424264358696855126184),(1435,828761849185149061),(1436,14610298740171107565634),(1437,8389353559),(1438,5704802357),(1439,1783483730917580844),(1440,846776247694688404),(1441,9224480056519031406770),(1442,1126036811544150194),(1443,1648378493358686257),(1444,9003002018649834406021),(1445,9187469459386929922181),(1446,9408965508355497230498),(1447,8389304387),(1448,262470492295739760873408970758),(1449,3557007382),(1450,5704810525),(1451,990910679573217428),(1452,8117540287063193264261),(1453,1108012517094449353),(1454,8523538499),(1455,8781695141208057897161),(1456,1040432680939102358),(1457,4464440867097980248072),(1458,66525352976425),(1459,1067452079008948356),(1460,846777897163571333),(1461,9335178530960543547549),(1462,32038932580268223836233732),(1463,62871263855893024783581320),(1464,9076770979996205965462),(1465,8523538514),(1466,9002984002601856114836),(1467,35738288988177),(1468,1076417492459208774),(1469,9076798002144061571207),(1470,1121518367436087431),(1471,8560050449808729710601),(1472,604184865207686419244234604676),(1473,9076770979996205637767),(1474,35737148137501),(1475,8560262141533687939208),(1476,887308094182588581),(1477,9003002018649833898131),(1478,1099005315826131108),(1479,57179504140296),(1480,8560262144832692625606),(1481,69827377520690),(1482,8781695141207319584934),(1483,9076798003793396162695),(1484,562985691106394148),(1485,109959283499049),(1486,88859885128367218314510342),(1487,1107989974287294630),(1488,1035941177416278183),(1489,68726725247027),(1490,1107983376009314367),(1491,9076798003793396162710),(1492,1139529467276370068),(1493,712771),(1494,968378385436033174),(1495,68725181661204),(1496,139652943691981),(1497,9335178535360133562461),(1498,101167217803412),(1499,32040297648347323226710022),(1500,4058752127206894723113),(1501,15503769769),(1502,68725181546556),(1503,6789194545579406041221),(1504,563017029805056045),(1505,1144031961620127806),(1506,140199813152820),(1507,563000534513369133),(1508,1139529467276009619),(1509,17114652838),(1510,50583239688245),(1511,98964503232564),(1512,134156258173124),(1513,6375858196),(1514,1148516872166883380),(1515,5839167541),(1516,12818325552),(1517,15089914069593136472110),(1518,810739200848347188),(1519,129757941899301),(1520,10134036521),(1521,17114652711),(1522,9999818793),(1523,1712255),(1524,4685936917166730846270),(1525,1139518469944688692),(1526,68725181521973),(1527,69827377872961),(1528,1062977070576607396),(1529,8560226109437932273797),(1530,20771337592410081520240230993746149422),(1531,981897982156111924),(1532,1107983376008601623),(1533,68726725238869),(1534,468414496642506788),(1535,46733808074805),(1536,1135026966690889852),(1537,1035947774888738918),(1538,7121294492298605027490),(1539,1099005867595243684),(1540,1099005867595243689),(1541,134155586609321),(1542,828759099802173604),(1543,13154754729),(1544,981897982156013608),(1545,563009333223759925),(1546,67623992074276),(1547,14905446628856040955950),(1548,6198808639032118452264),(1549,563000534983155748),(1550,1098979476296196244),(1551,68723839320123),(1552,1220695),(1553,1476534279),(1554,102266461036706),(1555,5838905373),(1556,9371707167056549453895),(1557,1139532216055480348),(1558,1040440377923149974),(1559,99516742074432),(1560,828759099802173576),(1561,1842018981268070406),(1562,490925348289396781),(1563,906210496653136089734894305340),(1564,2576121063724932449364843182899244),(1565,10884056434532395089986),(1566,88253540411941717050294276),(1567,3837341644433029382212),(1568,92919940604008),(1569,76775866442592693989326996),(1570,117657878831238),(1571,9408699764637844152482),(1572,58337459986449486927118486),(1573,9076843046387410395302),(1574,139103388901540),(1575,262472003526792244403747471364),(1576,9261310487120478986302),(1577,9150346260715983110264),(1578,16979927203),(1579,139103724544169),(1580,17114800359),(1581,574473699433001609407595872390),(1582,129755862343813),(1583,9372062950879570616385),(1584,3136216737647807332357),(1585,74356280539201229489848452),(1586,4021867631414518071340),(1587,262463238002884740209226858500),(1588,1044936280432255139),(1589,262474421489161483201370275844),(1590,139104864895040),(1591,88253983147315782721110020),(1592,14905446628855839555601),(1593,270245116042616837),(1594,468414498118705160),(1595,88255237579957639766507524),(1596,1044959371854258309),(1597,103907405889556),(1598,5704491030),(1599,1139514621721690279),(1600,14905541226988472582185),(1601,9335151509363181977757),(1602,139099496185896),(1603,74357498236005666696560802),(1604,76473819464163364680597666),(1605,5838807047),(1606,69826371108929),(1607,70125372315538792245166215),(1608,4899110929),(1609,138001461330070),(1610,9335151509363719110844),(1611,626471411142615977805405823138),(1612,238718270792957957),(1613,8560226109437932765206),(1614,89620667342869),(1615,9371981909726180876393),(1616,124807321944214),(1617,14905446628856040898589),(1618,124809201172684),(1619,262470492148156800534856613904),(1620,1116971880478482441),(1621,51681946034185),(1622,29139474219027),(1623,5838635027),(1624,314468809722791166680752365597),(1625,8117540287062857785477),(1626,8560307184677793996933),(1627,69825095983174),(1628,2576128491365057503705546753589257),(1629,122105418783588687511167017),(1630,69825297309775),(1631,66498779238544706290983045),(1632,127007888842916),(1633,9335169515514951745656),(1634,2150168177918503756061427722895364),(1635,9076545717540927807508),(1636,1044962121438535813),(1637,32989308690452),(1638,64381941429492603098791988),(1639,74961259836229473207877752),(1640,35737685041172),(1641,119861063303365),(1642,2576128489249215935930863553159190),(1643,6308945987),(1644,75566055071188231870718099),(1645,1139537711398051893),(1646,9335047913926496256052),(1647,139100301541428),(1648,51683154124822),(1649,990910679573102613),(1650,8523265057948509159574),(1651,139104060498084),(1652,1139531116745236676),(1653,116011228922022),(1654,1220616),(1655,810733704968315012),(1656,5369339933),(1657,5167980573),(1658,35738289037353),(1659,15089828501747824517141),(1660,17614096561584327188257083266009473030)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2614020,get4 s2614020 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2614020 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x328a67bccf700ad 0x8a45bb832f1002 0x2bc267dc6f10dfa 0x2bc637e888505aa) (w 0x147c4ee86ad14b6 0x33d267ec4fb14a6 0x7ec57e4cf5861e 0x8cc0f04afd8152)) (q (w 0x2b2e565876699ff 0x27743568a5b0de1 0xcac11287870a3e 0x2a12680c4fb065e) (w 0xcb2681ccb913da 0x340c67e830f144e 0x1ab44ee851f14b6 0x11c433e87b111a6))) (q (q (w 0x225267ec7a90f3a 0x2aa244ac24701ee 0x1c1426f4d058a0e 0x335467b86fc8e0b) (w 0x147c52d8d030792 0x296e27d86ad13ba 0x27b266ac06f0b2d 0x1bc44649ed80de)) (q (w 0x340e528883e99ef 0xb5467a86ad1401 0x341e27d8d01197a 0xcb4185830f15e1) (w 0x1ab428f86fd0452 0x13ec65e4af189f6 0x342e27d89dc9a13 0x176a686c6890f35)))) (q (q (q (w 0x17c42324d0f8b5e 0x147c52d8d049a23 0x1f5c27d8cbd0a3a 0x194c3448a4f14ae) (w 0x16da527cd0d11f2 0x277252dc669041e 0x19ba527ca4f09fa 0x132c28e4b47968e)) (q (w 0x19f44084d1389e6 0x331440489dd1a0e 0x19f46818cfd13da 0x335c4ee851f1a26) (w 0x20d45228cfa998b 0x14cc68385230a4a 0x168c2bd8cfd1a06 0x33141d083610cfa))) (q (q (w 0x184c28f89dd19ae 0x326a662ca4f1a26 0x331223ac37108ea 0x19f449e4c9b89fa) (w 0x1bc0c5493d949e 0x4042cb8163148a 0x11f41b08b310bc6 0xff435f881108ee)) (q (w 0x1c0c3848cbd083a 0x23e432989f10e0a 0x340c66b89dd0a3e 0x27d42ff8b6a8d7f) (w 0x141c35f470385f6 0x326c49e867d0a3a 0x135c52646bf89fa 0x33f43a244d78996))))) (q (q (q (q (w 0x3424578493d949e 0x202440889f19a16 0x27c24fac7e10e9e 0x327c3f68755105a) (w 0x27d41b085330a4a 0x24f42b385630abe 0x19f435f8a4f0c26 0x1c0c43f493d8b46)) (q (w 0x18c42388775094e 0x3bc17e81808e07 0x17f44eb8b6b01da 0x1c0c1b08b310a66) (w 0x184c2d1893d09d6 0x19ba35fc6bf0abe 0x19f441f4703862a 0xeac013835a927b))) (q (q (w 0x33434e49f1875e 0xe9423e49f581b2 0x33cc59c8a4f8a3e 0xff42658a4c95e3) (w 0x147c28e89dd08fa 0x2ce42118cf0949b 0x1a8c578807b149a 0x8c06586950d26)) (q (w 0x160c1b083bc80f7 0xbe457a88e68847 0x1a8e314824f0532 0x141c42a837d1551) (w 0x147c28e89dd184e 0x23e43298cd71a06 0x1eca526c67d06fb 0x29365268af18d12)))) (q (q (q (w 0x341257ac67f0fa9 0x2bd441a8cbd184e 0x1fb428f851d13ba 0x194c526882d0f7e) (w 0x2a526c87f11f2 0x8c022807b087a 0x444086847908fa 0xa243e4407b99ae)) (q (w 0xdf6526867d06fa 0x44c44680cd06f1 0x277428f8cd71972 0x263418785b686f3) (w 0x32c438d8aa91146 0x20d46848379095e 0xdf441687bf0cfa 0x335c28f851d13ba))) (q (q (w 0x21fc47c8653149a 0xdf633f87d686f3 0x276a1bcc4fd06f1 0xa644e888a7192e) (w 0x194c03d80f70c52 0xde412d81a111f2 0x253223cc6130d7e 0xa64127828d188e)) (q (w 0x1e2462086a30c52 0xde435f861308f2 0x6340ba8c0c88f3 0xa6417588e7184a) (w 0xde45998653185e 0x31fc14544af8d7e 0xb0c1958307113e 0x1ec07b8b330532)))))) (q (q (q (q (q (w 0x194c23c84af1a06 0x96c35f81a111f2 0x160c463407b86f2 0x1ee27e807a86f3) (w 0x11e63ea85610f9d 0x15044c644af8d12 0x32c438245418876 0x13ec65e851d13ba)) (q (w 0x19f43ef84fb0a82 0x1f2c3eb87d50f66 0xe841b086630d12 0x1afc47c8653095e) (w 0x21fa257c07b0abe 0x1afc25785b798ae 0x198e06a8cc6895f 0x19fe41a85611021))) (q (q (w 0x27741d18cb71551 0x13ec684851d0a3e 0x1efc2b087b88747 0x2aa42a088068d47) (w 0x147428f89dd0746 0x13ec5288b5d1a12 0x1a8c33e867f0fd6 0x12bc03d88f90ca6)) (q (w 0x1f2406a89928747 0x32840d682948a83 0x1502453c6050bee 0x2ba22a0c1630512) (w 0x275c0c682c30192 0x1d7c27583e716d6 0x26362fe86130f92 0x275c33280c918f5)))) (q (q (q (w 0x26324e8c5fd0c26 0x14cc33e85410512 0xe8c1b08c0f1662 0x12bc03d855f0c26) (w 0xe8e35f8c550b46 0x239c612818d0375 0xa640ba8b3305d6 0x157c35f8c550746)) (q (w 0x1ee35f85b700f6 0xe8e0ad816106f1 0x24ea257cc730225 0x104c055454186ee) (w 0xf0c02983b88b6f 0x24ee168832a8d7f 0x4a4c6c0cd195d 0xeb2526c429085a))) (q (q (w 0xe0423e4ae98056 0x10f43ca4af58202 0x1e560db83c2887b 0x65414c862d173d) (w 0x5fc1b6853a973f 0x30963438c6c981b 0x30be11586990da5 0x205a620c3111089)) (q (w 0x254426284d102a2 0x2f8c0d24c479076 0x28a4404816300f2 0x287430d80ef0f52) (w 0x1f043ab8817173e 0xb0c16c84c509a2 0x20ec50b895115f2 0x208c2c9858d127a))))) (q (q (q (q (w 0x24f63eb882d107e 0x20ec57c89bd0f81 0x16345e5867d04fa 0xb0c3c488a10b26) (w 0x20fc49e83070656 0x202249ec7d7105a 0x241c18f87a90ace 0x75c40449078b76)) (q (w 0x205c34d84eb00d2 0x37406687571076 0x4445a98af90192 0x1fc42c9858d021a) (w 0x20fc342893c937b 0x285e62c883e927b 0x41c37c86830965 0x2e7e12780f7020a))) (q (q (w 0x285c41b89071279 0x241e411883f105a 0xdec066807907ad 0x15242a5810d0222) (w 0x1b8440487c10ac2 0x136440b87570936 0x20ec4a884c509a2 0x163c0e587d706fa)) (q (w 0x120407b87f10b22 0x41408386f90042 0x126c03c880886fb 0x37436188170086) (w 0x44408681cb137a 0xf5e5cf87c08087 0x16442c7854b0086 0x41408386f90042)))) (q (q (q (w 0x20fc483837d01ee 0x19f462340439046 0x241c02185611012 0x20ea021c823107e) (w 0x1d5c4a68abd05f2 0x18643eb815502f6 0x164c3c489df13b6 0x15844d6828a85f3)) (q (w 0x311c3eb8809063a 0x164c2c6883b15f2 0x1f0433e85910b1e 0x10c17cc83f05f2) (w 0x2542021c823120e 0x1eac2208899098a 0x32406e8757102e 0x3dc1eb810d16a6))) (q (q (w 0xbe408281070df2 0x10e48388230086 0x20fc0218681106d 0xbe606e8a6e8087) (w 0x164c57c86850fad 0xdf641f883b0b1a 0x228408880f71759 0x9dc3d4817b00f2)) (q (w 0x1f04127829901de 0x15842a5818306fa 0x1d5c62386171012 0x134426c82c3102e) (w 0x163441d89510cb6 0x16442c785930f12 0x20fc0218681106e 0x20fc33e89071046))))))) (q (q (q (q (q (q (w 0xdf62de89e28087 0x10c33385031a05 0xf5e46684548087 0x12d41ec8adb073d) (w 0x13bc029803107aa 0x22ec23283b90786 0x14dc0b086030ba6 0xd8466088c71166)) (q (w 0x14cc2d284ee8903 0x22ec23386030886 0x172c561459186c2 0x164e0e883cb085a) (w 0x2c840cf892f0529 0x95c05c81d10b4e 0xdc0798181002a 0x16441b086810902))) (q (q (w 0xdc5b344818c16 0x12042fb8b170a66 0x1206305859106c2 0x12dc0978b45073d) (w 0x119427783d5096a 0xd3422280b90176 0xee41e1808500a6 0x16441b085d30b4a)) (q (w 0x124a1d1c3a30c16 0x10b400e839f096a 0x2e41df83c30816 0x119407981b7002a) (w 0x17dc30181750c6e 0x317459089250a6e 0x182c2c883610746 0x18dc13584808747)))) (q (q (q (w 0x1a2c49285370bee 0xe8c305859106c2 0x1206305874c8747 0x16f424489a30735) (w 0x12262ac855b0522 0x16463e8807b0fa5 0x1b0e0888acf075d 0xf2407c80fd0d39)) (q (w 0x1d3614e889e8dc3 0x1fc60af81610c11 0x782466c05f0529 0x1ef2483c31914ea) (w 0x24f63dd892f91f2 0x1dfc03d88f90e01 0x253600d8011002e 0x268e20580190739))) (q (q (w 0x1d8451884b51525 0x41c082834a8ec3 0x444011810c935b 0x89416b832e8047) (w 0x28ec51e86ca937b 0x2c5402f8bca93b7 0x17cc3038b7480bf 0x24ac4ee8ca693bf)) (q (w 0x278e27e850710aa 0x23b250bc4c90791 0x116422a8041004e 0x1bf253ac10d0226) (w 0x28f45fa42238446 0x4140634abd92ba 0x7a5b3c44904ae 0x134426c870102a6))))) (q (q (q (q (w 0x23e43e94b9f898a 0x311e2b5853897c7 0x66c39982191565 0x1a0440f473383a2) (w 0x315619d881e9567 0x141621d85051091 0x58c2f088ef0a6d 0x2126169826504c2)) (q (w 0x23be0ae81610ab5 0x315e288850f17ed 0x31663de807b1279 0x1fc262ec5a319cd) (w 0x3172636c4410c26 0x31ee3c98c7382b6 0x5840ae80171235 0x30fe1f48c3e9237))) (q (q (w 0x2fc2322c64518d9 0xeaa5f8c16102b6 0x1912575caeb06ea 0x231c3bb46458c4e) (w 0x5840ad855f0ac2 0x18e431387f098db 0x18442d1853a8fe3 0x115263fc16102b6)) (q (w 0x3460688c978872 0x20960b0815b1049 0x256a64dc40b0739 0x329e06484550586) (w 0x1542658c5010a35 0x9da2a8c16102b6 0x54265bc76715a2 0x2b8c3b34cb9898a)))) (q (q (q (w 0x57c06480dd193a 0x2b942a44ae382b6 0x18543b34ae58a96 0xc0a571c0dd15c6) (w 0x74c565827501de 0x1d9c0ee815b02be 0xb4c16c8cb683a7 0x56c00b815f0586)) (q (w 0x13744ad88e083bb 0x23860648b4089bb 0x1a6a4adc62f0931 0x2c0a067c0cf01b6) (w 0x1e419c4acb893a 0x2d0630d84649607 0x131426c8ad108d9 0x93c3c84c9d8c36))) (q (q (w 0x32de25084648f23 0xf6e08883db0225 0x6e258cc61b1631 0x1a4a65ec2990326) (w 0x10442ed4693819a 0x331e0ba87c8998b 0x148266bc27b1055 0x1ec2673c42109aa)) (q (w 0x1274408882b1232 0xe541be4cf18942 0x33c43118b0c99f7 0x21143068cc71262) (w 0xb441824931903e 0x306a182c75f01aa 0xc14275884705a6 0x2114262816312a6)))))) (q (q (q (q (q (w 0x254e01d8cb2860b 0x266c2bf83610be1 0x1d7a4cdc9530c1a 0x110c22f89950272) (w 0x33b42344139888a 0x15e4688813908bf 0x7d40fb881100f2 0x254c0c0899b03aa)) (q (w 0x1ec412d860d060a 0x16942994139908a 0x21146788138860b 0x2c3627c847c8273) (w 0x110401d80371595 0x32ce2c488669597 0x20ac4088c2910a9 0x188c150889b1966))) (q (q (w 0x24c409c88450b0a 0x5dc38c4139903e 0x14940cb87b08b0b 0x20442af867f0ace) (w 0x24c42c287b09263 0x2eb22c2c8110ace 0x23c40ca81e10576 0x18ac0828a9b04ae)) (q (w 0x2064544810c9263 0x139c16e88469033 0x2e407387610ebe 0x9943178a9f0e32) (w 0x32424d84410f2e 0x1c641c888188ec3 0x58c3b087c901d2 0x3240a883610936)))) (q (q (q (w 0x1d8640f8217006e 0x1ec43b08a6f1021 0x2b6a40cc0c902ea 0x27cc0798999081e) (w 0x118c27384e109d6 0x27cc1cb81569513 0x39c27484e30e32 0x2a2442382dd0ebe)) (q (w 0x1ec2544c7c908c6 0x562614c0c914de 0x1c640accc29053a 0xb743ef875f01ce) (w 0x30a63e4803705a6 0x1b2c10085a307cd 0x1ec403881710d2a 0x1f7c6688a6f0226))) (q (q (w 0x1c64079803f02b2 0x185c3ff883f0f2e 0x30a442382490496 0x98c12380371512) (w 0x58c06487c904ca 0x5c414e89a882b3 0xb443ef8a6f0f62 0x56405c80e70ebe)) (q (w 0x18bc1318265048e 0x58c40f88190f92 0x56606487611022 0x125425a840f19a5) (w 0x206631584411466 0x182425b8cfb19a5 0x161431588190182 0x185c22087970cfe))))) (q (q (q (q (w 0x26b2519c52d0076 0x1104235803b0f2e 0x2a2640f861702b2 0x176c03c82410f61) (w 0x12441b88411075a 0x148428e841b09e2 0x1cfc26284e119a6 0x1a32614c35314e6)) (q (w 0x1242547c5db151e 0x2a3a659c411082a 0x146a663c73f0856 0x29a543c3ab150e) (w 0x86c58880911306 0x138c25a81d10466 0x2a3c659876d0b96 0x1cfc6148a870836))) (q (q (w 0x2dd4408863114e6 0x28cc262853106a6 0x206409c8761135e 0x11ac234803b1512) (w 0x207c30b81590882 0x2bc56a40918f2e 0x1c420e84210956 0xeac3b6871900d2)) (q (w 0xdc41ca8399075a 0x1ffc41f862b0932 0x256a10dc03b06a6 0xd4c119c3ad06e2) (w 0x207c22087611022 0x6242558c3a92b7 0x22ac2a7876d0402 0x9042ed85af0822)))) (q (q (q (w 0xeac20d841d0842 0x20fc317849906e2 0x1ec441a83530ffe 0x14c44ad807900d2) (w 0x86c1a98a730e7e 0x11043b0881106ce 0x97c3e4421b903e 0x256e304824704ce)) (q (w 0x19860b182c30cc2 0x10342ed8ac319fd 0x19243238cd3082a 0x11043cb86610cca) (w 0x1184298852d0c2e 0x19860488485103e 0x1a324c1c415198d 0x13643af81370296))) (q (q (w 0x260c3b684bd0a3a 0x18c442384f10e7e 0x4de1a98a730a62 0x260c3b684bb12b5) (w 0x121433081370586 0x58c539873f0436 0x204430b84410c62 0xd4c09c81590ec2)) (q (w 0x118429883670a5a 0x24c2048c091103e 0x16142b387b102e2 0x1e5c29680910cfe) (w 0x4e43b088110c2e 0x7e44984091903e 0x159c2928bd10f62 0x185c3cb867f0b0a)))))))) (q (q (q (q (q (q (q (w 0x28bc3ef41379022 0xb0c16e82d90f92 0x79c0d788848437 0x1e40d28bfd0406) (w 0x1a540348a0c88c3 0x108425ec6f5090b 0xfec3ff883f0a42 0x1f2413180cd01b2)) (q (w 0xfec23087b102ea 0x86c3af84e313e6 0x2e8c32f863d0c7e 0x16742d188470cb2) (w 0x20440b187ff107e 0x185c52f8137098a 0x4e43b0809102b2 0x11c088421b903e))) (q (q (w 0x1b145ce804780d2 0x152410685b90e3a 0x290c24c83710a9a 0x11040d0851d09e2) (w 0x8644554461898a 0x13c420d84990bb6 0x87c5d6851d0a42 0x58c0d28bfd0306)) (q (w 0x1e430284c50882 0x2f4441a84610f62 0x86c29985f70a46 0x185c0488a5f026e) (w 0x204440f813902b2 0x2b342a4421b8ec2 0x2a3c28e85af09e2 0x148c41a8521084a)))) (q (q (q (w 0xfc42998bd10bee 0x18c410d84e707ee 0x4dc26288110882 0x2440ac861714be) (w 0x24640f81390ec2 0x44401580b10e71 0x1e45378779075a 0x15f424c87b106e2)) (q (w 0x148428e842109e2 0x204422081630ffe 0x297c262855f0ec2 0x207c30b80910a5e) (w 0x1b0a09bc62f02b2 0x4dc41a415980f2 0x2f84048c0910ad2 0x284a09bc7611022))) (q (q (w 0x1ec40bb821b820a 0x4a048c091026e 0xc8a09bc4e909c6 0x186c56b4323853a) (w 0x7bc0f4832e88c3 0x222c0c9871889cf 0x16164b9851c8a5b 0x111431fca59098a)) (q (w 0xa342fc863e8cc3 0x2044330871900b6 0x240c48b80c900f2 0x1e5c0bd817f0632) (w 0x5d43d88297049e 0x16e40f80911056 0x1f3231fc4c504f5 0xa7445846618a4a))))) (q (q (q (q (w 0x8d406087188cff 0xa745dd831900ba 0x4ca11ac79702e2 0x28a099c0b9017e) (w 0x4cc38c804f00aa 0x7c40fb873f0296 0x8d43d88181126a 0x1f2407b8c270ebe)) (q (w 0x35416e826480ab 0xc6411f833e83e3 0x31ac42a46c5853a 0x1b140a5873f0fe6) (w 0x1e5c0c08055106a 0x211c0f8875f107e 0x1f24283816300f6 0x147c1fe86f480ab))) (q (q (w 0x25cc3f988550d2a 0x52c088873f00ca 0x20ac28387ff107e 0x4ec25c811c8d8b) (w 0x7dc362884f0266 0x1d7c07b805503aa 0x20ac03d884703e2 0x36406680c902c6)) (q (w 0x1564ab87c9129e 0x47660d83210cb5 0x5dc3d8804b0d3a 0x92c432847b080a) (w 0x1ffc12f85e10bce 0x20ac03d884702c6 0x15416187c901ee 0x8440f813900b6)))) (q (q (q (w 0x20f441a41338122 0x101408e8a9b0496 0x21944eb82f508f6 0x13143af85e10bce) (w 0x157c60d81f104be 0x8401d80370266 0x211c0b187ff0f2e 0x1f2407b882b00f6)) (q (w 0x24402d80550586 0x472099c81f0272 0x36423d883d080a 0x17842f3824b10ca) (w 0x20d408ec25f04ca 0x7d40998181046a 0x16c3e480550586 0x211c0b187ff01ee))) (q (q (w 0x207c048882b00f6 0x31ac41a40558272 0x10f44ee81950046 0xa2c07f850710aa) (w 0x20ac41f833512e6 0x27c37e405b853a 0x147c4ee814907fa 0x13f442a8111149e)) (q (w 0xcfc18380ff0a0e 0x1ffc41f823f00b6 0xbd202dc29d1056 0xa7402d81f51892) (w 0x1f240f8875f0f2e 0x58c415807b108e 0x694085811c80b7 0x241c2af8183106a)))))) (q (q (q (q (q (w 0x16742fc8533052a 0x185c4eb865b08da 0x131412385e10192 0x97c13283191712) (w 0xb0c0fa82e71836 0x7c43af87ff0f2e 0x58c03d88470f92 0x3fc49a411d8f62)) (q (w 0x4ea099c14b0e7e 0x7c43af81330c7e 0x4ce0b1807b108e 0x98c07f897310c9) (w 0xd408e81330192 0x58c3e4805b0f62 0x18fc23640359056 0x32462185f906c2))) (q (q (w 0x245c03c810d1022 0x1ec414b861b01fe 0x14b202dc0351056 0xc6444f828b0766) (w 0xa5c02d816d02e6 0x1e5c02a80350c36 0xd60488139103e 0x1a6a02ac44508c1)) (q (w 0xac410586cf016a 0x6a40d1806f065a 0x58c3ff883f0096 0xd845e8404b8bce) (w 0x185c64f85671022 0xac4195405b8342 0x168438686990592 0x207c03d8847107e)))) (q (q (q (w 0xd43ef80911056 0x11d423d411d8272 0x10c42bd80fb087a 0xb4c40886c906c2) (w 0x28f432e83b10d96 0x4741f683eb07ca 0x12c11482210e7e 0x20ac03d8847107e)) (q (w 0x178401a87df0122 0x4e42ce805b0bce 0xd43ef84e7103e 0x4042848864823b) (w 0xcac10286cf0d36 0x3641f684e7065e 0x92c12482651836 0x1ec40ba87c905a6))) (q (q (w 0x58c3ff883f023a 0x20ac40f807b108e 0x4e401a87df0122 0x1b2c05a86c8823b) (w 0x2c644f940b58442 0xd84099cb5b0b4a 0x18b4292881100b6 0x2d40258c9f0ace)) (q (w 0x186c07785fb0f62 0xb2416c87c90ebe 0x2be426282c305ae 0x178408e8ba30cb6) (w 0x207c03d8847107e 0xd43ef80911056 0x14c4099404b8272 0x16c31685251022))))) (q (q (q (q (w 0x16e3d88c9f0ace 0x17a45db854510a9 0x19c1968a590866 0x2ff40d481a31022) (w 0x1ec416b883f00b6 0xb643af80ef0bf6 0x2e643e4861b0586 0x131403d884702c6)) (q (w 0x1ec423804b0cb2 0x24441580350fbe 0x9ea02dc81f0272 0x1ec423805b0caa) (w 0x207c09c80911056 0x16e01a87df065e 0x211c197865704f5 0x207c02d882b00f6))) (q (q (w 0x4e404880350fbe 0x14741ff842680b7 0x1e44f140b58a42 0x20fc3d88229122e) (w 0x20ac01a87df0ffe 0x1f240ba805b0122 0x211c0b1804b1732 0xd43ef881f00f6)) (q (w 0xd609c80911056 0x4ea025c7691471 0xd6a02dc1350506 0x1494623409187c2) (w 0x138c234411d8c16 0x79c0f282648267 0xdc05d834c826b 0x4ee278897e8273)))) (q (q (q (w 0x18f432c89810b41 0x1344210841d0dea 0x2cfc19641f78e1e 0x13440fb8520846b) (w 0x145c29041f794f6 0xf54277428389a2 0x15fc5c842b18796 0x2a4c1c4801285cf)) (q (w 0x109e140889c866b 0x1f1a230c00d01e5 0xdec1d644758d0e 0x14261cc815688f7) (w 0x1942296c68b0f89 0x130609386090982 0x15164f2813f15b9 0x1822063c259018d))) (q (q (w 0x2e405d84930976 0x206406086088177 0x2ec234846b096e 0x149431586170882) (w 0x3063158cfa8177 0x334c12cc5a517a1 0x2ec0608bf70aff 0x1e640cb8cc90e46)) (q (w 0x1ee435185670a4a 0x17a630b855f0ece 0x17ee20d882f02a1 0x3242fd89710785) (w 0x157c2f48361042e 0xa540ea83228bd3 0x2a6c12b893116c2 0x199c3158767032a))))))) (q (q (q (q (q (q (w 0x185c0cb8cc90e46 0x332439181050a4a 0x159c3cc855f032e 0x126c35185250f72) (w 0x255403b43238bd2 0x1dc19187c880ef 0x65c66487231812 0x18ac29286170f32)) (q (w 0x126c3dc86a30ace 0x157c22087670bd2 0x3324498872280ef 0x185c2b48c09032e) (w 0x2b72191c7670a4a 0xd4c03c85031626 0x21c466085390f72 0x185c03b83330302))) (q (q (w 0x1e642b485250c56 0x22122f4c00f0646 0x6a450585fb944e 0x1e42818ae1035e) (w 0x334c0b187b90956 0x14cc58f835306c2 0x1ed42f481e30b4e 0x149430b80770f82)) (q (w 0xc8c3cc85690182 0x69448683ac8bd3 0x60c3dc837100f2 0x1f245ee8a5d162a) (w 0x19562b485250a7e 0x604262803708d9 0x1f1c2ce85a71212 0x185c5f58bd10a72)))) (q (q (q (w 0x1b162b485250a7e 0x1c3e1cc819d1395 0x1104362836d0e46 0xc8c3cc86550bd2) (w 0xe72191c0770c2e 0x26b22f4caf7172e 0xeb41b884910ece 0x195603c835300ee)) (q (w 0x152c36080470311 0x1774258830f0dea 0x19a4337851d13ba 0x10ac2ed85af0a06) (w 0x1f24539872d0482 0x1efc3e087b50cfa 0xfec0d083530646 0x1dc2be83610f72))) (q (q (w 0x1c40348694808f 0xde60bb83788963 0xe6a362c4c5123d 0x123a38ecb1500be) (w 0x1ce6310849d0882 0x19923b0c5a717a1 0x2d7c2ff87698b9a 0x140c64648198c06)) (q (w 0x213e46f8cde907b 0x31640a8827119b9 0x222e32984750f8a 0x20f2458c50312f5) (w 0x147c51382270802 0x1f043da8a5313ba 0x1f244fb884f0742 0x213e44587bb0cfa))))) (q (q (q (q (w 0x213a445c02b1209 0x2bc433e87c90a06 0x114c4458454909f 0x123c1b885489117) (w 0x2ec2483c4330bc6 0x294c61c490d8796 0x3062b480c0922f 0x146a498ca5b0cd9)) (q (w 0x28124aac4ff083a 0x15bc0cb495b8102 0x1a142e541978a4a 0xf6c53945cb8bb6) (w 0x260603a803f0f6a 0x1e624c1c6890f8d 0xe843518567032e 0x21c40238af0935f))) (q (q (w 0x21c634a8a48808f 0x228c2fd49e38a06 0xcb419581e71416 0xe1a2fdc5030622) (w 0xeb431d8add05c2 0x1a74069802b1552 0x30cc058843f049a 0x1b641e481130222)) (q (w 0x30c2126c6f50dd6 0x1e43cc8193053a 0x1f043da824d00c6 0x260a170ca0b007e) (w 0x90c28182e10992 0x1f0420e85fb0f66 0x277428e89af0f6a 0x23d42818afb0e5a)))) (q (q (q (w 0x41414842e188e2 0x1eea1c3c62f04ae 0x1d1c4c284d314be 0x5bc536814b0632) (w 0x2efc01781b9015a 0x1d9c1c387230102 0x13644c1402f898a 0x11140738a5882df)) (q (w 0x1fc1c684228373 0x10d4279888a8847 0x110424d8a9e887f 0x13dc44246d98f72) (w 0x260e0768ccc9117 0x13bc67784b5174d 0xe8c1e183f70062 0xd8436c89830d8a))) (q (q (w 0x18841d0821702a2 0xe8e2bc84750ca6 0x2df409780b90699 0x260c15843f78e72) (w 0x14742788b7d1342 0x13141d184750ca6 0x1d9c4d6812e8747 0x11ac1b6892d0e73)) (q (w 0x183422084c50746 0x1c32683f68747 0x11043b383a31696 0x14b43d984750c76) (w 0x2e0c4a443a38c62 0x193622086210732 0x19344c189e70e8d 0x193627883a308ea)))))) (q (q (q (q (q (w 0x324326894f025d 0x1ce61b687388c9b 0x2dc420785bd084d 0x11a439c84b517ee) (w 0x18dc3268b7508d6 0x183431083a30ae2 0xc8c3e243a38882 0x109e262892c8647)) (q (w 0x3372326c44116ae 0xa1a023c7c7008e 0x9042be85db0b5e 0x1cb402389090b3a) (w 0x1ee432a8a730f32 0x1f1403b836106da 0x1b1426283530746 0x2c242208b570c9a))) (q (q (w 0x2fc1ec40478882 0x110419a83630986 0x260c17086d8817f 0xe8e1d187c5008e) (w 0x492230c01508c1 0x11c064810d01ee 0x1ee40388870824b 0x279c3e380f9109e)) (q (w 0x44c020812509e2 0x1ed41d18747021a 0x11e02380c90f82 0x6545d0814b0b6d) (w 0x292424c802f0e8e 0x8f434a862f053a 0x10407c806300e2 0x44c3d9879901ee)))) (q (q (q (w 0x17ec4998a6f021a 0x1074396850305c2 0x23d420d8421084a 0x1ee422087c10f6a) (w 0x11c24e87c50936 0x1d1c0a5895a805f 0x904082872302de 0x17ec39687990f66)) (q (w 0x2bec508841b083a 0xb8447a893313ba 0x3dc3e087b50a06 0x5be0f3832c824b) (w 0x1f1424d81250f71 0x292092c047093a 0x50c391841b0126 0x18c28182e111ea))) (q (q (w 0x2c05980af0e8e 0x444034844f0f6a 0x1ee4431872d0046 0x11c24e87c50936) (w 0xc440a24093805e 0x24c0a587b30a06 0x113c3da87470016 0x1cb408880690046)) (q (w 0x126c3dc802f10c6 0x32c4f14093808e 0x8c08880690126 0x126c3dc87c10f6a) (w 0xeb2049c047005e 0x124048c3af0122 0x1ed456086e50d2a 0x6bc058844f0f82))))) (q (q (q (q (w 0x1dc01780930216 0x126c3dc849d0f8a 0x2ae452f40a5808e 0x1f1c34a86130092) (w 0x14744f38a49098a 0x126c3dc87c10f6a 0x11c24e87c500ee 0x2c406480d3014a)) (q (w 0x12601780930216 0x12407e83db0465 0xbc09280930216 0x1ee4220844f0f6a) (w 0x12743e280770936 0xd9c52f402f808e 0x24e30b8a5e8093 0x29608880fd0499))) (q (q (w 0x1ed43e085fb15e1 0x49647a89dd083a 0x2b405780890e45 0x2940a580630962) (w 0x279c26487470dea 0x24cc50581250f8e 0x17ec3d982430836 0x1f044ee88f5083a)) (q (w 0xb8457d872d0f6a 0x1dc01784f108e2 0x127424d87b90f8a 0xd7405f402f808e) (w 0x260c23484670bda 0x126c51886d9091e 0x189c22087670742 0x297a023c02f0f92)))) (q (q (q (w 0x1f22052c61706da 0x49601780bf8d0a 0x119a0d7c4b10221 0x1b6424d835d1306) (w 0x183465b42338f72 0x1d1c26c87c6849b 0x13143dc8233109e 0xb8601787c918ae)) (q (w 0xcb4197830d17e9 0x16941fc43a394e2 0x106c396808d19a6 0x13643a3851f15f6) (w 0x315c287851109e2 0xb84262802f0f92 0xb8601787c9178a 0xf6e3e3802f19bd))) (q (q (w 0x12745a583f7000d 0x16405343f78882 0x90424c842f011a 0x1e6407b80630e5a) (w 0x29bc08681131922 0x1f2431380c91306 0x13643a38233005e 0x131417083db0882)) (q (w 0x44456783ac811b 0x23402442338962 0x2bca024c617098a 0x8cc37a408d883a) (w 0x1c8c1a980af15c2 0x1ed44c180a514be 0x1f2431384410f82 0x1dc02387b9005e))))))))) (q (q (q (q (q (q (q (q (w 0x131417083f70f8a 0xeaa119c6170ece 0x28c20d812914fa 0x221c5a640a3814e) (w 0x22c11d80a2814f 0x192c261811b014e 0xe5c029805917ee 0x1cb4083849906e2)) (q (w 0x132430b82331302 0x1dc220844f09aa 0x11c3dc811f0092 0x19f43e383f70f8a) (w 0x1f2431384c505c2 0x2f12023c767005e 0x1d1c01787c909b2 0x12c437a4047808e))) (q (q (w 0x1de671810c8093 0x28e1b189ad10f9 0x84208dc0d90d25 0x1d4a094c2b303e6) (w 0x103c56341f381aa 0x3f463342118736 0x444112823381f2 0x2cba170c32b065e)) (q (w 0xc2434c439781f2 0x1ec3f243db861a 0xe4c36e43f98ff6 0x149458d43938c5a) (w 0x2322217c56d0c32 0x30040f0848f8896 0x18b43c98b5b1536 0x9cc140869e8987)))) (q (q (q (w 0x169426145b7849e 0x31e43858619049e 0x10bc2b685250726 0x26ac10c8294885f) (w 0xe6a261c62d0336 0x10442fdc01d13c2 0x5430c85250f9a 0x9ca326c44b0892)) (q (w 0x9f612782b304fa 0xdbc159cb5b0039 0x9a429c853507ea 0x149431680c513a6) (w 0x11142ff800f0c32 0x3e22580c30892 0x3c13e864d0ab1 0x1864292862d017a))) (q (q (w 0x104408285fa801f 0x543e68559052a 0x3c30482bb0c9e 0x18643168525049e) (w 0x14d41fa82b2817b 0x274c13583c10a72 0x2f42db80e90172 0x49c15b864f0576)) (q (w 0x1494316800f0c12 0x1d42007c619049e 0x78205ec7d105b2 0x1864292819b1636) (w 0x301a061c00f0036 0x130c14881e104d6 0x6c30c824f0172 0x18b429280c3001e))))) (q (q (q (q (w 0x14d40fe82768173 0x782062c61902f6 0x30c05c80c51896 0x1494316801b001e) (w 0x11344ea400f849e 0x169c1ea827703c2 0x31e429a839b0782 0x2e630c800d02fe)) (q (w 0x32243b483f30a65 0x17426188e70b46 0xe4c0ce87cd0ab2 0x72430c824f0c5a) (w 0x23e438f40c38a4a 0x3c0618701024f 0x130c47382768187 0x5fc63c89570782))) (q (q (w 0x186412785250186 0xa243ee40c398e6 0x67405c834c8393 0x15642ab89ab02ba) (w 0x3c12785250c5a 0xd2a0fec5bb0173 0x14e401c83c10726 0x93c292817b018a)) (q (w 0x14ca01cc00f0c32 0xf3c1b780c58b9a 0xa5415d8609089a 0xe4c0ce87cd00ba) (w 0x186412785250c5a 0x1c2a134c0b9001e 0x9a438f871910e6 0x30c05c85af001e)))) (q (q (q (w 0x30e01c81fd03c2 0x30c0bf85cd0a69 0x30e05c86190a4a 0x1741a68c790735) (w 0x66c2e484c30f9a 0x3c12785250186 0x2fe457640c38172 0x23bc63d837113ca)) (q (w 0x5743c1877f0ef6 0x14fc05c85af0186 0x246a05cc24f0c5a 0x186458d40c3904a) (w 0x334c182801883fb 0xa5415d86090886 0x93c2aa839b00ba 0x2a6c0fe81e10c32))) (q (q (w 0x18b405c80c30a4a 0x26241a542698b7a 0x29b4062427d8a72 0x9a42ad819d04fa) (w 0x30c00786190a4a 0x9f2134c62d0172 0x155c0ce834d02fe 0x3c30c85250ab2)) (q (w 0xace31680b90186 0x14cc2d18873085d 0xd8466080350e3e 0x9a42dd839318f2) (w 0x2e422782b30b5e 0x2e600786190a4a 0xd3429985cd0aad 0x3c13e817f14da)))))) (q (q (q (q (q (w 0x9a630c862d0a4a 0x156213ec07916c5 0x9a40ae8bf10b9a 0x1b72134c62d0a4a) (w 0x4a159c62d0732 0x3141a5836b0b7a 0x66c01c81e11272 0x18b42ad855711de)) (q (w 0x9a40078619049e 0x31629280b90566 0xdac0098939190d 0xe41a6817f0a72) (w 0x3c30c824f0c5a 0xe5429282b304d2 0x2e0201cc0b9018a 0xe4008815b0aa2))) (q (q (w 0xacc13480c5071e 0xe630c85250172 0xe205cc4471215 0x5ec4fe40398ad2) (w 0x31630c83190766 0x93c4b387e71399 0x185c669853284d3 0x206c47c8826860b)) (q (w 0x1194274846086d7 0x11821e0c60713be 0x110c235846509c6 0x185c1b0876087e7) (w 0x8141f2888487eb 0x28f4197832b0cbe 0xaac16f442f9476 0x27b464586948557)))) (q (q (q (w 0x30dc1f6887885bf 0x12b431d886b0cb6 0x212c204863b0cba 0x186c3b3444b93ca) (w 0xcac47581dd089b 0x774169844c88d7 0xffc4708a7483bb 0x13444bf8a150506)) (q (w 0x57c16182d30ece 0x1dac3ac878902b6 0x20e2226c8250ef6 0x5840ad85a30af6) (w 0x113622687930987 0x1e0a2a8c5610f05 0x1dbc13b45b78cce 0x37422887670c32))) (q (q (w 0x5840ad815f0192 0x27043b345c986a6 0x5840ad88d51246 0x5861a985c909a2) (w 0x114c55e8209120d 0x134457084370506 0x58433c84a9065a 0xc1c318844f0b6e)) (q (w 0x199c2a887890ee2 0x189c3bb867d0f26 0x584235877a82c3 0x58633e8793060e) (w 0x23e43bd81dd0eb1 0x19f43c981610efe 0x2d0a0b0c76b089a 0x13243c544378c2e))))) (q (q (q (q (w 0x11364ee851d0a3e 0x18e42ee8b790cf5 0x16de1078adc8aa3 0x56c09c45fb9096) (w 0x181e18d874c8273 0xdf2326c6191819 0x1284173437d8ad2 0x31618d80c485cf)) (q (w 0x150232ac4a11335 0x163415545418aca 0x19e62c78a968557 0x2c322fac5f51911) (w 0x3074134437386e6 0x1a4e0668cac84d3 0x88a34fc3e31551 0x18b424442238396))) (q (q (w 0x88e11182268913 0xb82113ca1913b5 0x286421742e180f2 0x1b660738882885f) (w 0x1b7640785611065 0x306a396c0dd0f8d 0xd4c2288c131252 0xa740dd445185a6)) (q (w 0xd7c12c4739847e 0x46612b81188e8f 0x22823a6c5631065 0x1eba0b0c31d02c2) (w 0x1ee23b0c80f0ace 0xe43cc476f8072 0x1dbe3b785670ee3 0x19723bfc1d1139d)))) (q (q (q (w 0x1b6a256c63d095a 0xc6414646db8842 0xb744374789852e 0x15b41b285388f17) (w 0x20e60738b8a8f9b 0x21be47c807b1029 0x2b72202c4051081 0x14e2420c40107fe)) (q (w 0x185c0bb836d13ae 0x220e60581e090f3 0x2eb2443cca1113e 0x954441489f820e) (w 0x95444348838c0a 0x1ec3d14887851e 0x83c2a748c98f5e 0x8b40dd420b8416))) (q (q (w 0xa8e151817505ca 0x12260ca87e30911 0x6023f1c8d11629 0xfd466080830072) (w 0x1ebc2b188330ec2 0x138c613875c91a3 0x1f1c0c0803714b2 0x20a460084430072)) (q (w 0xf0c1de849b0716 0xd841fa874711a2 0x20cc2af86171982 0x1ebc3b084310ac6) (w 0x1f741218b6e8717 0x2d543ae809b107a 0xe3c21883bd06a6 0x297442380c11372))))))) (q (q (q (q (q (q (w 0x26e18f85af0a4a 0x20c385800f12f1 0x20a404d806300fa 0x157c1c5881d11f2) (w 0x1ebc2b188330ec2 0x193c2218436801f 0x2d6c0f08c0104aa 0x14943c9862d1536)) (q (w 0x26e30b874707ea 0x207401c872d00ad 0x20cc007873d0136 0x1ebc2af87610ac6) (w 0xe2e4cf89fc801f 0x22ba327c5010de1 0x140437a472d849e 0x1c2c0278cbc8ec3))) (q (q (w 0x13ac0a948af8c0e 0x43466a811291a3 0x434064821691c3 0x1474278886901ee) (w 0x1104017849b0f92 0x21a63dc87bb008e 0x17ea441c5f31105 0xddc42a45fb89f6)) (q (w 0x12c455583ae91df 0x16e438a87170dae 0x8d653d8234920f 0x1eea485ca7b167d) (w 0x119a48dc4d1008e 0x8ec67f492986d2 0x256e28088849293 0x1f24499891b08e9)))) (q (q (q (w 0xad24bcc6811237 0x231a126c24d0caa 0xad630185f10066 0x147c21089bd1109) (w 0x1956467843b09f6 0x1ee41b08a070499 0x33d43da87c10caa 0x1efc0ed884b0616)) (q (w 0x13ec56e85af1656 0x1a043e4863b0f7a 0x1e6449787bb0af2 0x18c429687b30902) (w 0x932185c47512f2 0x1fbc17383610d8a 0x16bc595830b06e2 0x1a043e484fb15ba))) (q (q (w 0x120449787bb0af2 0x9364bc87bd08ea 0x15c405085af10e5 0x11d43de861d0f92) (w 0x147a173c61d1236 0x1494173430b883a 0xb9c3f7885485cf 0xb9c48d87bc85cf)) (q (w 0x14b6489867a85cf 0x2fea173c68105cd 0x15c638983c90b42 0xe8443a82ff08e9) (w 0xb9c24f87bd0c62 0x1c6c498424d849a 0x13ec53282e78de2 0x1f043da863b0a7e))))) (q (q (q (q (w 0x21fc3e384d50992 0x197223ac4fb0a3a 0xaae31d89090556 0x1f2232ac617163d) (w 0x159c531447588ea 0x41c1cc8c2c8fdf 0x8fc1c38adf0e46 0x21d62ba8195053a)) (q (w 0x279430486110f8d 0x95c14a83070576 0x1c8c0f08449020a 0xaee3b3817702e2) (w 0xaec62e8bef0f8d 0x2adc0cb8c4b0b5e 0x15d443a87b30a4a 0x11d43de862d032a))) (q (q (w 0x151408841978f92 0xeb41a98beb0f8e 0x1ee43b7837100f2 0x1f1429f89b90cc2) (w 0xaee2b4824d0f32 0x29ec06b8b2d0555 0xc442868bd3062a 0x1eec3da87c115ba)) (q (w 0x2662155c799005e 0x2fac62e8a6d0952 0xacc29f824d109e 0x2792286c5250ad2) (w 0x155428687c70556 0x1ef42d7802f0576 0xaae0cb87c908ea 0x1f1c35e88410ae1)))) (q (q (q (w 0xd541ab8c5d02d6 0x1fbc1d6816303ca 0x60c1b881a5034e 0x1e42b485590aae) (w 0xaac18f87b90ede 0x18b43da87c10a4a 0x11d43de802f0f76 0x65c3cc87c50f92)) (q (w 0x13444994197849a 0xaee308896c8557 0x14fc0ca8bd5032d 0xd5e011800a86ab) (w 0x17fc2198b070cf5 0x78448988fc88eb 0x149430b83f50a1b 0x1e322aac56d0b8e))) (q (q (w 0x13e433d843f0c72 0x10d4268847709e2 0xdc423a85550f76 0x1d9c1d085bb162a) (w 0x1ef40cb862d0f82 0x9343e28c590f8e 0x169c5618534887f 0x66c108840b1226)) (q (w 0x17c2b48b150e3a 0x1d9c292862d1796 0x10fc49e8617032e 0xc8a02fc1970b76) (w 0x4ec142419b849a 0x213c3e387bb032e 0x7dc3d9413b8f72 0x1e643da87c10d0a)))))) (q (q (q (q (q (w 0x17c0cd87bb0276 0x65c33e87c706aa 0x51c081811480bf 0x1acc37e84030292) (w 0x2774367844d0992 0x29c428e892b13ce 0x13f419682290442 0x66c3de8c590f8e)) (q (w 0x78c3da87c10f76 0x40e12687c50f32 0x29c4141895b12fd 0x8845e2813b93f2) (w 0x78c3da87c1065a 0xc743d981030f32 0xd5402f830702c2 0x17e12687c5032e))) (q (q (w 0x29ec081c2210d95 0x140454886fc832f 0x27e44bf813b142a 0x1f1c2688a3b0506) (w 0x1ed43e083a1109e 0x44407e8c328277 0xf2437a84b10226 0x79c48b419b93f6)) (q (w 0x337c18888df127e 0x1f1c36d89f90f6a 0x1efc09d87b912fe 0x13445e7421180be) (w 0x8243e18658850b 0xc3419685a10406 0x1c445388a3b110a 0xd565e283238de2)))) (q (q (q (w 0x84428187c9050a 0x1a8c4fc86db011a 0x1ed43e0813b0f72 0x9343e2805f0f7e) (w 0x1b6c046819a8277 0x220c147419b93f2 0x1f1c42e87bc8423 0x1f143dd802f18b2)) (q (w 0xd5a017c13b049a 0x240c1c0843d13ce 0xa1642a84fd01fe 0x1ed414288690f79) (w 0x1efc3dc884f0f8e 0xd5e2178520850b 0xa12201c4d905b2 0x1ef2142c13b00be))) (q (q (w 0x102e28e804711de 0x108420e84f706a9 0x1f043de80470a42 0x158401787c90f6a) (w 0x9343e282850816 0x17c3df813b0f76 0x17c3df828511de 0x80c104854e805f)) (q (w 0x50a023c20b065a 0x26da09dc0950166 0x8c635414381fe 0x146c1f286588417) (w 0x10f4105428589aa 0x82e27e885501fe 0x1f0413d84d50992 0x31643e3805f0f7e))))) (q (q (q (q (w 0x17e12687c508e2 0xbc3d98503017d 0x4944bf87ba817f 0xbc3d9805f0f7a) (w 0x66c3dc40bf817e 0x1f0405f87c7109e 0x1ef409287bb0f6a 0xbe01787b300be)) (q (w 0x129202fc6070421 0x23b422b40bf810a 0x8462098632824b 0x277428f81e70fb1) (w 0x20f451388a31416 0x936188832d127e 0xba1aac3b3005d 0xfa44a042f385e6))) (q (q (w 0xe2c07488ae8817 0x8b430d8a350ffa 0x1ec0ba879305ca 0xecc6108a2e845b) (w 0x24ca172c7930c36 0x203c52c838b898a 0x240c064811100f2 0xa2c42385f901ee)) (q (w 0xa5c3c989bb0f12 0x18fc52c4413849e 0x150c2388109088a 0x6640d28079101e) (w 0x74418d84130306 0x9d40b1800f05ca 0xa5c30d824f0192 0x13144e2443f8f5e)))) (q (q (q (w 0x2c8c385844508da 0x1e44078361087e 0x32413a8163034a 0x104c0cc81830c36) (w 0x74418d8297049e 0x3e17287af001e 0x240a172c0e91501 0x1a2c421400f801e)) (q (w 0x2c8c51b400f801e 0x29fa18dc829049e 0x3c414831b018a 0x2072007c793052e) (w 0x10244a2431b89a6 0x1fda209c84b0cd6 0x14444ff42ad855a 0x185c2bf8a02887f))) (q (q (w 0xefe05183be88eb 0x207223bc039005d 0x23d2252c82911f2 0x3b424b45438dfa) (w 0x143c456888e892f 0xb2c50f454f8c96 0xfae1f58ae68aab 0xa8a2bac38d0771)) (q (w 0x136449b42a3980a 0xe12303c78b05ba 0x27741fe80450416 0x13f459d88550a3e) (w 0x29d21c2c0230222 0x13444bf82830a02 0x102c573463381ba 0x1964493845902ce)))))))) (q (q (q (q (q (q (w 0x13442f385df178e 0xa5c01745df975e 0x1ace06e89268d47 0x2f7a38ec5af1361) (w 0x13c14547238b3a 0x2ab4017476780a2 0xc7439288108edf 0x1c94344880e8e4b)) (q (w 0x66404b821c8e4b 0x1684124858a812f 0x22122c5c1ab04c2 0x162c165878b94ca) (w 0x16d456e458b8c76 0x7b4132478d89fe 0x1b823ccc2db0356 0x434532873500da))) (q (q (w 0x20243f0814b0226 0x1cd402b87a080db 0x150a3d9c243047e 0x1e8402b858b0f1a) (w 0x1f84161833f053a 0x1b43cc87251012 0x132426c874f0c76 0x1a1440887b309aa)) (q (w 0x2512036c689101e 0x6ac3cc858b0f1a 0x135440487e100da 0x203c34288110992) (w 0x26b443d406d8d12 0x111441c846d094e 0x97c43c82470dfe 0x25140f686170afa)))) (q (q (q (w 0x200c26287770356 0x32426c874f09a2 0xf2434e803f053a 0x204431d872514ca) (w 0x135426488090d0a 0x1f843458689101e 0x7b603680cd01b2 0x52c39a80fd1845)) (q (w 0x1a740f682c3067e 0xa7411f8a650792 0x135439288090fc2 0x18ec26c874f0992) (w 0x1a2440786851022 0x7b603680cd01b2 0x29941e48a0f0d39 0x7b43d088090fc2))) (q (q (w 0x18ec03680d9019a 0x135426486851022 0x2042036c689101e 0xcfe49981ed8d0a) (w 0xcfa2a1c0dd0bbd 0xaac0f6406d80da 0x20420f6caad1006 0x7b43a786851616)) (q (w 0x1a24407806d005e 0x7b61518b3280db 0x3fc151c619148d 0xa8c07b8a7e867f) (w 0x1dec19f8813018a 0x11a2151caad05e2 0x110424d8a9f15a2 0x424621433f8c36))))) (q (q (q (q (w 0x42630d85f9088a 0x2b4408483611939 0x131426c833f052e 0x6646758a588213) (w 0x259c13983190766 0x66630d824f052e 0x32407f8caf0709 0xcfc3a981090332)) (q (w 0xa8c3ab87430ea2 0x24cc26284d109b2 0x426333802f00da 0x20a4252822d001d) (w 0x1e4c2c381ec8333 0x3c4bd881c83db 0x28dc53f400f83da 0x93c14b80c5166e))) (q (q (w 0x2ad4007875d0f26 0xbc03681090332 0x13643a8400f8cce 0x131452c406d89a2) (w 0x1b5c2cf86c68213 0x153420385b90e2a 0xb342ee863d0a96 0x20d426c865f0cba)) (q (w 0x1ffc64f88470ebe 0x26d40c68685107e 0x5741d983190402 0xb0c12782970306) (w 0x335a0f6c2ef05e2 0x1d7c3c484d90c5e 0x7b44dd8797108e 0x93c14b82f105de)))) (q (q (q (w 0x8b63cb80c483db 0x207c01a861b13f9 0x28245b4821a8547 0x23e4415862f045a) (w 0x7b412782970546 0x1a24017800f0d0a 0x7b64378820801f 0x2be2116c4d5076d)) (q (w 0x36445a42978c76 0xcfe16286ee8547 0xece67a8c1712f9 0x36406683b78d36) (w 0x12744148a8d14de 0x20ec3fd82f9103a 0xd2c24f8b04880f 0x149404d8393094a))) (q (q (w 0x11a204dcc7b0ad6 0xc1422184e317ca 0x265417c875d103a 0x211c2de8079080e) (w 0xec04d880f0c3a 0x1734492860b0a6a 0xbc2b585250142 0x122204dc7af0072)) (q (w 0xa8424083939106 0x28463d85d10136 0x26e292856b1536 0xa842e88c690725) (w 0xe4e292856b1536 0x101e29a833b0069 0x149401c802f0c3a 0x72234c60b0ad6)))))) (q (q (w 0x24e42514489891e 0xd2c1b683650026 0x169c2d281e10912 0x2a6c305861f08d2) (w 0x15ac29280a10b7a 0x11a601c802f17da 0x2c9c02e87590529 0xb4c30f8469033a)) (q (w 0xd2234c039005e 0x2c8408e859d052e 0x2fb4292861d08d2 0x101a08ec039005e) (w 0x47412a81e10b4e 0x15ac2928a9b0c3a 0xe40178bed0c16 0x23b))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,2150098844208105591415719610859524),(3,1121517267924459668),(5,207993875794555023565875363844),(7,106110992842804),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(17,180229),(23,1474612),(26,139649050722388),(28,1892533),(30,59243416400319521383055493),(33,876630),(35,468430990793515055),(36,262470492037476336642019180553),(37,2150098845719447346883893393530886),(42,972894630655205523),(43,2751627281),(45,5111711971772587458231506138464396),(47,74356059205297241744228502),(48,64987179143083960426365063),(54,116558702551133),(59,990910679573102614),(61,139102516093015),(70,647241),(72,97926828689894800309157892),(73,990910129817288852),(75,8781505959783715446919),(77,1135044010798186561),(80,1121527164670107874),(81,8523364153085176357026),(82,990910129816895621),(83,9408965499556988289186),(90,1513260057432227856),(92,76473634987712128990503090),(93,571994494808431418821982707844),(94,7822284264151601283133),(95,8560194574893215719557),(96,15503909071),(97,9076843046386605400227),(98,106115691356322),(99,7748474768760792842387),(103,1824004582758588422),(104,50583239565331),(129,119687567144357779625836585),(132,959382182840926301),(140,986374640124461203),(141,1769950940997263366),(142,9187518999529163563073),(145,3394565743465518546964),(146,262468980880201815603684622340),(147,963850593599782997),(148,105016045478050),(150,467994533489602041545992814728),(151,1121518367436087446),(153,73752555643291296035217556),(154,29140346839060),(155,995412629462950021),(156,896314743211597958),(157,5476483349289087347988227017539590),(161,56631157776457),(162,51681207427091),(168,120960709206217),(169,8117535783463230546077),(170,101167217877149),(171,972895731307823239),(172,609133602644441471966394261545),(176,140200551743609),(180,1315075283132653572),(181,1315079681447600132),(183,35738289152045),(190,1062977068563013765),(192,810742502202318980),(196,1324083581899038726),(197,88859885123832280323784710),(203,262468980437430412743142637609),(204,9298122889584891101305),(205,58279821123650),(207,1035923583082487942),(213,69827377856572),(215,1787969188669866002),(220,990909029500035219),(228,1135012667737473111),(231,307041168638452088749129302044),(233,76171329606201894363226164),(235,9335043411426850447508),(237,69827176489039),(238,959356339216719933),(239,68723436593188),(240,102266259734690),(246,1139537163924217958),(248,68723033800733),(249,963856087936049173),(251,37782842955546893065134121),(254,127558516908205),(259,51680335224854),(261,477438191390613580),(264,126457260597391),(267,118211795820692),(269,1144032512986611838),(273,17614096561584327188257083269163991089),(275,1783494178090000430),(278,314474553005990653242947092524),(280,106115355779234),(281,32038969482774016138862596),(282,32039670463553516509429801),(290,8523849790),(294,572015433101099073),(300,134155922415812),(308,74357940782199960178442388),(311,846777897163456660),(312,118211795869897),(316,1107989974287294614),(317,753751),(318,544975691784421417),(321,8389304397),(322,68727664787533),(323,8523849838),(324,8523538497),(325,104465954029718),(329,5704687638),(335,81917173448740),(337,262470492037476332792856092678),(341,8523849813),(342,16644776003),(344,138553297854620),(345,1044962122311327879),(346,574468561313742256951499489417),(349,1139548159443697837),(350,35738154770449),(351,67626274054214),(352,3837251556495415623687),(358,68725651234845),(367,14647106643979600633874),(368,32039227741695748285472772),(369,307041168527758110209454997532),(370,9298118379386046562428),(371,2576168109073645555594934409068610),(374,1139514621251829917),(377,139101174472756),(378,869298643609600157),(380,46734143561769),(383,8389320789),(384,1135012671898681500),(386,8707908162163903733966),(389,6308880457),(396,106115691282594),(397,1135023662652170269),(399,130857387614409),(400,15053034108739421585474),(401,20771337627079958997007374020858363969),(404,572024227247915055),(409,73753182904654541010337960),(410,8043748802220925706402),(411,1480779323962796200058799742124041),(412,46732801130504),(413,69827377504309),(414,68725584339012),(415,46733606740021),(416,80273342496835),(421,887298196832829572),(422,896305396087570564),(423,950348591616016516),(424,124804368744580),(426,869298643609600052),(427,37782326469233576113610812),(428,1459208065542299652),(429,1459212463857246212),(437,136353804877944),(439,954875284611965060),(441,47834058006550),(444,1017930627264356485),(446,135255434059974),(447,31434469625427112065409032),(449,77078171553884201188122744),(450,4612163447821477003282),(451,118209849376915),(453,1810559),(457,1121527714358698153),(459,218257487486980),(461,963883583378350214),(462,1035941177416278150),(463,1035945575865442438),(465,309517049676330112222436532272),(472,468418346611146793),(473,14905541226988472541225),(475,2576128482901764983543864599035908),(479,4706091021635264702561671072465032),(480,604180029024761085214307278983),(483,140203236450505),(484,15053020595190753755202),(486,923326993851793540),(488,136903627710648),(489,932334193106534532),(491,414377898989232148),(492,986377388634980484),(493,1751958533525987372),(494,65894242622850078675615876),(499,626471413061253001856599474333),(501,490931946432856068),(503,8781713156154913759408),(505,73752555643291295095881863),(506,127007888842925),(507,9187478468785342161058),(508,558512880086581315),(513,4612091385279234449437),(514,69827377619015),(517,68727664648261),(521,21104030036376312666483325587518111788),(529,7859249837935705792647),(531,1827037),(535,309512818435974972918718799932),(539,9224480049370997866674),(542,6308945939),(543,9408956492909435781240),(549,314474552821518694062750154812),(550,309517049823881541315880927276),(552,70122309606510825361022997),(559,9003002018649834405896),(560,98966516703367),(563,990910679573102740),(565,959356339216719934),(567,9261364524272049627284),(569,64382089111547529435299997),(570,8523377663884393971776),(571,1892404),(572,8486403099393105141824),(573,3837386678229943779335),(575,1126004373065261210),(576,16711876777),(578,1787969188669833220),(582,122608969900183),(584,999917878962077846),(587,73752444949314405024374917),(594,138552828133500),(598,68725852823612),(599,32988905766917),(600,1787969188669833225),(601,828761849185075333),(606,262470492037476336642019180548),(607,1148538315932745878),(608,628949711360505988119847649435),(609,16980189347),(619,2515281262251538928556884510162948),(622,562996686692261908),(627,7315398701),(642,572013783632502857),(643,745559),(644,1040450275608535175),(646,631423173033954123608208277666),(649,17047478486),(651,68725181653069),(662,631423777755100322561103593634),(667,129757942939812),(670,1071984270166614182),(672,463918595274473513),(673,562996687497764905),(674,69827377872919),(679,5172559208745083154613084496306308),(680,631423777164660360175984369734),(681,9002984003701568995476),(682,68725651234869),(686,1148545463832068262),(696,1010196854899825853960200667180),(698,70125667467950870096281735),(703,9003051559345247076557),(706,17047404636),(712,9335016377178527531072),(713,76775349870719781553152165),(714,32039670463549668084514857),(715,1842020080779714564),(716,105011749593141),(717,68726724976693),(720,200118431744044),(725,76471494859125663271723153),(726,76473118397796776538341508),(731,572025878461538351),(732,1648386740299874350),(739,140203303690415),(740,734155464442945557),(741,584377824726676274136057512110),(748,4058752127208505663561),(756,5172623584951930333818784113606856),(760,8560239617486827618436),(762,9335183032362355490978),(765,69827377684527),(771,8389042205),(782,140204444541154),(793,68726590971957),(794,8523849793),(799,1810519),(801,69825297096763),(802,1148557007630540963),(806,1062973771169046661),(807,14942340133498080821314),(808,1144052860663316666),(810,129757875970212),(816,127558852591782),(817,1107976772160757789),(824,9408938487307757568178),(825,138555311210687),(826,1134992877668769808),(828,4095636594410358423596),(831,905329639316308104),(833,1220630),(839,210474592314386612064247398404),(840,1751936540138848260),(841,3557064723),(842,1787965337157812228),(843,75264192578164551486226524),(844,1751958533056086060),(845,1823994134176776196),(846,1842008532686258180),(847,2515281262251981731508037960089628),(848,178283314408939000453610389508),(849,12953526324),(850,3318031),(851,3350799),(853,3252501),(854,8523571229),(855,3318037),(857,50583239565348),(859,3219749),(860,3252517),(862,3350821),(863,8560262142083443753095),(864,3252519),(865,609133602644441471966394261512),(866,1810641),(867,1769972931565568044),(868,1787960941393371154),(869,1783483730447679532),(870,14352044320389790793794),(871,1819512527466643500),(872,1842030525603495980),(875,14499618272979467206722),(876,66498890031623881197068435),(877,5704884297),(878,9298194951023394496617),(880,32039854985043497655132164),(882,3252549),(883,3318085),(885,3252551),(886,1117002666804060180),(887,46733271195701),(888,14942340130748496445506),(889,3318097),(890,14610298737421724516418),(891,3318109),(892,80273342496875),(893,756685010740740136),(894,262470492148165809933201719312),(895,900800198816596040),(896,954843394345042004),(897,69826371108911),(898,2515281262251981731506388558430236),(899,864771401797632064),(901,1134987379439861884),(903,15503908999),(908,1143994578694602878),(910,16040058967),(911,963850593599782998),(912,1035908187637710950),(913,127550664253477),(915,1148555359436914878),(916,657604719426961424),(918,968375087102476438),(921,1044962119492427926),(924,1044941227764793508),(928,74960817064825511073480744),(931,134155922415817),(934,9298194909241751183401),(944,14610298740171308892226),(946,15053020596840490975298),(947,104465953792135),(948,9335178535360335151292),(950,981897982156251301),(951,117110941655092),(952,127004867723304),(953,1134992872366907445),(954,1035937876733272169),(956,468430988847120391),(958,5839044627),(959,1135012671898640540),(960,56630687899667),(961,10939777126),(962,9187307307807158878372),(963,14905541226988472623148),(964,74356059164761546764370082),(965,2576168109073202752659176605204524),(968,9408965511654300860597),(970,574469467897426503481458761893),(972,572025875709927444),(975,2150098844208105591415721020260358),(981,990910679572783237),(987,1117012568181407864),(993,554003234286264358),(998,9003051563742487937157),(1009,140203235401810),(1011,9408668237791386419350),(1013,69823350874141),(1016,9408938474112543907963),(1017,8389238801),(1018,314467601055266502029913276420),(1020,1116972980930379896),(1024,468430992672546863),(1029,2150158270771006118241827769647143),(1036,5132053814589264807153480976900284),(1042,14295834787),(1047,1810512),(1052,9003002018649833971859),(1054,8523726913),(1056,69827377635407),(1060,8560172024452035813396),(1061,69827377741886),(1062,463918595878494230),(1064,563009333223923780),(1065,69825297276990),(1066,712774),(1067,46733271146546),(1068,9408812373322977894601),(1069,3800358080444436389896),(1070,69827377684545),(1071,9076874549041592393878),(1072,66498963579883003948712076),(1073,4899127313),(1074,51682885394454),(1075,9187586561773334503608),(1077,69827377725500),(1078,7969952822025367494789),(1080,2576128491364540927291646260854788),(1081,69827377872983),(1083,8006751685094735937600),(1086,1040449725718405270),(1087,139103724535895),(1088,1139528917520589001),(1090,262470492037476332793191841836),(1091,74357940773192760118493334),(1092,968391031363379333),(1093,262472003194750851079660224556),(1094,3556835333),(1095,7933005284632488460420),(1096,1107986675349504063),(1097,626471413061253009550160543838),(1098,1148522370932563991),(1099,7859209291242790887558),(1100,9335025395928627650708),(1101,1121523864994226360),(1102,1071984270166769830),(1103,968378385436033159),(1104,140200551743650),(1105,8523571262),(1106,69521019982594984262156422),(1107,1022421580360491158),(1108,46733808001044),(1109,1144045712428294318),(1112,8523522077),(1113,13758963876),(1115,69825901289545),(1116,7969952819276588228756),(1117,972894631594893460),(1118,8560262138234816569353),(1119,604181237950603217833564741682),(1120,1071984268421759057),(1121,4058752127208035762198),(1122,1121531561642492073),(1123,1044959372659728548),(1124,6198664521646495924264),(1125,8560262144832491298952),(1126,9076694405056497369223),(1127,69824827506758),(1128,9335020892328060952733),(1129,1144031964371345448),(1130,563000536660975669),(1131,274854729019115366590001463342),(1132,3556950035),(1133,68726724984891),(1134,9261310487124506099878),(1135,8523358256),(1136,1842020080779862036),(1137,2150190453584585897409895756611588),(1138,262470492258846274375257702404),(1139,1139514621721690274),(1140,9002970490152766119957),(1141,68723839320117),(1142,32039670540121858879045636),(1143,6912925769),(1144,9224480056518695886995),(1145,136901345706132),(1146,1040464),(1147,9002880403865561612461),(1148,712789),(1149,1121513967375269952),(1150,9224471042172615540923),(1151,65289853509024612403519621),(1152,9076897086833690337467),(1153,712724),(1154,32039854985043498058162180),(1155,171520758116787438012234728710075478032402),(1156,69827377856604),(1157,32039670463553517516062761),(1158,17047478477),(1159,90713266470932),(1160,88255421988844984502124548),(1161,1148555905367113890),(1162,68723839246384),(1164,5839069225),(1166,1237000),(1167,1712220),(1168,130300517498972),(1169,563009333223923732),(1170,1121526065158439108),(1172,8117540287063461625989),(1173,712784),(1174,1826908),(1177,1040476),(1178,2751643665),(1181,35738289086493),(1183,8523358268),(1185,1062957276078612647),(1186,32947139699609123953328172),(1187,1062977067220328529),(1188,102266460979345),(1189,81919790981188),(1190,139102583545977),(1191,1237012),(1192,16912310364),(1193,990910679572848773),(1194,69825163026505),(1195,14362534021),(1196,851279847053607069),(1198,563000536661000252),(1199,16711139452),(1200,139103792021668),(1201,382843355278901268),(1202,1315079681783144452),(1204,46732801359908),(1205,136901815607460),(1207,92368641007625),(1208,1122324),(1209,17047404639),(1210,69825297104947),(1211,5704687624),(1213,6308929565),(1215,8389378133),(1219,563000534983155732),(1220,1044959372659425413),(1221,98410317651988),(1222,5838905363),(1223,69824827408435),(1224,105561505751093),(1225,292763115253374996),(1226,3557007368),(1227,40135731519517),(1228,118761685827731),(1230,1117010915222388856),(1232,75264118773201901591314632),(1233,8486484173537817460935),(1234,614092010897349642291787120760),(1235,314470321470415540720478142508),(1236,9076667380160198443158),(1238,968382232652865668),(1241,136904701575352),(1243,463922444504735766),(1244,127008023060646),(1245,1148524020201046182),(1246,68723839180841),(1247,1035937873579024425),(1249,69827377684542),(1250,8523579479),(1251,1022418282630906004),(1252,127558852305022),(1253,127008023036070),(1256,626468994877572400713564594212),(1259,1022438075987951764),(1260,9076626837864524267571),(1262,770125),(1266,69827377872958),(1267,8389378077),(1268,382843355748802580),(1269,64079746868077093224218708),(1270,2751700997),(1271,753755),(1272,97926828689898649003040838),(1274,1842008535035191302),(1275,8523571285),(1276,745557),(1277,696339),(1280,21103644601263457654040081686669410348),(1281,981897982156210240),(1284,1107991623957389462),(1285,8523595835),(1288,4899282966),(1290,8389304400),(1291,123315045764143296235012162),(1293,468396903785209861),(1294,8117535783463566090397),(1296,9408965508355497582782),(1297,69827176046639),(1298,6174711875),(1300,1098981675319459988),(1301,20251647521559262446026768),(1302,1040453574143418569),(1304,9076798001594171465878),(1306,12148088980),(1307,1135025313731870844),(1308,14905446628855839596585),(1309,68725651284013),(1310,68725651284027),(1311,468430992672219143),(1312,5704589317),(1314,57181517660239),(1316,119688342092276252969287709),(1317,139101174407332),(1318,119860794826885),(1320,8523702366),(1321,69825297129531),(1322,139654956302400),(1323,8456732736),(1324,990909030104375444),(1326,1148544913740849353),(1327,9003002018100078477460),(1328,468400752277233669),(1329,468418346611163177),(1330,8523825231),(1331,69827377504315),(1332,207993875794555024665588318212),(1333,6308880399),(1334,108312969494662),(1335,4899282964),(1336,8389140539),(1337,57179504148497),(1338,3911124121526622322708),(1339,292763115857453076),(1340,13429792702690358820908),(1341,218258762907689),(1343,968380035508904086),(1345,74961592143371466978656376),(1346,2150168177918503742550628840783876),(1349,9408947493956987895931),(1350,5839069191),(1352,4362461201),(1354,64381498707634834069553192),(1356,8560118009301033877639),(1357,127558852821167),(1358,981902380337037398),(1359,972895731106521223),(1360,9408947493957323702462),(1361,136903425753172),(1362,9076798001594171441302),(1363,752158315127275528),(1367,999917878961684551),(1368,1117012568382709880),(1369,136903425769556),(1370,139654889177183),(1373,1135017066924834897),(1375,14942434715137905098818),(1376,14610393321811133169730),(1377,1071984268623061157),(1378,6375858184),(1380,4021858607171692167176),(1381,1121514519010779269),(1384,959366236432547868),(1385,32038674249289998237229062),(1388,65289669010057028514799751),(1389,122060287959187),(1390,69827377872990),(1393,139099160354837),(1394,807170154911494033511581073480),(1396,3837251568588701106181),(1397,3837386691974577856580),(1399,7674638256168252850309),(1402,56631157776391),(1403,1148538315999994054),(1404,563017030878896181),(1405,6308831249),(1406,515044718533180521813973803150),(1407,101166210342935),(1408,1035950524204638342),(1409,382846104058011670),(1412,972894631594852500),(1415,4990042280206309504225034221305990),(1418,17114652870),(1419,135805256892580),(1420,8117553797861740028052),(1422,6493974569610265034833),(1425,959367887847833733),(1426,9076770979996407218326),(1428,1148522370530853014),(1432,139101711401124),(1433,12617949353),(1434,74357424264358696855126184),(1435,828761849185149061),(1436,14610298740171107565634),(1437,8389353559),(1438,5704802357),(1439,1783483730917580844),(1440,8117540287063797563573),(1442,1126036811544150194),(1443,110621398427152135985020977),(1444,9003002018649834406021),(1445,9187469459386929922181),(1446,9408965508355497230498),(1447,8389304387),(1448,262470492295739760873408970758),(1449,3557007382),(1452,8117540287063193264261),(1453,1108012517094449353),(1454,8523538499),(1458,66525352976425),(1459,118207835963539),(1461,9335178530960543547549),(1462,32038932580268223836233732),(1464,9076770979996205965462),(1465,8523538514),(1466,9002984002601856114836),(1467,35738288988177),(1469,9076798002144061571207),(1471,8560050449808729710601),(1474,35737148137501),(1475,8560262141533687939208),(1478,1099005315826131108),(1479,57179504140296),(1481,69827377520690),(1482,8781695141207319584934),(1484,562985691106394148),(1485,109959283499049),(1487,532373460936253588940776251485),(1488,1035941177416278183),(1490,1107983376009314367),(1492,1139529467276370068),(1493,712771),(1494,968378385436033174),(1497,9335178535360133562461),(1498,101167217803412),(1500,4058752127206894723113),(1502,68725181546556),(1504,563017029805056045),(1505,1144031961620127806),(1507,563000534513369133),(1508,1139529467276009619),(1509,17114652838),(1510,50583239688245),(1512,134156258173124),(1515,5839167541),(1516,12818325552),(1517,15089914069593136472110),(1519,129757941899301),(1520,10134036521),(1521,117660629770304),(1522,9999818793),(1523,1712255),(1524,4685936917166730846270),(1526,68725181521973),(1528,129757943079075),(1529,8560226109437932273797),(1533,68726725238869),(1534,468414496642506788),(1535,46733808074805),(1536,1135026966690889852),(1537,1035947774888738918),(1543,13154754729),(1544,981897982156013608),(1545,563009333223759925),(1546,67623992074276),(1547,14905446628856040955950),(1548,6198808639032118452264),(1549,563000534983155748),(1551,68723839320123),(1552,1220695),(1554,16979525696),(1557,1139532216055480348),(1559,32038674262801896899411984),(1561,1842018981268070406),(1562,490925348289396781),(1564,2576121063724932449364843182899244),(1566,88253540411941717050294276),(1567,468425493705203782),(1568,1144050652847546431),(1570,117657878831238),(1573,9076843046387410395302),(1574,139103388901540),(1575,262472003526792244403747471364),(1576,9261310487120478986302),(1577,9150346260715983110264),(1578,9371900821290569179189),(1581,574473699433001609407595872390),(1582,16980435108),(1583,9372062950879570616385),(1584,3136216737647807332357),(1585,74356280539201229489848452),(1586,4021867631414518071340),(1589,262474421489161483201370275844),(1590,959356338948612199),(1591,88253983147315782721110020),(1592,14905446628855839555601),(1594,468414498118705160),(1595,88255237579957639766507524),(1596,1044959371854258309),(1598,5704491030),(1599,16980148387),(1600,14905541226988472582185),(1601,9335151509363181977757),(1602,139099496185896),(1605,5838807047),(1607,70125372315538792245166215),(1608,4899110929),(1609,138001461330070),(1610,9335151509363719110844),(1611,50583239294995),(1612,238718270792957957),(1613,1035942826683719814),(1614,64383048409795003325325405),(1616,124807321944214),(1617,14905446628856040898589),(1618,124809201172684),(1619,851262251578654805),(1620,1116971880478482441),(1621,51681946034185),(1623,5838635027),(1624,6174670927),(1626,8560307184677793996933),(1628,118211795820637),(1629,122105418783588687511167017),(1631,66498779238544706290983045),(1632,127007888842916),(1633,9335169515514951745656),(1634,8707908152267560771760),(1637,32989308690452),(1639,74961259836229473207877752),(1640,35737685041172),(1641,119861063303365),(1643,139652339056732),(1644,75566055071188231870718099),(1645,1139537711398051893),(1648,51683154124822),(1650,8523265057948509159574),(1651,8389238857),(1652,1139531116745236676),(1654,1220616),(1655,810733704968315012),(1657,5167980573),(1658,69823350825001),(1659,3557105669),(1660,17614096561584327188257083266009473030),(1664,314468809722737119636530470941),(1665,17046528094),(1668,8523538511),(1670,139099495727144),(1671,1062977069368344687)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2614020 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4743bd849d0185 0xbc2b5861f17da 0x117a061c09b0072 0x1e44ca875309c6) (w 0xd8418288050886 0x194208ec8130f4a 0x11245a284930976 0xacc4d68a6d04ae)) (q (w 0x2fb401a8873023a 0xccc0ad803b03aa 0x12042e689250a6a 0x18742de809b0186) (w 0xe4017860b0c3e 0x15ac29280a10b5e 0x30e228895c8137 0x26a08ec5c70a19))) (q (q (w 0x11245a2409b8d0e 0x14941598a6d04ae 0x21cc3e942978ad6 0xf3c3288297080f) (w 0xccc01d836f03aa 0x182c2e689250a6a 0x1f7c2b580a10b5e 0x1f7401c85250c3a)) (q (w 0x120201cc68b0d0e 0x127420341d58726 0x1f742b580a10b5e 0x149430e87df0d0e) (w 0xacc05d8a6c852f 0x14d41b6887311f6 0xa5c4d985cd124a 0xe434384750fba)))) (q (q (q (w 0x18743ef85bd0b5e 0x2840ea860b0ed6 0x1a2c04d856b0a4a 0x111c14084948073) (w 0x127c1e889b9071e 0x1f7450184070c3e 0x1f7c01c86870e8e 0x182c30e868b0b7a)) (q (w 0x15ac29280a10b5e 0x178457c40398136 0x286169825f0137 0x1b4205dc2d310d5) (w 0x26c13041d585ae 0x12c41b986f48137 0x2012085c0cd0216 0x2272140c80f10fe))) (q (q (w 0x27aa14bc5bd072a 0x9da199c75101d6 0x33821b7c25301d2 0x1274232437389e6) (w 0x24a21c9c60d0882 0x261a1cac013026e 0x30e26882d30186 0x2ef2099c4430265)) (q (w 0x99c33244078586 0x191c2708443086e 0x111e275875284cf 0x1eba1eec01307b9) (w 0x1d4a228c79b1832 0x1f4222fc7d305b2 0x641ee446997c6 0x110c323843687bb))))) (q (q (q (q (w 0x12262da866e8903 0x196a247c68b0f9d 0xba251c2db186a 0x1e5445942a5854a) (w 0x2bba25dc42d06be 0x25bc63a44f39292 0xbc4017450d8e56 0xade15b865085e3)) (q (w 0x24822a9c36d0aa5 0x126c36c456b8c72 0x3b4052458b89d2 0x16d664e802e8b3f) (w 0xe122e8c39711b1 0x30421c2c43d01fe 0x126c27484e310b2 0x1a143d845df8882))) (q (q (w 0x1c406c810e8c3b 0x191e34487ae8c3f 0x18744998cb90f45 0x1e941c288c88db3) (w 0x1eb41d087a90db2 0x1b6630e85030d16 0x191a392c5731729 0x1b6630e86d90556)) (q (w 0x187239ac9330c39 0x3043ba47438a06 0x2ac57780868ea3 0x140c4f386468eb3) (w 0x1d623bbc61d0e8a 0x2aa3acc2111936 0x52c3ac805317ce 0x84428682430eee)))) (q (q (q (w 0x18741b886d90f42 0x107428c82e68157 0x191c31d84c911ea 0x1b643d08735187e) (w 0x1e7430e80ab0a7e 0x932055c3710f52 0x81c09d424d8a06 0x1a42588397021a)) (q (w 0x19f43d7413b80e2 0x27c2173c4c9040f 0x113c61f86478a32 0x44401583968e6b) (w 0x1cd409d83ad0226 0x1bd41d186a70dc6 0x30fc38283c90d9a 0xb9c09dc11f089e))) (q (q (w 0x1e74046824d0f62 0x1e6c286809d0f52 0x1b42173c3710156 0x354668830d0612) (w 0x2341e484771276 0x1e7417387450996 0x1e6c1b88c3f0f52 0x66c3d142e78156)) (q (w 0xb9e3d4879d05ce 0x1dc21d1c0ed1529 0x19f43d7842f05a6 0x107449984f70f62) (w 0x1e7417385210a3a 0xc8a173c0ab0f36 0x1d1409d85210842 0x27417387a70806)))))) (q (q (q (q (q (w 0x1e8c1b8808d0a1a 0x1e6c3ce87a90336 0x19f43d8413b8156 0x13dc09d820685cf) (w 0x2ac3cd824d0f62 0x4ea217c79d0f52 0x147433e87af0992 0x2ac3cd824d0f62)) (q (w 0x2ae217879d0f52 0xba09dc4fd0709 0x334c5e840ef81de 0x1ec21c2c6170b46) (w 0x1e6c3d786810c6a 0x13e4185442f8d16 0x143626c89868997 0x17a2353c2d3130d))) (q (q (w 0xba2f4c3d50a1e 0x42c088425384a6 0x132c1e4410b821a 0x1cd6264851c8d9b) (w 0x15fa3accc6b08f9 0x1ec40b457f8c2e 0x35466847719076 0x2be40f28c148eef)) (q (w 0x139e16784e7065e 0xba17bc2f7005d 0x5b4017417982f2 0x9d613a802e82db) (w 0xba13cc279005d 0xa6c017427384e6 0xbbe177802e8537 0xba13bc277005d)))) (q (q (q (w 0x96c079426f84de 0x3d612d80f481e7 0xba30cc619005d 0x39401740eb81d6) (w 0x3a6074802e81cb 0xba078c0f1005d 0x183c017426b84d6 0x185630a802e8c1f)) (q (w 0xba30dc61b005d 0xa64017417382e6 0x93e127802e8533 0xba128c251005d) (w 0xbac01742e985d2 0x5d60ba802e85d7 0xba0bdc17b005d 0x96c153417f82fe))) (q (q (w 0x60612d8180854f 0xba180c25b0601 0xbec017426d84da 0x1e364b5802e85f7) (w 0xba3cac959005d 0x239c01747b391e6 0x1ee64d2802e8f6b 0xba259c4b3005d)) (q (w 0x282401747bb938e 0x1efe53f802e8f7b 0xba3e0ca4b005d 0x28a4017415382a6) (w 0x1f1e436802e8f8b 0xba239c473005d 0x287401747c995a2 0x5560aa802e8fb3))))) (q (q (q (q (w 0x17c23f7cb37005d 0x222401745f184b6 0x213e51a802e8ffb 0xba434cbb5005d) (w 0x2ccc017486d912e 0x16b612d85ac90df 0x336a43acc79005d 0x1934017487984b6)) (q (w 0x21ee5cf802e8c9b 0x16a43fc25b19dd 0x2d04017405b84b6 0x1e463c8802e9107) (w 0xba02ac055005d 0x31401748899632 0xf0612d83c0818b 0xba134c269005d))) (q (q (w 0x96c1f941fd83fa 0x118612d846087e7 0xba44bcb23005d 0x1cb401747898f12) (w 0x2276468802e8e5b 0xba15ac25b0569 0xdbc01741998332 0xb96172802e86df)) (q (w 0xa02199c333005d 0x99c017425b84b6 0xbe47b802e84cf 0x96013802512c5) (w 0x9e40d80391029 0x15b42d685250f99 0xeba140cb8d0a4a 0x992202c841080a)))) (q (q (q (w 0x3262070c0e118c2 0x23e4410456d81b2 0xb0c13b4027804e 0x94417482768b5b) (w 0xba63dd853884a3 0x7523ddc6271549 0x2d6466741d58592 0x110424d88588f9b)) (q (w 0x4860908056915b 0xb7a065c0cb195d 0x2c92065c0cb0fee 0x277437a42df95b2) (w 0x22d606c88af8d2a 0x14ca468c1651591 0x239e1af85a50af6 0x20a2479c1f90301))) (q (q (w 0x111e16982d1088e 0xecc2b287790d35 0x1e408980d9019a 0xfb61f685a091ef) (w 0x23ee169865d15f2 0x33d453386d10e26 0x23de31d88f702ca 0x14da48bc0670351)) (q (w 0xf0a2c1c58302ea 0x20aa48dc57b149a 0x1a2c3e949218d02 0x71c1f6859a924f) (w 0x20a4303875287db 0x24be34287d29253 0x196a223c4470fa5 0xfc427749318bc2))))))) (q (q (q (q (q (q (w 0x143616e850c87e3 0x13bc65285a30609 0xd8448f83b8926f 0x10da49cc4c50af6) (w 0x12dc45d81390c5a 0x33043a384ef0886 0x11c403d82b1073e 0x44a21bc9390c2e)) (q (w 0x17a25bc521117a 0xa7418c80bf10fe 0xd84607857b104a 0x33a449b405f847e) (w 0x9c42bd83611102 0x22f606484b684e3 0x13142bd8361042e 0x24ec0f984b69277))) (q (q (w 0x13142bd8361086e 0x12de0b181f0886f 0x21401882b51175 0x6d40c042b586c2) (w 0x13bc25b88b2836b 0x174c29b44b7896a 0xc401b83c31277 0x85e10b857b06c2)) (q (w 0x209410b8adb0699 0x12de13884b6842f 0x18dc2c984bb0301 0x12ee459857b0d02) (w 0x12ec42184b70eb5 0xfc445983c30066 0x85c25a848b09de 0xd8430b838f04e2)))) (q (q (q (w 0x85e21b89390af6 0x9c61e58747073d 0x210c0b181f10eb5 0x6d42ed41f1886e) (w 0xdc2088c5b1586 0x168c66188791562 0xd840f88ce91752 0x10dc41389390af6)) (q (w 0x13144c341b5842e 0x2cc442182dd01aa 0x10dc1b0875b036a 0xe7c34382b0836b) (w 0x24e410b81b50072 0x180c47384ee836b 0x11841f988bb1752 0x6d61b08617036a))) (q (q (w 0x180c2228cb501e5 0x185c0da846508ce 0x62079c57b06c2 0xd3c473807f170e) (w 0x20e430184430be2 0x185c41284650f56 0x6d6079857b06c2 0x17c41a784290845)) (q (w 0xd84412844507ba 0x10a42ba41f18af6 0x22f445d42178032 0x13a427184c503e2) (w 0xd842bd80f3036a 0xac415a891a8563 0xd8407981b509c6 0x21d41e940f38af6))))) (q (q (q (q (w 0x4cc30183dd042e 0x209407788b91176 0x3cc02a857b0c2e 0x24dc441413386c2) (w 0x20941e683d3069e 0xd8407980550af6 0x10b435f41338266 0x180c3e341b5842e)) (q (w 0x6d4099421790ea 0x15ec079821706c2 0xf6436286be8267 0x154412857b042e) (w 0x110c1b080f31106 0x15c3d640f38266 0x24ac49741338e76 0x1cdc27d873e836b))) (q (q (w 0x147c0da88d300ae 0x15c3d741b59092 0x3240da873d042f 0x15ec1b0844314b2) (w 0x106c2188521098a 0x14ca0dac0f30936 0x293465288c711e6 0x15ec1b08617036a)) (q (w 0x16d20dac429085a 0x6400e8c01069e 0xac6214842d149a 0x85a15ac0570e89) (w 0x3bc33a82b509b2 0x6d415888890192 0xd844128521098a 0x29620dac4310836)))) (q (q (q (w 0x180c03984e119da 0x14cc3d28a9d0e6e 0x185c0da85a300f6 0x3cc24d857b06c2) (w 0x6d6214842d0862 0x42210bc7d70275 0x2124084cc1b0192 0x992158c36105a6)) (q (w 0x1a1410b41098212 0x15ec1d082b1125e 0x5d40b180f30936 0x113c5f38035036a) (w 0x85e1b0857b1276 0x160c299816313a1 0xd8430b85a31662 0x13f441442b58af6))) (q (q (w 0x148428f84c5056a 0x126c10b81b50836 0x110c1ee41b581e6 0x10a40da8217888a) (w 0x16b432f41b5885a 0xf4c03f8c8e856b 0x426169810885bb 0xef4028804f0529)) (q (w 0x17602e88cc809f 0xf762d3817b0a6d 0xfce4148689088d 0x7c2211c5f71541) (w 0xc0423f41f18886 0x12d425c8685014e 0xc06450864b09c6 0x24cc423813b1055)))))) (q (q (q (q (q (w 0x3cc24d83a112a2 0x110e13d892e886f 0x1314079849b086e 0x99221bc689064a) (w 0x13ac0b183f303e6 0xd843298b3100f6 0xa321f9c0f30936 0x313a0d9c9430366)) (q (w 0x14741ff86fd00ca 0x1a4c29081110046 0xf7c274892906e6 0x176c07b85c1194a) (w 0x228418081b3114e 0x18140b189510d1a 0xe8429985370bee 0x126c2bd8617104a))) (q (q (w 0xd8460784c5036a 0x128421b83f3055a 0x9ec41441b381e6 0x131431c865906e7) (w 0x30040848a02888f 0x138c3b987488213 0x98c06a82dd0212 0x23c4304824704be)) (q (w 0x111c2958617104a 0x16940bb845b02c6 0xfcc21b81b30b3a 0x15ec079849b036a) (w 0x2714414410986c2 0x42431480351212 0x3cc262849b089e 0x4260d9859d07e6)))) (q (q (q (w 0x32942e0892d1699 0x16142fe84c50602 0x42446384c50936 0x303c1f981b30b4a) (w 0x3cc2bd8361104a 0x335c26284428213 0xdcc26289091826 0x14dc2ce84c50936)) (q (w 0x3cc2bd83611662 0x6cc1c580348367 0x255c14742dd889e 0x1a1433d82a70c02) (w 0xc040098411081e 0x9c416e88a10c52 0x6040068033077a 0x15ec1b08617104a))) (q (q (w 0x3cc25081b50936 0x2cd2138c1090366 0xb763428677054e 0x14cc2fb86050b0a) (w 0x7441fa85a71586 0x15ec1b0861704e2 0x128426281b50936 0x42608481b301e6)) (q (w 0x16443a981f31325 0x42403d84eb0d12 0x58c079849b089e 0xb0c32f41098366) (w 0x7ce411824c8367 0x2cc403d8591006a 0xe8400782ad0d1a 0x3cc250849b089e))))) (q (q (q (q (w 0x89a138c3610212 0x152c57281850dd6 0xc0629184230b5e 0xc04299856b0f21) (w 0x148428e83ff09e2 0x24bc41488210ac6 0x228413d84770f4a 0x118c427882507ba)) (q (w 0x116c08482710cfa 0x15ec079849b098a 0x4261d0861706c2 0x9c658085c10845) (w 0x14dc30282dd1585 0x303c1fa85a70a66 0x15ec1b0861703a2 0x18a40da80f30942))) (q (q (w 0x13e02e804e85bb 0x1fc10e80590779 0x6042e1822f031a 0x181412a88c703c2) (w 0x6d42bd8361009e 0x209416e88a10c52 0xef409c8294843b 0x60444381b7035a)) (q (w 0x6d42bd83610c2e 0x209416e88a10c52 0x3cc24d821d188a 0x9c6138839e8273) (w 0xef40d88685054d 0x1814650829504e2 0x8746228139118e 0x128424d857b06c2)))) (q (q (q (w 0x228431481b501e6 0xef209cc82505ba 0xdc01888c704e2 0x15ec1b08139001a) (w 0x22840da80f30936 0x47209cc82505ba 0x209416e81390a4a 0x3cc22e857b0c2e)) (q (w 0x4e64c78262823b 0xef20d8c92906e2 0x39c0d8821d92e2 0x3cc24d80c9036a) (w 0x47401a85a302c6 0x231c1b08533089e 0x8720d8c6170af6 0x6d441281b1069a))) (q (q (w 0x231c01b83610192 0x19fc3e941b18af6 0xdc409c88290562 0x6c40c9807f077a) (w 0xd42d185a70302 0x231c2998163006e 0x15ec1b08617089e 0x47422e80c9036a)) (q (w 0x2f0a09cc0f30936 0x39c38f804f060e 0x6d42bd89291052 0x274401b86050bee) (w 0x126c08e844f006a 0x4241b0816301e6 0x6020d8c1390a56 0xc1c07b8ac3114e)))))))) (q (q (q (q (q (q (q (w 0x19a433688650b5e 0x98c2f081b109f6 0x4e406481b50af6 0x47401a803702c6) (w 0x8b443941b1889e 0x1d7c3aa89090f32 0x22ba10ec6070b36 0x1d7427d86ad15ea)) (q (w 0x87441d88471066 0xdc41cf877d07f6 0xc407683bd1252 0x86064800d0042) (w 0x34244ee8cf90a3d 0x13ec21e86ad0226 0xc1c4298b728063 0x1d740738351009e))) (q (q (w 0x20cc27d8af50062 0xe84414883b108e 0xc630285f70192 0xc1c18c8bc30fbd) (w 0x39c10e892884e3 0x2124138804f06a2 0x169c15680210062 0x6c459885370b3a)) (q (w 0x4e42fb86050a4a 0xd8441280c9023a 0x3cc250849b0af6 0x2ee43684021836a) (w 0x135416d83c9045a 0x24240d585630992 0x20a441087a50b36 0xd415688cf1046)))) (q (q (q (w 0xdc45808411169a 0x2d6c0068033077a 0x16742d185a707f6 0x10cc10b81f102ee) (w 0x14cc47385f90bfe 0x844eb8a59118e 0xd8430b8825089e 0x3cc250849b0af6)) (q (w 0x3402010c109036a 0x1f7439e875d0242 0x1474414883b0f5e 0x106443085af13ca) (w 0x1f4026808f029e 0xef401a89730a26 0xe3415683071142 0x85c2d1834f009e))) (q (q (w 0x239c43a85f9088a 0x222442788c70a66 0x209422789d714b2 0x4240da84a10c2e) (w 0x3c1b0857b07ba 0x126c010824f0742 0x2284027403181e6 0x1f7414488470c52)) (q (w 0x126c412882905ca 0x15ec1ee81b501e6 0x93c1d0800f06c2 0x325208ec0310042) (w 0x168c598853304da 0x4242bd83610c2e 0xd2084c0310042 0x48618388a11786))))) (q (q (q (q (w 0x13ec0ed82d71401 0x1d5c3aa87490bf6 0x132426c84d508be 0x167431d89090356) (w 0x17dc3148533006a 0x4e44a782788273 0x2094227826b0242 0xd842bd83dd0c2e)) (q (w 0x3bc064849b08ee 0x8400782ad0062 0x47407984a10742 0x279c3af41218212) (w 0xc1c45089731096 0x2c5c4638351009e 0x3c4084811d0242 0x93c01880ef01d2))) (q (q (w 0x20940da802107ba 0x3cc24d857b06c2 0x22845e188448043 0xf74412804f060e) (w 0x126c0108361162e 0x231c30280f30942 0x6cc1b740318af6 0x42630185b50ff2)) (q (w 0x185c08480f10569 0x16d429b859d0c0a 0x3cc25080210062 0x15ec463860306c2) (w 0xd842bd85370ba6 0x42606481328063 0x85c084882f14b1 0x106c218842d0852)))) (q (q (q (w 0x5d407984a10042 0x13ec4f341098062 0x48631f8826823b 0x209a099c49b0942) (w 0x1284010849b04f6 0x228462f413981e6 0x17e422287f9009e 0x13643ad80ef14b2)) (q (w 0x424099824f0272 0x5fc250849b104e 0x3cc01083dd0062 0xc641283610af6) (w 0x474084c6851089 0x1f6c3b7811d8eb6 0x126c01088270062 0x1992018c0f30942))) (q (q (w 0x4ce30b8a5904da 0x131433e89c51089 0x14cc2fe86030266 0xc442185a31662) (w 0x209c2bd83610c2e 0x3cc24d84a10042 0x4ce65481128063 0x126c25080210241)) (q (w 0x239c10b412181e6 0xd8430b8a5913ae 0xa9c45241398242 0x7c4006837912ae) (w 0x4e42fc88e716b6 0x20946108a5913ae 0x126c41383610c2e 0x8401884a10242)))))) (q (q (q (q (q (w 0x1d0454c41b181e6 0x6e414e81a10ff2 0x211427d89e70eb6 0x209c0bb823f0d0a) (w 0x6c434488430936 0x1284010857b0242 0x106c49541b381e6 0x21120dac331009e)) (q (w 0x7c6183831d1386 0x6e43fc81b51669 0x14cc30285f703a2 0x6041fa81f10b4e) (w 0x48434488430366 0x6c430b83610af6 0x8424d88270062 0xa520dac0f30942))) (q (q (w 0x6d4230887f033e 0x14cc2fb860503e2 0x29640e883f50b4e 0x126c41385f10302) (w 0x4840d886891086 0xc430b83610af6 0x8407984a10366 0x1a1446788448367)) (q (w 0x10cc21483bd06e2 0xdc0198a590272 0x15ec1b081b10366 0x126c2508021104e) (w 0x4ca01bc12101e6 0x472027c04f0862 0x474413413381ce 0x1fe418c804e823b)))) (q (q (q (w 0x209c099811d01da 0x126c41287ad0192 0x18145988843162e 0x231c4eb85370b4e) (w 0x4841b0857b006e 0x13e01080f30942 0x21dc04dc2d30135 0xc422783a1009e)) (q (w 0x12840108b311086 0x32429b859d01e6 0x15ec01b88c713ae 0x314a027c12106c2) (w 0x17c14680bf0372 0x12844128319053a 0x2c5c018802101e6 0x48446389d70c0a))) (q (q (w 0xd8401b85370b4e 0x6c4027823f0af6 0x238464589f48043 0xde283820a8063) (w 0x3042027c8f91191 0x17e3ba87510afe 0x2fe26580210f41 0x8c08880450d39)) (q (w 0x13241e480ff08fa 0x1ea421e851d13ba 0x11605f804f0f3a 0x112027c17b04ed) (w 0x107c115404589fa 0x1ea45b6832a817f 0x143460d8bc701be 0x19742f084d905a6))))) (q (q (q (q (w 0x18743cd82d309b2 0x1974046832081bf 0x1b4422682d315f2 0x3640b440f3840a) (w 0x17845cc811d84c2 0x1ea436586b901e6 0xb4c19782050f3a 0x18743cd84e711d6)) (q (w 0x486538879a81e7 0x11045bd83a31175 0x4ce02287a50936 0x147c4ee80bf0445) (w 0x1e8409984f10e6a 0x48434c80f30da6 0x23ac197820509ce 0x1e6c16980df0e8a))) (q (q (w 0x1ea43d8861d0c4e 0x2fe02287a50f3a 0x13240f48a670f15 0x2be4194832f09aa) (w 0x37e31d82d310d6 0xf2436883150825 0x1e7431d8a6509aa 0x1212079c7a90992)) (q (w 0x3cc3cc80d9019a 0x197426a84c90dea 0x1e6c36c87a10356 0x29943d4879d01be) (w 0x912079c0bf0c76 0x1e743d48885062a 0x48616d863b14ca 0x482099c4f50e69)))) (q (q (q (w 0x1e84079813319ce 0x2fc06f879b0db2 0x228a06fc7a90f3a 0x251434c8abf0b6e) (w 0x16844aa870d0e22 0x140c50540f38cae 0x2fe06f80bf0243 0x242432e81ef01e5)) (q (w 0x1ea426c82cd19e6 0x37e30e863b0f3a 0x1e8406f876f0e89 0x29ca06fc0bf0db2) (w 0x54c3d0835300be 0x3ce02287a50fb2 0x126423b87750155 0x4ce3d0862f020e))) (q (q (w 0x336409980a507b1 0xf541e7864b0a1e 0x1e9407784410ec6 0x3bc0524133808a) (w 0x1e9209cc0450f4a 0x126202fc04500be 0x11043b18139135a 0x1143d281530c5e)) (q (w 0x4e63d0805f0156 0x4e40d8c51119a5 0x1143d281530266 0x1e6c12687b1017e) (w 0x4e63d4879d01be 0x1f1413f81790a59 0x26437d879508e6 0x126420c8105020e))))))) (q (q (q (q (q (q (w 0x144421585c10156 0x13a42718c1100be 0x186c22087630272 0x1143d2862f01de) (w 0x9343d880bf049e 0x1ea43ce80df0f36 0x4cc079405f8f42 0x17c3958425105e)) (q (w 0x9343d880bf0f42 0x1ea43ce80df0f36 0x17c2ef87d880bf 0x1e743d4824d0f62) (w 0x1e6c05f80450f4a 0xffc4f3404581be 0x197431e85210806 0x1d14228805f89b2))) (q (q (w 0x1e7406f879b008a 0x2ae10380458ca6 0x2fe3ce87a90499 0x1ebc68680ab0f62) (w 0x10bc6428045808a 0x332a022c0450f5a 0x215c17d40ab858a 0x19a444985e10586)) (q (w 0xaac68687ae81bf 0x2fe05f80450f46 0x1ec433e897f0f5d 0x3ce02287a3017e) (w 0x11da099c3a5008d 0x1143d181398186 0x3cc3a1879b0f5e 0x5e428182e682f3)))) (q (q (q (w 0x58c4b1417981e6 0x374299853506a6 0x5e62b481788367 0x1f0a0b7c16f0655) (w 0x81a0daca230406 0x1143d187b1142a 0x145c10341b9817e 0x44403286fc83d3)) (q (w 0x29d406d8c33072e 0x7a40f8c3c90dea 0x1ea427b81b90a32 0xe843d880f30f3a) (w 0x6e602287a3017e 0x6e60dc850101e5 0x1e743d484f70645 0x1ebc30e879b09a2))) (q (q (w 0x28520f4c0450f46 0x1eb42b081e90842 0x1e9c07987af085e 0x6e43d080bf02f2) (w 0x1ec433e80450f46 0x1160798501017e 0x126205fc17f04ed 0x3ce3178449020a)) (q (w 0x5e627b85010645 0x11541f080db1209 0xf8453a41b988a6 0x252c13b41e988b2) (w 0x82e0648276840f 0x300a10ec5670581 0xeda135c7b70072 0x21bc022426d99ee))))) (q (q (q (q (w 0x222a13cc2c304e3 0x248a158c44d011a 0xc6c3ae42b589a2 0x23e441542c180da) (w 0x1de413642cd903e 0x5d60ba804485bb 0x112173ca4d0775 0xc643df41c38386)) (q (w 0xc6e46280448603 0x11218ec0211035 0x6fc02243218b02 0xca62df8724837f) (w 0xa198c4090cf1 0x1041958777040a 0xb44089810d065e 0x35c26e436181aa))) (q (q (w 0x2fe07580be86df 0x34e53780d305c1 0xdce07b81831759 0x9f40228b7f0759) (w 0x156c53983710e52 0x574536835306a2 0x12b439a43798696 0x141c0118a84871b)) (q (w 0x1c1a1cfc0ff09fa 0x1140d581dd0e72 0x2584385815d0ace 0x209437f835114da) (w 0x157c1a58bf10b3a 0xa842ea87848747 0x1c842b280450777 0x1bfc1d1878f0072)))) (q (q (q (w 0xd2c0ae882517e2 0x1a5a1d1ca6d0abe 0x1c2c38084d10c76 0xf3e1a88a6d12c2) (w 0xf7622c80dd0c31 0x24241f0c59d0a6a 0xd4c1d1870109a2 0x29b42af89610e16)) (q (w 0xf8442843a386a2 0xd4c636870109a2 0xd4453689610e16 0xd2c2af83a30f06) (w 0xf84340878e87c3 0xe8e1a583a30f2e 0x14d41a5815d0775 0x29b41a885790c16))) (q (q (w 0xf8634087968777 0x1be4345876b11ee 0x1c2c01c87210682 0x29b41a8857912c2) (w 0x1141a588250dfe 0xa6c0e943bb8776 0x29b44b0868b0776 0xd2c2bc860b06a2)) (q (w 0xeec1e783e08777 0x82a1ddc34b0af2 0x13445de84590586 0x82e0af84d1179a) (w 0x29ba1e7c6890e0d 0x313437f804515c6 0x29b41a887930986 0x82a1f0c7010696)))))) (q (q (q (q (q (w 0x1c041f084d107ba 0xf761a58a6d06a6 0xe8c2b4862d06f1 0xd2c1ee88250dfe) (w 0x1a721bcc3bb0ff2 0x33406c84b108f6 0xb0c1e486f504ee 0x24240d584d50992)) (q (w 0xf86064863b03b6 0xd2c0ee86850e0d 0x28fc08843f387ba 0xf2437a869d0962) (w 0x197c57584d50992 0x3641f9865b0bba 0x16741f08797019a 0x209437f83790e42))) (q (q (w 0x57c1d183dd0c2e 0x1be41a0835314da 0x213c02243e18696 0x1bc43b5832f1472) (w 0x177400f8aeb05e2 0x196c26c84d50992 0x9dc161865f11b6 0x185c0af859d07c2)) (q (w 0x1bfc1bc87210192 0xd2c1d183dd104a 0x1be41a0835314da 0xfce3178ba487c3) (w 0xbc407b876b08d6 0x57c26c801f1422 0xf7441286ff02ba 0x1e5a00fc0450696)))) (q (q (q (w 0x7c435865d0fe2 0x57c53682770586 0xf74220834b0c2e 0x18f45e08a78803f) (w 0x1a7438983c90992 0x108400f80cd01b2 0xec438f837506f6 0x15f4022854104fa)) (q (w 0xde439083e117e2 0xd4c1a086f90192 0x1fe41ee88250dfe 0x7e1d1834b0776) (w 0x15f412089710379 0x5745368a6f008a 0x209437f8a730e52 0xd4c1d1834b07ba))) (q (q (w 0x9343b5401f803e 0x253432287190d12 0xd0437c801f0f26 0xeec3fc834b07ba) (w 0x5763858c7f003f 0xf3a0afc5870089 0x1c2c1a086f9049a 0xbc6385867d0e32)) (q (w 0x1dc21a5c8f907f1 0x6c0ae437991f2 0xcce3e4833282bb 0x2682013c1ed004d) (w 0x186c0e943a38072 0xe56076839483a7 0x17a21ddc3cb0afd 0x186401743cf8c4e))))) (q (q (q (q (w 0xf761278788805f 0x13ca17ec2fd0b55 0x163463243e18022 0xa06308828087eb) (w 0x21ea174c61905d1 0x17cc1e043f9803e 0xfee2c788d68783 0x6d2201c58d1289)) (q (w 0x146409141b58412 0x99e30a82668247 0x112012c0db0049 0x5b40224237846e) (w 0x8f611e804482db 0x11211fc23f0089 0x15f4022440f8b12 0x10662b780448827))) (q (q (w 0x112214c5770089 0xa7402242a18542 0x9061208044853b 0x112117c22f0089) (w 0x1fc02240818102 0x5ce0b9804480ff 0x11214cc2990089 0x63c022418d831a)) (q (w 0x6460c88044831f 0x1120cac1950089 0x5dc022417182e2 0x216042804482ef) (w 0x1120d6c1ad0089 0x64c02241b7836e 0xa9615280448327 0x1120ddc1bb0089)))) (q (q (q (w 0x6f402241c18382 0x67e0d0819e808b 0x21a0c0c1a10301 0x68415340878342) (w 0x6f62c789068343 0xd343178be10929 0x1ef2153c6ff069e 0x12a4153442f818a)) (q (w 0xa9e2bd84130af2 0x32424c842714bd 0x7c0888a6f01ee 0x18bc30b834f069a) (w 0x1bfc153841300f2 0x33dc17042a78af6 0x10ce26489ee884f 0x10de30c81750a71))) (q (q (w 0xee624f85d30771 0x148421081790a39 0x24cc38c8b150e42 0xfe41a683410df2) (w 0x18bc1ee444385e2 0x58c0fe81a50306 0x7c1a886190a72 0x110c3838079054e)) (q (w 0x7e60fc818083fb 0x110e30589250a72 0x136c26683751015 0x77c5fe81a50d66) (w 0x106c0b1870114c6 0x169c2e58537060a 0x1be40e881e30472 0x14fc1e983d90682))))))))) (q (q (q (q (q (q (q (q (w 0xbc41a8801f00f2 0xce44d3854483a3 0x166c16d84db099a 0x167448481ab0e02) (w 0x14e429b87190c2e 0x1e40e881810d0a 0xa9c0fe82f10682 0x14ca0e8c351003e)) (q (w 0x1c1a0fcc53903f2 0x1c0417881d10186 0xa9c0fe81f90c2e 0x2c0a0e8c351003e) (w 0x16bc4f28add027e 0x1c8458a85570e32 0x17ac30b870103a2 0x7c1a881fd03f2))) (q (q (w 0x746153834d05e2 0x18ac0fec1950ab5 0xd341a882398e42 0xa1c1784339854e) (w 0x111615582f0850f 0x6ac48482db0459 0x111438083050b3a 0xf4c1ec83410626)) (q (w 0xd4400f82a7086e 0xa1c0e8833905e2 0x7020d5c2f1048a 0x3e4258422d847e) (w 0x11b40648113021a 0x277426284c90dea 0x12a430b808d0a3a 0x1fe2122c3a10c62)))) (q (q (q (w 0xd0437c82450d02 0x1c02122c2f1003e 0x43414980c91612 0xd3c122849501ee) (w 0xa9c21b834d0c4e 0x2be2122c351003e 0x1a1438385cd1516 0xc142ce85a702c2)) (q (w 0x189c122870109e2 0x1be40d587190c66 0x10dc1e983d905e2 0x6ae1a8801f054e) (w 0xe8c07b82930e01 0xf4c1a7834d0932 0x91428a42878c42 0x6ac3fc828709e2))) (q (q (w 0x10dc1d083d307b2 0x7441a8801f054e 0x159c2b082388357 0xa9c1a683510356) (w 0x158c0bc870683a3 0x10dc007828312fe 0x1c6458a87210c66 0x8438082ab09a2)) (q (w 0xd0437c81d10dfe 0xd34178801f06a2 0x1a0428a4179854e 0x6ac2b28437050e) (w 0xf341e983d904d6 0xd4449283b90dfe 0x7c1a682a70ff2 0x2004335417982f2))))) (q (q (q (q (w 0x185c29c41ab8b66 0x12c408941d18826 0x16c423686f50192 0x271443984c509aa) (w 0x1bfc59d81750d26 0x1a0438c862310ce 0xd040d6889b0e3e 0x58c00f82f10df2)) (q (w 0xf4c1ec826b069e 0xc84306815b079a 0x23a413241ad8ff2 0x8437f42399836) (w 0x22fa135c567048b 0x197c32d84c50bc2 0x8e40b1853b0b3a 0x104c21b42398c2e))) (q (q (w 0x7f631681fc850f 0xa9e17886f90c65 0x155a182c5790885 0xd442dd89c9069a) (w 0xa8444d43138e32 0x1c041a6c3210673 0xd4400f8305054e 0x6944718720860b)) (q (w 0xb6c165825d0ad2 0x33430b823903f2 0x1be41a0807914de 0x33dc2208351003e) (w 0xbc4153870104d6 0x1c0412283050ff2 0x56c0bc4239854e 0xd4400f823903a2)))) (q (q (q (w 0xc4a0e8c2a70e02 0x9ec38f42398832 0x2341cf424583a2 0x91426a825d8276) (w 0x1c7c17886f90682 0x322c13641d183a2 0x28e41f68226848b 0x1e7c066869b0d2a)) (q (w 0xc46458cf70e26 0x189411c403185a6 0x1e340cf81ac844f 0x194415b828d03b2) (w 0xd3c1ec86090ce6 0xa6c345868103a6 0x23e4380824f0c46 0xe4178865306a2))) (q (q (w 0x6b60e887f90c1e 0x5e42bc815b0a71 0x1fe43078351003e 0x6b60d6871f03a2) (w 0x14841ff84ad06ad 0x1c040ee817883a7 0x1e4431c865d05e2 0xfe41a889330e32)) (q (w 0x11040e8861b05e2 0x1a1438c41dd8e02 0xbc40e883f91266 0xad20eec1dd0e0e) (w 0x82c29d859d0b92 0x7c30c817902b6 0x77417881d106a2 0x1c62093c12702b7)))))) (q (q (q (q (q (w 0x246437f4179844e 0xa1c09387010042 0x1c7c00f835103a2 0x84407401f82b6) (w 0x65420c804483bb 0x1b72113c2410417 0x16c16042398cc2 0x16e20d8521098a)) (q (w 0x105c34684bf0ed9 0xef41af85310bb6 0x23c0a7805a84d7 0x3d41358431085a) (w 0x7040b88175053a 0x842528631008a 0x9545ec889e80b7 0x8bc11b87dd03c2))) (q (q (w 0x18402d821f047e 0x12942b1810700fe 0x1e4c33080211066 0x1d32006c00d002a) (w 0x129202dc193033a 0x16c010800d0722 0x8dc0b88044801b 0x17418c81c880c3)) (q (w 0x20a403081e104aa 0xe6402988471896 0x159c3168bcb0a4a 0x3440786dd0472) (w 0x2d9a006c79300b6 0x19ac0ad85e1053e 0x87c022816302ee 0xc1c15c87dd065a)))) (q (q (q (w 0x11dc1488295053a 0x15642d78bcb108e 0x312c03081e104aa 0x16e3c9862d0a4a) (w 0x87c11f88df0fb9 0x16c51b8177008a 0x2472022cbcb108e 0x5c40dd405b80c6)) (q (w 0x18614e823f19ca 0xcc0db838702b5 0x20ec3fd824c8067 0x16c03087dd011f) (w 0x1564208839b008a 0x18b45e58525108e 0x203c36e82390ace 0x25dc14c40458f26))) (q (q (w 0x18c042815b070e 0x16e01084a5103a 0x1a3a030c29d0459 0xfa41ac40f58bce) (w 0x325c0cec457029f 0x1aec34886e70872 0x10407a8c6f0d6a 0x1fec089810d004a)) (q (w 0x37403087dd0742 0xa640ba81be836f 0x20cc2b1805b036e 0x8440e84a51372) (w 0x186c13b4045808a 0xb44257836080b7 0x3402241b781aa 0x1fec41d81b6801b))))) (q (q (q (q (w 0x33c64b869a808b 0x72620985da8383 0x8b601c868b0fa9 0x50e4068143104d) (w 0x11041b480ed08d9 0x65414e89ba81db 0x2b402680a88473 0x2a60458318809b)) (q (w 0x11c443c807b004d 0x9ae03d8802804f 0xb2c124811d03bd 0xa2a08ec6b70d8e) (w 0x2d620efc193020e 0x138c2a74137826e 0xa1e456813715ee 0x70a063c117018d))) (q (q (w 0x2c3c59241178482 0x5de0bb89888523 0xa7e214838f077d 0xade20782a10c6d) (w 0xae663181570359 0xb6e0788acb0f65 0xa42178c4eb02a1 0x84c0cf42918882)) (q (w 0x95c0828387051e 0xc4e0c681e08427 0x332a1a0c17510d1 0x177432d42cb8596) (w 0xa3409481ba869f 0x188c25082b6851b 0x104c0e142b78c1a 0xd540c683dc86a3)))) (q (q (q (w 0x5c0ae42ef85de 0x12a4248415d8022 0x1821afc39d0f76 0xd8603f815f0326) (w 0x1440f0816d0385 0x8436e4051831e 0x63e010881082db 0x64620c81911895)) (q (w 0x169420981750a6d 0x1440dd436999a6 0x64009801e80a3 0x225c51b4013803a) (w 0x5c42d386548033 0xe460b98274803b 0x1fa4402819b1025 0x64c083872c8737))) (q (q (w 0x66c407439d8532 0x74c28e439f8ff6 0xee616984d10747 0x134428e827903a5) (w 0x9e64c8883a83a7 0xba41378353080d 0x66a137c41302ea 0x2cf41dc880f167a)) (q (w 0x74a13cc67d04f2 0x23e4021839f169e 0x2fec06d83ea83a7 0x9e40e940db867a) (w 0x2f41d141d38cfa 0x31d2036c7e500da 0x1d427880f7155e 0x1b5205ecafb10c6))))))) (q (q (q (q (q (q (w 0x139c102822b023a 0xd0213cc8eb122a 0x9e41ce82990666 0x2074036811f017a) (w 0x18c425488170cfa 0x74c40188150ac2 0x17643238356817b 0x1bd40de81d50dca)) (q (w 0x11c6738b3b0792 0x1e0433e84cb103a 0x158405e881306ee 0x200c40b87e5102a) (w 0x32c2023c66703a6 0x1c8c22c40bd883a 0x134406e86b3056a 0x9c4653826e83a7))) (q (q (w 0x74c137c4d10532 0x1f4433e87dd0826 0x1143ae4047808e 0x9e633e880e808b) (w 0x1a82023c685008d 0x3f4012869b18e2 0xa4c4fd811319a2 0x2a4436542b5867e)) (q (w 0x27ec07e83970d42 0x37415a42e9804a 0xe8459e84710086 0xcce3338a56856b) (w 0x11c0af82b503a6 0xcfc59e82e883a7 0x44c08680dd19a2 0xfd404d42b581ba)))) (q (q (q (w 0x5a4050409b8596 0x29c459f83f50d72 0x1fcc04d80d909ce 0x81408e86d50456) (w 0xb4c273832f0656 0x205c33e881d0137 0x1292050c1d30fa2 0x57c061811d8cfa)) (q (w 0x2845f180a1008e 0xf61b2803c83a7 0xda036c06d0fa1 0xba6495827b07c6) (w 0x81420f86d30455 0x29c4195822307b6 0x277439a84e7122a 0x1f9440b84fd1256))) (q (q (w 0xe8433e881d05a6 0x2840e987d11026 0x28dc3f340a1808e 0x93c0ae81550fde) (w 0x48c0f841558532 0x31f42908501027a 0x1d7416080d712f6 0x19f43fd89f902aa)) (q (w 0x10c05080470742 0x36c19140d791f2 0xffc28b8a3b03d2 0x9bc06b40db92fe) (w 0x9bc3ee40d78142 0x134406d8a148247 0x208441187e9023a 0x11c1d080d708d2))))) (q (q (q (q (w 0x181410340d791f2 0x186429b853506a6 0x4400b812681b7 0x18c0e141278036) (w 0x3241978113043e 0x5d413883410586 0x35c2af813d8532 0x28433e81230142)) (q (w 0x48e26a835681af 0x284023815f0279 0x2072023c0d70fa2 0x2254086406d80da) (w 0x277401b40a184c2 0x11e3428046806f 0x26e206bc1270ef5 0x6545e54127832a))) (q (q (w 0x8e430281fc827b 0x11e09e804682ab 0x5761968cbb0655 0x11620e1c1870439) (w 0x2b6a0e9c26317be 0x1f415380f3076a 0x2cfc0ae407d8106 0x1bc34a869b19a2)) (q (w 0x43408980f901fa 0x7c616b823481e7 0x13e30c82f7009d 0xf60bf80830079) (w 0xdfc041c0670d29 0xcb40798b3f019a 0x81e19782cf19ee 0x1bc210ecce70561)))) (q (q (q (w 0x8e64fc86db011a 0x10e4137c35908ad 0x11c2b38278854f 0x11c59e820685ef) (w 0xf1c33e8832840f 0xbde2b182f7023a 0x11c47c8043040e 0xb8c2698a24840f)) (q (w 0x28da191c32f046a 0x189c1278295017e 0x186433e84a50eba 0x7ac0d18183017f) (w 0xcbc1618323170a 0x81c02388f90086 0x11c184830d05ee 0x193a103c333060e))) (q (q (w 0x2d3c141897f0866 0x10c19782d70d9e 0x1344184830d04f6 0x7c41974295840e) (w 0x1a141e387ce83e3 0xa0c219876085ef 0x11c5a78a7b12fe 0x81c191c4710086)) (q (w 0x81c47c892e840f 0x136c1fa4207852a 0xcb214ac65d0cb6 0xc8c199433d840e) (w 0x2d4219ec33d0647 0xcb4497406b80d6 0x81e47c8207067a 0x7be32e81ef0cb1)))))) (q (q (q (q (q (w 0xcca19ec3c704f1 0xbdc3ea800f0c66 0x159c2b184710086 0x2f5c007433f808e) (w 0x11c2b385630faa 0x1f8a1abc33f125e 0xd5c19f892f086a 0x894021890a867f)) (q (w 0x8e40ae4359967a 0xcac162859482bb 0x2cf447c804306b2 0x11c1038221044a) (w 0x57659e815c8473 0x242a1b2c7fb0335 0x51a1d1c7fb044a 0x6e20a3c50114d6))) (q (q (w 0x133c2a585210bc6 0x60c0a386f50b72 0x1b2c16382af017e 0x199c4fc8a7b0e2e) (w 0xd941d1832b0586 0x10c33e88330ff6 0x81c112822111f2 0x36a05fc0470472)) (q (w 0x7fc2bd808b0582 0x5ec161873d073e 0x228419585a70cfa 0x87c06b80bf060e) (w 0x81c11488f90086 0x15c2045c239008e 0xa0c29080b5083a 0x28f436786d10de6)))) (q (q (q (w 0x89405acb4f09a2 0x11c05fc2290442 0x23e4021808b040e 0x2d408e408b8646) (w 0x24bc1148221044a 0x11c47c80430116 0x2d4419408b840e 0x8a411082250cfa)) (q (w 0x22c2b18357105a 0x572045c207008e 0x81c19e847706b2 0x11c47c80430116) (w 0x2fa05ac333023a 0x4a05fc8f90086 0x4762f6864b04b2 0x143c28d88c10025))) (q (q (w 0x169c1f7415d89e2 0x192c489811d0026 0x57406b85c70e4e 0x16ec26885690182) (w 0x476103821f0116 0xebc1d584f700d5 0x176c05e841b0a36 0x47445082f70b4e)) (q (w 0x16ec10f80d701a2 0x2fc497804309a2 0x23e40238207016a 0x22c58a83710ad2) (w 0x22a035c08b08ee 0x2d4035855f0272 0x13a035c06b067e 0x20c088408b8192))))) (q (q (q (q (w 0x20e0668233167e 0x68447584e70142 0x205c31882d319ee 0x19f440e83250fca) (w 0x8ca050c06b008e 0x1bc11940b594c2 0x227a05fc113021a 0x2bc0d1801f0306)) (q (w 0x9dc071816b02fe 0x186419782c314c2 0x2912057c0c9049e 0x34644283f5069e) (w 0xc9c06883c50245 0x1aa435a80bf015e 0xc34219830907b6 0x47c3f28817015f))) (q (q (w 0x20744de832500da 0x346023806b0cfa 0x44c086806f072d 0x5042808094823b) (w 0x38c1cb81450166 0x286c1b98022812b 0x9dc0b18779012a 0x93c30c811d0192)) (q (w 0x25636586a50d5e 0x307c1108a390586 0x3441968b770656 0x47c3f288170142) (w 0x20744de832500da 0x286023806b0cfa 0x93c365808b0239 0xcb44758c1f0442)))) (q (q (q (w 0x26f405083071142 0x35c33e881d00da 0x205419287e5102e 0x20a036c04700d6) (w 0x2bc05f808399ee 0xc2045c9bd060e 0x205c17440318442 0x1ac0368813102a)) (q (w 0x28618482b080db 0x297432e880309aa 0x88439384230c72 0x139c195832f060e) (w 0xb4c2dd87e5102e 0x11c036867d103a 0x1b4409847700d6 0x277412e40af80d6))) (q (q (w 0x1f9440b80b389fa 0x2bc035867d103a 0x8741e38802815f 0x29c4273832b061a) (w 0xb4c03687e5102e 0xafc47d40bf80d6 0xf6c442870d07fa 0xe344ee851f14e2)) (q (w 0xcac197822105a6 0x13c43f2881709ce 0x204c035804705a6 0x2bc33e881d017e) (w 0x1b6036847700d6 0x2ddc02b80b51269 0x139c01840af8452 0x19f440e82d3065e)))))))) (q (q (q (q (q (q (w 0x204c3f2881708ee 0x20542b38803078e 0x1ac023806d0ac6 0x23467386e08063) (w 0x1f42023c4331422 0xc603580310d0a 0x1ae03c888d008d 0xdc41d2891d0f75)) (q (w 0x2d603a833680db 0x1c434d8c170005 0x43408980fd01f2 0x44c099800399a2) (w 0x17e16c805e817f 0x1b0c534806d15d1 0x189c22781110226 0x7a068c0310882))) (q (q (w 0x4600d8011002e 0xeb200bcb530eb9 0x2364258401b8962 0x1b424c86c301ee) (w 0x8401840d786e2 0x324c0bb8a36823b 0x170c0c680a70846 0x44209867d03b2)) (q (w 0x28dc262859e8247 0xdc403684990a42 0x4ce01884410c4e 0x19c409cc5230a91) (w 0x78433d82550b5e 0x189c0b081231226 0x4401886170882 0x15244a383aa8247)))) (q (q (q (w 0x14d429b852306a6 0x48c11b85a702e2 0x19f430b84130266 0x295c33e80450062) (w 0x19f43338833101e 0x11c4021809a8247 0x100c2cd41338246 0x17942514141838e)) (q (w 0x5762a88549028b 0x6242a587c30289 0x78c0b0815d06f6 0x1b04333821d0b72) (w 0x23436b87150dea 0x35a0a2c43319ce 0x35e01884410c4e 0x182409cc5af0271))) (q (q (w 0x7844898255169a 0x4e429a415d8022 0x8dc2d381710bb6 0x35c4f8841b02ba) (w 0x1b940a081450402 0x189c04684330dea 0x11c40218441089e 0x339c20980310c2e)) (q (w 0x4e634287d481af 0x1f3a0a2c6850f95 0x51406b815d8d0a 0x35e09181330272) (w 0x33411980b50221 0x81400184e701b2 0x2d616989150656 0xc429084c500ed))))) (q (q (q (q (w 0xd8c04283c30836 0x2dec56d80f703a2 0x35c0af849b1462 0x4f401884410c4e) (w 0x9545d08bac80ef 0x445a680a70b82 0x324c0c68912814f 0x11e2053c011014e)) (q (w 0x5b408e86850136 0x11c402180310cfa 0x28da03bc13d00ee 0xb94134827502e6) (w 0xe7414c824f0c36 0x9a4436849881af 0x48e008861b0882 0x41400f80f10721))) (q (q (w 0x93c14c839d0246 0xc403b86850c36 0x185c2a940778c4e 0x1e41bf8a6e8247) (w 0xe5c16286ca8267 0x4cc110822505c2 0x10c3ee8a1119ee 0x203c2b38b9b08e2)) (q (w 0x4ce33e868500ee 0x2e6c238804300d5 0xcaa09cc0770266 0x113c4df88070116) (w 0x20a0a2c4710086 0xcbc19580f3044a 0x4e43e782d30107 0x1dc5cd84710086)))) (q (q (q (w 0xc401086850266 0x70c4b287788267 0x1b8c37486910d7a 0x2c413e802b06b6) (w 0x564210811100da 0x1e423b883314de 0x189c2b3867d0ff6 0x1dc0188441089e)) (q (w 0xc4010813304f2 0x44f680d080db 0x1dc2b38079008e 0xc340ea40d18086) (w 0x1bc451c832f065a 0x10cc538808d0792 0x11c4068413999ce 0x1b401080771736))) (q (q (w 0x28e2068c1330062 0xb0c1968221012a 0x29c405781450116 0x26fc02f8043089e) (w 0x11dc40389bd0fc2 0x3bc027816108e2 0x1f84127805f0e9e 0x3440ae803100ee)) (q (w 0x4cc018806d0042 0x1de16c80d280db 0x324045ccd30125 0x1b74419851f017e) (w 0xe8428785110062 0x25603684f10ff6 0x17bc1ca883902f1 0x15742ac84830732)))))) (q (q (q (q (w 0x25420c81950b76 0x189c018804509d2 0x10c288850f0026 0x1b433e866708e2) (w 0x35a022c66714ae 0xc4022867d0d0a 0x139c15840458c4e 0xb4c195830d0612)) (q (w 0x139c1868a2a812b 0x254195832f14e2 0x3f445a409585a6 0x2be0898111019a) (w 0x2bc03885d10961 0x10cc04a87cb0dea 0x4c1ef8afb011a 0x1b4288850f09e2))) (q (q (w 0x1a142388043008a 0x143c1b48012808b 0x114018806d0a22 0x324262808a808b) (w 0x13c40188a6f0a3a 0x114036850f0a22 0x203c404809a812b 0x8404a87cf0cfa)) (q (w 0xb4c13c40bf8062 0x1f3c40487e10106 0xc405f8021012a 0x279c13c40838d0a) (w 0x147426281530e9e 0x2540418cd309e2 0x1b428880310a1e 0x223c16f801e812b)))) (q (q (q (w 0x220c02a80ef07e2 0x1ff4440835d16ea 0x20c30d80950936 0x4c01884410c4e) (w 0x4403685110a1e 0x1b6281881e80ab 0x492041c1690d25 0x25628f841d074e)) (q (w 0x2cf402a883f0335 0x140c6818094817f 0x44c0388069017e 0x25602a80dd0db6) (w 0x207a036c05500da 0x1f9440b8055049a 0x12c412584a2817f 0x83c37a80af043a))) (q (q (w 0x18ec56e884b0992 0x205c0908689103a 0x107428e89dd0fca 0x1b405f87d10a3e) (w 0x1b602a8095103e 0x9ba04ac24d0f9d 0x133c56088ed0dca 0x37440487e10a42)) (q (w 0x7a205fc81109fe 0x202427f80bf0a32 0x93205fc0dd1022 0x15440888090fc2) (w 0x1a3 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,32039227741695747815751700),(3,1121517267924459668),(5,207993875794555023565875363844),(6,9298203939530951565417),(7,106110992842804),(8,163),(9,14631420108),(11,1134992876326264854),(12,623986767421777680465673551924),(13,119989724848320537445285906),(14,127007888613416),(15,9798992004),(16,1745097),(17,180229),(18,46732801024005),(19,1139477233024032821),(23,869295895099056180),(24,17114497145),(25,7932847639952155000872),(26,139649050722388),(27,58281029255255),(28,2040039),(30,7416298264146329247796),(33,876630),(34,1148536110600233000),(35,4612163440124493111300),(36,262470492037476336642019180553),(37,2150098845719447346883893393530886),(38,7674638256168252833927),(39,801735851965055028),(40,4705979597358883394684320961953832),(42,17114521721),(43,2751627281),(45,7859159749997756579892),(46,1107994922492248199),(47,68723906453533),(48,1044941227563221032),(53,4612163440124493209641),(54,968390476237971509),(59,37782842901499849178685469),(61,139102516093015),(62,67103315993866863192481845),(63,110510113611816),(64,79723788017704),(65,10773137254018569101316),(66,110510113595432),(67,900795251014271017),(69,8117549295362765340820),(70,647241),(71,138546988941377),(72,97926828689894800309157892),(73,990910129817288852),(74,7379562390438378274882),(75,8781505959783715446919),(77,563008231900094504),(80,2535563666717071398197714701631532),(81,8523364153085176357026),(82,990910129816895621),(83,42373807869563397918113436562399346728),(84,7121303489051693817997),(85,35738087759892),(87,32040002613040382371864584),(89,68726590988354),(90,37782842901499849178783784),(92,76473634987712128990503090),(93,572025878327337013),(94,6174662729),(95,628933989753218130666607132676),(96,15503909071),(97,1044903838731477045),(98,106115691200564),(99,7748474770410060284051),(101,14647831753209508339741),(103,1824004582758588422),(104,968383879168196673),(105,32039227741695748285472797),(109,71335183493280218613456948),(111,5132053815797784514623326726635605),(112,46733271146501),(114,86321663205428),(116,117107988783156),(117,86321663090740),(118,73752592532275843491405957),(119,117108525670452),(120,117107988668468),(121,3911007016939516403732),(122,25692330236676303277309956),(129,119687567144357779625836585),(132,136352394887288),(133,262470492369517729968791396374),(139,8560118002702353498152),(140,986374640124461203),(141,1769950940997263366),(142,17114407033),(144,1040443),(145,972895731307413637),(147,127008023060520),(148,105016045478050),(150,467994533489602041545992814728),(151,1121518367436087446),(154,29140346839060),(155,7969952819826344042629),(156,4612163440124493307945),(157,68726590988360),(158,17114652712),(160,37782252628212986235281461),(161,9150548940839411572830),(163,5302108186),(167,1459217411391135748),(168,120960709206217),(170,9408884439712303423528),(171,972895731307823239),(173,118207298977924),(175,15638011944),(181,1315079681447600132),(183,4362584109),(184,11611185192),(186,11073388584),(189,11611185204),(190,1062977068563013765),(191,11074052148),(192,774709854475821097),(197,88859885123832280323784710),(198,11745419304),(199,139652271947848),(200,1108012517094187048),(201,11208286248),(202,15503515688),(203,262468980437430412743142637609),(204,9298122889581065871412),(205,58279821123650),(206,97926422866033726263033860),(207,1035923583015108649),(208,1116998273119723561),(213,4686022491058282971183),(214,80273342496888),(215,1787969188669866002),(216,9408843900169972523205),(217,9003074085040836747317),(218,572014334193311791),(219,477417848747499549),(221,8560118009300832780328),(222,20937592538597162213973322438581534738),(223,8560118003803140194344),(224,14942277077604128309252),(228,1071986467646341160),(231,307041168638452088749129302044),(233,71335183060891221059059732),(234,15089999660526313381934),(235,9335043411426850447508),(237,69827176489039),(238,138552760303688),(239,968378385838432296),(240,102266259734690),(246,1139537163924217958),(247,68727664771117),(248,37782842955543044707188777),(249,963840145017552961),(251,37782842955546893065134121),(252,73753035303663857673084969),(254,1044962122311188520),(261,1040428281952796712),(264,126457260597391),(265,74357424376948685458685993),(267,117112150016204),(269,1144032512986611838),(273,17614096561584327188257083269163991089),(275,1040421683607961640),(278,16710942784),(279,11879702568),(280,106115355779234),(281,32038969482774016138862596),(282,32039670463553516509429801),(286,106114751537192),(287,12953460776),(288,11879456808),(290,314468809722737119636060708882),(294,69826102444097),(295,1466420),(296,9002853371271070253108),(297,12013690932),(301,8523359642333554999349),(307,626472017524212373508851015732),(308,74357940782199958098051124),(309,9334953287748799856712),(310,314468808947969358342756909062),(311,97926127704614449493213188),(312,12616892456),(313,9002857885867223187508),(314,9002839868169239298100),(317,753751),(318,544975691784421417),(320,9335092943325028974645),(322,68727664787533),(323,631415616694129672019758039197),(324,8523538497),(325,104465954029718),(326,4990047223805073521080934774095912),(328,609136020532996767301737037958),(329,5704687638),(330,37783433251350104408178732),(331,1044962121573064870),(332,12415565864),(333,16711622708),(334,12953526312),(335,571993588077164205906357977128),(336,16711622696),(337,262470492037476332792856092678),(338,136901613223976),(339,97926127677590649216065540),(341,8523849813),(342,16644776003),(345,1044962122311327879),(346,3911092589181532545064),(347,136903493492776),(348,40878142403239150834415185849102663800),(349,1139548159443697837),(350,35738154770449),(352,138552693456989),(357,68723436593172),(358,139652339761278),(365,1121514519010517044),(366,21103644626026187005890030216103100434),(368,32039227741695748285472772),(369,307041168527758110209454997532),(370,9298118361792853803060),(371,65894427067769522454855813),(372,7114383447),(373,139100906020916),(374,1139514621251829917),(375,9076667382907902787624),(376,1139528917520556189),(377,139101174472756),(378,869298643609600157),(380,46734143561769),(381,139100905775156),(382,9334845229950213267601),(383,8389320789),(384,7932969240992062554164),(386,9187446902900583858229),(389,6308880457),(393,837764099899408424),(396,106115691282594),(397,1121531561642491944),(398,136352931709012),(399,130857387614409),(400,16712015912),(404,1040449724912885926),(408,4095636603756207259692),(410,8043748802220925706402),(412,1121523864994226216),(413,69827377504309),(416,101165002293288),(421,68177841807427),(422,136903627808808),(424,828759099466383400),(426,869298643609600052),(431,5172628536712087457319986635391110),(432,110513871708200),(437,136353804877944),(439,68725181480989),(444,68177841971287),(446,135255434059974),(449,77078171553884201188122744),(450,1139537713949221070),(451,118209849376915),(453,1810559),(457,1121517267924459716),(458,8043753310768690602117),(461,963886881912471638),(462,118206560108584),(472,468418346611146793),(473,14905541226988472541225),(475,2576128482901764983543864599035908),(477,127008224485581),(480,65289853495511063467188277),(484,15053020595190753755202),(487,9408875425917187055816),(488,136903627710648),(491,414377898989232148),(496,7674683292164526555269),(499,626471413061253001856599474333),(505,968371787560828991),(507,9187478468785342161058),(509,33551455035463848864268334),(513,4021795574921199894572),(514,4686036001855554265096),(517,68727664648261),(521,1908776),(524,15638257704),(529,1148548762098712766),(531,32039227741695748285571113),(532,128108608430120),(535,1107991622078087220),(537,1024091),(542,6308945939),(543,9408956492909435781240),(549,314474552821518694062750154812),(560,85771907293237),(564,117661972824128),(567,9261364524272049627284),(570,8523377663884393971776),(571,1892404),(576,9335160513813657854130),(580,572008835024666671),(582,122608969900183),(583,136902620020800),(587,73752444949314405024374917),(594,138552828133500),(600,1787969188669833225),(601,828760197904244788),(606,262470492037476336642019180548),(608,628949711360505988119847649435),(613,5839118409),(619,2515281262251538928556884510162948),(642,572013783632502857),(644,1040450275608535175),(670,1071984270166614182),(673,562996687497764905),(674,69827377872919),(682,68725651234869),(686,1148545463832068262),(694,29140413915141),(709,7933059331129169125523),(712,9335016377178527531072),(715,1842020080779714564),(716,105011749593141),(719,990910129816969349),(762,9335183032362355490978),(771,8389042205),(780,2007092),(783,40135731363845),(793,68726590971957),(794,8523849793),(801,69825297096763),(806,1062973771168653364),(817,1107976772160757789),(828,4095636594410358423596),(833,1220630),(840,1751936540138848260),(841,3557064723),(845,1823994134176776196),(847,2515281262251981731508037960089628),(848,178283314408939000453610389508),(849,12953526324),(851,563000535318700052),(853,3252501),(854,8523571229),(860,3252517),(864,3252519),(865,609133602644441471966394261512),(867,1769972931565568044),(868,1787960941393371154),(869,1783483730447679532),(870,123314344715807602564997186),(871,1819512527466643500),(872,1842030525603495980),(878,9298194951023394496617),(882,3252549),(883,3318085),(886,1117002666804060180),(887,46733271195701),(888,14942340130748496445506),(890,14610298737421724516418),(891,3318109),(894,262470492148165809933201719312),(897,69826371108911),(898,2515281262251981731506388558430236),(903,15503908999),(908,1143994578694602878),(910,16040058967),(914,1071983719337238694),(921,1044962119492427926),(922,8389378139),(931,134155922415817),(940,2150190462048247420007041680424964),(946,15053020596840490975298),(947,104465953792135),(948,9335178535360335151292),(951,117110941655092),(956,468430988847120391),(959,1135012671898640540),(960,56630687899667),(963,14905541226988472623148),(972,572025875709927444),(986,1139514621251829812),(987,1117012568181407864),(988,614092010897349625797971738676),(989,9408839394920943370390),(990,1107991623957135412),(992,139101174267956),(993,554003234286264358),(998,5030582340612753309935096401281144),(1013,69823350874141),(1015,828760198508224564),(1018,314467601055266502029913276420),(1020,1116972980930379896),(1036,5132053814589264807153480976900284),(1052,9003002018649833971859),(1054,8523726913),(1056,69827377635407),(1061,69827377741886),(1062,463918595878494230),(1066,712774),(1068,9408812373322977894601),(1069,3800358080444436389896),(1070,69827377684545),(1071,9076874549041592393878),(1080,2576128491364540927291646260854788),(1081,69827377872983),(1084,139103723774005),(1086,1040449725718405270),(1087,702644564997996597),(1090,262470492037476332793191841836),(1096,1107986675349504063),(1097,626471413061253009550160543838),(1099,959367887646138420),(1100,9335025395928627650708),(1101,1121523864994226360),(1102,9335020892328060756020),(1104,140200551743650),(1105,8523571262),(1108,46733808001044),(1109,1144045712428294318),(1110,1148536116775346377),(1112,8523522077),(1115,69825901289545),(1116,7969952819276588228756),(1121,4058752127208035762198),(1125,8560262144832491298952),(1128,4021858611570007154696),(1130,563000536660975669),(1134,9261310487124506099878),(1135,8523358256),(1137,2150190453584585897409895756611588),(1138,262470492258846274375257702404),(1141,68723839320117),(1143,6912925769),(1146,1040464),(1148,712789),(1150,9224471042172615540923),(1151,65289853509024612403519621),(1152,9076897086833690337467),(1153,712724),(1154,32039854985043498058162180),(1156,69827377856604),(1157,32039670463553517516062761),(1158,17047478477),(1159,90713266470932),(1160,88255421988844984502124548),(1163,468400752277356551),(1164,5839069225),(1167,1712220),(1168,136903559987286),(1171,136903559659584),(1175,140202094542912),(1176,68726724984883),(1177,1040476),(1178,2751643665),(1183,8523358268),(1188,102266460979345),(1193,990910679572848773),(1199,16711139452),(1200,139103792021668),(1204,46732801359908),(1209,17047404639),(1210,69825297104947),(1213,6308929565),(1215,8389378133),(1219,563000534983155732),(1221,98410317651988),(1222,5838905363),(1224,105561505751093),(1227,40135731519517),(1228,118761685827731),(1230,1117010915222388856),(1233,8486484173537817460935),(1235,314470321470415540720478142508),(1236,9076667380160198443158),(1238,968382232652865668),(1243,463922444504735766),(1246,68723839180841),(1247,1035937873579024425),(1249,69827377684542),(1250,8523579479),(1253,127008023036070),(1260,9076626837864524267571),(1262,770125),(1266,69827377872958),(1268,382843355748802580),(1270,2751700997),(1274,1842008535035191302),(1275,8523571285),(1276,745557),(1277,696339),(1288,4899282966),(1291,123315045764143296235012162),(1293,468396903785209861),(1296,9408965508355497582782),(1302,1040453574143418569),(1304,9076798001594171465878),(1307,1135025313731870844),(1308,14905446628855839596585),(1310,68725651284027),(1312,5704589317),(1316,119688342092276252969287709),(1320,8523702366),(1321,69825297129531),(1322,139654956302400),(1323,8456732736),(1327,9003002018100078477460),(1330,8523825231),(1331,69827377504315),(1334,108312969494662),(1335,4899282964),(1336,8389140539),(1337,57179504148497),(1339,292763115857453076),(1341,218258762907689),(1345,74961592143371466978656376),(1350,5839069191),(1357,127558852821167),(1359,972895731106521223),(1361,136903425753172),(1363,752158315127275528),(1369,136903425769556),(1370,139654889177183),(1373,1135017066924834897),(1375,14942434715137905098818),(1378,6375858184),(1385,32038674249289998237229062),(1390,69827377872990),(1405,6308831249),(1406,515044718533180521813973803150),(1407,101166210342935),(1422,6493974569610265034833),(1426,9076770979996407218326),(1428,1148522370530853014),(1432,139101711401124),(1436,14610298740171107565634),(1437,8389353559),(1438,5704802357),(1439,1783483730917580844),(1443,110621398427152135985020977),(1444,9003002018649834406021),(1445,9187469459386929922181),(1449,3557007382),(1454,8523538499),(1458,66525352976425),(1459,118207835963539),(1461,9335178530960543547549),(1464,9076770979996205965462),(1465,8523538514),(1467,35738288988177),(1474,35737148137501),(1479,57179504140296),(1481,69827377520690),(1485,109959283499049),(1493,712771),(1494,968378385436033174),(1497,9335178535360133562461),(1504,563017029805056045),(1508,1139529467276009619),(1512,134156258173124),(1515,5839167541),(1517,15089914069593136472110),(1520,10134036521),(1522,9999818793),(1524,4685936917166730846270),(1526,68725181521973),(1529,8560226109437932273797),(1534,468414496642506788),(1535,46733808074805),(1547,14905446628856040955950),(1554,16979525696),(1557,1139532216055480348),(1559,32038674262801896899411984),(1564,2576121063724932449364843182899244),(1566,88253540411941717050294276),(1568,1144050652847546431),(1576,9261310487120478986302),(1578,9371900821290569179189),(1582,16980435108),(1595,88255237579957639766507524),(1598,5704491030),(1600,14905541226988472582185),(1601,9335151509363181977757),(1605,5838807047),(1608,4899110929),(1613,1035942826683719814),(1617,14905446628856040898589),(1621,51681946034185),(1631,66498779238544706290983045),(1634,8707908152267560771760),(1640,35737685041172),(1641,119861063303365),(1651,8389238857),(1657,5167980573),(1658,69823350825001),(1659,3557105669),(1671,1062977069368344687)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2614020 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x34406bc6890f9d 0x10405f897f101e 0x3741498113004a 0x1b602a806d1006) (w 0x224205fc6430ddd 0x10c12640d184ae 0x6ea099c471024b 0x8fc03082b30066)) (q (w 0x932019c525053a 0xfcc4ba41459736 0x84c38c4153848e 0x1c0c44241598c5e) (w 0x1a2404a415d934e 0x5a6276801282c3 0xa2c0f182550625 0xb3c61c416d851e))) (q (q (w 0x24120b9c0ab0656 0xb64f48265005a 0x21120bbc4ff0911 0x2afc18541798cfa) (w 0xcac1678c17110a 0x1fdc41b83110156 0x2d1c196418981ba 0xc3c06e850302e6)) (q (w 0x1c6c33e88450312 0x1a1c41b87f70de2 0xc3c0bb84c7099e 0x203433e88450312) (w 0x5ce26384cf0d0e 0x140c0c4c1c502b9 0x13fc2d8866e8373 0x1a1c33e8c408387)))) (q (q (q (w 0x1d945ed802c838b 0x237a016c4cf098e 0x1b5428f841f0456 0x13fc19582cf0d8e) (w 0x21143fb8837005a 0x71405583a10cfa 0xb6343817301ba 0x140c28f822311bd)) (q (w 0x1fdc41b84cf098e 0x2ac1d0867d108a 0x714016817701ba 0x1a1c33e884502e6) (w 0x2f6c3c38488805b 0x1c2437b893f059e 0x20dc38284df09fe 0x2bec39d40ab8fee))) (q (q (w 0xc444514173901a 0x30ba0bbc67d108a 0xb3c162809d0b66 0x24fc46f81730cde) (w 0x211418888370a06 0x82433c409d8cfa 0x19bc16782c5038b 0x140c188893f11be)) (q (w 0x5dc05583c5013a 0x19f4422811f0ca6 0xeec3db409d805a 0x206c010809c8157) (w 0x722016c687005a 0x1fac422409d8b46 0x1a1c016875b0cfa 0x11840a88290805b))))) (q (q (q (q (w 0x143c045417790fe 0x262c59441c78a22 0x39c2cc81ad0326 0x185c07681c70192) (w 0x210c169843f090e 0x29c0f180a081db 0xc342cf899d0f76 0x20dc07688eb060e)) (q (w 0x1d6c40d84d50fee 0x210c26884d9101a 0xf02053c4c5005a 0x2c94148805d06ce) (w 0x10fc2888395133a 0x288202ec3cf0c4e 0x2d241ca85ed0b82 0xf3c183805d1506))) (q (q (w 0x11043ad80a711d6 0x134426c88451036 0x176262802d1086 0xa1c3e688b90f6d) (w 0x110424d838310b2 0x12345d640a78022 0x15742ac853d0846 0x189c4758307032a)) (q (w 0x29c02e85bb0832 0x134440d84c5108a 0xb442184d90eb6 0x17601688430676) (w 0x2aca076c3cf0361 0x6c602e84d1069a 0x44183816d0f0d 0x6c619d81b082db)))) (q (q (q (w 0x22120e3c681108d 0xb3c16281c30372 0x133c263893f0622 0x1fec1908339103a) (w 0x71c01c88331076 0xb6016805d0362 0x176475830d0141 0x174050c225065d)) (q (w 0x1fdc41b805d85a6 0x2ae06080aa8363 0x206c01081b11019 0x29bc07688108363) (w 0x32424e80390676 0x441fb8393000e 0x1f9402e880281db 0x13540d880ed102e))) (q (q (w 0x176262802d09a2 0x13140a8833b1565 0x13540d8805d09a2 0x320202ec02d09a2) (w 0x237a076c4df0dee 0xc441e2866f038a 0x17433e884282a3 0x3b425580aa8363)) (q (w 0x24fc16782c502a2 0x1740d888450a06 0xb4418844f106e 0x228c34f851e81db) (w 0x54628183110386 0x1fdc41b81b1108a 0x3b6076844f00ba 0x3b406a80210dd9)))))) (q (q (q (q (q (w 0x168c0d940ed805a 0x1bb20d8c5250ad2 0x320c3db41b981ba 0x2434161837d0b46) (w 0x21141c7862b127e 0x2fcc4ce41c58cfa 0x1cec24c843100fa 0xc441618b771032)) (q (w 0x15cc1c7862b127e 0x19f442281c50372 0x4a03ec6110372 0x6e62d187471906) (w 0x134c3ad807d1061 0x17442180ed1036 0x20f2016c4c5005a 0x24fc16782c5134e))) (q (q (w 0x1fdc33e884500fb 0x133c263805d1086 0xb601680ed1036 0xe402e86871065) (w 0x131c03e40ed805a 0x20ec0a8407d899e 0x257c08f86870ff6 0x54602e802d01da)) (q (w 0x12740038b4b02ed 0x188401c81c58882 0x1a1c0e2881c838f 0x13140a886210072) (w 0x1f20a8c02d00ba 0x5444af86870ff6 0xb602e802d01da 0x188401c80150425)))) (q (q (q (w 0x176150831a802b 0xdc41a6807910b5 0x55c54f87cf0faa 0xe4c1a980390d16) (w 0x18340e38839060a 0x1f622084c51696 0xb403e868b0fa1 0x3b626887dc80fb)) (q (w 0xb4343807d0d16 0x5460168c2480fb 0x1a2c076c0ed0fa1 0xb403e849d02a2) (w 0xdd41bd82a280fb 0x2d24051817682af 0x110424d81d708ca 0x5de008862f0c26))) (q (q (w 0x7160c9805300c1 0xd9c45589a30391 0x6342948119032a 0xe1c5b380930982) (w 0x7140d680e704ae 0xa74317823f0882 0x7162cf84130c2e 0x77c0dd81710631)) (q (w 0x5c6008829d0326 0x14a420a840d0391 0x46404984c10f6e 0x6b4073825716ce) (w 0x71424c890d02e2 0x84209859f133a 0x8fc31784410c2e 0x6342eb806082e3))))) (q (q (q (q (w 0x22404082f5015a 0x4411f814b197e 0x199c0b8881a80c3 0x1d6c01687db098a) (w 0x20642184d109b2 0x147c0a582431639 0x14e02c805302e6 0x149c2948c9b1989)) (q (w 0x130411880ab0116 0x2d9c06381190126 0x14c0d680e704ae 0x842cf899d0932) (w 0x4431784410c2e 0x1d6c01687db098a 0x199c268881b09b2 0x1f40a888430a06))) (q (q (w 0x1664fa811280a7 0x1e431d81db0792 0x22438788308113 0x2263fb8837007e) (w 0x14a420a840d0bb5 0x1304118808b0a4e 0x2d9c06381190126 0x2240d680e704ae)) (q (w 0x842cf880d133a 0x18bc33384410c2e 0xcd2044c0111086 0x22402940ab8232) (w 0x135401687db098a 0x206c26c875b0992 0x544421808109a2 0xb43ed810900fa)))) (q (q (q (w 0x2a4026402d80fa 0x4411e829d03be 0x1f61928c2480a7 0x20627484e30025) (w 0x22b414384e90025 0x226008849b014e 0x2114053c02d1265 0xe2417340a98d0a)) (q (w 0x4dc042836307aa 0x31e01686a6815b 0x23ac37a813f035d 0x147467380bd0866) (w 0x210c06380cd017b 0xb405388450cfa 0x20343ed87f7106e 0x232c21f40a78152))) (q (q (w 0x44c07b80631462 0x126c3f58845021a 0x31e31780d50fb6 0xb406383d71035) (w 0x57c06a87db05a2 0x39c2c580aa818f 0x2a7c4ce801f092a 0x110424d80ad0c5e)) (q (w 0x2ae00880c70eb6 0x210c33e89331089 0x2ac40d80c797da 0x2a405387db005a) (w 0x8406a80a78dda 0x8405340ab8eb6 0x2a605487da814f 0x211433e80bd1085))))))) (q (q (q (q (q (q (w 0x20dc016880d1266 0xcec42140bd8fee 0x126c0448899108a 0x32406680a9017a) (w 0x22622080ab014e 0x22440d80c70151 0x440f04089805a 0x2a600882ec814f)) (q (w 0x2282055c01106a9 0x443da40bd8022 0x4de0088334818f 0x17d209fc01107cd) (w 0x444d641518022 0x31600880c482bf 0x28a094c0110251 0x444a440a38022))) (q (q (w 0x6b6008830082e3 0xae20d7c011085d 0x4414f41c58022 0x1460088050838f) (w 0xa320e4c01105dd 0x6d40d340118022 0x23543ef41d1830a 0x2fb440f41d9903e)) (q (w 0x24cc3ef41df908e 0x786044802d0d16 0x211a0f1c0890d02 0xcec0ec41e99266) (w 0xd34192868703d2 0x2fb4343880e83b3 0x2ec41941ff9006 0x138c28a4207906a)))) (q (q (q (w 0x1c3af812f16e2 0x284406480d501ee 0x7a416980bb130e 0x127434384410c42) (w 0x204419d880e800f 0x1e0ec8687000e 0x77c05d82f91039 0x7fc00381d90d0e)) (q (w 0x78c044802d000e 0x3152003c0890d02 0x1a1c01081e917da 0x224003802d03c2) (w 0x11ba003c0890d02 0x10a40aa402d8bda 0xf2425880588113 0x16659d84f91672))) (q (q (w 0x14940ca84190ab1 0x13f40a188308177 0xc72097c007104e 0x50e003882717ae) (w 0x55608984b11491 0x1cd408584d504f5 0x21e442180ff09fa 0x209c41b87f7025e)) (q (w 0x29ba097c007101a 0x141421083c913ea 0x132c27d8a8d0a3e 0x4be0a1812e83b3) (w 0x7a0a1c6871051 0x249a03fc08500fe 0x50c19d812f000e 0x1c4908007025e))))) (q (q (q (q (w 0x22dc3ea4085825e 0x2143ef812f0072 0x77c01087ce83bf 0x4bc340868b0fa2) (w 0x1620efc08511f2 0x27d4366405999ce 0x3dc0b68be883c3 0x2a3406680d90d36)) (q (w 0xddc481847d09f6 0x129427d82b7101e 0x1c419883b0ff6 0x21434381df0072) (w 0x5b609782a10c46 0x5b40ef885d0109 0x364066875882db 0x271426a8735021a))) (q (q (w 0x25ca0f1c80909f6 0x11f40978681000e 0x207c15b881106ee 0x20d40ef895f17da) (w 0x4bc340803902da 0x45c39f4007810a 0xd40898c9100c6 0x147426a81e117da)) (q (w 0x1c07d810100b2 0x207c15b88111676 0x257c3ff883f17da 0x77c34082a102da) (w 0x1e042812f0642 0x4ba02cc681031d 0x1a1c0974101845a 0x42c07d83b6822f)))) (q (q (q (w 0x81c26a84c919ee 0x1c54681171066 0xe441687ed0cce 0x3ee0808085025e) (w 0xe407d8021100d 0x246400340fb825e 0x29440ec4101810a 0x21ca085c4fb16ba)) (q (w 0x13542cb83c90b62 0x78c4e2873519ee 0x45c01084fb101e 0x21408080fb000e) (w 0x45e01087e081f7 0x13ec08b8a5101f5 0x1f4207dc101010a 0x1a2c04280fb11f2))) (q (q (w 0x205c1364117825e 0x23e4645898d0fca 0x214003811701f6 0x3ee12a80a6800f) (w 0x153208bc6810fbd 0x63c40f416d841a 0x4bc34080070202 0x1b0a003c08517ae)) (q (w 0x122042cafb09e2 0x1ab4089804981f2 0x20ca080c0d516a6 0x2cf43f2412f83da) (w 0x7661bd8090831f 0x109404241df8d36 0x1f4c220862b010b 0x1b440941e180ea)))))) (q (q (q (q (q (w 0x11441041e3800e 0x24bc4154045906a 0xd462e884683d3 0x20aa0f6c00700aa) (w 0x7fe003803100da 0x81e344824d0fa9 0xca106c7ed1066 0x243a019c1950832)) (q (w 0x18c07b820b02a6 0x54e0ca8113021a 0x4c33485a91a1d 0x35434f84ab0c82) (w 0x1cbc20d824102a6 0x23d404685031266 0x65414b844f03c2 0x2ea009c0330832))) (q (q (w 0x30ac1618c510ed2 0x4c0db893f0622 0x10640ca82970c5e 0x7a009c613041a) (w 0x1d2c61589531792 0x18c3318731044e 0x2e3c3e58a730a12 0x18c40098343055a)) (q (w 0x65414b862f000e 0x4e10680330832 0x4c3fd824d0fb9 0xe84036820d0066) (w 0x1a243e94013800e 0x1fa4126882902a7 0x113c0f640138026 0x7b633e882a83c3)))) (q (q (q (w 0x1140ff81e11052 0x2082022c3a1000e 0x1120f0c83500aa 0x81a009c0430026) (w 0x1c1d086dd0fda 0xacc5368bd08417 0x14942d18c5d04ae 0x18ac2af84750902)) (q (w 0xea447a42138c26 0x3ec05c421d8226 0x149400e808b1536 0x184c0ca82970c56) (w 0x198c615821d0192 0xcc00682970426 0x1c2af862b032a 0x23f2006c0130416))) (q (q (w 0x5442de80a7042e 0xd9c31680bb1536 0x14942d1801d17a2 0x157c00688290c26) (w 0x6c2006c0130416 0x1b4414808b8c22 0x1c1d0800d03c6 0x20a2006c0130416)) (q (w 0x32009c84700aa 0x2ea006c0450086 0x11c4097862d0e3a 0x211a022c00d000e) (w 0x9c0978045027a 0x36003800d08e2 0x1c1d08b9b040d 0x1b40034045905a))))) (q (q (q (q (w 0x116022800c8173 0x9f40c183711395 0x2f440b18353034a 0x159c30885a318ba) (w 0x1c00680bb80f2 0xdc446e40fb808a 0x9f40c181f50576 0xd4c0d2818109d6)) (q (w 0x2f440b1803b1026 0x168c62e808b0ad2 0x1e42b385250c22 0x3ec4cb8753000e) (w 0x24ca022c045001a 0x12ac1fe84210e0a 0xd4c669827d0762 0x185c040859f03f2))) (q (q (w 0x2e6c06085250ad2 0x265c3ae88331076 0x11441480b9089e 0xe84003800d0ace) (w 0x4c05d81e0808b 0x7b4003800d008a 0x11600380450026 0x11207dc61f0fe9)) (q (w 0xfea006c00d1232 0x212c2648841041e 0x24cc47a828515ba 0x1f2a022c63b0a06) (w 0x1fb43f480330676 0x6060068151808a 0x1c1d08b9b0089 0x3ea022c00d0302)))) (q (q (q (w 0x21ca07dc0ff0a16 0xd1c07d41818b1e 0x1f4a022c04516e6 0x20aa07dc7df00aa) (w 0x2120d8c6850066 0x6c407d407580ea 0x20fc0354085800e 0x2140f480550ffe)) (q (w 0x1140f0800d000e 0x4f44154085800e 0x29c4808cd2827b 0xd400e86170a72) (w 0x6440608419103e 0x154061862b0a4a 0x1c0f08419027a 0x2e6c4c88426803b))) (q (q (w 0x21419282d3003a 0x11400680070742 0x20b43f680b2801b 0x13f46558110803b) (w 0x34022c0ff10aa 0x1c036839a801b 0x3e406a815480db 0x1fec28180170eba)) (q (w 0x228c068801e802f 0x52c34f8a3700a6 0xa7400b811f00c2 0x1fec4148abb0c5e) (w 0x24cc262808d0d12 0x1b422788f50836 0x40200bc3a10086 0x140c4ee808d0086)))))))) (q (q (q (q (q (q (q (w 0x19a42d7809c80a7 0x904029869f0c82 0x5c3ee87cb0e5e 0x2bec20d806d089e) (w 0x140c49988f5011a 0x5e52b80430742 0x140c2198ce702b9 0x10c029c63b03b6)) (q (w 0x5c00687990596 0x15340d58ad280c3 0x1841a280050692 0x1c2b082cb0f32) (w 0x3400b80430c76 0x15542648140800b 0x1bd4472801a80c3 0x76c5e084c902ae))) (q (q (w 0x339c06680d901ba 0x14c00385610c76 0x339c0ed804300c2 0x140c4ec401b8c76) (w 0x1534317829d0306 0xd141a487e91726 0x1c2b080050036 0x20a002c00d002e)) (q (w 0x1b3c365869b0d72 0x1c403487990596 0xc544f240538226 0x1f2c3eb80530b66) (w 0x3400287cb0036 0x2340244005802e 0x10cc673810d0226 0x1c02a883f0ffe)))) (q (q (q (w 0x23425e401b83d2 0x364066843319ce 0x1543ff883f0036 0x1c00b800503d2) (w 0x6d4187832c800b 0x2b4c2788a52802f 0x18bc2a684410926 0xab459e87e90fca)) (q (w 0x5c09283450692 0x44c66880f700d2 0x10c2b08631021a 0x5e002800d000e) (w 0x1b9c34d84b103b1 0x110444c401b8d96 0xab43f487fb0e96 0x1c31881e3024a))) (q (q (w 0x35406e80c90742 0x14e37381de8093 0x6e2b0801b0d9d 0xcec0028049002d) (w 0x31dc2a54017800a 0x1a6c10182090d76 0xc11980f9065a 0x434089806900e2)) (q (w 0x3466880070ac2 0x15441f4003800a 0x5c00180499046 0x1543ff4003800e) (w 0xc2400d40618fd2 0x1c197832b040a 0xbf42d1813e80d3 0x1d4275873f0482))))) (q (q (q (q (w 0x18bc220875f006a 0x184c003856100aa 0x6c10081ed00db 0x7fc06e8069058a) (w 0x4c06c80cd0742 0x1c0248061036e 0x167c10d8bac80d3 0x1b43af818d09d6)) (q (w 0x91c0f6800700aa 0xcbc18381e504be 0x7fc03482cf02de 0x12403081b70742) (w 0x2d4003801301ba 0x5c02480610006 0xe003800d000a 0x10ec204816d0379))) (q (q (w 0x26dc42688c30bc6 0x1c3c083770ac2 0x344778002800b 0x5e09a81ce8007) (w 0x6a034ca6f0005 0x10c03c81d10242 0x1c2b083a11736 0x6e06680d901ba)) (q (w 0x2e6c2b080530d9d 0x37403c83a1000e 0x19a2029c0cd01b2 0x2442a3866b158a) (w 0x27d412f86e90bc2 0x2ff43bc81a503ce 0x36406e801b02ca 0x158403c83a11736)))) (q (q (q (w 0x1ac52b401b800e 0x6c02483a11736 0x8840d3406b800e 0x2e6c2b0805311c6) (w 0x36403c83a1000e 0xb141704053819a 0xe845cd806b00a6 0x1c00d804901b2)) (q (w 0x295c498825e80a7 0x23445fe822503ce 0x1a400d805302ca 0x1e4003800d0ac2) (w 0x3fc002401b8006 0xe840038b9b0216 0xe00680030036 0x1ab455f830b0de1))) (q (q (w 0x95c4d4400599e6 0xe12006c62f020a 0x140c381401b8182 0x434020811280a7) (w 0x20cc34487d480d3 0x21f401987ce80d7 0x317401d815e80db 0x43426280c914be)) (q (w 0x54c03680f71266 0xee03580030c26 0xec40980330fa1 0xcc3ee403b80d6) (w 0x1ac01d80339052 0xec04580328077 0x1a2407d403380d6 0x1c01980130077)))))) (q (q (q (q (q (w 0x32426281d68067 0x13940b4406b8a3a 0x934019406d8ed2 0x1d7c054806c80e3) (w 0xca439285fd0bde 0x6540fe8663052e 0x1543158811071e 0x7b400381e10832)) (q (w 0x1c01980710026 0x1f92019c0430006 0x266459e807f038e 0xab43f087e9071e) (w 0x1b600386310fda 0x3dc278806b0219 0x1f42035c87d145a 0x1b401940718d12))) (q (q (w 0x8425240338006 0x4bc12d847100db 0xc0198471004e 0xe2c5a44027800e) (w 0xce220849b0c26 0x24cc5e484c502ed 0xce0198a9f003e 0x83203ac0b70339)) (q (w 0x4ca03fc4710086 0x1a243e780030fc2 0x14c36540838006 0x29ec4ee86fd0802) (w 0x48447a850313f2 0x1a243e880dd00ae 0x63c23880430006 0x3040dc405380d6)))) (q (q (q (w 0x63c09940578c22 0x20c013805300d6 0x15452a405380fe 0xd41404085800e) (w 0x1c02a844f0146 0x1ccc0548056811b 0x3dc0db875f0ae6 0x3740308043021a)) (q (w 0x784408808d103e 0x684003847100aa 0x18c40298085064a 0x14e00380270006) (w 0x15e035808b00e1 0x20c02b82cf0141 0x15e029802700fe 0x23440f80dd14ed))) (q (q (w 0x784408868901f6 0x154238800300ae 0x14e0138053000e 0x23d439e841b11fd) (w 0x126c07b8a37126a 0x11c4009838f10fa 0xc540a34057800e 0x1ac436586f5022a)) (q (w 0x29ec09089f913ba 0x1544588ab513f6 0x2074009883b0ff6 0x203c003847100ae) (w 0x14c01388330006 0x16bc55a866880d7 0x59413185e1063e 0x374009805500d6))))) (q (q (q (q (w 0x1c2388057103a 0x9c001880f1066 0x21e40a9402780a6 0x14e0038027025e) (w 0x21e402987e903e5 0x14e0038027025e 0x4bc029887903d9 0x96a029c007004e)) (q (w 0x9c001812f00da 0x912013c053000e 0x2eca029c4fb087a 0x37413081d30586) (w 0x15e30881b30bfa 0x241433282c301c1 0x11541f484c5098e 0x17842f381db08ae))) (q (q (w 0x168c0d985fd00ae 0x35a035c0dd0c22 0x1aa036c0030042 0x10c05c80710af6) (w 0xc013806d08e2 0x1c61bc804280d7 0x1c238806b0075 0xec34484688077)) (q (w 0xcc3f0403b80da 0x18c4220824d055a 0x1c001803b00e2 0x1ae0c7824c8067) (w 0x1c01d80710066 0xbc415a881e8067 0x18440881b70ebe 0x11c402a80710066)))) (q (q (q (w 0x1b601d80070006 0x1ec03fc7e90499 0x1b401d806b000e 0x208a035c00700e2) (w 0x1ec0f6408386f2 0xb32045c007010b 0x1ac045808d8062 0xb72035c00700da)) (q (w 0x1b600385630d26 0xd4c02b80dd1151 0x2cc42bd85a31026 0x1b440281630042) (w 0x14e003807100a6 0xcc029834b0fd1 0xec0138003000e 0x2a7c0ac403380d6))) (q (q (w 0x184c220849b092e 0x207c06e80f280a7 0x20440db875f00a6 0x14fc23880550092) (w 0x2140464049800e 0x182024c0070092 0x68401980490696 0x18c401d832500d6)) (q (w 0xce0138003000e 0x37407a8c3d12d1 0x1b9c03a81c08077 0xec35a86bb0d22) (w 0x92400b403b81ba 0x15b407081d10352 0x3742b1806f02ce 0x1b9c0a74017800e))))))) (q (q (q (q (q (q (w 0x73c36783d717fe 0x3d44b4404981ba 0x1c06e85630ef2 0x94020803a80a7) (w 0x9606e810d0226 0x77201dc26b1009 0x106019881d0006 0x9201bc83b006d)) (q (w 0xcc3fd80410006 0x6143e18668804b 0x59402440578b66 0x2ad405f805700a6) (w 0x158c4588667002e 0x1a6a00bc0071076 0x1a437381c100ea 0x5c1498a410766))) (q (q (w 0xc02080dd004a 0xcc41d87fb004e 0x4c27e8036802f 0x1c0138033002e) (w 0x4ea012c151002f 0xc01280278302 0x1544084025802e 0x1543a94033900a)) (q (w 0x47441540378ebe 0xc01981e1024e 0x207a020c007004a 0xdc404440498062) (w 0x21544048991107e 0x5c001813b003a 0x4ea00ec0250082 0x27d2012c3251322)))) (q (q (q (w 0xf2437e879900ca 0x10cc26a815d015e 0x24cc28188f50242 0x76c02187e10083) (w 0x46409b40538c76 0x74010805280af 0x102029c003002e 0x18ec0ed8053031e)) (q (w 0xc00b801d0086 0x39c02b89988083 0x2b40ad821b0b16 0x7a402a849b06c2) (w 0xdc07d86330092 0xc02180410066 0x10600380170c0e 0x10419289910135))) (q (q (w 0x135450b4041802e 0x1b7c18b814880a7 0x147c350811b013e 0x8c0868381087a) (w 0x13f40e681cb0222 0x4ec07f88551756 0x5c00e8041004e 0xc02080250006)) (q (w 0x1cc057401d802e 0x135426488410dfa 0x8e499850311ea 0xc010818f0086) (w 0x8a012c017003a 0xc01288090fc2 0x8a012c01d002e 0xc0128b5d0302))))) (q (q (q (q (w 0x207a011c01d002e 0xcc01080310a86 0x7400b8003000e 0x2f5c40f401d8046) (w 0x4ea003c0070062 0xc012c0211012 0x8c00e8007002e 0xc17d8b6a8007)) (q (w 0x5e0478012800f 0x11c423b82e9025d 0x5e001883b002e 0x93c0d786a30031) (w 0x5c3ee88290c5e 0x11c40cc40198006 0xc00b87dd0032 0x225c074801e802f))) (q (q (w 0x93c14c839d0682 0x2bfc08640198006 0x31c064818d0656 0x9c41a085910586) (w 0x5d400c87c10532 0x760018017089e 0x18ac00d826718b9 0x58200dc0030b46)) (q (w 0x1ec01987e100e2 0xcaa011c0170042 0x145c28ca30f0e 0x1667a83a11736) (w 0x8c03883a10289 0x151c50d4027803a 0x47c17d800b1126 0x27b4438400b8006)))) (q (q (q (w 0xd4c13e800b0e92 0x32405880fd0126 0x24cc5378a11098a 0x2e6c22786190a06) (w 0x1f5400185670742 0x1c401380bb0b46 0x5c011801d0d12 0xbec06980368017)) (q (w 0x29bc064805b0586 0x2c01a80fb049e 0x1ec22780710d12 0xe845cd8055002e) (w 0x2e001801d0046 0x1a011c62f035d 0x324013c4eb005a 0x1ec0028a6f0ea6))) (q (q (w 0x143448590800b 0xec2d18083003a 0x842538017089e 0x2c0f686310016) (w 0x712002c01700f6 0x93c14d82db002a 0x1274310805d0017 0x5600180051086)) (q (w 0x176a00bc0f10245 0x23d40b9841b02e2 0x1edc09f85c50a06 0x16c1b3852f0c92) (w 0x22740038c83009e 0x186427580ef05f6 0x5433e88450b46 0xc002824f0042)))))) (q (q (q (q (q (w 0x14740e184d6800f 0x2844281831101fa 0x1c3ad89ed0226 0x19f400d88451062) (w 0x1e43fb8837002a 0x8440687db0032 0x18840054007800a 0x640028007093a)) (q (w 0x1400a807d0006 0x8bc02887f8800f 0x225c06382eb01d2 0xa6413883410826) (w 0x210c0018175049e 0x3bc013400b800a 0x32c52440158006 0x5e43fb883709f6))) (q (q (w 0x20342d180150eb6 0x209c01084a70042 0x2c0028843000e 0x440c982e4800b) (w 0x188c12782710682 0xc19082a502ea 0x24640ee400b800a 0x2c00280070286)) (q (w 0x1c3438004800f 0x94c0748274800b 0x2e0018016800f 0x100a003c003000d) (w 0x102c1d8401587ca 0x24240f7840307ca 0x9f200bc5670c76 0x11c50d802b0a8e)))) (q (q (q (w 0x284453785670a8a 0x147427a80168033 0x5e2b38079080a 0x6ec0df81290ecd) (w 0x6e00181930532 0x1c00f801d8826 0x93c14c88970c32 0x9e001817504e2)) (q (w 0x843f080950065 0xb602180030ede 0x9f40c585470a89 0x401580291436) (w 0x2c435586c101c6 0x33d453381110d96 0x1e40218a6f137a 0x643ea40018006))) (q (q (w 0x11dc002844f0002 0x2d943b7811f0086 0x66001802d004e 0x3ec5b280430271) (w 0xb400c80050ede 0x1f3a00cc003004e 0x3c3f0874f00be 0xa600180050042)) (q (w 0x10c03b8001006d 0x7a000c3a11736 0x6b40068897020e 0x1d4c3a486a3005e) (w 0x7a2015c003049e 0x5c07b80fb0046 0xe845cd84d91422 0x401580050006))))) (q (q (q (q (w 0x1422780190052 0x940024001804e 0x600080450002 0x9c0008021137d) (w 0x1fe2000c00308ee 0x9c40038897003a 0x93c30c81750532 0x75200bc0030002)) (q (w 0x132402982c90312 0x140c499893f09aa 0x76c3fb88370033 0x1423b88310c76) (w 0xf8200ec0030002 0x204098842b0132 0x8e00180ef014a 0x2d9c10a812b0259))) (q (q (w 0x26743fc80871652 0x1cec0b880970046 0x29c16185c3057a 0x5c30c825100b6) (w 0x93c02780bd0042 0x8e001800101de 0x964ce8aa71651 0x1e4011816302fe)) (q (w 0x20c440680170aca 0x13c05e802108ee 0xc00080ef049e 0x29bc025832e8047) (w 0xfc19283030552 0x7ec48f804c804f 0x1fdc41b80270476 0x9e15e873b0eb6)))) (q (q (q (w 0x93c05e8be11651 0xf2c57e40298006 0x12641af82111936 0xae317851d09e2) (w 0x193424385cf0845 0x9fc005836d02fa 0x169c11d802b133a 0x1dfc013819f0052)) (q (w 0x1cec22084770ca6 0x1d6c16c84d9057a 0x8400b880d000a 0xc940008023029a) (w 0x324127805b0006 0x203400b80790226 0x2e00180010042 0x5ec0bf80bd0049))) (q (q (w 0x1e4127800b02c6 0x20c440680170aca 0xc000802108ee 0x225c4ce82688017) (w 0x2114089800b0192 0x1e41278619003a 0x209c317880d002e 0xc00083250042)) (q (w 0x26a444b899c8017 0x2c3ed86a3005e 0x412788270c5e 0x246400b400b8006) (w 0x4010880d0016 0x18ec0ed80188003 0x1c00d801e8017 0x225c30c817504e2))))))))) (q (q (q (q (q (q (w 0xc000829b049e 0x10c3f48018800f 0x20ac410863b03b6 0x5c42e8058802f) (w 0xa6c34085791136 0xc00280010072 0x226c00380171232 0xe414d86810af2)) (q (w 0x1600180050002 0x143e98919091d 0x15e4345889b000e 0xc000829b0042) (w 0x18645d980da8003 0xb0c19540058006 0x168c4b085fd000a 0x148427a8014800b))) (q (q (w 0xf2003ca650a3a 0x23e40a140158006 0x660018272802f 0x186200dc0030d45) (w 0xc127401d8006 0x8e001816a8043 0x5fa012c00302f5 0xc17940278006)) (q (w 0xae00180aa8053 0x1ee2016c003018d 0xc25940358006 0xee00186c88073) (w 0x1f0201ec0030f79 0xc171403f8006 0x11600187ee8083 0x312023c0031221)))) (q (q (q (w 0xc23b404b8006 0x3e001800e809b 0xba027c00301c9 0xc14d402f8006) (w 0x15600180ea80a3 0x6ba02bc00302e9 0xc14c40598006 0x176001827080b7)) (q (w 0xe7202fc0030681 0xc0e440658006 0xb2416b83308007 0x1a6225884b13ca) (w 0x206a035c01706d5 0xc441540498092 0x3ec3ed406d904e 0xb40c6801080df))) (q (q (w 0x18c1a840118826 0x15c197821f0226 0x17c064805d0586 0x13c00f402d80b6) (w 0x16c02f8021008a 0xac0c681ba809f 0x1f44209802b847e 0x17402d80570002)) (q (w 0x443ee405f805a 0x16c02b80210006 0x1f4a008c02d00ba 0x4431784a5007e) (w 0xb402b800111f2 0xdbc3a4401180be 0x18bc0328003009e 0x17c016805d0586))))) (q (q (q (q (w 0x16c01540038022 0x1f4c47c805e8023 0x17420980110006 0x4ca001c02d00ae) (w 0x433e881f0fca 0x2422008c001103a 0x26f43688053000e 0x33d431d87e503b6)) (q (w 0x134000881514ce 0x12423880430006 0x207a003c0010022 0x11c402186810016) (w 0x4402688150fca 0x102003c001000e 0x894281812112f6 0x11c4021893f11be))) (q (q (w 0x2e001800719ea 0x70434d84cf054d 0x11a008c6e7019e 0x1b2c00886b900ce) (w 0x10c00182251472 0x42015c00708e2 0xc51c802b030e 0x4600384710086)) (q (w 0x29c10d821910bd 0x10c401280270bb6 0x2cfc39f82a9000a 0x88411282290022) (w 0x18bc0018021043e 0x168c00384710086 0x52002c57b0742 0x1cfc5d6821b00aa)))) (q (q (q (w 0x6a40d180730306 0xc1c16a81eb006e 0x14196832f046a 0x184021802114f6) (w 0x290423881e10ac6 0x1c0008031009a 0x66c01940058006 0x10c0098061000a)) (q (w 0x16238800b000e 0x2c00281791085 0x10e426d826e800b 0x33c34d81c114de) (w 0xc9c034400b8006 0x1b3c0058779122e 0x1b2c35c80230dca 0xa5452084710086))) (q (q (w 0x33d453389bd0c76 0x2e4a005c003000e 0x1b2c00580090076 0xc53389bd19ea) (w 0x29ea004c4710086 0x1b2c00485630fda 0x299c02689bd19ea 0x11c40218003000e)) (q (w 0x29c4081832c8013 0x1844de890b14f6 0x11c402180030012 0x65a004c007000a) (w 0x10c2688a3d044a 0x143fb800b88e2 0x7c400380090006 0x1423880430006)))))) (q (q (q (q (w 0x1600487f7000e 0x24fc1618be50031 0x74343895f101e 0x1402883d10042) (w 0xaac3ff40098006 0x4400580028023 0x1c00280090d02 0x237c0fb88108017)) (q (w 0x10c34080110016 0x1402883d108e2 0x160048003000e 0x1e00088f90091) (w 0xdac038828900fd 0x2631a80050002 0x4004800700d9 0x270c5514009800a))) (q (q (w 0x2400280011026 0x18d400b400b8622 0x2e00480050016 0x2482008c0011565) (w 0x2c008800511f2 0x1a0c01c40058012 0xf407b8107003e 0x6c017800d0c5e)) (q (w 0x43e888130096 0x1292004c0050042 0x431787d30d12 0x16c406f400b800a) (w 0x131453d87490dea 0x27dc2d1897b13ba 0x1f2c3ee85031266 0x460018005003a)))) (q (q (q (w 0x43c00f80c90071 0x16403c80f7020e 0x6c017800d001e 0x1f52009c0030042) (w 0x46002804d0022 0x3c00983a10735 0x10c000800b0022 0xb04499400b8556)) (q (w 0x267401a80450052 0x6c317803d020e 0x2c3ed88270096 0x140108001003a) (w 0x246400740098012 0xc00280010fa2 0xbfc035400391f2 0x11c400080031036))) (q (q (w 0x31f401b40038012 0x41c00f80450212 0xbc006805901ee 0x1b4037862f0036) (w 0xc02480050042 0xe00180070002 0x434380ed1265 0xc08b80050006)) (w 0x1868b000a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h15 h28 h44 h48 h58 h59 h64 h76 h91 h114 h120 h128 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u16 := (R u48 (R u15 (R u12 Z784 12) 15) 48)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u112 := (R u48 Z2435 48)
  have u50 := (R u114 Z2541 114)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2614020 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4102,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1129,(R u37 Z1961 37),(R u121 Z2941 121)⟩,⟨Z179,(R u91 Z1375 91),Z2200,(R u128 (R u120 Z3295 120) 128)⟩,⟨(R u12 Z521 12),Z1549,(R u48 (R u15 Z2391 15) 48),Z3703⟩,⟨Z930,Z1785,(R u114 Z2688 114),Z4003⟩⟩,⟨⟨⟨Z35,Z4126,Z35,Z35⟩,Z1187,(R u48 Z2022 48),(R u121 Z3028 121)⟩,⟨Z393,(R u91 Z1429 91),Z2263,Z3351⟩,⟨Z690,(R u91 Z1597 91),(R (R (R u48 (R (R Z2461 u16 16) u44 44) 48) u64 64) u176 176),Z3866⟩,⟨Z989,Z1818,(R (R Z2776 u50 50) u56 56),Z4022⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4161,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u120 Z1227 120),(R u121 Z2093 121),(R u57 Z3117 57)⟩,⟨(R u65 Z446 65),Z1496,(R u101 Z2322 101),Z3501⟩,⟨(R (R (R u15 Z745 15) u16 16) u143 143),Z1659,Z2600,Z3941⟩,⟨Z1040,Z1869,(R u120 Z2840 120),Z4044⟩⟩,⟨⟨Z139,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2154,(R u128 Z3188 128)⟩,⟨Z479,Z1524,Z2361,Z3613⟩,⟨(R u85 (R u65 Z875 65) 85),(R u114 Z1752 114),Z2655,Z3981⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u37 Z1906 37),(R u57 Z2925 57),Z4079⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4108,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u21 Z1133 21),(R u37 Z1972 37),(R u121 Z2945 121)⟩,⟨Z284,(R u91 Z1387 91),Z2205,(R u128 (R u120 Z3305 120) 128)⟩,⟨(R (R Z560 u76 76) u79 79),(R u15 Z1556 15),(R u15 Z2400 15),Z3749⟩,⟨(R Z957 u27 27),Z1796,Z2693,Z4007⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4131,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1199,(R u120 Z2043 120),(R u121 (R u91 Z3038 91) 121)⟩,⟨Z403,Z1447,(R (R Z2275 u76 76) u112 112),Z3412⟩,⟨Z698,(R (R (R Z1628 u28 28) u64 64) u160 160),(R u114 Z2573 114),Z3899⟩,⟨(R (R Z1015 u28 28) u148 148),Z1837,(R u120 Z2793 120),Z4028⟩⟩,⟨⟨(R u1 Z103 1),(R u57 Z1242 57),(R u121 Z2106 121),(R u121 Z3138 121)⟩,⟨Z459,Z1504,(R u48 Z2332 48),Z3519⟩,⟨(R (R (R u15 Z749 15) u16 16) u143 143),(R u37 (R u1 Z1678 1) 37),(R (R Z2615 u59 59) u179 179),Z3946⟩,⟨(R u21 Z1049 21),(R u37 (R Z1888 u5 5) 37),Z2851,Z4049⟩⟩,⟨⟨(R u12 Z150 12),Z1325,Z2166,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z495,Z1532,Z2373,Z3641⟩,⟨(R Z906 u50 50),Z1756,(R u120 (R u114 Z2674 114) 120),Z3987⟩,⟨(R u21 Z1080 21),(R u37 Z1910 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4113,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1157 85),(R u101 Z1996 101),(R u121 (R u114 Z2977 114) 121)⟩,⟨(R Z298 u69 69),(R u91 Z1391 91),Z2218,Z3318⟩,⟨(R (R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44) u140 140),(R u15 Z1563 15),Z2425,Z3816⟩,⟨Z969,Z1800,(R u37 (R u21 Z2719 21) 37),Z4013⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4151,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u120 Z1217 120),(R u120 Z2056 120),Z3052⟩,⟨(R u1 Z408 1),(R u21 Z1458 21),(R u37 Z2284 37),Z3445⟩,⟨Z713,(R u128 Z1639 128),(R u114 Z2586 114),Z3904⟩,⟨Z1023,(R (R Z1844 u44 44) u164 164),Z2823,Z4033⟩⟩,⟨⟨(R u65 Z117 65),(R u121 Z1268 121),Z2135,Z3155⟩,⟨Z469,Z1512,(R u48 Z2341 48),Z3525⟩,⟨Z830,(R u101 (R u65 Z1704 65) 101),Z2630,Z3950⟩,⟨(R u85 Z1060 85),(R u101 Z1892 101),(R u128 (R u120 Z2894 120) 128),Z4068⟩⟩,⟨⟨(R u12 Z156 12),Z1336,Z2170,(R u128 Z3239 128)⟩,⟨Z505,Z1538,Z2382,Z3661⟩,⟨(R u114 Z922 114),Z1765,(R u120 Z2678 120),Z3991⟩,⟨(R u85 Z1103 85),(R u101 Z1933 101),(R u121 Z2933 121),Z4091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4119,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1170 85),Z2009,(R u121 (R u114 Z2981 114) 121)⟩,⟨Z336,(R u91 Z1422 91),Z2222,Z3323⟩,⟨Z651,(R u91 Z1580 91),(R u48 Z2437 48),Z3823⟩,⟨(R u91 Z979 91),Z1811,(R u101 (R u85 Z2745 85) 101),Z4017⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4157,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u120 Z1223 120),(R u57 Z2074 57),Z3105⟩,⟨(R u65 Z434 65),(R u85 Z1487 85),(R u101 Z2311 101),Z3491⟩,⟨Z722,(R u128 Z1647 128),(R u114 Z2591 114),Z3913⟩,⟨Z1036,Z1865,(R Z2830 u56 56),Z4038⟩⟩,⟨⟨(R u65 Z127 65),(R u121 Z1280 121),(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u12 Z473 12),Z1516,(R u48 Z2345 48),Z3559⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1735 u50 50),Z2642,Z3956⟩,⟨(R u85 Z1066 85),(R u101 Z1898 101),(R u128 (R u120 Z2903 120) 128),Z4074⟩⟩,⟨⟨(R u12 Z161 12),Z1340,(R (R (R Z2193 u44 44) u59 59) u171 171),(R u128 Z3247 128)⟩,⟨(R u15 (R u12 Z513 12) 15),Z1544,(R u48 Z2387 48),Z3668⟩,⟨Z926,Z1774,(R u120 (R u114 Z2684 114) 120),Z3995⟩,⟨(R u85 Z1109 85),Z1957,(R u121 Z2937 121),Z4098⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4103,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u21 Z1130 21),(R u37 Z1962 37),(R u121 Z2942 121)⟩,⟨Z180,(R u91 Z1378 91),Z2201,(R u128 Z3297 128)⟩,⟨(R u15 Z525 15),Z1550,(R u48 (R u15 Z2392 15) 48),Z3742⟩,⟨Z936,Z1787,(R u114 Z2689 114),Z4004⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4127,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1190,(R u48 Z2026 48),(R u121 (R u91 Z3029 91) 121)⟩,⟨Z400,Z1431,(R (R Z2271 u76 76) u112 112),Z3352⟩,⟨(R (R Z693 u16 16) u142 142),(R Z1603 u79 79),Z2488,Z3868⟩,⟨(R (R Z1011 u28 28) u148 148),Z1824,(R u120 (R u114 Z2790 114) 120),Z4023⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4165,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u120 Z1228 120),(R u121 Z2096 121),(R u57 Z3118 57)⟩,⟨(R u65 Z447 65),Z1500,Z2325,Z3505⟩,⟨(R (R (R u15 Z746 15) u16 16) u143 143),(R u37 (R u1 Z1666 1) 37),Z2606,Z3942⟩,⟨Z1041,Z1870,(R u120 Z2841 120),Z4045⟩⟩,⟨⟨Z141,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2156,(R u128 Z3199 128)⟩,⟨Z484,Z1525,Z2362,Z3632⟩,⟨Z883,Z1753,Z2656,Z3982⟩,⟨Z1076,(R u37 Z1907 37),(R u57 Z2926 57),Z4080⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4109,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1140 21),(R u101 Z1985 101),(R u121 (R u114 Z2974 114) 121)⟩,⟨Z287,(R u91 Z1388 91),Z2213,(R u128 (R u120 Z3308 120) 128)⟩,⟨(R u12 Z567 12),Z1557,(R u15 Z2401 15),Z3756⟩,⟨(R Z962 u27 27),Z1797,Z2700,Z4008⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4132,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1205 u56 56),(R u120 Z2047 120),(R u121 Z3039 121)⟩,⟨Z404,(R u21 Z1449 21),Z2276,Z3415⟩,⟨Z700,(R (R (R (R Z1629 u16 16) u28 28) u64 64) u160 160),(R u114 Z2574 114),Z3900⟩,⟨Z1016,(R (R Z1839 u44 44) u164 164),(R u120 Z2794 120),Z4029⟩⟩,⟨⟨(R u1 Z104 1),(R u57 Z1245 57),(R u121 Z2109 121),(R u121 Z3143 121)⟩,⟨(R u12 Z460 12),Z1507,(R u48 Z2333 48),Z3521⟩,⟨Z817,(R u101 (R u65 Z1692 65) 101),(R (R Z2616 u59 59) u179 179),Z3947⟩,⟨(R u21 Z1052 21),(R u101 Z1889 101),Z2858,Z4065⟩⟩,⟨⟨Z151,Z1328,Z2167,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z502,Z1533,Z2374,Z3645⟩,⟨(R Z908 u50 50),(R u114 Z1757 114),(R u114 Z2675 114),Z3988⟩,⟨(R u21 Z1081 21),(R u37 Z1911 37),(R u121 Z2930 121),Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4114,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1166 85),(R u101 Z1997 101),(R u121 Z2978 121)⟩,⟨Z300,(R u91 Z1392 91),Z2219,Z3319⟩,⟨(R (R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44) u140 140),(R u15 Z1569 15),(R (R Z2431 u79 79) u112 112),Z3817⟩,⟨(R u91 Z970 91),Z1801,(R u37 (R u21 Z2720 21) 37),Z4014⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4152,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u120 Z1218 120),Z2064,(R u128 Z3091 128)⟩,⟨(R u1 Z411 1),(R u85 Z1475 85),(R u37 Z2291 37),Z3447⟩,⟨Z718,(R u128 Z1641 128),(R u114 Z2588 114),Z3905⟩,⟨Z1026,Z1846,Z2824,Z4035⟩⟩,⟨⟨(R u65 Z118 65),(R u121 Z1271 121),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3158⟩,⟨(R u12 Z470 12),Z1513,(R u48 Z2342 48),Z3545⟩,⟨(R u21 (R u1 Z836 1) 21),Z1712,Z2636,Z3951⟩,⟨(R u85 Z1061 85),(R u101 Z1894 101),(R u128 (R u120 Z2899 120) 128),Z4069⟩⟩,⟨⟨(R u12 Z158 12),Z1337,Z2181,(R u128 Z3241 128)⟩,⟨(R Z506 u76 76),Z1539,(R u48 Z2383 48),Z3663⟩,⟨Z923,Z1770,(R u120 Z2679 120),Z3992⟩,⟨(R u85 Z1104 85),(R u101 Z1936 101),(R u121 Z2934 121),Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4121,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1171 85),Z2011,(R u121 Z2982 121)⟩,⟨(R (R Z352 u69 69) u79 79),(R u91 Z1424 91),Z2251,Z3325⟩,⟨Z654,(R u91 Z1584 91),(R (R (R u48 (R Z2456 u44 44) 48) u64 64) u176 176),Z3824⟩,⟨(R u91 Z980 91),Z1813,(R u101 (R u85 Z2746 85) 101),Z4019⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4158,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u120 Z1224 120),(R u57 Z2076 57),(R u57 Z3106 57)⟩,⟨(R u65 Z440 65),(R u85 Z1488 85),(R u101 Z2316 101),Z3495⟩,⟨Z723,(R u128 Z1650 128),(R u114 Z2592 114),Z3915⟩,⟨Z1037,Z1866,(R u120 Z2837 120),Z4039⟩⟩,⟨⟨(R u65 Z128 65),Z1288,Z2144,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u12 Z474 12),Z1518,Z2346,Z3598⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1737 u50 50),Z2644,Z3958⟩,⟨(R u85 Z1068 85),(R u101 Z1901 101),(R u120 Z2908 120),Z4076⟩⟩,⟨⟨Z164,(R u91 Z1369 91),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3263⟩,⟨(R u12 Z516 12),Z1545,(R u48 Z2388 48),Z3670⟩,⟨(R u114 Z927 114),Z1775,(R u120 (R u114 Z2685 114) 120),Z3996⟩,⟨(R u85 Z1110 85),Z1958,(R u121 Z2938 121),Z4099⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4104,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u21 Z1131 21),(R u37 Z1969 37),(R u121 Z2943 121)⟩,⟨Z183,(R u91 Z1384 91),Z2202,(R u128 (R u120 Z3299 120) 128)⟩,⟨(R u91 Z554 91),Z1552,Z2394,Z3746⟩,⟨Z943,Z1788,(R u120 Z2691 120),Z4005⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4128,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1193,(R u48 Z2029 48),(R u121 Z3036 121)⟩,⟨Z401,Z1435,(R (R Z2272 u76 76) u112 112),Z3388⟩,⟨(R (R Z694 u16 16) u142 142),Z1606,(R u121 (R u114 Z2516 114) 121),Z3896⟩,⟨(R (R Z1013 u28 28) u148 148),Z1825,(R u120 (R u114 Z2791 114) 120),Z4024⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4166,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1229,(R u121 Z2100 121),(R u121 Z3132 121)⟩,⟨(R u65 Z450 65),Z1501,Z2329,Z3506⟩,⟨(R (R (R u15 Z747 15) u16 16) u143 143),(R u37 (R u1 Z1672 1) 37),Z2610,Z3943⟩,⟨(R u21 Z1044 21),(R u37 Z1873 37),(R u120 Z2842 120),Z4047⟩⟩,⟨⟨(R u12 Z146 12),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2164,Z3209⟩,⟨Z491,Z1527,Z2365,Z3635⟩,⟨Z894,(R u114 Z1754 114),Z2657,Z3983⟩,⟨(R u21 Z1077 21),(R u37 Z1908 37),(R u57 Z2927 57),Z4081⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4111,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1142 21),(R u101 Z1986 101),(R u121 Z2975 121)⟩,⟨Z288,(R u91 Z1389 91),Z2214,(R u128 (R Z3313 u112 112) 128)⟩,⟨(R (R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44) u140 140),(R u15 Z1561 15),(R u15 Z2402 15),Z3810⟩,⟨(R u91 Z967 91),Z1798,(R u37 (R u21 Z2710 21) 37),Z4011⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4148,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1213,(R u120 Z2049 120),(R u121 (R u91 Z3040 91) 121)⟩,⟨Z405,(R u21 Z1452 21),(R u37 Z2278 37),Z3417⟩,⟨Z705,(R (R (R (R Z1631 u16 16) u28 28) u64 64) u160 160),(R u114 Z2577 114),Z3901⟩,⟨Z1017,(R (R Z1842 u44 44) u164 164),(R u114 Z2797 114),Z4031⟩⟩,⟨⟨(R u65 Z115 65),(R Z1256 u27 27),Z2112,(R u121 Z3144 121)⟩,⟨(R u12 Z462 12),Z1510,Z2335,Z3522⟩,⟨(R (R (R Z826 u76 76) u79 79) u112 112),(R u101 (R u65 Z1698 65) 101),(R (R Z2618 u59 59) u179 179),Z3948⟩,⟨(R u21 Z1057 21),(R u101 Z1890 101),(R u128 (R u120 Z2887 120) 128),Z4066⟩⟩,⟨⟨(R u12 Z152 12),Z1331,Z2168,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z503,Z1536,Z2375,Z3649⟩,⟨Z920,(R u114 Z1758 114),(R u114 Z2676 114),Z3989⟩,⟨(R u21 Z1083 21),(R u37 Z1913 37),(R u121 Z2931 121),Z4089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4117,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1167 85),(R u101 Z1998 101),(R u121 Z2979 121)⟩,⟨(R Z323 u5 5),(R u91 Z1393 91),Z2220,Z3321⟩,⟨(R Z643 u5 5),(R u15 Z1573 15),(R (R Z2432 u79 79) u112 112),Z3820⟩,⟨(R u91 Z971 91),Z1808,(R u101 (R u85 Z2736 85) 101),Z4015⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4153,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1219,(R u57 Z2067 57),(R u128 Z3097 128)⟩,⟨(R u1 Z414 1),(R u85 Z1481 85),(R u101 Z2304 101),Z3488⟩,⟨Z719,(R u128 Z1642 128),(R u114 Z2589 114),Z3906⟩,⟨Z1027,Z1853,Z2826,Z4036⟩⟩,⟨⟨(R u65 Z125 65),(R u121 (R u91 Z1274 91) 121),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3168⟩,⟨(R u12 Z471 12),Z1514,(R u48 Z2343 48),Z3546⟩,⟨(R u21 (R u1 Z842 1) 21),Z1723,Z2639,Z3954⟩,⟨(R u85 Z1062 85),(R u101 Z1895 101),(R u128 (R u120 Z2900 120) 128),Z4072⟩⟩,⟨⟨(R u12 Z159 12),Z1338,Z2188,(R u128 Z3242 128)⟩,⟨(R Z509 u76 76),Z1540,(R u48 Z2385 48),Z3665⟩,⟨(R u114 Z924 114),Z1771,(R u120 Z2680 120),Z3993⟩,⟨(R u85 Z1107 85),(R u101 Z1937 101),(R u121 Z2935 121),Z4093⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4122,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1180,(R u48 Z2016 48),(R u121 Z3026 121)⟩,⟨Z353,(R u91 Z1425 91),Z2252,Z3327⟩,⟨(R (R Z670 u69 69) u79 79),(R u91 Z1586 91),(R (R (R u48 (R (R Z2458 u16 16) u44 44) 48) u64 64) u176 176),Z3825⟩,⟨(R u91 Z982 91),Z1814,Z2753,Z4020⟩⟩,⟨⟨⟨Z87,Z4159,Z87,Z87⟩,Z1225,(R u57 Z2080 57),(R u57 Z3111 57)⟩,⟨(R u65 Z441 65),(R u85 Z1490 85),(R u101 Z2317 101),Z3496⟩,⟨(R u15 Z737 15),(R u128 Z1651 128),(R u114 Z2593 114),Z3916⟩,⟨Z1038,Z1867,(R u120 Z2838 120),Z4040⟩⟩,⟨⟨(R u65 Z129 65),Z1305,Z2147,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u12 Z475 12),Z1519,Z2348,Z3602⟩,⟨(R u85 (R u65 Z868 65) 85),Z1749,Z2645,Z3959⟩,⟨(R u85 Z1069 85),(R u101 (R Z1904 u69 69) 101),(R u57 Z2923 57),Z4077⟩⟩,⟨⟨Z174,(R u91 Z1372 91),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u128 (R u120 Z3292 120) 128)⟩,⟨(R u15 (R u12 Z517 12) 15),Z1546,(R u48 (R u15 Z2389 15) 48),Z3689⟩,⟨(R u114 Z928 114),Z1782,(R u120 (R u114 Z2686 114) 120),Z3997⟩,⟨(R u85 Z1111 85),(R u37 Z1959 37),(R u121 Z2939 121),Z4100⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4107,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u21 Z1132 21),(R u37 Z1970 37),(R u121 Z2944 121)⟩,⟨(R Z191 u76 76),(R u91 Z1386 91),Z2203,(R u128 (R u120 Z3301 120) 128)⟩,⟨(R u91 Z558 91),Z1553,(R u15 Z2395 15),Z3747⟩,⟨Z946,Z1791,(R u120 Z2692 120),Z4006⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4130,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1196,(R Z2034 u56 56),(R u121 Z3037 121)⟩,⟨Z402,(R Z1446 u76 76),(R (R Z2274 u76 76) u112 112),Z3390⟩,⟨(R (R Z697 u16 16) u142 142),Z1608,(R u114 Z2570 114),Z3898⟩,⟨(R (R Z1014 u28 28) u148 148),Z1831,(R u120 (R u114 Z2792 114) 120),Z4027⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4167,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1235,(R u121 Z2102 121),(R u121 Z3137 121)⟩,⟨Z455,Z1503,(R u48 Z2330 48),Z3517⟩,⟨(R (R (R u15 Z748 15) u16 16) u143 143),(R u37 (R u1 Z1677 1) 37),Z2613,Z3944⟩,⟨(R u21 Z1046 21),(R u37 Z1878 37),Z2850,Z4048⟩⟩,⟨⟨(R u12 Z149 12),Z1319,Z2165,Z3211⟩,⟨Z492,Z1529,Z2372,Z3639⟩,⟨Z897,(R u114 Z1755 114),Z2667,Z3984⟩,⟨(R u21 Z1078 21),(R u37 Z1909 37),(R u57 Z2928 57),Z4082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4112,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1144 21),(R u101 Z1995 101),(R u121 Z2976 121)⟩,⟨(R Z296 u69 69),(R u91 Z1390 91),Z2217,Z3317⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z1562,Z2420,Z3813⟩,⟨Z968,Z1799,(R u37 (R u21 Z2716 21) 37),Z4012⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4149,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u120 Z1215 120),(R u120 Z2053 120),(R u121 (R u91 Z3041 91) 121)⟩,⟨Z406,(R u21 Z1455 21),(R u37 Z2281 37),Z3418⟩,⟨Z708,(R (R (R (R Z1632 u16 16) u28 28) u64 64) u160 160),(R u114 Z2583 114),Z3903⟩,⟨Z1022,(R (R Z1843 u44 44) u164 164),Z2806,Z4032⟩⟩,⟨⟨(R u65 Z116 65),(R u121 (R u91 Z1265 91) 121),Z2117,(R u121 Z3150 121)⟩,⟨(R u12 Z463 12),Z1511,(R u48 Z2340 48),Z3524⟩,⟨(R (R (R Z828 u76 76) u79 79) u112 112),(R u101 (R u65 Z1703 65) 101),(R (R Z2619 u59 59) u179 179),Z3949⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1891 101),(R u128 (R u120 Z2890 120) 128),Z4067⟩⟩,⟨⟨(R u12 Z155 12),Z1335,Z2169,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z504,Z1537,(R Z2379 u112 112),Z3651⟩,⟨Z921,Z1760,(R u114 Z2677 114),Z3990⟩,⟨(R u21 Z1085 21),(R u101 Z1932 101),(R u121 Z2932 121),Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4118,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1168 85),(R u101 Z2000 101),(R u121 (R u114 Z2980 114) 121)⟩,⟨Z332,(R u91 Z1421 91),Z2221,Z3322⟩,⟨Z650,(R Z1575 u27 27),(R (R Z2433 u79 79) u112 112),Z3821⟩,⟨Z972,Z1809,(R u101 (R u85 Z2742 85) 101),Z4016⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4156,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u120 Z1221 120),(R u57 Z2070 57),Z3102⟩,⟨(R u1 Z421 1),(R u85 Z1482 85),(R u101 Z2310 101),Z3489⟩,⟨Z720,(R u128 Z1645 128),(R u114 Z2590 114),Z3908⟩,⟨Z1029,Z1855,(R Z2829 u56 56),Z4037⟩⟩,⟨⟨(R u65 Z126 65),(R u121 (R u91 Z1277 91) 121),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3178⟩,⟨(R u12 Z472 12),Z1515,(R u48 Z2344 48),Z3557⟩,⟨(R u21 (R u1 Z847 1) 21),Z1727,Z2641,Z3955⟩,⟨(R u85 Z1064 85),(R u101 Z1896 101),(R u128 (R u120 Z2902 120) 128),Z4073⟩⟩,⟨⟨Z160,Z1339,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u128 Z3246 128)⟩,⟨Z512,Z1543,(R u48 (R u15 Z2386 15) 48),Z3666⟩,⟨(R u114 Z925 114),Z1773,Z2683,Z3994⟩,⟨(R u85 Z1108 85),(R u101 Z1939 101),(R u121 Z2936 121),Z4097⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4123,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1182,(R u48 Z2020 48),(R u121 Z3027 121)⟩,⟨Z360,(R u91 Z1427 91),Z2257,Z3328⟩,⟨Z671,(R u91 Z1592 91),(R (R (R u48 (R (R Z2460 u16 16) u44 44) 48) u64 64) u176 176),Z3854⟩,⟨Z985,Z1817,Z2773,Z4021⟩⟩,⟨⟨⟨Z88,Z4160,Z88,Z88⟩,(R u120 Z1226 120),Z2086,(R u57 Z3112 57)⟩,⟨(R u65 Z443 65),(R u85 Z1493 85),(R u101 Z2320 101),Z3498⟩,⟨(R u15 Z743 15),Z1653,Z2594,Z3917⟩,⟨Z1039,Z1868,(R u120 Z2839 120),Z4043⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2152,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z476,Z1521,Z2354,Z3608⟩,⟨(R u85 (R u65 Z873 65) 85),(R u114 Z1750 114),Z2647,Z3960⟩,⟨(R u85 Z1073 85),Z1905,(R u57 Z2924 57),Z4078⟩⟩,⟨⟨Z177,(R u91 Z1373 91),Z2198,(R u128 Z3294 128)⟩,⟨(R u15 (R u12 Z519 12) 15),Z1548,(R u48 Z2390 48),Z3694⟩,⟨(R u114 Z929 114),Z1784,(R u114 Z2687 114),Z3998⟩,⟨Z1128,(R u37 Z1960 37),(R u121 Z2940 121),Z4101⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
