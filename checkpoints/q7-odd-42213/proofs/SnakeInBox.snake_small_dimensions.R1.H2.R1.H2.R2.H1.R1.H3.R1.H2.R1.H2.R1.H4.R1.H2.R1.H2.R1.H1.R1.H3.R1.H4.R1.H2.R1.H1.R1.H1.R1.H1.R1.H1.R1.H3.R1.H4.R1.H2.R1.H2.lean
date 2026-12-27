import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s2639297 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 125358553464916) (lf 548871) (lf 548871)) (lf 15906250925) (lf 119311307415701) (lf 3547567)) (node (lf 6493974569610265067656) (lf 12282388631) (lf 53332690001999) (lf 3490135)) (node (lf 118209782210711) (lf 1441185969645944864) (lf 991345) (lf 10939990040)) (node (lf 123705863938193) (lf 1712333) (lf 2056419) (lf 1925283))) (node (node (node (lf 9463472261) (lf 126458870415456) (lf 9463472261) (lf 9463472261)) (lf 12819226791) (lf 9076770979996205891734) (lf 3440925)) (node (lf 1220629) (lf 136351657132184) (lf 1008928926708973774) (lf 3309933)) (node (lf 10404369013426501148690) (lf 55531042086981) (lf 68726792429645) (lf 86871887822876)) (node (lf 125905692598437) (lf 14027448519) (lf 140754200477912) (lf 11275165736))) (node (node (node (lf 11208417415) (lf 138553901154406) (lf 11208417415) (lf 11208417415)) (lf 132503030849705) (lf 12765696389844703002650) (lf 3211569)) (node (lf 117110136283283) (lf 4094124061) (lf 15504023779) (lf 3449251)) (node (lf 7010483411371519295630) (lf 127007486173319) (lf 7584211023) (lf 10603487262)) (node (lf 6715398561535624495238) (lf 132506252353743) (lf 141304224768237) (lf 136351522422836))) (node (node (lf 92918464454789) (lf 12282388627) (lf 16980386005) (lf 3424585)) (node (lf 47830433718279) (lf 139100905971869) (lf 1108012517094375590) (lf 3539327)) (node (lf 2214830105) (lf 1695949) (lf 141303419347121) (lf 12080021539)) (node (lf 1532077) (lf 14698586323) (lf 141304157634784) (lf 14362894422)))) (node (node (node (node (lf 1335429) (lf 131955623329876) (lf 1335429) (lf 1335429)) (lf 15906349229) (lf 1540282755446358086) (lf 3211543)) (node (lf 7674638256168252850312) (lf 12282405033) (lf 53332689936415) (lf 3318163)) (node (lf 18143619768341) (lf 175925887369248) (lf 893035) (lf 10201096216)) (node (lf 417827) (lf 13758931085) (lf 1859763) (lf 16644333688))) (node (node (node (lf 13221601413) (lf 136354475212896) (lf 13221601413) (lf 13221601413)) (lf 16040583343) (lf 136903762043093) (lf 3309861)) (node (lf 46732801122323) (lf 4228341811) (lf 193520556818464) (lf 3342703)) (node (lf 981886983818403986) (lf 125908377182341) (lf 132507057823949) (lf 98966515908636)) (node (lf 125905692565637) (lf 16040714439) (lf 8389615675) (lf 138549740404776))) (node (node (node (lf 1122313) (lf 16644923512) (lf 1122313) (lf 1122313)) (lf 132503030833297) (lf 1794203) (lf 3424565)) (node (lf 117108257235077) (lf 4094074909) (lf 130307497435301) (lf 3219847)) (node (lf 8191210140627843072142) (lf 5436399685) (lf 110620845065368920025317422) (lf 116558836432926)) (node (lf 3288670217) (lf 123709085556881) (lf 17249050861) (lf 14228570196))) (node (node (lf 42333143965709) (lf 33538661834773) (lf 16980385949) (lf 3260747)) (node (lf 87421443301523) (lf 1135011022429847708) (lf 843877) (lf 92368640737296)) (node (lf 2214797329) (lf 1695939) (lf 9445818464107209818288) (lf 1597603)) (node (lf 1925295) (lf 14698569875) (lf 3219847) (lf 15435874371)))) (node (node (node (node (lf 1597575) (lf 125358687682646) (lf 1597575) (lf 1597575)) (lf 4228259887) (lf 119311441748167) (lf 3424537)) (node (lf 1812127763) (lf 16711606441) (lf 6376054815) (lf 3473761)) (node (lf 1261025489527685128) (lf 1614019) (lf 1941739) (lf 123155503644696)) (node (lf 1466531) (lf 5436465223) (lf 16712130775) (lf 12215189544))) (node (node (node (lf 1105927) (lf 15772450916) (lf 1105927) (lf 1105927)) (lf 3288719377) (lf 136903762043033) (lf 3506473)) (node (lf 29138736029701) (lf 12819325107) (lf 15101321433) (lf 3539313)) (node (lf 10478020867438799912972) (lf 5839118407) (lf 139104127590605) (lf 117658213859356)) (node (lf 1368103) (lf 16040714383) (lf 16980598971) (lf 116560312827956))) (node (node (node (lf 22541666164741) (lf 138554572243056) (lf 22541666164741) (lf 22541666164741)) (lf 1466419) (lf 16846119067) (lf 3277117)) (node (lf 117110136348821) (lf 8389107741) (lf 1062975421309026468) (lf 3441021)) (node (lf 2214846493) (lf 581641) (lf 131407143362735) (lf 126454441230366)) (node (lf 11342766217) (lf 1008921229322190992) (lf 210014909087838) (lf 15436529766))) (node (node (lf 112710479126669) (lf 1387137825643986964) (lf 16980222109) (lf 3375445)) (node (lf 118208171548823) (lf 516155) (lf 991335) (lf 117657408552976)) (node (lf 88521357631641) (lf 1925339) (lf 1007667) (lf 14362632278)) (node (lf 3288703013) (lf 186922681647124) (lf 3293443) (lf 16107044931)))) (node (node (node (node (lf 2483101701) (lf 131955757547606) (lf 2483101701) (lf 2483101701)) (lf 7449600047) (lf 122609976533143) (lf 3195163)) (node (lf 12013723795) (lf 16711590041) (lf 123710025162911) (lf 3309923)) (node (lf 10268893321) (lf 1613893) (lf 1941613) (lf 15771828248)) (node (lf 55528894308389) (lf 7449731143) (lf 16577650871) (lf 117659019165736))) (node (node (node (lf 79187223900077411688054791) (lf 15435915366) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 3288670225) (lf 1008925627905638552) (lf 3244331)) (node (lf 46732801122309) (lf 16845856923) (lf 15101206689) (lf 3252619)) (node (lf 12684894365) (lf 6912794631) (lf 9298240007368015970476) (lf 10469859356)) (node (lf 127005875314855) (lf 7583965263) (lf 208915598884972) (lf 126455917625396))) (node (node (lf 2751668233) (lf 12282405043) (lf 16980336853) (lf 3506497)) (node (lf 17044108140563) (lf 103916399665309) (lf 131407143297191) (lf 3383707)) (node (lf 53328528793625) (lf 663561) (lf 62129856946225) (lf 136350046027806)) (node (lf 385069) (lf 5704933395) (lf 141304224751857) (lf 16644489336))) (node (node (lf 113810124972175) (lf 12685058213) (lf 1826911) (lf 3539285)) (node (lf 118208171532435) (lf 105015911309471) (lf 7584129065) (lf 138548129792016)) (node (lf 123705863954585) (lf 7315529805) (lf 2056439) (lf 15302156388)) (node (lf 4094009381) (lf 14564368595) (lf 3416479) (lf 16912449603))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 126458065109076) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12684992677) (lf 972894631594852500) (lf 3358983)) (node (lf 7674566190327676371080) (lf 12819292327) (lf 6510338135) (lf 3539287)) (node (lf 118209782145159) (lf 175926021685296) (lf 8121098281) (lf 92369177608216)) (node (lf 123705863905425) (lf 15906513101) (lf 2056403) (lf 16107044899))) (node (node (node (lf 11074084997) (lf 15033262176) (lf 11074084997) (lf 11074084997)) (lf 11745419407) (lf 9076798002144061472918) (lf 3490077)) (node (lf 15944596496403) (lf 136351657033880) (lf 1843297) (lf 3342701)) (node (lf 87421711769747) (lf 125908377247941) (lf 68726792429613) (lf 10469269532)) (node (lf 125906229469349) (lf 14966989007) (lf 2056315) (lf 15771959336))) (node (node (node (lf 13355901063) (lf 16107044971) (lf 13355901063) (lf 13355901063)) (lf 132503030849681) (lf 1827035) (lf 3227955)) (node (lf 86321931657349) (lf 8389107771) (lf 1876069) (lf 3506553)) (node (lf 8191075032088930599054) (lf 127008023044231) (lf 7584210991) (lf 92369580261406)) (node (lf 1384489) (lf 123709085573265) (lf 17249050875) (lf 138550545711156))) (node (node (lf 92919001391241) (lf 12550824083) (lf 15101239453) (lf 3162443)) (node (lf 47830836371463) (lf 139100905906333) (lf 1108016365720617126) (lf 83572547584016)) (node (lf 53328528777241) (lf 1679555) (lf 1153054011731837136) (lf 12080930868)) (node (lf 1925293) (lf 14295916691) (lf 141304157569248) (lf 15033983072)))) (node (node (node (node (lf 1597573) (lf 136353669906516) (lf 1597573) (lf 1597573)) (lf 15906218125) (lf 1540282755446358038) (lf 3277079)) (node (lf 7674638256168252833928) (lf 12282405017) (lf 6510338079) (lf 3375457)) (node (lf 13745439023113) (lf 565315) (lf 909419) (lf 13087473688)) (node (lf 811043) (lf 1941709) (lf 1728691) (lf 16912449571))) (node (node (node (lf 11074183301) (lf 138553498501216) (lf 11074183301) (lf 11074183301)) (lf 16040452239) (lf 119311441764505) (lf 3309863)) (node (lf 15944596496389) (lf 4228341787) (lf 1585320401457250336) (lf 3457393)) (node (lf 1286173) (lf 954875284410613892) (lf 132507057823917) (lf 12215091228)) (node (lf 125906229436549) (lf 13893165199) (lf 1007707) (lf 12215287860))) (node (node (node (lf 22541666164743) (lf 16912449643) (lf 22541666164743) (lf 22541666164743)) (lf 132503030800529) (lf 16846151899) (lf 3506485)) (node (lf 117110136316053) (lf 8389107765) (lf 129757741859012) (lf 3375485)) (node (lf 8191210140077751713934) (lf 581701) (lf 132507192058063) (lf 117658348077086)) (node (lf 10920688686960707141640) (lf 132505178579089) (lf 17249050813) (lf 14362787926))) (node (node (lf 9887797121270329483268) (lf 29140480991253) (lf 16980287693) (lf 3293515)) (node (lf 118207768879251) (lf 1135011022027194524) (lf 6913040425) (lf 98965710602256)) (node (lf 53328528744465) (lf 1794255) (lf 1153054011731607728) (lf 14227767331)) (node (lf 1925307) (lf 8043744303020015894674) (lf 3227907) (lf 15436636262)))) (node (node (node (node (lf 1335443) (lf 126458199326806) (lf 1335443) (lf 1335443)) (lf 7449485359) (lf 122610110881991) (lf 3473689)) (node (lf 5570224147) (lf 16711606425) (lf 123710025195735) (lf 3490145)) (node (lf 1261025489527668744) (lf 1630403) (lf 1958123) (lf 125354526933016)) (node (lf 1859747) (lf 6376005711) (lf 16712130743) (lf 11274838056))) (node (node (node (lf 1543577607) (lf 131956697071716) (lf 1543577607) (lf 1543577607)) (lf 7583703087) (lf 136904298930389) (lf 3522857)) (node (lf 46730922074117) (lf 12819325083) (lf 15101272273) (lf 3359091)) (node (lf 10805813403) (lf 6912860231) (lf 139104127590573) (lf 123155772080156)) (node (lf 10847144907794593103878) (lf 8781650092566125265038) (lf 16846119099) (lf 117659824472116))) (node (node (node (lf 1677795333) (lf 138555109113976) (lf 1677795333) (lf 1677795333)) (lf 3959857203) (lf 15101288661) (lf 3375425)) (node (lf 117110136283269) (lf 68723570810925) (lf 129757741613220) (lf 3506557)) (node (lf 53328528793629) (lf 663621) (lf 1080995317913600174) (lf 10604077086)) (node (lf 11879653541) (lf 1728595) (lf 210014909087806) (lf 1491051))) (node (node (lf 918828892453707908) (lf 1387141674136010772) (lf 1135030266031145164) (lf 3391829)) (node (lf 118207768879239) (lf 4228243487) (lf 8121016361) (lf 123154966773776)) (node (lf 88521357631633) (lf 1053962173398220994) (lf 811059) (lf 15033172003)) (node (lf 4094042157) (lf 1531270608053633044) (lf 3318163) (lf 16107724912)))) (node (node (node (node (lf 4630585349) (lf 136353804124246) (lf 4630585349) (lf 4630585349)) (lf 11879702695) (lf 9076798002144061571270) (lf 3277083)) (node (lf 12013756563) (lf 16711491737) (lf 123710025097375) (lf 3342691)) (node (lf 7969714099905612644488) (lf 5704884293) (lf 68727060930661) (lf 131951596797976)) (node (lf 55528894341157) (lf 5302181903) (lf 2039929) (lf 123156577386536))) (node (node (node (lf 11208302727) (lf 15772467302) (lf 11208302727) (lf 11208302727)) (lf 7583703081) (lf 1117012018962530456) (lf 3260715)) (node (lf 117108257235091) (lf 9224227824150620029082) (lf 9445746397715736690848) (lf 3375481)) (node (lf 6936696433977169445004) (lf 56630687948871) (lf 9298226494919463764140) (lf 131951865233436)) (node (lf 127004935774343) (lf 6510223437) (lf 1711436586065690684) (lf 12080472116))) (node (node (lf 84122371432583) (lf 12550840499) (lf 14698586269) (lf 3522881)) (node (lf 47830433718291) (lf 139100906021045) (lf 1108016365720846534) (lf 3408255)) (node (lf 2214846481) (lf 1477224662940811272) (lf 13577312605488510795824) (lf 138549069316126)) (node (lf 483373) (lf 6107619411) (lf 141304224751841) (lf 16912924796))) (node (node (lf 113811198828687) (lf 12148056213) (lf 53332690034775) (lf 3359063)) (node (lf 118209782145171) (lf 105015642808479) (lf 991333) (lf 85772107743256)) (node (lf 123705863954577) (lf 5436448781) (lf 2023651) (lf 15435874339)) (node (lf 7315365933) (lf 119311307530437) (lf 3449251) (lf 16913031292))))) (node (node (node (node (node (lf 1106053) (lf 14227955796) (lf 1106053) (lf 1106053)) (lf 11611185293) (lf 1761367) (lf 3383707)) (node (lf 7674638247921714299016) (lf 12282290327) (lf 53332690001951) (lf 3359067)) (node (lf 6715326495144419672198) (lf 175926021685280) (lf 925737) (lf 98966247473176)) (node (lf 303139) (lf 1679557) (lf 2056371) (lf 16107462768))) (node (node (node (lf 13221568645) (lf 15772418144) (lf 13221568645) (lf 13221568645)) (lf 16040452263) (lf 9076798001593970114710) (lf 3522845)) (node (lf 29138736029715) (lf 136351522816152) (lf 53332689952801) (lf 3211631)) (node (lf 102815008792731) (lf 117111747289221) (lf 110016382146554406048989228) (lf 10940022812)) (node (lf 125905424130181) (lf 16040730831) (lf 1024123) (lf 131952670539816))) (node (node (node (lf 13356032135) (lf 16108052592) (lf 13356032135) (lf 13356032135)) (lf 97318390276241) (lf 1794259) (lf 3375413)) (node (lf 99516339658901) (lf 68723570860085) (lf 7315693605) (lf 3539321)) (node (lf 8191210140627843104918) (lf 963883583311200390) (lf 7449927759) (lf 98966650126366)) (node (lf 26940786647049) (lf 132505178595473) (lf 139105067180221) (lf 1491011))) (node (node (lf 756688309476966532) (lf 6863008549520194945170) (lf 16980385997) (lf 3195211)) (node (lf 10256524826167014998022) (lf 851282596235411612) (lf 9076870067985174806694) (lf 85771570872336)) (node (lf 2214830097) (lf 1794253) (lf 1153054011731837104) (lf 1490979)) (node (lf 1433763) (lf 14698602707) (lf 3187075) (lf 15301640259)))) (node (node (node (node (lf 1204359) (lf 138552693194836) (lf 1204359) (lf 1204359)) (lf 8707709976289488437388) (lf 1540278906820018198) (lf 3375385)) (node (lf 1543675923) (lf 16711606453) (lf 6376087639) (lf 3408225)) (node (lf 1261025489527685140) (lf 680003) (lf 876643) (lf 116558433779736)) (node (lf 1351843) (lf 15906480269) (lf 1126035161941164210) (lf 16912769148))) (node (node (node (lf 13221666949) (lf 126459138850916) (lf 13221666949) (lf 13221666949)) (lf 1450033) (lf 136904298930391) (lf 3424553)) (node (lf 29139004497941) (lf 94905178124558541550665754) (lf 1585320401457250336) (lf 3482023)) (node (lf 85835946946058649289785356) (lf 1026932878448541828) (lf 139104396091597) (lf 13087506460)) (node (lf 6641602578041397330052) (lf 16040845519) (lf 1007675) (lf 12080144436))) (node (node (node (lf 1677795335) (lf 16913358972) (lf 1677795335) (lf 1677795335)) (lf 797232803100295312) (lf 14967070875) (lf 3522869)) (node (lf 99516339626117) (lf 4094009373) (lf 129757741858980) (lf 3391869)) (node (lf 1318945) (lf 4765294601) (lf 132507192058031) (lf 123155906297886)) (node (lf 11342766245) (lf 132506252353681) (lf 16980484285) (lf 15033876576))) (node (node (lf 86321394720901) (lf 1387141674136125476) (lf 14295867549) (lf 3342667)) (node (lf 87421443301511) (lf 1564735) (lf 925799) (lf 12214992912)) (node (lf 6509830169) (lf 1925327) (lf 1153054011597390000) (lf 14228414548)) (node (lf 1053944579064430754) (lf 1744981) (lf 3252619) (lf 876611)))) (node (node (node (node (lf 1597587) (lf 14362173526) (lf 1597587) (lf 1597587)) (lf 4228243495) (lf 119311441649815) (lf 3490073)) (node (lf 10134659219) (lf 12148088985) (lf 123710025195679) (lf 3514795)) (node (lf 10268893333) (lf 1728707) (lf 1925347) (lf 126454038577176)) (node (lf 1351717) (lf 7449747535) (lf 16577781975) (lf 13087604776))) (node (node (node (lf 4764803079) (lf 136354743648356) (lf 4764803079) (lf 4764803079)) (lf 3288703017) (lf 136903762026649) (lf 3162411)) (node (lf 46732801155093) (lf 16845889723) (lf 15101272225) (lf 3391859)) (node (lf 10537361549) (lf 6912925767) (lf 130307497500845) (lf 125354795368476)) (node (lf 127005338443943) (lf 1712209) (lf 1135045110511911098) (lf 123157382692916))) (node (node (lf 22541666230281) (lf 3557187603) (lf 16980386011) (lf 3408193)) (node (lf 6641530511650192507012) (lf 68723570810909) (lf 1892455) (lf 3539325)) (node (lf 18144022437905) (lf 5436383241) (lf 1974385) (lf 15771877406)) (node (lf 11342749833) (lf 5839167571) (lf 210014908956734) (lf 1925302))) (node (node (lf 87420906365063) (lf 12685058227) (lf 1135030266031079580) (lf 3424597)) (node (lf 118209782161559) (lf 516143) (lf 843817) (lf 131951059927056)) (node (lf 123705863954589) (lf 1679437) (lf 679987) (lf 15033720928)) (node (lf 3288702989) (lf 1531270608053633044) (lf 3326211) (lf 16643981379)))) (node (node (node (node (lf 2483134469) (lf 138552827412566) (lf 2483134469) (lf 2483134469)) (lf 12819243183) (lf 8191327264458147414166) (lf 3293467)) (node (lf 14161240211) (lf 100067639099544) (lf 122610245099679) (lf 3178861)) (node (lf 1269787) (lf 6778691653) (lf 68727060930637) (lf 136349643374616)) (node (lf 55528894275589) (lf 7449731087) (lf 3080313) (lf 125355600674856))) (node (node (node (lf 13355786375) (lf 131956831289446) (lf 13355786375) (lf 13355786375)) (lf 7583703057) (lf 1117015867454554264) (lf 3309867)) (node (lf 99516339626131) (lf 1548349) (lf 6913040483) (lf 3408249)) (node (lf 1302559) (lf 127008023109831) (lf 1957999) (lf 136349911810076)) (node (lf 127005875364007) (lf 7584096337) (lf 208915598884924) (lf 15772057652))) (node (node (lf 92918464454791) (lf 12148170899) (lf 16980336797) (lf 3547567)) (node (lf 17044108140551) (lf 139100906021021) (lf 1108016365720846502) (lf 3441023)) (node (lf 6509830175) (lf 647245) (lf 141303419363565) (lf 11274616867)) (node (lf 10994736881380318609442) (lf 5839151123) (lf 141304224686305) (lf 14227767363))) (node (node (lf 44533509398537) (lf 846776247694688404) (lf 6510338139) (lf 3408215)) (node (lf 100615985488007) (lf 105015844192430) (lf 8120999977) (lf 86871619387416)) (node (lf 88521223381137) (lf 7315497029) (lf 2023635) (lf 15436374118)) (node (lf 11879686309) (lf 14295916741) (lf 3482023) (lf 117661971955796))))) (node (node (node (node (node (lf 1204357) (lf 15772319828) (lf 1204357) (lf 1204357)) (lf 15906218149) (lf 52232641372183) (lf 3178765)) (node (lf 7674638256168252850316) (lf 9076653868811560468630) (lf 6510338127) (lf 3391835)) (node (lf 1253401) (lf 175926021586976) (lf 991273) (lf 12215058456)) (node (lf 319523) (lf 15906480325) (lf 1859795) (lf 16643981347))) (node (node (node (lf 11074117765) (lf 131956428636256) (lf 11074117765) (lf 11074117765)) (lf 12819226767) (lf 123709622509781) (lf 3227941)) (node (lf 46730922074131) (lf 4228358203) (lf 193520556818512) (lf 3285391)) (node (lf 120407194837147) (lf 125907840311429) (lf 139104396091621) (lf 92369446043676)) (node (lf 125906229502117) (lf 14966972615) (lf 8389615707) (lf 136350717116456))) (node (node (node (lf 7305658333200028598407) (lf 16643981419) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 132503030833321) (lf 2056411) (lf 3391797)) (node (lf 117108525703317) (lf 4094074925) (lf 59930162274341) (lf 3187075)) (node (lf 8191210140627843104910) (lf 1035941177349128326) (lf 7449927727) (lf 12215107614)) (node (lf 2751766537) (lf 132506252353741) (lf 16980598973) (lf 1597622))) (node (node (lf 1155085) (lf 1482805) (lf 15101173917) (lf 3244363)) (node (lf 10256777031044682629126) (lf 1135011022429913244) (lf 8121016421) (lf 86871082516496)) (node (lf 6509830173) (lf 1925325) (lf 1085498367919390896) (lf 1491107)) (node (lf 1532079) (lf 14430134419) (lf 3195139) (lf 15302418532)))) (node (node (node (node (lf 1335431) (lf 123159664394326) (lf 1335431) (lf 1335431)) (lf 1433647) (lf 1540282755446259734) (lf 3408153)) (node (lf 1812111379) (lf 12282306713) (lf 6376054863) (lf 3440993)) (node (lf 1261021641035644936) (lf 811075) (lf 1007723) (lf 117657945423896)) (node (lf 1368227) (lf 1695823) (lf 16712130791) (lf 98967321215016))) (node (node (node (lf 13221798021) (lf 15301697636) (lf 13221798021) (lf 13221798021)) (lf 3288719401) (lf 123709622509721) (lf 3457321)) (node (lf 46731190542357) (lf 16845873339) (lf 193520556703776) (lf 3506545)) (node (lf 10478020867438799962132) (lf 1630279) (lf 139104396091565) (lf 116558702215196)) (node (lf 8412490009117514285188) (lf 14966972559) (lf 16980599003) (lf 13087703092))) (node (node (node (lf 13745036271621) (lf 136355548954736) (lf 13745036271621) (lf 13745036271621)) (lf 1080961229026328744) (lf 14698569883) (lf 3522875)) (node (lf 117108525670533) (lf 8389107757) (lf 125909249589412) (lf 3416479)) (node (lf 18144022470681) (lf 663623) (lf 132507191861423) (lf 125354929586206)) (node (lf 11879653543) (lf 1080987069898670284) (lf 1153060609606910140) (lf 15302312036))) (node (node (lf 95118293082253) (lf 1387141674136125460) (lf 16980287645) (lf 3359055)) (node (lf 100615985504407) (lf 4228341791) (lf 7584145449) (lf 116557896908816)) (node (lf 6509830161) (lf 1794243) (lf 1007699) (lf 14362001443)) (node (lf 1417261) (lf 186922681647172) (lf 3260675) (lf 1597547)))) (node (node (node (node (lf 873787397950718084) (lf 15772336214) (lf 873787397950718084) (lf 873787397950718084)) (lf 4228243471) (lf 122609976631495) (lf 3522841)) (node (lf 12013707411) (lf 16711590057) (lf 123710025162959) (lf 3539297)) (node (lf 10805780631) (lf 1859779) (lf 2056427) (lf 10201423896)) (node (lf 29140078370853) (lf 6375989319) (lf 16577781943) (lf 116559507521576))) (node (node (node (lf 4764917767) (lf 138553766936676) (lf 4764917767) (lf 4764917767)) (lf 7583703085) (lf 136904298930329) (lf 3195179)) (node (lf 46732801187861) (lf 12550824091) (lf 17248821457) (lf 3506547)) (node (lf 10805813389) (lf 5839052807) (lf 139104127393965) (lf 126454307012636)) (node (lf 100616656707719) (lf 6510223439) (lf 2072701) (lf 125356405981236))) (node (node (lf 1677860873) (lf 11289668610479358230546) (lf 15101288605) (lf 3440961)) (node (lf 1237015) (lf 95509714816837451367415836) (lf 127008828350631) (lf 3359103)) (node (lf 2214846489) (lf 565257) (lf 62129856946257) (lf 131951999451166)) (node (lf 792726454291169416) (lf 6107603027) (lf 210014103650366) (lf 16107618416))) (node (node (lf 96217938927759) (lf 12148170917) (lf 1135026967093543068) (lf 3490133)) (node (lf 100615985488019) (lf 516127) (lf 925797) (lf 136349106503696)) (node (lf 88521357598865) (lf 5436448837) (lf 1666398938913718322) (lf 15301640227)) (node (lf 7315267629) (lf 186922681532436) (lf 3350935) (lf 16644595832)))) (node (node (node (node (lf 4630814725) (lf 125359358771296) (lf 4630814725) (lf 4630814725)) (lf 16040468655) (lf 9076798002144061571222) (lf 3391773)) (node (lf 7748434236364146507923) (lf 136351657132200) (lf 122609976598687) (lf 3244397)) (node (lf 10404224882845128286226) (lf 5704818693) (lf 68727060930605) (lf 138548666662936)) (node (lf 88255274378863047984037892) (lf 100949364644900102929432590) (lf 17249018073) (lf 126455112319016))) (node (node (node (lf 13355835527) (lf 136354877866086) (lf 13355835527) (lf 13355835527)) (lf 91882494582086001678942224) (lf 1794139) (lf 3326251)) (node (lf 117108525670547) (lf 4094124085) (lf 106993846205060452603936802) (lf 3424633)) (node (lf 52231030431767) (lf 118211393151111) (lf 7584211047) (lf 138548935098396)) (node (lf 127005875298439) (lf 6510223377) (lf 208915598770236) (lf 131953475846196))) (node (node (lf 84122371432581) (lf 12550856883) (lf 15101239501) (lf 3408201)) (node (lf 47830836387863) (lf 139100905971885) (lf 1071983720075411622) (lf 3506559)) (node (lf 18143888220177) (lf 12175328519692063703106) (lf 132507192107185) (lf 11275624488)) (node (lf 1433773) (lf 14430150867) (lf 141303956250849) (lf 14228676692))) (node (node (lf 114909770817679) (lf 12282388647) (lf 53332690034719) (lf 3424599)) (node (lf 118208171532423) (lf 4228358177) (lf 827433) (lf 10200834072)) (node (lf 123705863938201) (lf 14027432133) (lf 2023603) (lf 1335403)) (node (lf 12685025453) (lf 14564368581) (lf 3514795) (lf 123159530176596))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x102242ac3350811 0x1cf219dc33b0902 0x1b04347485788de 0x12a442dc61110b3) (w 0x217e2d285d490bb 0x4ea430c3d50815 0xfba431c203040a 0x1752432c5b90ade)) (q (w 0x19ec20748678ade 0x21a6088860d0c0a 0x1214207486b890a 0x21be05a826e90db) (w 0x1b32438c6d90cf5 0x21d634688738d9e 0x21e625488778b72 0x144001487b8a42))) (q (q (w 0x162426e487d8096 0x14fc2e9487f8afe 0x220e438860c9103 0x15d420548858816) (w 0x22261ea83f0910f 0x107420f8595068d 0x223636c86d69117 0x16f42ea888f8d96)) (q (w 0x224e2d284911123 0x107620e857d0845 0xb24211c0ad04dd 0x4a244ac5750afb) (w 0x21b244bc26104be 0x1b5c2eb486d81be 0x149c3db48998c0a 0x200244dc7bf0f86)))) (q (q (q (w 0x2276404880d0a4e 0x227e34686cf0c3d 0x167436b86d90d75 0x192436086209143) (w 0x229636786549147 0x1b5c453c6d90d15 0x15da455c4ad1153 0x1e9a359c6050d66)) (q (w 0x1752456c2950532 0x194c457c6050dae 0x22ce36086489163 0x1a3445ac6cf0ce5) (w 0x22e629384ca916f 0x22ee2fd86bf0b39 0x229e20488a70cf5 0x1a4a44cc8990d15))) (q (q (w 0x22fe32c88bd8d2a 0x1742460c8a50c8d 0x1b0433a48c38b4a 0x4c41fa8621118b) (w 0x231e24c841e8c43 0x1024464c56f0ba1 0x17e434684ae9197 0x22ec34748cd8ce6)) (q (w 0x234645585d4919f 0x1f02469c5a50ba5 0x22b6456878f0536 0x194a46ac6550611) (w 0x1af42ce48d78db2 0x19cc46dc5f911b3 0x237e45d865691bb 0x194c18348e1860e))))) (q (q (q (q (w 0x392471c6d70c0a 0x5c40a040e58c12 0x236e46d864691cb 0x5c40a148e784e2) (w 0x1e5c065878e91d3 0x23ae2b885d28197 0x188a453c8a70959 0x1a2433546238bfe)) (q (w 0x23b60ee835f0c7a 0x232a477c0c1002d 0x18fa1cdc39b073a 0xdca1cec1dd0bee) (w 0x1d0a31fc45b08da 0xa3c3d548cb82e2 0x1e42479c78f11e3 0x23ce47982950516))) (q (q (w 0x5a47ac6cf0c8d 0x1f4a3fbc7890fee 0x1f6247bc7a1051e 0x192a47cc28f0536) (w 0x1b5a47dc6770d2a 0x238c2eb48d791ae 0x233646683f691fb 0x1af247fc6950ced)) (q (w 0x24062ce83f3116a 0x149c2b1490387aa 0x241e2b885d4920b 0xfca484c45d06e5) (w 0x18f40ee490b8aea 0x110c1c28372921b 0x17542b88270921f 0x18142fc86d70c8e)))) (q (q (q (w 0x15b2488c6530caa 0x5a489c52f048e 0x1b4248ac0f301d6 0x16f413788b39166) (w 0x1b4248bc0ad05aa 0x22cc2de49198d82 0x23be06988ee9237 0x247629d85670bc5)) (q (w 0x247e06480bb002d 0x16ea490c5a50b79 0x249628c89238b4a 0x18fc192844708e9) (w 0x2454132858d0806 0x100a08ac11501d6 0x245648f890f921e 0x7a40f3844b0b69))) (q (q (w 0x249e2668800923f 0x2472494c53b0acd 0x34c2018329064a 0xf7c18980f9002e) (w 0xf7c48a841e923b 0x1c141468706922b 0xa4c14c87aa9257 0x452495c92b125b)) (q (w 0x1f540e0891503ce 0x24be1ef818f0526 0x6642b385290e25 0x12ac139822d076a) (w 0x195434686490612 0x1b3436885f90bf6 0x16f405085e306e6 0x11e4487844b0b46)))))) (q (q (q (q (q (w 0x1bec445858d02ce 0x18fc165828504fe 0x24bc38c871f0e0e 0x99c0e184a307be) (w 0xa4c3e4492f9256 0x170c2c649318e1a 0x245407582651267 0x169444840eb87be)) (q (w 0x24d60dc87069123 0x229436649378e06 0x128249cc305114b 0x5041d3844d889a) (w 0x16cc2c6493b8292 0xb5448d826c927b 0x120c204491b8b4a 0x2506302867b127f))) (q (q (w 0x1c1a4a1c57504dd 0x12a24a2c58d04fe 0x19ec30289478d16 0x120c4a5c4091293) (w 0x25141e98167129b 0x24cc2d04945865e 0x1bf24a7c5850b06 0x253c23a49518296)) (q (w 0x10141a2836b128a 0x4ac02284a30626 0x253e13f829c928b 0xdcc0e184470b1a) (w 0x1c3c19e83df126e 0x1c6426b8313128a 0x11ac49749458b1e 0xd1449b83610b42)))) (q (q (q (w 0x114189894506c2 0x24be2c784d709b2 0x52c4a2c15d0df9 0x16d424182b90952) (w 0x16f436685f90d1a 0x1c1c14282830596 0xe9c237870f0e3e 0x18fc1b583ab067a)) (q (w 0x1c1438c83130b46 0x16f2497c92f0df6 0x102433d86050d96 0xf7c38784830b4a) (w 0xa7413f858d07a6 0x1c1438f832f0596 0x2556189863e92a7 0xa724abc5050e35))) (q (q (w 0x17644ab49598386 0x168426b81c312a6 0x24be49b892f0b1e 0x1b744a9c6c10cfd) (w 0x24bc133892a92b7 0x1bec1648308925f 0x25760a48173029a 0x1bf40ae82f7060d)) (q (w 0xae44a8495d92ba 0xf4c433858d05ee 0x181433d86d70812 0x7b4126895d0ca6) (w 0x15ac2b1822d0402 0x19824a8c4830e32 0x25444ab46618d82 0x6f4141827f0e06))))) (q (q (q (q (w 0x24ac38382850522 0x25462cf818f0b1e 0x17aa4aec5050e05 0xc31c895f8d72) (w 0x258e265871292c3 0x132c26782070a71 0xb6c16f81ec92cb 0xc4af866685bf)) (q (w 0xbd42a4495f86be 0x259e2d2885f0ba2 0x25424b4c2b90b69 0xd141d583a1074e) (w 0x24bc214870f0626 0xcbc02284d909ae 0x147443b84a6925f 0x1b342de451d8ade))) (q (q (w 0x21d42de48778bf2 0x25924b5c4af12a3 0x2504338496d8652 0xc7428c89629283) (w 0x1b2c1f785b90632 0x102433d86050ce2 0x258e1ea84830b4a 0x25be33986cf0cbd)) (q (w 0xcbc38689630e3d 0x25c6148895c92c7 0x258c2ec871b0e0e 0x24da4b1c92f09ae) (w 0x176449bc71b0a0a 0x25d629884cc92e7 0xb7616e82e303d9 0x1752484c4711211)))) (q (q (q (w 0x122c46849779152 0xacc17e48d185ee 0x17d24bcc1490286 0x97404f45f58bee) (w 0x4042cf888a8bef 0x1a944b3848b0dfa 0xf5c1af86650bd2 0x1c5c26a83ef07a6)) (q (w 0x25ee36d85550e12 0x16324bec2cb1255 0xf942d9897f84be 0x14a4295837303da) (w 0xc6418e87130996 0xedc4bd49818e32 0x19d436685f90776 0x25f42de86d10bf6))) (q (q (w 0x9b4495497b8b4a 0x15d44bd835b038e 0x192433a898107de 0x1b442fc85fb0cbe) (w 0x7044be85bd0d9a 0x63c2c7832f0626 0x1c3c19e84d7008a 0x24d4381892f0e1a)) (q (w 0x25cc38f85a512c6 0x71c0de8706838f 0x71e49a870312ae 0x1a0249ac8710d95) (w 0x9dc4a749638d2a 0x25ce27c8712929f 0x217a4bdc44f0b19 0x1b7425485bd05fe))))))) (q (q (q (q (q (q (w 0x18142fd868b0d96 0xf54204867b0cfe 0x25f42de49818b4a 0x47a4c1c6cb12fb) (w 0x11041f8808f811e 0x199433a835f07ae 0x1b442f485fb0c32 0xbfc4b385bd0d4a)) (q (w 0x129c25483b702ce 0x217c17b82f10b4a 0x17e4366897c823f 0xdcc1ba811f0d1a) (w 0x217c17b86fd093a 0x11e438487170e32 0x181434286d70b4a 0x16944c0870f1306))) (q (q (w 0xc4c2aa85d90e3e 0x24bc38684d5065e 0x47e0e383a708f2 0x24da0e3c5a50b71) (w 0x16bc2c6411f823e 0x186605b83f085ff 0x163c332c4390b41 0x101408f84a30d0b)) (q (w 0x242437d46a5925e 0x1c6416582c90e3e 0x24de27f8712925f 0x16e44b3c875095d) (w 0xdcc2d7871f12fb 0x15941da83830a32 0x260e2d187190ad6 0x16ec0f685b10e3d)))) (q (q (q (w 0xed42b185190402 0x17fc3668693095e 0xc2432a86590bf2 0x141438d8983045a) (w 0x6e4381871909b2 0xcf449581bd125e 0x16342d18313031e 0x47c2d0841104fe)) (q (w 0x135c352870f0b1e 0x49c09285b4925f 0x1bec37e81451212 0x24bc0a6816702ba) (w 0x1c1c141827f0b1a 0x168420884150826 0x1c6426b858f0626 0x1a94387833d023e))) (q (q (w 0x12a445f8304823f 0x9bc46083048d4b 0x24be1de84ae9183 0x20624a8c9510951) (w 0x158a4c1c75710da 0x16824c2c56b0402 0x73c0e049878852 0x22942dd49898436)) (q (w 0x263616583091317 0x70414687b302da 0x158c11681cf0a32 0x1e624c7c18f0ad6) (w 0x1f2c0dc89918a0a 0x16944c789939032 0x1e642828818931f 0x6d44cbc56b132b))))) (q (q (q (q (w 0xd141d0898f0436 0x263e26c80450626 0x1e3a4ccc5050f21 0x15ac3eb499b8a0a) (w 0x267618983450742 0x63c0e0821b1332 0x155c256499f808a 0x1b3434985d10b76)) (q (w 0x18142fc85ff0dae 0x169432986550cb2 0xb2c28f85ba9343 0x1d063a0874503ba) (w 0x18f43a083ab0295 0x16d433582b90be6 0xbd4285858d06be 0xf4c1ed851d05e2))) (q (q (w 0x102442f85d1061a 0x17e433d86d70d9a 0xe9c345868d0c0a 0x12b41b5836d071e) (w 0x5b41de834511a2 0x16942db832f0626 0x37c435451d8906 0x1bd44c281ec8be7)) (q (w 0x163231ec173024a 0x10241e9874192d2 0x52c4a386050cf6 0xd141b5836d074e) (w 0x21ae2db832f0626 0x1d144b4c0590be5 0x19ec4c149a38f1e 0x146432985630c0a)))) (q (q (q (w 0xb2c0b6898d0612 0x1e944b48756934b 0x268c4d2822d0ad6 0xeac435496982da) (w 0x5b41a283a112d2 0xa1413f828d0a3a 0x1694241899f0506 0x135c022832f0626)) (q (w 0x147626c858f131e 0x1b342e885590b75 0x1a3430285f90dae 0x268425683090d16) (w 0x5b43d582cb077a 0x73c4ce84830b4a 0x263c28e81b9052e 0x1f2228ec4d9008a))) (q (q (w 0x5cc0a245598372 0xdcc1e8874908a2 0x15941da838311a2 0x21ae40384a30ad6) (w 0x9b40ca8199124d 0x146432a85f90c8e 0x25a6165898d0612 0x15941c1844706e5)) (q (w 0x201c4b4822d0ad6 0x180430b498f82da 0x1b544d0c1130c2f 0x146439785bb015a) (w 0x5b42d2856510d6 0x9ac0e5486b8596 0x17ec308862d0226 0x21ac11683090cae)))))) (q (q (q (q (q (w 0x16343d882cb131e 0x1f24141827f051a 0xc4c0b685051012 0x135c26c81b10b1e) (w 0x15643cb80590b4a 0x261c2088413082a 0x163c2d0851d067a 0x35c088426b823e)) (q (w 0x21ae18e83f68a3b 0x1ca24c7c31d07dd 0xa5c3d549a3815e 0x6e43d549a58372) (w 0x26a646286d0934f 0x146418c85b907ee 0xfc24d5c4cd099e 0x1b4433b85bd0ade))) (q (q (w 0x192432585fb0bfe 0x1b4c47f886a8cef 0xb2c4d585bd0f9e 0x6e426b81cd0b4a) (w 0x269e14b89a7016a 0x26b62f685eb0005 0x15d42fd867507e1 0x19dc2de826f0da2)) (q (w 0xfdc4b7835a935f 0x26c6307811292df 0x25061ea894107e1 0x14ac1b985b303d9) (w 0x26ce2b585650706 0x26d6138857507e1 0x26ba4dbc85d0225 0x26ee05a89b98596)))) (q (q (q (w 0x26f62d2826b023e 0x17ec36884c50b71 0x1e7418e83f70cea 0x16f24dfc1951356) (w 0x16944dc49c18596 0x27a4e1c0b51373 0x271e2da89c588a2 0x7042c6801703ce)) (q (w 0xa3413b827b0356 0x27260c787a30f1e 0x6ac2c689c7002d 0x7a40f3827704f6) (w 0x63c0e0829d138f 0x18bc0e549cb8b6e 0x184c4d985fd045a 0x5b428281130f7e))) (q (q (w 0x9fc146858d0f7a 0x272402c89cb037a 0x10e42088415067a 0x163c18989ab0b42) (w 0x1140d8818f0946 0xfb42db84d709b2 0x26f408f826b134e 0x13fc3db45fd8b4a)) (q (w 0xa34317c78f0c27 0x15ac1c1853a9367 0x141441949c98aca 0x13fc3d249cd8f3a) (w 0x27244e7c9cd09ee 0x7040ef81e90436 0x1140c785fd1366 0x9ac4d385b709b2))))) (q (q (q (q (w 0x26aa2fec9bd023e 0x5b408949ab8b4a 0x27224d9c0590c1e 0x7044e681df0436) (w 0x63c3db8831051a 0x26cc2d289be93a3 0xc741fb86730bf2 0x17f40ca89ab13a2)) (q (w 0x16dc26b84d9008a 0x26f408f826b134e 0xef428d897c8bfb 0x86c0b689c90f4a) (w 0xa342d281c103be 0x16dc0c787a30f1e 0x146e2db89d109fe 0x6b41b281e10b69))) (q (q (w 0xa34195858d0f7a 0x132c4e5802f04fe 0x16942dc8519099a 0xfb436685b7031e) (w 0x14e41da856a86cb 0x133c18c838706b6 0x77c0f4821b099a 0xcbc18981c11396)) (q (w 0x25f62db8045031e 0x5cc4d5c1250289 0x2614375874503da 0x1efc1da83bf0916) (w 0x5b428284af0952 0xa3414187bd0e52 0x63c02c897d037a 0x1a3432f85fd015e)))) (q (q (q (w 0x104c20a83650bf2 0xfb42d084390822 0x269c4de851b0946 0x136426b826b023e) (w 0xd96189858f008a 0x1e3c28dc28d0f21 0x269c4de83650bfb 0xcaa135c11f04d6)) (q (w 0x159c0d5836586fe 0x25f62dc8519099a 0x17e44e3860f0a39 0x16e41b986cd07ca) (w 0x132c26785190a52 0x14760f485a50b6e 0x35c23c83d31115 0x19d408884a907de))) (q (q (w 0x17e42fd860f0d1a 0xc644be86cd0da2 0xa743c880590a3a 0xfb42d2818f0382) (w 0xbc1b2451d82da 0x24f21b2c4cd0ace 0x7b41b9867587ca 0x25f6288852b0a52)) (q (w 0x25f41b2c3650995 0x63c28e81bd04fe 0xbc0d6451d87da 0x132c14681fd134f) (w 0x86c2b081c1099a 0x178c0c7858f0a3a 0x14762cf84a30b6e 0x18ba4d9c31d0f6d)))))))) (q (q (q (q (q (q (q (w 0xe7435449bd9376 0x271e27f87ce937f 0x14642b349c98f22 0x1f3a4e8c3b51397) (w 0xa344e449d3863a 0x114189851d137a 0xcf42d284d709b2 0x26ec4d2826b023e)) (q (w 0x16e228ec11f0b4a 0x164393437d86fa 0x6e418e879c934b 0x2841fb49bb93a6) (w 0x12bc42c862c937b 0x18ce300863290b3 0x1efa4e4c1b503d9 0x275e3c789d58a0a))) (q (q (w 0x772300c6010c99 0x14143eb464d92c2 0x276628c85b892c3 0x72a4edc28d0381) (w 0x1bd411c83bf10b2 0x21660b680590a0a 0x15c433bc67704dd 0x277e4e1878e93bb)) (q (w 0xfc24f0c63903b9 0x20ca4f1c5b91352 0x279e28289e589fe 0x16fa333c66706bd) (w 0x15bc2de49e9914a 0x17e433986cd07de 0xef402c87a493d7 0x1aae35686aa93db)))) (q (q (q (w 0x25fa356c4f70f39 0x73c0f681c10b62 0x63c2b589850436 0x191c367860e93df) (w 0xbc1c2832a93e3 0x7344a749f38996 0xe040428858929f 0x14b44f249f58aca)) (q (w 0x6bc011802713ea 0x27ca4f2c505032a 0x13dc3d249f38a62 0x88c10d89e513eb) (w 0x14dc29681ed139a 0x16c428b81b1031e 0xe042b189ce8a6f 0x145c1b989f30a6e))) (q (q (w 0xc4c4a7858d0b5e 0x168420881cd07da 0xcf426b84d90b1e 0x279c3d24537823e) (w 0x19cc485827093cb 0x27de2fc89f38c8e 0x275405a81130c1e 0x27dc34649f980b2)) (q (w 0x1e3c1de80b5095a 0x132c18c89f90f4a 0xa144458479139e 0x5b426b8045051a) (w 0xcf408f8195039a 0x13fc4e649f78626 0x27ee4b0879093f3 0x17640e6859f13ee))))) (q (q (q (q (w 0x132c4e749f78a6e 0x27dc1f38017005e 0x135c022818f0626 0x27de29b85d9039a) (w 0xf941b98531139d 0x27dc28885c10b1a 0x163c18981cd129e 0x14dc2ec833d09ae)) (q (w 0x253e01180648a6f 0x9c24fbc4f70f9d 0x149c4dd49fd816a 0x27bc2b283b5119a) (w 0x17642d08411039e 0x2d40b687d70faa 0x47c0dc81c3008a 0x26ee2c784d909ae))) (q (q (w 0x2bc29389b31199 0x27bc3948565076a 0x16844848411039e 0x1ef43df85d902da) (w 0x1142c783131376 0x47c19e84d709b2 0x2d44d149b3852e 0xadc158814a9347)) (q (w 0x992158c5b10b1a 0xc64466409b8136 0x268c4fb89bb899e 0x1f5448449f7877a) (w 0x26cc14b816d13ee 0xcf426b83130372 0x1ba24d9c537023e 0xfda4fbc14902e6)))) (q (q (q (w 0x1ab2339c5f90ce6 0x141439380af1376 0x2422356c3bd02da 0x135c356833d0626) (w 0x14dc08f85050f46 0x216c25746ad9366 0x13324ffc1131377 0xe044f74a018a66)) (q (w 0x25d44f28a03808a 0x163428b85af06e6 0x222c189859f04fe 0x1364022858f0626) (w 0x279a502c33d09ae 0x21143d2837312ea 0xf9420885a10bb2 0x13344f34a078626))) (q (q (w 0x9fc3d2858d0b82 0x28122e0c5a10bb2 0x281c2e08413082a 0x105619e84d70b1e) (w 0x274c39580af12dd 0x170402c87908b83 0x15941da85271212 0xc4c2cf87d713de)) (q (w 0xcf426c858f065e 0x63c0e0821b03d2 0x26cc3568415008a 0x170626b811f0a6e) (w 0x17042d085d90fad 0x26cc35684150b1e 0x17644f245c18a6e 0x10441b985a112ea)))))) (q (q (q (q (q (w 0x7040f485c107ca 0x14dc4d986ad082a 0x1140c7858f0626 0x183a20ac33d09ae) (w 0x17061f98537916a 0x20dc0ca897d0999 0x2d418984ff13e6 0x20dc4be84ca8d5b)) (q (w 0x17e43568319063a 0x1f0c05a81130c1e 0x63c189828d04fe 0x13fc41b46ad80b2) (w 0x6f435687a89213 0x163c0b687db0372 0x1ab6428833d09ae 0x6e44b7c5050f51))) (q (q (w 0x147420a86ad0fb6 0xa343ed4415823e 0x1ab643886448a3b 0x44a4d9c32f127d) (w 0x181430689f380b2 0x1ea40b689b30cf6 0x2d41ea87db0372 0x105440e851d0f86)) (q (w 0x133c41b451d823e 0x24fa4d9c1950332 0x120c4c04a0587aa 0x281e06b840e9303) (w 0x28261f885370219 0xcbc4c04a0b81ae 0x6140c489fc941b 0x28464e1811e941f)))) (q (q (q (w 0x105428e8a0d0f95 0x283450887b3051a 0x248228ec4150a3a 0xfba506c5f90d9a) (w 0xd542564a118632 0x19c4345811307e6 0x24fc33d86050c1a 0x5b419783d50906)) (q (w 0x1b043084355816a 0x264a50ac6571427 0x266a1aac5d906aa 0x264e3df87ab0372) (w 0x5b419783d51299 0xa344c94a17823e 0x14742ec841506aa 0x105450b87cb023e))) (q (q (w 0x14760c7898886ab 0xfb420a83550cc9 0xd121aac4a30b1e 0xcf44cb44158626) (w 0x261c3e449898742 0x13640228989082a 0x267a4c9c58f06aa 0x6f44c98997880a)) (q (w 0x264e26c821b036a 0x26fa4cfc3f90b19 0x175410c854905e2 0x18f439d4a178ba2) (w 0x44c25680ad077e 0x1b5c302860d0d16 0x16c40f681ef142e 0x5240a5899f0b46))))) (q (q (q (q (w 0x120c02c85f30eae 0x210c3c187bf0f4a 0xeac1d083a70ad6 0x10e41a2836d071e) (w 0x128c26a832f0626 0xa3420285a109ae 0x704141827f050a 0x1364022818f1326)) (q (w 0x18f608f816d0b1e 0x1a2c50cc3bd0959 0x287602981129437 0x17ec00186110162) (w 0x12b42f6868f0bd6 0x1e3c0ee83bd0c72 0x7b40f785050eba 0xbd428b85b10a16))) (q (q (w 0x3842c685d105e2 0xf4c2b783dd10ce 0x1b5c204840f061a 0x120c50d86050cf6) (w 0x9fc14684d7065e 0x163c022818f0382 0x18f450dc11f02da 0x264c50d463d9326)) (q (w 0x7f450089f89437 0x160c4cf49f9849e 0x70413f89f913de 0xfe44f7499f831e) (w 0xe844cf87a507f3 0xc4c21c834506da 0x135c02284050946 0x163c26c89930b42)))) (q (q (q (w 0xd1231eca1b0c7a 0x267e189856b0742 0x1caa4cec4051339 0x102444a89ef88de) (w 0x18142fc867b0c8e 0xef4256868b0d1a 0x120c0b687ab13f3 0x1014251832f0872)) (q (w 0x6e414b81cf133a 0x47c26c80450c7a 0x1f220e7c58f0b42 0x26760dc863d86aa) (w 0x73c4ce84290f95 0x26762c781b90b42 0x20242d78a0306e5 0xcf420885050b1a))) (q (q (w 0xc4c40387970872 0x9fc26b84d90946 0x1046022818f0382 0xe8428283f91031) (w 0x10a43cc8415102e 0x264c0e7899d0822 0xd5426b84d9008a 0x1e5a0e7c58f0b42)) (q (w 0x18f40dc83f98a0a 0x73c2ec84119012 0x120c3e5463d86aa 0x9940f58372900f) (w 0xe1404c845903d7 0x16324c9c4031266 0x170c235845903d6 0xf7c20f8993012a))))))) (q (q (q (q (q (q (w 0x163c189833d0852 0x201c0f5c4d7031e 0xf7c44545c388f2 0xc4c1428995067a) (w 0x2652403c1b9008a 0x170c0dc88070852 0x170e2ec84790906 0x1b5c49f856f142d)) (q (w 0x7bc4a386050cf6 0x26762cf81ce9327 0x5b43c188431325 0x2b44d086829327) (w 0x4941e9873b127e 0x52c4c981ed0562 0x1640b685f30eae 0x1c9a158c7a50f7e))) (q (q (w 0x24fc44a899388de 0x18142fc867b0c8e 0xef4256868b0d1a 0xcbc0b685050f1e) (w 0xe3c1d583a70562 0xc4c202834506da 0x24ca158c4d5065e 0xac44038995082e)) (q (w 0x176426b8045031e 0x47c0e7863d0b86 0xa0c14281bd0372 0xac62c7899d04fe) (w 0x1ac07380910259 0x17a41ba86070c12 0x18d431b83730bca 0x8dc3a381dd093a)))) (q (q (q (w 0x15c17b82f105ea 0xc1418480190066 0x1964139810d0226 0x17fc30f86470c22) (w 0x1a3c34985f90bf6 0x2b41de84ad0d1a 0x1f5c19e81eb0592 0x1d943e987d50f56)) (q (w 0x1cac0b683130f96 0x1ae23785d90b86 0x5b43d589f90fad 0x170c2ec832f00d6) (w 0x47c0e782b10c7a 0x4b6146896080d7 0x7ae0e7806b0bb2 0xa5c3d2828d1331))) (q (q (w 0x73c2ec806b03d6 0x73e14b851a80d7 0xd141b5806b0b69 0x133a0f5c0450626) (w 0x265c4ca42b18652 0xac429d85670bc6 0x7ac2c683e3002e 0x13642c7827504f2)) (q (w 0x1ac14b818f09ae 0x86c0f381df0946 0xd141d08361037a 0x7ae02281e90626) (w 0x7ac19e863f05d1 0x79c0ef806b0626 0xed448e41eb83d2 0x9743478105095e))))) (q (q (q (q (w 0x111c308858d0bf6 0x35c0b683730222 0x100c20f8059070a 0x261c21483df121e) (w 0x1364251858f067a 0x23bc035811f09ae 0x73c189818f008a 0x7a40de821b03be)) (q (w 0x167c4cb8988820b 0x114189834509b2 0x178c0d5892884eb 0x178c158892885d3) (w 0x9de13b825d002e 0x216404481370109 0xf8c20184c90ace 0x253c1748017035e))) (q (q (w 0x168413b827d032a 0x6c42c7847504ea 0x23bc08f84d709b2 0x128c0358297031e) (w 0x86c11181df039e 0xdac1b081eb037a 0xc4c08283450742 0x442082c04503d2)) (q (w 0x4144ed413780b2 0x416022818f052e 0x1a4c0d7c4830951 0xa343e441cf8bfe) (w 0x2022082c355020a 0x65449341eb8a0a 0x15541aa841084eb 0xba6058811284ef)))) (q (q (q (w 0x17ec001887d0c22 0x12b42f6868f0bd6 0x285c0ee83950c72 0xbc417a8969046a) (w 0x1dac26a885f0ba2 0x16940b688050fba 0x16ec11689d08823 0x1a2c3658309095a)) (q (w 0x38420844c98ca6 0x1024207857507ba 0x1324302867b0dae 0x5b416585a50906) (w 0x6e43cb82771012 0x135c26c832f0f92 0x203408287b1023e 0x200213bc06b06aa))) (q (q (w 0xd96189836509fe 0x13fc400827f12f9 0x10460de818f0b1e 0x18b427f82750395) (w 0x8b418486570bf6 0xb2c3e4841106ca 0x164282880902da 0x135c26c81b10626)) (q (w 0x203408287b1023e 0x9dc3fe833d00d6 0x15643cb427586aa 0x107a13ac35504ea) (w 0x43425480d708f2 0x1b342fc860f0d1a 0x18fc39580ad0b7a 0xf7c3ed87d50596)))))) (q (q (q (q (q (w 0x9de214831302da 0xcf413b85a50fb5 0x9d4035811f0b1e 0xd56022841484ef) (w 0x1ac25185550bc5 0x16d404d858c86cb 0xeac1d3814b024a 0x245c395835506d6)) (q (w 0xf4c2ba80d705da 0x24fc207885f0e8e 0x181433d86d710da 0x1f5c0b682cb0992) (w 0x1f543e5848306ca 0xcbc13b87db0b4a 0x135c26c818f0b1e 0x9de082806b023e))) (q (q (w 0x16f21b2c06f010d 0x1b34208c26f0ae2 0x21a2acc5f90c8e 0xf4c4a645c38492) (w 0x9fc0a58741065e 0x1d6c43480d70506 0xe9c02c85f30906 0x163c197836b0756)) (q (w 0x213408f816d09ae 0x207413b81b90f52 0x225449f45e580d6 0x18142fc867b0c8e) (w 0xd122f4c60d0c1e 0x179602283130bca 0x13fc4d98323106d 0xdcc2fc864704e6)))) (q (q (q (w 0x163408984470c1e 0x1cfc13f82c9015a 0xcf41ef895500b2 0xc4c42687a90bca) (w 0x9d403584d70b1e 0x47c0b682770372 0x17ae27f87348bcb 0x163423c85a312a1)) (q (w 0xf7c142827f083e 0x9d426b858f0852 0xb2c08f816d04ee 0x112c25045ed8bca) (w 0x27dc3a144a1874e 0x9cc09f807d038a 0x44c1828309095e 0x19543468649021a))) (q (q (w 0x1b442fc85fb0c1e 0x11d42de89510d9a 0xa0c165816d0946 0x128c25085a3050a) (w 0xd541d5836b06c2 0x9dc0dc85e50bda 0x273209fc11f00d6 0x168c2de41c593ea)) (q (w 0xbdc02c87428bff 0x16d40f0853a8c0f 0x273c29dc5170ace 0x103437846098652) (w 0x9c13680850aea 0x27b429d84cf032a 0x5c30484af00fa 0x124116860701ee))))) (q (q (q (q (w 0x192408883050612 0x19ec30786550d1a 0x1b4430285f90bf6 0x35c2ff86cb0d9a) (w 0xb2c0b6832f0626 0xae404f801680fb 0x145c29d85b50652 0x260a29dc5850b06)) (q (w 0x5222c2c32f077a 0x14ec2c2814b0266 0x1a3418484af045a 0x18142fc867b0caa) (w 0x11d42de86cb0d9a 0x1f42cf82830806 0xeac1d0813f0142 0x12841aa836106d6))) (q (q (w 0x128c18985830b46 0x135c26c8045031e 0x9dc0dc827500d6 0x1794165811f02da) (w 0x122c42f407d8bda 0x1632099c74b05ee 0x24fc1e9813f84fe 0xcbc33d86d70266)) (q (w 0x24942b3413389ae 0x194c3658309045a 0x5b426c81330c0a 0x27ca099c3a10596) (w 0x35c0a444a1815a 0x1640b981110a77 0x6ba2c2c6f10e62 0x1b3436785f98d1a)))) (q (q (q (w 0x1f42c281328bf7 0xe9c2c782390942 0x47c0b6833d0756 0x1b34367860f04ee) (w 0x8b42b385190b76 0xe84251806b0bc6 0x17942d282cb09b2 0x14642dd85fb0f32)) (q (w 0xc24176822d0ace 0x16940b682cb060a 0xcf4251806b0bc6 0x179426c811f0742) (w 0x4ce27f881080fb 0x169403e88770ca9 0x1e6203ec5e50596 0x9842c644a18906))) (q (q (w 0x1b7c50b458587c6 0x1a4c4a88695059e 0x179624185a50952 0x17ee05f8123013d) (w 0x1eec3c785050bc9 0x1f43d987c30ec2 0x1ac08f84d502da 0x1f619e838f020a)) (q (w 0x1f40dc82770f55 0xa444b7407d820a 0x2b42f4811284ef 0x1d6c0a481730e7e) (w 0x15ac4c285f3049a 0x1ea4428805902da 0x6f4141828504ee 0x1f0c40e87db0522))))))))) (q (q (q (q (q (q (q (q (w 0xeac19e807d04d6 0x136419783a70742 0x1ae082806b023e 0x1f618989870689) (w 0x284135c9a10d2d 0x16423c890f0952 0xa44142878f1116 0xc4c1a2842907be)) (q (w 0x58c3d587bd008a 0x17b43de89550e52 0x41408f8313068a 0x11413a806b00fa) (w 0x1a2c0d7406b8b1e 0x1b4c3258410820b 0x9d645f84ae823f 0x1ea213bc92d00d5))) (q (q (w 0xfac2c644119212 0x17a6149806a8bcb 0x14c44ba89a70995 0x6b419584ce8bdb) (w 0x16bc2c68265000e 0xdca2f9c5ed06e6 0x17b62f685f307ca 0x79c0f480eb13ce)) (q (w 0x704189826703be 0x16842ec8045031e 0x17b40e284310536 0x77c0f381e901d6) (w 0x168414d85d90382 0x163c0c78431067a 0x1ac26b80450626 0x3ae2f4827704ce)))) (q (q (q (w 0x15aa0e2c29b00d5 0x86c4b085ed8bb2 0x63c0e281c10f22 0xd141d085e909b2) (w 0x3ae022831301d6 0x716094809d0b19 0x3ae2f480eb0fb5 0x17ce16a80b70ced)) (q (w 0x4a22ffc4310f95 0x1f2c20f83e507ce 0x8840a4814b02e2 0xa6c0e081e70446) (w 0x4a6022818f0bfe 0x11e424185e90e8e 0x1caa2ffc06b0b1e 0x94404d85f311ca))) (q (q (w 0x4a420b891f0b1a 0x79c11182210e8e 0x1140c7829b0382 0xd1220bc2670b6e) (w 0x1d2c09485f3874e 0x4a60228313082e 0x15dc2a4818b137d 0xb1413483950432)) (q (w 0x217c28481fb0aae 0x16e42de84a70ba2 0x1b2c34586dd0d6e 0x1a0436c86c10d2a) (w 0x28144a0867b0cfe 0x4a2162c5a507aa 0x13542ff82c50526 0x1ac26b832f0b1e))))) (q (q (q (q (w 0x16d40e2412981d6 0x714228897a838b 0x52404d8171038b 0x7a411182210296) (w 0xa6c0e0874703ce 0x26e1338045031e 0x63c21889150f91 0xe9c0228313068a)) (q (w 0x105e14d81c0858b 0x17a404d82c503d2 0x135c022858f031e 0x4a407585b700d6) (w 0x4a61ef841e8137 0x19ec36c86cb0b71 0x16941978483081e 0x159c28c87cb01ae))) (q (q (w 0x147418983450742 0xf7c08a42c5808a 0x178c0f382c5067a 0x10d4149829b0382) (w 0x114189858f031e 0x1ac25184d909ae 0x26c13380eb0b6e 0x49c2da85e4822b)) (q (w 0x3a40a38265038a 0x88c110874701e2 0xa6c08b81c103ce 0x99c2db818f0526) (w 0xae415b858c822f 0x163c08a8116838b 0x1ac26b80450626 0x17ca08ac09b01d6)))) (q (q (q (w 0x45e02283130832 0xdb43aa80f10689 0xc4c04d8117022a 0x132204dc06b008a) (w 0xbdc0ae85d5111a 0x16dc25185e30596 0x3ac26c848b0b4a 0x8e4184409b8136)) (q (w 0x26e04d8276822b 0x45e17381e105d5 0x1ac022818f082d 0x99627f87968443) (w 0x10d42d042779002 0x10144cf81ea856f 0x16820f5c2b7008a 0x7ac3fe82b98862))) (q (q (w 0x7ae15b8797056e 0x15ac21889811329 0xcbc21883450742 0x1140f585a10626) (w 0x17a4110821b036a 0x163c26c806b0136 0xe1c266406b81d6 0xf7c201409b899e)) (q (w 0xb440b0830881d7 0x124417b85d483d7 0x88616a89ae8437 0xb1644489a90b79) (w 0x1caa173c2d5016e 0x1dc04442eb815e 0x105e29f85d0868b 0x10662c784c109c1)))))) (q (q (q (q (q (w 0x154a228c4970835 0x151c47644c98752 0x130426e44d78a8a 0x155e24c84ba8a8b) (w 0x159e1e084970975 0x16f42f2c9190d7d 0x17ce43886ba8bd3 0x4a22ffc1250575)) (q (w 0x14f426d4605884e 0x182629385ce8c0f 0xa308c03d09c1 0x165427045f58bea) (w 0x1dc0a4461f8982 0x18de17b88928c5b 0x196a31cc2af0b19 0xf34045463d8cba))) (q (q (w 0x86c4ad840a8c7f 0x7f412746478922 0x181e19786068c93 0xb9a32dc4c109b5) (w 0x169410d42e78b4a 0x19de17b88e08437 0x19ee3ed82d10e55 0x19fe10d82f711c5)) (q (w 0xd1a28bc5170b69 0xc541f543478626 0xcae188832a87d7 0x702196c3110659) (w 0x144c2a941c1831e 0x14e628885388aa7 0x261a0d6c18d0359 0x144c26445b58b22)))) (q (q (q (w 0x149628485248993 0x95a0d9c1870365 0x142c2a442578312 0x12fe28684be8a93) (w 0x8820cfc185033d 0x123c1cd4221816e 0x135e28584d68737 0xa2f8c5f10005)) (q (w 0x17bc00145e78bce 0xe630180388007 0x7722f7c63503b9 0x190c12b41dd8c76) (w 0xab632782ac84af 0xd7a301c66306bd 0x19ac1af46358cd2 0xd7e336835e8c77))) (q (q (w 0x11021cfc66f073d 0x1a6c25f44418d0e 0x12fe34c84be8c87 0xe22bbc6b50aed) (w 0x1b641cf40398db2 0x11063678440873f 0x18522bbc6cf0aed 0x197431246158d2a)) (q (w 0xab632e82ac8c4b 0x180a2f7c6c70bdd 0x1b242f346038d8e 0x189e35c86268bcf) (w 0xa12bc6b904ad 0x1a9c0ee40038d4e 0x18d6353863483bb 0x17c230ec6890c39))))) (q (q (q (q (w 0x1a2431d45f18d12 0xda61b480168c77 0x5a18ac315002d 0x1fbc00b43118622) (w 0xc4e18980168c9f 0x5a18bc317002d 0xdbc00b436386c6 0x19763ca801686df)) (q (w 0x5a331c7e7002d 0x1fec00b46698fbe 0x19b63f980168cd7 0x5a337c7e1002d) (w 0x1fac00b46818f8e 0x1a2638580168d0f 0x5a349c7e3002d 0x1cb400b46958f5e))) (q (q (w 0x5600a8372802f 0xdca34cc76906e5 0x441b9400b8016 0xdce3c086988023) (w 0xc5a327c77f0c9d 0x62c32143178326 0x62e0c584be8c87 0x198a25fc75f0cb9)) (q (w 0x1db4334465d8ef2 0x19a63c6866a8cc7 0x19ba335c7850cd9 0x1d9c340466d8ee2) (w 0x1a063be86868cdf 0x1a4a343c7010d11 0x1d8c34a46898eea 0x5e39280168d27)))) (q (q (q (w 0x1cfa34ac15d11a1 0x193234cc2c90596 0x1fda326c25504a6 0x21240058011002a) (w 0x1a9e2cb84e08d37 0x32425f46b58372 0x13ec3e746b78176 0x1afe27d88008d73)) (q (w 0x1b0616582d10e51 0x20da363c4fb0f6d 0x6e426e46c989f6 0x1b3e0b6892e8d9b) (w 0x89e10e82270101 0x1b5e1ec83d712bd 0xfda36cc0af07ed 0x1c2e08985378a6e))) (q (q (w 0x23d445a890b04dd 0x1cb64ee89ae8e4b 0x44a3a0c5830841 0x11fc25447558156) (w 0xf9c07c809e88ff 0x48e05e812304ba 0xe07380030c15 0x432073c47d0951)) (q (w 0xfc212ec0a701b2 0x1a2c45a888d10ce 0x1942305c4a90d1a 0x1a6a0eec2d703ba) (w 0x17c216bc49f093a 0x37408846518146 0x16ec42547698096 0x16e23c0c5090a1e))))))) (q (q (q (q (q (q (w 0x127c20e47958a1e 0x16a62d485bc8f5f 0x174a3dec46d0d35 0x175a3e3c2110426) (w 0xa8a3eec2110426 0x27823efc27d04b2 0x19a212bc2a904ae 0x1e52154c10301f6)) (q (w 0x12f42bb47958a12 0x7ce0f985be897b 0x44a2d4c2c30b51 0x18323f0c0510166) (w 0x185c36240398072 0x143c28585d08fc7 0xbc42d685d48fcf 0x12b41ca85d08fd7))) (q (q (w 0xbc41824395890e 0x1fce01783108fdf 0x24e053809307e1 0x19723fdc48b0951) (w 0x201e00580150022 0x7ca426c5250b71 0x185408641f383ee 0x1fce0c687f290b3)) (q (w 0xc1a436c101050d 0x16b42e9487d85e6 0x1e41e280869117 0x18ec35085249127) (w 0x238e354854891a3 0x24323f7c2c30fdd 0x1372477c22f046a 0x19b2487c54d037a)))) (q (q (q (w 0x205c00a800b0022 0x245631e87ee902f 0x20d248bc2bd1241 0x2476283891989fe) (w 0xc1248fc63d0609 0x1fac47648b19162 0x24961eb83ee8fd7 0x195e50986570609)) (q (w 0x1a6a493ca150225 0x1f82494c47108ba 0x14f42e849338c2e 0x253617688669283) (w 0xcb24aac4eb107d 0x20a4adc403070a 0x1e41e2847502e6 0x24e4490495f86d6))) (q (q (w 0x25a62d885ce9273 0x1da412e87e11359 0x25d614689c68ed3 0x16944a8491d923a) (w 0x1fca4bec48b12f7 0x2c19649838022 0x261e2018385065b 0x18ea4c4c98b0609)) (q (w 0x12b24c5c48708fa 0x5a4cbc11310b6 0xc22069c0d101a6 0xb3c28f899d93d2) (w 0x229645283088a3f 0x702069c0c101a5 0x267e27084db044a 0x100a4d3c4eb0fa1))))) (q (q (q (q (w 0x22dc1f849a98182 0x12a24d7c4a9116f 0x111c28b49b3917a 0x27461f38314937f) (w 0x276e25488a90ba1 0x27761218077010d 0x23f24f3c0750101 0x22a442f49e985ee)) (q (w 0x27d6197835a9153 0x22d4290832110c9 0x84043486590e6 0x122425649f78112) (w 0x27e616585ba8913 0x114c04a800b0625 0x280e021840308be 0x21c044802100e5))) (q (q (w 0x1ce0b384a88043 0x134a509c03d068d 0xec3084a158a32 0x1a2c438840a8077) (w 0x21d643a84aa8c23 0x1b6a308c6110951 0xb54448487790ee 0x286e02d84be9123)) (q (w 0x107c50fc3a7068d 0x28862c883e70842 0x16fa511c4f10f3d 0x69c266496792ce) (w 0x14043d24a258a56 0x136c03584dc944f 0x57424284ac9453 0x28ae26084cc890b)))) (q (q (q (w 0x132a516c3351301 0xf7c2104a2f8982 0x2f605e84be9463 0x1b62519c1bf0831) (w 0x25dc2544a35863a 0x163c2608a2892ef 0xcc41cd839e946f 0xe6e44688710a82)) (q (w 0x4ba1cfc6270ccd 0x40c5184541823a 0x2f606680bc9473 0x33616781f30611) (w 0x7ce2d288a10ba5 0xfba2f9c5f30b39 0x2d44804a3b91ba 0x1632480c30b061a))) (q (q (w 0x21643254a3d8982 0x14de29b810c90b3 0x1ca51fc53d146d 0x23ec1374a418906) (w 0x1ee03d81489487 0x9ba522ca0d0d79 0x1b0c2ce4a47816e 0x292e2f9840c9493)) (q (w 0x1e4a526c5950841 0x81c0d64a4f8a0e 0x1ee24d807a94a3 0x16fa522ca450b39) (w 0xe9c2104a15942a 0x10a420f4a53883e 0x228c0974a558b22 0x191413748a384de)))))) (q (q (q (q (q (w 0xf2c2b64a578d66 0x231e21688c694b3 0x100a52dc58f0b41 0x1b544904a5d870a) (w 0x106c021841e94bf 0xcfe19f841c94c3 0x10a45304a6381fe 0x1682532c59107be)) (q (w 0x299e2c8842d0bbe 0x133a534c5270999 0x1042104a6b8656 0x14d629a81ac94db) (w 0xc2c18680b507e5 0x29c60ac84a894df 0x187e1a181bb0c3d 0x444539c6151491))) (q (q (w 0x29de0ab830494eb 0x29e62b6822d0ced 0x25a246fc8df0611 0x3cc19f49698a4e) (w 0x82e1058538867f 0xfca53dc4c1099d 0x176c2d04a439486 0x29fe2d2822094fb)) (q (w 0x175a540c2cb04d9 0x1c404548ab9156 0x6542694a838796 0x2a1e2a78564950b) (w 0x106a544c1670609 0xf9420f4a8b868e 0x133c52884ca951b 0x293a547c58714a3)))) (q (q (q (w 0x293e14987f5051e 0x4a2548c599050d 0x94413741298b32 0x2a5610281ac9527) (w 0xc12527ca4f0f89 0xd0c4e84a978596 0x27462ca841d083e 0x292a10fc21f0aa5)) (q (w 0x165c4bf4a4b87aa 0x2a6621985a092ff 0x6b243cc5a510f1 0x132c1018a9b805e) (w 0x1ad254ec4cd0407 0x16944ed4a9f8982 0x25160b689449543 0x2a8e05480b90be9))) (q (q (w 0x2c00880150d0d 0x140441e46878e32 0x11bc404471989e2 0x2a9605680b50e76) (w 0x16f2326c64d04dd 0x16f2553c5a505aa 0x10bc20e42d385a6 0x6245404aa981ea)) (q (w 0xa4c3b24a81830a 0x1914446821a9557 0x2abe4d9864a955b 0x17cc20588a110cd) (w 0x25422f9c49105ee 0x14143c14ab185a2 0x195e32b810c9567 0x44a55ac0f50841))))) (q (q (q (q (w 0x2ade2ce87e38fc6 0x17ca539ca730219 0x6f42a245f381be 0x2ae6283875c8a8b) (w 0x2aee14687870512 0x28aa464c8c90815 0x2afe0d18abd8a4e 0x2802560cab90f0d)) (q (w 0x16743c34ac3834e 0x2b1e1d88552958b 0x1dea564c3870655 0x28fe2e88417147e) (w 0x2b2e2d284830ba1 0x12ba55dcabb0ec9 0x57c0894acd877e 0x2b461d48414959f))) (q (q (w 0x2b5635a8ad389ba 0x1b5456bc2cb1241 0x2a0456dc60115b3 0x2b7655d87611503) (w 0x1d8456fc8db141d 0xa3c3b24ae19576 0x1e1c57086ff1582 0x6140c488e69583)) (q (w 0xfc2473cabb0ec2 0x2d4507864b11fe 0x1d941ea82930dfe 0x2b0655d87611582) (w 0x283c555caab0dfd 0x1d92570cabb0ec2 0x2b963ae8ae38522 0x2a64573c5930ec9)))) (q (q (q (w 0x1e2c560876b0bb6 0x11bc3914ae995ba 0xffc5174aeb8592 0x1dec577c52715db) (w 0x141427a87770f06 0x1d94148875d09fe 0x2b043b58ae70b42 0x72a3bdcadd0f16)) (q (w 0x102c3ae810b0476 0x1d942b7829104e2 0x1804438888d147e 0x61c34b868b0c66) (w 0x2aec3b081850312 0x1dec24185d90f06 0x2ba43b98add0f16 0x120c2ec87831432))) (q (q (w 0x5b456e878b0ef6 0x2b920c3cae90ee6 0x1e0c0c3877709f2 0x2b743c5877b0bb2) (w 0x2bac3b041879556 0x61c56246339576 0x2b04319876a830f 0x18041368add0f16)) (q (w 0x6140c481870d8a 0xc120c2cabb0ec2 0x236c136418785ee 0x120c0b684a88313) (w 0xe442b7893e8c67 0x165c2a24391872a 0x2d40b689f28a8b 0x10b421887730dfe)))))))) (q (q (q (q (q (q (q (w 0x2aec3b081850ede 0x164432586150b42 0x2b8c3ae81850ede 0x283c15c86fe8ebb) (w 0x6143b785910eba 0x1e2a15ccabb0ec2 0xae42ec8ae115b6 0x297a15ccabb0ec2)) (q (w 0x2a043c5475d8c02 0x16d455d87610bb2 0x6143b782b90ed6 0x155a0c2cae51566) (w 0xa3c55c42b9879a 0x155e3b281850f0e 0x1daa3b2c02f0655 0x6143c3846f15be))) (q (q (w 0x155c37f8abb0ec2 0x14b41e3856c8ed7 0x1c8c05688e68edf 0x1e1c2ab86ff0ed6) (w 0x61655d8761030a 0x155e0c183cd0975 0x61656e81850f15 0x62a37fca4f0e11)) (q (w 0xc3c321418b861e 0x82e1c6820a8c87 0x1bfa384c3df14a9 0x163c514472394de) (w 0x1dae48086fe8ec3 0x28f23b9c591118d 0x166451c47778b1e 0x1e0e0068a208ef7)))) (q (q (q (w 0x147a3c3c36112bd 0x123c1cd451f846e 0x137c2bd84e28737 0xe6e1dc839a89bf) (w 0x2ae0c280ab0ca1 0x288a1dcc0151305 0x9242b644e38a0e 0x23ec13946518a5e)) (q (w 0x173c15e83f10f17 0x236e1c28764918f 0x220c43048e7899a 0x20c44034883821a) (w 0x240619a840c900f 0x21cc45a837d07dd 0x257e280885086fb 0x260e28084fb1065))) (q (q (w 0x207a507c4f11081 0x17a42ce4a2189f6 0x28a616785bc8bd3 0x28e602080450839) (w 0x28f62d5848d0ba1 0x232251fc17b0285 0x23b2527c0df0922 0x29560c2848d091e)) (q (w 0x1682437c25310dd 0x29be2c88a5f8bb2 0x135a50bc185142d 0x6142f344d7830a) (w 0x1b5e0c286d68bcf 0x26b22fac1850be9 0x6142f849ad830a 0x24360c2890c8be3))))) (q (q (q (q (w 0x27821cec1850739 0x6142f749e1830a 0xe0c280028bdf 0x23b23f5c1850fd5) (w 0x61412b48ed830a 0x23be0c288ee84af 0x1da20eec18503b9 0x6143264769830a)) (q (w 0x6160c28aa28c9b 0x206a53bc2f714ed 0x1c3a540c71d0856 0x2a065408429086a) (w 0x2a8e3fe84310e19 0x2aae3e784e70fa1 0x2ace38f828f0fb5 0x1a9255cc9b30cb1))) (q (q (w 0x2aee17b848b02ba 0x2a8e2cd8a811545 0x1b82560c4c10d99 0x17c4314491f923e) (w 0x11ec4d74629833e 0x2c0088688958b 0xd7a344c825002a 0x11743434adb8bea)) (q (w 0x3ec20f4add88e2 0x272256fc3e70b32 0x3d409449c9831e 0x123c19884088253) (w 0x3962f380e495c3 0x2b8e0ab80df1105 0x79e0ef81e705c9 0x16540dd834309c1)))) (q (q (q (w 0x120423d866685cb 0x291e1648a4695cb 0x26d2573c31b15b5 0x1b1435e8601116a) (w 0x2ba62cb8ac0936b 0x1b32575c03d0829 0x139c40346cd8b2e 0xd9e1b8836d06ce)) (q (w 0x22341b8c5a51101 0x201e30b810e89cf 0x2a2a440c4ef1089 0x2a2e2c88a6507be) (w 0x281a578c4eb0f45 0xcaa503c287065e 0x6542664af3805a 0x133454d84ca95eb))) (q (q (w 0x145428881e31537 0x177c1e6856295ef 0x14442898761104a 0x141c3d14af98a2a) (w 0x9341278af91092 0x1b320f1c1e903c6 0x10520f4c5150a26 0x55c18346cd885a)) (q (w 0x7a43ea4af985ee 0x74c26641e383c6 0x20ec1b385150a22 0xb1c1ce436783c6) (w 0x219c42a4afb857e 0x1f5257ec871111a 0xd9c4248aff8522 0x78c27a883a86cf)))))) (q (q (q (q (q (w 0xa1a0f1c3670f46 0xc1a1b3c2ed01ae 0x284c08d4b0182da 0x1145364a138842) (w 0x2c0e278883a94db 0x20ea582c045068d 0x1682583c7a309de 0x6fc26d88250d9a)) (q (w 0x14541b68b070ec2 0x159442282910b26 0xdb6288851303c6 0x144c0f185651101) (w 0x20ec14887a30a22 0x144c28a836d09ba 0x21120f1c7d50b26 0xdb641285df09ee))) (q (q (w 0x2bc2288c28d0fa9 0x1d8441d87d50522 0x2bda289c5130a2a 0x1446418851115fe) (w 0x14440f1836d0a26 0xdb60ca827283c7 0xc22288c0b50e49 0x9ac4974513924e)) (q (w 0xdc446b830284d7 0x145601f834686e3 0x1c922b2c31d07e5 0x2492412c0b5063a) (w 0xbb454b4831863a 0x98407b85fa9077 0x141c42445fb87c6 0x19023d1c7a303c6)))) (q (q (q (w 0x8fc029804d0bce 0x179e178888a847f 0x190606d80e10be9 0x240a422c0430829) (w 0x4d40a148818632 0xbc4486488b8102 0xf541be492585ea 0x291c2ba861886fb)) (q (w 0x2a5e30088b5124f 0x78c42481e91605 0x43a0f1c7d50f46 0x230a0f4c04b01c2) (w 0x123c20487a38732 0xe5e1cb87a28fab 0x137a3d1c5230b75 0x43a424c1bd0a9a))) (q (q (w 0xf541f9840d069a 0x142428789f8869b 0x2bde164827295e3 0x66e163819b04e5) (w 0x2b6a3d1c2cf0f45 0x138256dc31f0662 0x14343594aff837e 0xb1c13946b38a1e)) (q (w 0x16ac1af4197832e 0x2c1e29984d09607 0x1752023c075008d 0x62a153c5ad054e) (w 0x11a439a4b098c76 0x134a586c81f1617 0xbcc4f04b0f8a4e 0x11a439c42ef85de))))) (q (q (q (q (w 0xcdc56d42f39046 0x9c54a4adb8636 0x2c4629981ac952b 0x1edc3dc889b145d) (w 0x7b60f181ec9137 0xb724b6c1e312d9 0x78c4b242dd83c6 0xb7e0f182de92cb)) (q (w 0x42005c1e30015 0x78c00a401183c6 0x261e0f18986802b 0x280a196c1e30659) (w 0x78c1dc4a0383c6 0x78e0f189c88773 0x3924e4c377095d 0x1a4a046c6ff011a))) (q (q (w 0x543374b138016 0x543344b158016 0x540088680962f 0x445894b198016) (w 0x14ac2664b13802a 0x14ac2694b1b8342 0x5425f4b1d8342 0x2d43834b1f8016)) (q (w 0x2d43a24b218f56 0xb2c2df4b238dfa 0xd601a840c964b 0x2c5a593c57104d9) (w 0x243258bc00b0022 0x1c9a594c2bf058e 0x2d43da4b2b85a2 0x2c9c2de4b2d8e22)))) (q (q (q (w 0x2cbe19b840c964f 0x2cc638d80b50f7d 0x268c37d80b70e09 0x1edc05a87129667) (w 0x5c40bb86e4966b 0x1c840be86e68dcb 0x232c393417d8dca 0x1c860d18a7a8dcb)) (q (w 0x232e120824703d9 0x7b2071c0e3165d 0x23217cc2fb05f2 0x4400b408d8172) (w 0x1c1a00bc00b002a 0x169c2204b2f85d6 0x2c7e0088b1e8883 0x18a258ac0111629))) (q (q (w 0x12a2314c01f058e 0x2ce62418b378212 0x17d2573c31f15cd 0x2b0259dc0a70166) (w 0x2b062cb8a9f0992 0x26ae17c89ab03d9 0x1fda59ec7c70605 0x138259fc0fd01ee)) (q (w 0x132426e4ad395a6 0x1cf4057871c9683 0x1ccc05787109687 0x22f459c8860968b) (w 0x22dc520496392c6 0x1a431048b787aa 0x2b9c1f940698642 0x18860d08a008643))))))) (q (q (q (q (q (q (w 0x137259cc0570ded 0x115c34d4b478a9a 0x12ec23383c11693 0x2b360b78acc9697) (w 0x20fa5a6c49b0d35 0x153c2b44b4f89d2 0x90616f85cd0482 0x1cf45a181611411)) (q (w 0x8740a44b518e3a 0x2d4e1c2832a843b 0x1332074c0e90cdd 0x26b45724b559592) (w 0x1ac631e86b095cb 0x2b22341c8070d05 0x201e26784cd005a 0x2b2622b84670029))) (q (q (w 0x25925abc48f15cd 0x6941954b598656 0x9061e0824096b7 0x2d1a5a4c4671691) (w 0x2c4a0f1c1ed03c6 0x2cf25aec45508ca 0x14f426f4b3d85ea 0x185447f834c96bf)) (q (w 0xd36322864b10e2 0x2182074c0ed01d1 0x3b62418921126a 0x9ba45bc0b7116d) (w 0xf1c195434d869a 0x15c11e8512926b 0xbec1434b6182d2 0x2d960dc8ac116c7)))) (q (q (q (w 0x2d2c5b3c49b1691 0x2da60ab810c9697 0x2d7a4d0c9a10cf1 0xd40874b5f865e) (w 0xd6070860f0cfa 0x2d4137862913f9 0x19f62cb8b648c53 0x1a6a5b2c2370611)) (q (w 0x5225b5c45508ca 0x244c2b182f90762 0x2d2a489c5270782 0x2b8a21dc1750876) (w 0x2d2e3ac8ae38922 0x24941ce82310601 0x23d432c819b10de 0xb2405a860f0c2a))) (q (q (w 0x13c320423182c2 0x18ec118810d0226 0x2d41ea806906be 0x123424781610592) (w 0x18942a08a3e809f 0x1a6c06b867900f2 0x11542328b5107e2 0xf5423c804f0dee)) (q (w 0xb2405a81070fea 0x26c2027c73d02c2 0x2d418e851100ae 0x7b2034c1610592) (w 0xa1c2c4825f168e 0x26ba118c59705f2 0x5b405a83d50906 0xe6c39183208603))))) (q (q (q (q (w 0x12b4346868b116a 0xc861ea8ac5077a 0xfc21cdc2930fa1 0x17d43214723916a) (w 0x290c52b831f063a 0x36c070832094af 0x2da2190c16d1106 0x29a43c24b6981be)) (q (w 0x25043b04b6d831a 0x2dbe01f84149283 0x1d925b8c4c91465 0x1a0c430476588ca) (w 0x1a0e341890096e7 0x2dd606f849116e5 0x1d825bbc30b15cd 0x1645b94b798a7a))) (q (q (w 0x9ca5bdc0b50906 0xf543084b7d8c02 0xfb43324b7f8906 0x7b2332c4a3080a) (w 0x13b43d245ff8bfe 0x2e0e27687be9703 0x133a5c2c54b0ad5 0x1382588c4cb1622)) (q (w 0xdb426740418082 0x2e1e5a084e086db 0x165c14381bd0bfd 0x29264b18a488bff) (w 0x20fa4f8c9f104e5 0x14144274b8989ea 0x2e36276883e9717 0x15b25c7c24b0ad9)))) (q (q (q (w 0xbe42ff4b918a5a 0xd1612183448bff 0x17642c982930cc9 0x2e4e2a785628ccb) (w 0x15b2483c8d7120d 0x239c5174b9583fa 0x2a743044b978982 0x176429385790af6)) (q (w 0x2a6c5ca84cc8af7 0x2a6c0fe84cc953b 0x2e56149843883fb 0x271a5ccc5930b42) (w 0x243c0f64b9b8cca 0x26825cec5810b62 0x2c345cfc88902c2 0xa4c3898b3500b2))) (q (q (w 0x3845ab4b0d89fe 0x2b6c1ea840d0812 0x2e6c58689c6881b 0x160447384ca95b7) (w 0x239e29385d90c12 0x2e64586c4f50fa1 0xfb42ec84050946 0x2c1d88082966b)) (q (w 0x134c1958029004a 0x231c0ff824d032a 0x2ccc0f385630ada 0x115423484b3096a) (w 0x10145cc829308ca 0x15ec2d0852707aa 0xfb447385c70bb2 0x10dc27a882096af)))))) (q (q (q (q (w 0x2e5c59a8b57053a 0x17642bd85a10a4e 0xbe40a44b3587da 0x7fc06b87451737) (w 0x15b43418b750762 0x12c402c8b330ac6 0x11a45ae84b3096a 0xfb45cc82931256)) (q (w 0x17642d083d5080a 0x2cd43dc87ab0ec6 0x149c2bd8b9711ce 0x14ea1d8c3ed15b6) (w 0x1ba408682f900f2 0x152c0348161130a 0x12d42588b1f0e4e 0x119422a84690966))) (q (q (w 0x2da43a180b50ebe 0x2d41f986790c2e 0x1e7c52d83d5063a 0x1e6c149870309d2) (w 0x1e3c3c885d90cca 0x1e745ab879080d3 0x1a61d8878f00d2 0x133401784710655)) (q (w 0x149c1f684c10996 0x20a445b873d1712 0x1f043d384ff106a 0x2bd413943b180d2) (w 0xb241f886790c02 0x1604234873d016e 0x20d429383d50c12 0xec229dc5dd09fe)))) (q (q (q (w 0x28ac5c4457b88d2 0xf542e388c7032a 0x177427f88350a4e 0x1f0439e80b70a76) (w 0x1a43d383b10af6 0x16042d1894080d3 0x14ee3008af68763 0xbf22bdc6550605)) (q (w 0x12c5b942fd83c2 0x36c1a645a381c2 0x12c088434d84aa 0x72c27781b28b8f) (w 0xbd4315892503f2 0x42c18383090be2 0x2dfc32c863101c2 0x5b44b180a70166))) (q (q (w 0x265a0d9c4830476 0x23b2315c16d00b2 0x604044466584a6 0x231e1de862a8d07) (w 0x10141f68b9912c1 0x2b6e28288269283 0x2c4257ac1bd16c5 0x11a44a04af78656)) (q (w 0x2cd621b8a5a9623 0x144e02c81610a25 0x183c5abc8b51111 0x1645cf4b638226) (w 0x10dc282873b0e36 0x25064a08b1114b6 0x2c4628284f51079 0x9419282)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,25994340227052891329839108),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,981897982155915292),(16,515044718053547161499015979150),(26,15348082927575582801927),(28,84929621543246900267909127),(29,1108012517093875847),(32,9076838540037124710535),(35,59847953106111429574983815),(39,23112760238980071990979194985753110881159147331609),(52,76473450232009123261243477),(53,1121523314164293729),(57,193520556818461),(61,68009715161149554038136982),(62,77380440041887594685456518),(70,25691629156803867679301638),(71,10404224882845128286229),(73,1531270604228059155),(77,125909249663140),(85,14942159953224739758086),(94,6678478045741919027240),(101,6198795141428650868776),(102,1711543788650209312),(105,959366236432547868),(113,1540278906819698695),(114,19948382936384840604368900),(115,193520556793888),(116,819742553624731780),(117,972895731307806868),(118,4612122915425703395350),(130,226505905594400),(138,1441184868859117585),(139,138551150149788),(143,1927609364018274324),(145,968373436358566035),(148,8191327264458348617881),(150,136905305268265),(153,125358687567913),(155,1261030437799796758),(159,9224480046622017249447),(190,725163654659670032),(194,15089819494550180372486),(195,175925887238175),(196,544968543817842724),(197,222108194734179),(203,1387137825308483604),(205,1387164214124453908),(207,10773348923201055662084),(214,810742502202318980),(215,193520556761120),(217,2292174757820628500490155920138261),(224,819750800968704134),(226,1108009767241474203),(227,25502392428),(231,235851754430496),(238,307041168527758110209454997532),(241,609139345632452554493869236386),(243,103915929854108),(244,10330568516986596392967),(245,1441220603456757785),(246,102266259734690),(249,68727597809726),(254,8707894651362471190696),(257,71335072983966311997833381),(261,138554573168781),(269,210015110225951),(270,67101913924231918769062030),(271,131957436039345),(272,563017029335293981),(275,7047444454062500708488),(280,596756921153919078720158818454),(287,18610530701354691351287750754771795977),(288,5192923329040788629913211222958242),(299,32038858743756181790359570),(302,10330559504839942021139),(306,116559507660884),(309,4169401027416077533192),(314,176478126473248),(315,125358554021972),(339,210013029638203),(340,9298127387684947132540),(342,130870721258093759498174490),(344,1031448573777313925),(347,1153058410315030681),(348,633898146196754211053176610961),(354,4612235505416387657748),(361,1711436586065240109),(363,9150589481488032718968),(366,1139514621251829917),(367,1139514621721690274),(370,1040455773166313607),(371,562997787881807901),(372,10330415389651463372805),(373,819740899792855061),(375,1783483730783207455),(377,139095402348572),(380,860288145685758111),(382,105015575691437),(383,9335160511064878760114),(384,436896998315434009),(392,887298196832829572),(393,896305396087570564),(394,950348591616016516),(395,124804368744580),(400,2292174757820886763924833274372116),(405,116561924366468),(406,1026940575633998021),(413,12618036870511105556559),(415,8191327264457945718919),(418,72845455265533977341075592),(419,126457663250566),(422,26297272793355831551885331),(426,117661570228391),(431,15053020595190753755202),(433,923326993851793540),(434,62870636653085369849487502),(435,9076622340864583655447),(436,932334193106534532),(438,93095737737033477379235860),(439,986377388634980484),(440,4612194981814290841648),(441,119860593524899),(446,15385147574503235821645),(456,945892588104166460805685567520),(458,14094897806459651350560),(459,210015110160455),(461,136904633950310),(462,1842030525603495980),(463,10810269458237556883522),(472,14094443012725268029534),(476,981897982156251301),(501,981902380739747986),(508,116559507759188),(518,6936846554941240843250126354063378),(520,138553767297148),(522,117661570228358),(523,1720442135448969310),(524,1121523316177813670),(526,999917878962077846),(529,11363464594523139842073),(541,42540326499454122456254894330147438712),(544,15385147559110341443610),(550,1008928926440472731),(552,74357239914028594649227462),(575,1585320401255530527),(578,1585320400987488287),(580,12986944721041146249247),(592,963862685744357416),(606,15385134053259932745778),(607,756685010740740136),(612,131957435981998),(619,33551491928950896100589612),(623,130857387475110),(625,15436415097),(627,1860055373164896318),(648,15384967400829514850329),(649,2213825484169194709012),(650,126457663250575),(651,138555311210682),(653,136901345738792),(654,100067437764742),(655,68727060406304),(658,13429734148748914294828),(666,71637304344289428509073540),(667,3136252754899148914708),(668,1135039063399170220),(669,1950087778125717524),(672,10478448724796764299284),(674,1071983720276615343),(676,13503521126143398363182),(681,131957436039342),(683,77380144799411771630887057),(684,1878069768117198868),(690,1531279404348096532),(691,77380144799408473029337248),(699,1878068121400131634),(701,228702579818544),(702,1387137825643929625),(706,9224480046622218576019),(721,28412966877241121060323335),(724,25502392379),(730,140754200223957),(736,1265558230038773780),(737,72845455256526777146785932),(739,10330361346455935041543),(754,3121529),(755,25636487227),(756,68727665008700),(757,125354794885148),(758,9335174030111373131952),(759,1751958533056086060),(760,1823994134176776196),(761,66526292205593),(762,1842008532686258180),(763,7748447747163028619411),(764,228704928849952),(765,959367336615452819),(766,136900472373288),(767,41543060570417834259477853543242899606),(768,3547445),(769,14352044320389790793794),(770,9076811516241478590614),(771,1108012517093662791),(772,9445872513900143747260),(773,3579091735398031032340),(776,3579091736498884837398),(777,125356405588009),(778,3514649),(779,3547417),(780,1531270608053510173),(782,3318043),(783,1040457422433755271),(784,1139536614974136489),(785,3514653),(786,3547421),(787,3252517),(788,419244493120719170420333786172812253347846),(789,3579091732647842619412),(790,67102393539577835217404049),(791,125356406538292),(793,193520556761113),(794,14794766178158820032578),(795,68725315698719),(796,9076816013242291151026),(797,14942340130748496445506),(798,3547457),(799,72846082459336082153635976),(800,15089828501747556081668),(801,224307217989731),(803,549486988798189590),(804,1080961229026295973),(806,51177427936563469212387987540404125700),(807,80273342496875),(808,9445872508950126370961),(811,2287666498711490576404),(813,1108016365720871110),(814,1026900988382969956),(816,3449161),(817,954843394345042004),(818,2150158270771006118239079124811820),(819,14610298737421724516418),(820,1134987379439861884),(821,1080944183911415920),(822,963850593599782998),(823,100065357119620),(825,229253879201812),(826,9076816018191838306482),(827,66523674968095),(829,138550680191037),(830,594281042772498319145079922838),(831,562997785398607903),(832,1035908187637710950),(833,68009751991577410062631048),(834,77380439974339648125829272),(835,981897982155882520),(836,1008926177124515936),(841,810728206269186100),(842,67076719509535),(844,138548934582325),(845,1117012568181407864),(850,436900845062684704),(851,1040455772025577638),(853,3481969),(854,2810165),(856,3023169),(857,227056332455986),(858,1040455772025577641),(859,7859069664260307075112),(860,15302312057),(863,125358553636948),(864,98966516506685),(867,125356406153268),(868,138553766936697),(870,9187491977934352736390),(871,193521630584857),(875,262468981064678267941168398340),(876,1531270607113789465),(882,6198831172421740118044),(895,548888),(900,1121518367436087446),(901,3136252754899148898312),(908,16108011641),(912,1040457421158785193),(913,229253879316500),(914,15384967400829514850324),(918,562996686692458516),(928,9261373529272213880982),(938,10330320812410021150725),(942,20737663036),(944,1121527164602957921),(946,1139534415011553445),(948,983009019136208714960300400665),(949,66526158282805),(951,9445872508951267483824),(953,9187491976835109216406),(955,9224493560170953719986),(957,7969961830873688367239),(960,208924121587772),(961,9187514495383337353363),(963,623994625845537117522585813128),(965,1535760461839237140),(970,25502392427),(977,1711436586065633325),(983,7969961827575153287318),(990,9150566962390518440056),(995,210014908588079),(1002,14094852772111974023247),(1006,210013029539887),(1007,74960337607122626161082516),(1008,10330559509787811454981),(1009,1697874653382606856),(1011,25636462686),(1013,7748142940296344128765738736795692),(1015,175930249535520),(1017,108312969494662),(1019,1116972980930379896),(1021,193520556310559),(1027,1031448573710205077),(1035,981902380337037398),(1042,15385039467769401614361),(1048,186923755462741),(1053,1441256892508053536),(1058,117661570228375),(1060,1085494517078352047),(1062,940944446718709459339522441260),(1066,1540287703718486098),(1067,1139547059461750812),(1068,1391629878721429524),(1069,2892057),(1070,154487894032416),(1071,210015110283326),(1072,1540282755446382614),(1073,6383316631413488566420),(1074,1878069770868924493),(1075,210013029818430),(1076,28412966809682178847457288),(1077,186923755413524),(1078,74356870862035935812698271),(1079,11363577188362718978073),(1080,3383639),(1081,3416445),(1082,1715924790650994720),(1083,210564866326588),(1084,563009333559541792),(1085,37783433323428041827393568),(1086,1441178272192004127),(1087,130857387319462),(1088,887275652884635668),(1089,28412966877236173258014740),(1090,1265563178176757782),(1091,1540282755446104086),(1092,186922815889428),(1093,4503130735267398844321275504083080),(1094,3383679),(1095,3137917),(1096,563001634629001245),(1097,72845418376549429549342860),(1098,1387154318519672857),(1099,981885336094474395),(1100,194071185047614),(1101,59244006547491298290204724),(1102,8744711522236567945300),(1103,2892061),(1104,3137657),(1105,18135842874288826334003220),(1106,209460992016416),(1107,29319919505398867809583136),(1108,194072191680574),(1109,4058720597062372016160),(1110,84120693014568),(1111,227057339187262),(1112,549490835746947104),(1113,3121461),(1114,3416405),(1115,436896998315434013),(1116,1139543212245663940),(1117,3448953),(1118,3514721),(1119,2892097),(1120,2287666510258040471572),(1121,210015110414430),(1122,3449173),(1123,4169401061502011777044),(1124,14094852763866106617878),(1125,1085469776657326242),(1126,3579051200253008281620),(1127,2891897),(1128,2271899778577775274351287710793772),(1129,210015110414398),(1130,228702445502496),(1131,3137857),(1132,3407993),(1133,14228693157),(1134,2793593),(1135,66524480405536),(1136,66524614623264),(1137,15053047628335000698926),(1138,57429843203460139597349006),(1139,9335174030110769184956),(1140,67101249760377172994998414),(1141,210014103388211),(1142,262470492037476332793191841836),(1143,1819512527466668073),(1144,98967389151284),(1145,10268082216),(1146,3416373),(1147,10268532776),(1148,11342651512),(1149,2793781),(1150,495447640218402848),(1151,3514709),(1152,1540287703248683030),(1153,544983389372448788),(1154,9445872508952140095696),(1155,176477924999219),(1156,138553766936617),(1157,1531270607113969684),(1158,1819512527466643500),(1159,9076883578784056795311),(1160,11843233067774922489876),(1161,23386847569632316242342252355109000189182951547030),(1162,238052656504864),(1163,25502916733),(1164,136354743648297),(1165,562979093835186205),(1166,15302303785),(1167,210560637960224),(1168,25502392380),(1169,208915598770236),(1170,222108462866476),(1171,1531393203801333789),(1172,1139547058992291960),(1173,16710533144),(1174,16711360564),(1175,193521630584864),(1176,136903425425432),(1177,15975263196342934249477),(1178,8892344070006422151300),(1179,125354526449688),(1180,68723637977120),(1181,554661822473859659052858130574),(1182,9076816018191502762162),(1183,1540284404713799750),(1184,633901773859764786496037789716),(1185,1387154318989631508),(1186,86871619936289),(1187,226505905651744),(1188,188572754493472),(1189,3579091736498885148704),(1190,210019539468371),(1191,756695457309204614),(1192,4612235510914549776416),(1193,3449175),(1194,1117019159478968361),(1195,131951596216344),(1196,100067638968361),(1197,8412688192243149996164),(1198,92369178206232),(1199,138554572243065),(1200,16107618345),(1201,129660873245405478073344021),(1202,9298240002969432588484),(1203,4612172460518827065376),(1204,9445872508951535780027),(1205,4612235510913610252320),(1206,76171182104325592368906373),(1207,138549740404849),(1208,1121496922730668056),(1209,1026904285507821592),(1210,136904499961897),(1211,549492487161888800),(1212,67102098387169056237207694),(1213,563003286043983904),(1214,563003283762053151),(1215,9224412492627606724791),(1216,563003285574426694),(1217,16107995257),(1218,1153054011731607725),(1219,68916815471344631917691028),(1220,4612235516959716245536),(1221,14942340134597927993410),(1222,4612235516959112167456),(1223,186923755413586),(1224,117659019386966),(1225,1139527814987710492),(1226,131955758006358),(1227,29319919473846178935898120),(1228,12215189617),(1229,98967321714740),(1230,563009331076136992),(1231,74357461319984127709347974),(1232,1535745066797269000),(1233,810733700538114069),(1234,756690501184462857),(1235,126456051834921),(1236,7969952822025031950483),(1237,4503148070659668846165739286274198),(1238,1787965337157812228),(1239,3579091735399373209620),(1240,1873515038850056200),(1241,235851754487840),(1242,1697903792319922196),(1243,3579091706258489769992),(1244,68725181423636),(1245,154487893917728),(1246,186926976639044),(1247,16913490106),(1248,208915598884917),(1249,68725181423641),(1250,75868175800576053846638739),(1251,15302311977),(1252,1585320400316309536),(1253,1085498366040080493),(1254,131956697530468),(1255,16107995304),(1256,69823657410009289765077124),(1257,125356540076101),(1258,131953475354665),(1259,131953476304948),(1260,208923115102330),(1261,549499634189058080),(1262,72845455265533977341075596),(1263,6641584539998018142233),(1264,1783483730447679532),(1265,4612235516961259929620),(1266,131956697530480),(1267,53198639737299335484866695),(1268,495447639278747679),(1269,1878069769795043388),(1270,8855193813449732988937),(1271,139102516592668),(1272,1265544484197007380),(1273,1261030437799796756),(1274,1477290084553752584),(1275,7674638256168252850309),(1276,1711436586065690677),(1277,16107618472),(1278,11363577184513824161817),(1279,3579028655863706583048),(1280,1139536614974136484),(1281,4564077015301645584507787325751447),(1282,1540284404713824326),(1283,6937193211099269804917620864696407),(1284,3136315805293932101652),(1285,5571299561310735507476),(1286,27985420348),(1287,138553901154425),(1288,186930197864530),(1289,40878426359450087458638480498427609236),(1290,14020556928097073471548),(1291,945823066384076886365602168876),(1292,1585329197751713824),(1293,50780529785106249844555816),(1294,1261025489527668741),(1295,126458804101254),(1296,125359358943328),(1297,126455112474664),(1298,1085493419445756077),(1299,131952670613544),(1300,208915598884909),(1301,129757876101284),(1302,563006584780415061),(1303,129757876101316),(1304,9076770979996407218326),(1305,9187519006128649724039),(1306,1531279404347662361),(1307,1121527164602982497),(1308,999917878961823879),(1309,66526158405700),(1310,210014103625815),(1311,68010268423848631332905102),(1312,193520556761117),(1313,25692699239116721896177684),(1314,8389599292),(1315,1387155418031472669),(1316,36573585135079031620968469),(1317,544983389372465174),(1318,8523368657784919343254),(1319,14094852763865636397081),(1320,8449626707038980866180),(1321,9076770979996205965462),(1322,262472003526792244406432153644),(1323,166074744438572086273830992015817189769222),(1324,9445818463005617553553),(1325,140754200355032),(1326,972894631594926228),(1327,1139547611433148632),(1328,9076798002144061571207),(1329,8191327264457945768071),(1330,1121518367436087431),(1331,136905372737751),(1332,1139543212245663908),(1333,8449626715836684468356),(1334,9076770979996205637767),(1335,1139547611097399511),(1336,1585320401456848921),(1337,544953148775776276),(1338,544953148775776264),(1339,175925887229977),(1340,77380144848943664574234655),(1341,127008962543780),(1342,1139547611433017560),(1343,68725181423645),(1344,977398225181523992),(1345,72845344589573134576918664),(1346,129757741613093),(1347,9445818463005751771311),(1348,1441205211233746973),(1349,75264118773202451481403598),(1350,9076798003793396162710),(1351,8449559153044570308740),(1352,7932955736241568268438),(1353,1387207095547764756),(1354,98967322140813),(1355,1950287892530503709),(1356,1153058410315129045),(1357,8707894651362471149736),(1358,633898146602641133520477913256),(1359,1040457421293019305),(1360,563010433071169568),(1361,1121515609998917656),(1362,9335133426783810166805),(1363,208915598319645),(1364,8302034750497363517593),(1365,126459139506297),(1366,169882935812127),(1367,169881056821280),(1368,4612235510914549547037),(1369,138549807513624),(1370,74356907868128918665355417),(1371,544953148775759880),(1372,176478126587936),(1373,6510051359),(1374,1139543212379906212),(1375,9335137995816191828137),(1376,8855477612800871088297),(1377,1139536614974202029),(1378,29319808824936074953621524),(1379,131957435777167),(1380,123708883837075),(1381,1720443784515035223),(1382,23623114769),(1383,10330307299411780313096),(1384,131406002446470),(1385,9076838540038198575238),(1386,609136323133382032338839715974),(1387,25502392373),(1388,28992053301),(1389,131956428505129),(1390,1139523965959733272),(1391,999917878961954963),(1392,188022327492687),(1393,391859898905993236),(1394,2150175607069896720337864199553028),(1395,262470492295739758674184388614),(1396,1071983720276615337),(1397,117661570228361),(1398,1062976521022152917),(1399,9335137995816192123093),(1400,208915598762037),(1401,116561924366485),(1402,74357461126318348146303126),(1403,626466879220458553219195666564),(1404,175925081923609),(1405,1842030525804879918),(1406,1860043277261791294),(1407,9076838540037124972679),(1408,1441205211233648665),(1409,15053097165180512075842),(1410,126457663250599),(1411,9335083949869669654692),(1412,262474119626695511910847709250),(1413,1139536065150615580),(1414,15436529705),(1415,1139543212245418148),(1416,16108011561),(1417,981897982156111924),(1418,119860593524918),(1419,1135026966690889852),(1420,1035947774888738918),(1421,1085493419445690537),(1422,1085493417432424617),(1423,981897982156013608),(1424,819754098429173781),(1425,6641539518845151330325),(1426,208915598770229),(1427,14020912673427993042980),(1428,1819512527668027438),(1429,756690507694317608),(1430,8264952076524132671509),(1431,819740904289640469),(1432,8855247886883912065045),(1433,810733705034899477),(1434,1153058409308496025),(1435,12986944728734103691285),(1436,1116971880478351369),(1437,15089819494548301324294),(1438,1720550987703746607),(1439,9150409306713055330424),(1440,74357793383910846921818278),(1441,9150287705672744869909),(1442,8264843990133075779605),(1443,9076883578784056729766),(1444,1117016416471720056),(1445,74959230527714090794819604),(1446,74961702855362755492569208),(1447,136354877866085),(1448,74959156884871125974794262),(1449,14228693124),(1450,8449626715836214706308),(1451,229254013558804),(1452,76171182104325592301797508),(1453,8449563661043385049253),(1454,1139534414608760884),(1455,127004733988935),(1456,508939744919584785),(1457,3210116292387652403208),(1458,1441214007192428576),(1459,9150598493082314055800),(1461,1139547060267761784),(1462,1139536614974054512),(1463,117661570228367),(1464,616566683931880379303698219143),(1467,32039855016569794759639046),(1468,1121523315975774305),(1469,29319661241958691084902422),(1470,1950091627557322772),(1472,131952670466088),(1473,131953475772468),(1474,9445818460257040064688),(1475,9076879075184429351078),(1476,136354877866025),(1477,136355548954665),(1478,136354877866097),(1479,9445818463005818822801),(1480,9445872508950126633136),(1481,9445818463005819134127),(1482,9187487474335262343351),(1483,129757876101332),(1484,9445854485206171025591),(1485,549700692145365843807275499662),(1486,626473529050466815860840693922)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2639297,get4 s2639297 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2639297 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25825b4c5051661 0x25064a08b690526 0x1a1620283ed0d09 0x15040a14b6988d2) (w 0x2c7c33c80790c4a 0x115423284b11112 0x1ba452d8a0b02f6 0x1c9c164816116c2)) (q (w 0x2b8c3a1868516d2 0x25043d283d50e06 0xfb45cc87908a83 0x1504342cb35080a) (w 0x13b43cf45419282 0x25043d285411417 0x2d434287028a83 0x25043d285411416))) (q (q (w 0x36c57385c08a83 0x168c5628113076e 0x1640b6862b16f6 0x1f5a2d1c3d50906) (w 0x168c38d86858526 0x168e42187f1104e 0x176c2d186851661 0xc822d1c5050a82)) (q (w 0xa4c3c843218906 0x25061198b288d0b 0xc84562c6850e05 0x1e843d285db0f36) (w 0x2b12190c5a30a82 0x275c2d18321016a 0x13e4427432180d2 0x150619080690f4e)))) (q (q (q (w 0x2bd22d1c9071181 0x113c1f549078b2e 0x25fc15d809d813a 0x14143d342bb84be) (w 0xc84573c84f089f 0x16c3fb4af580d2 0x2da60348ae6966b 0x3a2094c42b0251)) (q (w 0x17743b740e981de 0x2db60c98b6c8edf 0x1b5a487c597121d 0x10a4545430d861a) (w 0x39637f80e48daf 0x23244dc5b71135 0x1774120408d816a 0x285e3f38a168483))) (q (q (w 0x149c47382791455 0xa3458683ed138e 0x13d438a412d825a 0xc84096851a9517) (w 0x146e1488706825b 0x15c0894b738536 0x152c58a4b7582d2 0x92c3b785ed08aa)) (q (w 0x10e45ba86ed079a 0x1f5c2c785d90b42 0x10141f682910fa2 0x185c27b84e9020e) (w 0x17b61ea85650cf2 0x2dd437683cd171d 0x1c8e39185270c1e 0x14c17a82370c99))))) (q (q (q (q (w 0xb2408983050612 0xd4234872b02c2 0x22d431e86170c02 0x1c8c3eb88890cf2) (w 0x1f3c18087cd0bb6 0xf5414887c50f56 0xa443e940358bda 0xa5c0968b73006a)) (q (w 0x12545a64035825a 0xb24234873c8bdb 0x1f0418088288e47 0x8c2180c0350e3a) (w 0x19440b0888301ae 0x1bdc39e804f079a 0x6e42ee8b750876 0x19e441f884f0c2e))) (q (q (w 0xfb42b284e909ee 0x1c743c483d5080a 0x1032027c035108e 0x290c13785ab0d5a) (w 0xa1c1a6825114ae 0xbe401880fd0e46 0x13041d48621082a 0x165c0dc8a9f15d2)) (q (w 0x1fd41ea840509aa 0xd441a88470f12 0x5ec5ba86f6869b 0x35c33c89130c2e) (w 0x2d4444485ed0d36 0x177421d845508ca 0xd3441f84ed109e 0xfb4180804f106a)))) (q (q (q (w 0x1f043c483d5080a 0x2d2c01a871d15ea 0xa3c01a871d0fb2 0x13e01a87d915ea) (w 0x2e7417c82bb03d9 0x165c4838ac305be 0x20fc180c2590982 0x1036144804e869b)) (q (w 0x103421dc4ff0f4d 0xd32206c0350fb2 0x1014205885501ae 0xd363c483d507da) (w 0x28ac0d58b3f0601 0x2b8c3ac84f5107e 0x1e241f684050f4e 0x20d429387d9009e))) (q (q (w 0xa2c01a871d081a 0xd43ec804f0512 0xbe431689aa8603 0x1f64144844e881b) (w 0xd4180884f009e 0x13e0d58b52806b 0x149c2608a2b0996 0x113e0b0810c8603)) (q (w 0xc122b2c1270289 0x181c2eb45a38b46 0x59c0b686fa8b57 0x1e444d387ce8c0f) (w 0x1e440d987d68c5b 0x1c0a356c7c50fa6 0x18b2391c71b12e6 0xfb42ec88e714b6)))))) (q (q (q (q (q (w 0x1c1c35682eb05c2 0x10141f68439051a 0x207c274882085d7 0x17644738a5b0c5b) (w 0x1e6c1708adb07da 0xc8421c82eb168a 0xbae01a83ed080a 0x1e72356c4ff1059)) (q (w 0x20b63cf876f89d2 0xbae17582990641 0x8bc11a82a703b9 0x7760b68b01060a) (w 0x17c40d888ef0395 0x35c08580e1050e 0x42c2cb89548217 0x1fd442388350c22))) (q (q (w 0x42e0ca87a702da 0x96408589490699 0xbdc17887d90eb2 0x213c3ef81dd05da) (w 0x196431886df05c2 0x29c4b187c10366 0x2cc05a816d015e 0xf542db871d1686)) (q (w 0x1fd442380350142 0x20d2085c4830f4e 0xa2c3ec41b18876 0x20a40858b690367) (w 0x17c08d410b85d6 0x1c0c05787268397 0x1eac05b872a83bb 0xbae2a188fc854f)))) (q (q (q (w 0xc8609685411069 0x25e2085c4690215 0x6cc190421d843a 0x4b401a810b1686) (w 0x6ce06f86468217 0xfb403483011711 0x2e2c096810b0f4e 0x296a034c12d0f4e)) (q (w 0xa44590410b8bb2 0x1a414d803500d2 0x1f62096c069052e 0x1a2180c0690512) (w 0xd405a871d11f2 0xc043e04035825a 0x1af201ac12d006a 0xd4034c59d16ae))) (q (q (w 0x130450884ca825b 0x1e743d288dd0a4e 0x140427d850709c6 0x1e72180c03507aa) (w 0x289a190c50709f6 0xc6451d434d8a0e 0x1506283879a8877 0x80e26082031455)) (q (w 0xbdc24885ab0811 0x35c1978a4a8a87 0x16ae0dc82310d6a 0x175a318c4fb0069) (w 0x162429e828705da 0xcbc06b84e109be 0x21c4446893f0816 0x207c323c4830b2e))))) (q (q (q (q (w 0x6e42ce84fb0d76 0xd418083d50d72 0x1f7e05a83f08dbf 0x1f7c441c28f0e25) (w 0x1af445a830107aa 0xd431887b70b3a 0x392318c6310f9e 0x120c49f840b006e)) (q (w 0x1f3401bc6bb10e2 0x16ac05480b9016a 0x18841ea89030b3a 0x4f429384cb0632) (w 0xc04260855516da 0x16ac3d540e5806a 0x18842aa8b6d01ca 0xd431883010982))) (q (q (w 0x191c2a1874c81cb 0x223443885970372 0x24fc1a784848b57 0x22f435d8871006e) (w 0x2d42d587cd0d86 0x240c35d80a90172 0x1c1201bc3d50b3a 0xdc3a285f311e2)) (q (w 0x132c18c830101ca 0xd431885270982 0xdc232832a806f 0x130451584cb034a) (w 0x18c4293830107da 0x2a60ca8b0e806f 0x1c5205cc4f10f71 0x121627880e5851e)))) (q (q (q (w 0x12142d5c4f10fa1 0xc0401a812d016a 0xd401b80b9006e 0xdc1448300806f) (w 0xd436f8aab025b 0x68c21d8b0e890b 0xc0401a83d5090a 0x4b435c443b806e)) (q (w 0x13ec389412d806a 0x18c627d8778890b 0x4400a800b062d 0x11942c086090482) (w 0x68c5b68a6908aa 0xdc21d85dd025a 0xd201bc3010aaa 0x2b02096c0371306))) (q (q (w 0xa3c180443b8452 0x94421d82868dbf 0xc6453d819504e2 0x165c57480371206) (w 0xcbc52580d70372 0x18040968301153e 0x4b601a859d0d8a 0xdc09685011661)) (q (w 0x1efa096c0350dbe 0xd4096843b8a02 0xd401b8719006e 0x4b401b87d6825b) (w 0x1f5a096c0350a02 0x4b414486df8a02 0xd601a8301006e 0x11bc29785ff0e91))))))) (q (q (q (q (q (q (w 0x176415240378b9e 0x212416e412d806e 0x35c06f832f025a 0x120c01a840b127e) (w 0x102e5cc880a825b 0x120c1a88359114d 0x24fc1a784ac86a3 0x183430b88710d2e)) (q (w 0xd3e24183510226 0x180408988951349 0x1a5c25443518c2e 0x18bc1a7846f06a2) (w 0x1014205848302da 0x6c21a7c0350946 0x207a1a7c34f0bb2 0x11843cd835189fe))) (q (q (w 0x1cba1acc03504ee 0x14be3ff840b88d2 0x17fe230846f0e65 0x1c0a1a7c34f06b1) (w 0xa741a78359926e 0x1de6442810c869f 0x9c23efc9111601 0x212612a80db10b2)) (q (w 0x9c42b88395142d 0x23d44468697032e 0x664307860d0c2e 0x23bc49287de872b) (w 0x1f7e0cc82bf058e 0xbc447a88ef11a9 0x17c43ef85a304e6 0xe5408981e900a2)))) (q (q (q (w 0x212424187f11086 0x66627c816d0332 0x7a649282eb1219 0xbae1ee80db0ef1) (w 0x7a615f82c703d1 0x66c139819d0c99 0x7a64a081e8833b 0x120c0cc88c71065)) (q (w 0x7a449283048333 0x66c07080530be2 0x185c300810d0226 0xbac25686970c7a) (w 0x1e4c0b684050942 0x1e743d283bd0f42 0xd3c31784d50332 0x66e2ed8a988333))) (q (q (w 0xe564278809104e 0x20d4400819b103d 0x1de427c83948ef3 0x1e6a3bcc0350b2e) (w 0x1f7e3d387970336 0xd3c01a81990ef2 0xa741a787230b2e 0x149c57684388333)) (q (w 0x1a5c0d7434f8216 0x44c3bcc6170e47 0x2e5a424c16d00b2 0x1764293834f1532) (w 0x14141ca434f8b1e 0xd42028849069e 0x20a21cac1990b1e 0x202c424885988c2))))) (q (q (q (q (w 0x9ba1cac395006a 0x15c417a85f11652 0x17442eb80e100a6 0x1804446810d0226) (w 0xbac34b868b0c2e 0x1e4c20284a1095a 0x2c7a424c16d0f42 0x2122442c45908d6)) (q (w 0xd3c29e87a5077a 0x1e9c2c787df0ec2 0x130401a8405072a 0xd3c4ea43958332) (w 0x10141ca87c10f1e 0xd3c4ab43958332 0x6641ca871d0e06 0x16bc2c24199880a))) (q (q (w 0x16be42d810c872b 0x6660cc859b0549 0x73e2ce81cf0d85 0x1b0c3efc8bd0c65) (w 0xe4425648498b3a 0x216e12882868723 0x229e49288ef060d 0x24941828941060d)) (q (w 0x2356283878e918f 0x237624d80790291 0x22244bc8970281 0x23c603c81490746) (w 0x23e601a82911015 0x1a9413782ed10b5 0xa4439e84830592 0x5b406b81b90b2e)))) (q (q (q (w 0x1de408648fd88de 0x23f60b688fd0ef3 0x23e2483c8bd1431 0x1a6a47cc19911fa) (w 0x192a47ec45908d6 0x20a2325c8f90fbe 0x192e0cc864b0522 0x66432582910f81)) (q (w 0xc243ee819c8c97 0xb243e7863d111a 0x1cac58786970d16 0x1f1423783ff0952) (w 0x7a45b2419d8fa6 0x14c31e85f1118e 0xef425689970d2e 0x2abc0ce41e982da))) (q (q (w 0x1f1424181e90fae 0xd43e487d30f56 0x73407080db02da 0x1caa0cec58f0b42) (w 0x75c23781950a76 0x44c37680490496 0x12a434b861716ea 0x120c0f487d702da)) (q (w 0x1f1406d80e1033a 0xd43e487d30f56 0x7a20cec16d0ef2 0x1f5c3e987c501c2) (w 0x1de4241816d05d6 0x1f340b6819d0bb2 0x66432587d90f56 0x7a6230880a833b)))))) (q (q (q (q (q (w 0x2b5229dc0350522 0x20d2325c1b90b2e 0x163c0cd477989ee 0x14ec3ec87c90337) (w 0x6760cc8035033a 0x14ee01a88490ffd 0x11bc22c846b002d 0x11bc3198732802f)) (q (w 0xb2436188bd0c67 0x21243da47dd8b3a 0x113c1b383048fbf 0x94431988f982c2) (w 0x185c30088bd04de 0x1f7436286c30c7a 0x6e42cb87df0b3a 0x8dc492453b8a76))) (q (q (w 0xb2454988f88c67 0x13040d282b08fbb 0x66429d819c8fbf 0x137c43f8a068a77) (w 0x219c2e882ed0a7a 0x165c24186470ade 0x102a323c88d10e2 0xc4c35a440b88c2)) (q (w 0x1f7420546b5862e 0x1b14300863d0c2e 0xd42cb81b90b3a 0x23e623087b08817) (w 0x6640ce80350816 0xb34486440b8a76 0x18cc18442c18582 0x764594453b860a)))) (q (q (q (w 0x17c40ecc8c70a76 0xd423087c88a77 0x18cc42487cc8c67 0x1c6a0cec19d0816) (w 0x1184386440b8a02 0x1c360ce8633806a 0x1c1c463c1b90c8d 0x2446388859d0d76)) (q (w 0x244e2ce88c70d75 0x6740cc870d1221 0x1c345b9871c8e1b 0x1a4a0ccc199033a) (w 0x2d0420c419d817e 0x9cc0f883088e1b 0x2b42ff41f1858e 0x5418845ff8332))) (q (q (w 0xca419183730022 0xd42ff852e9223 0x215a4a0c199015a 0xa8446386bb0b3a) (w 0xa944a08199015a 0x1aec46382a48543 0x1f2440588578b3a 0xa8601a89410542)) (q (w 0x2c407081090a75 0x140439d453b814a 0x252628087569283 0x21a6026833710d1) (w 0x1e5a4aac34d15cd 0xa8447c45038a06 0x215c3d548f9806a 0xa8447c87b50f82))))) (q (q (q (q (w 0x171e07085c68543 0x1cca42bc0e110d1 0x1962434c72b118e 0x21a408248f9920e) (w 0x66c237873302da 0x4161508199015a 0xd408282910f91 0x14143cd41058542)) (q (w 0x273a483c82710d3 0x120c464853d146e 0x14ea464c88d10e2 0x120c3c987a511f2) (w 0x141455241098212 0x120c44687e70212 0x27b425641099192 0x1a2c306816d0222))) (q (q (w 0x1a2c59b81090906 0xa840cc84830212 0x1c9a084c5ff020a 0xd3c056846f0bd6) (w 0x66415084050212 0xfe44044109820a 0xd429743f9806a 0xdc17b88668a5f)) (q (w 0x9fc14282dd025a 0x223432383b1037a 0xa842ec803510e2 0x120c0b689470906) (w 0x1db439783f90a5e 0x2b401a81090f92 0x266a01bc1050332 0x4263d581058522)))) (q (q (q (w 0x4b63c7834f0c25 0xc2418282f111dd 0x1eac148812c8333 0xa8408487bf080a) (w 0x11ac5894037806e 0x94041412d88b2 0xdc31942a18052 0x1c721d8c0370e22)) (q (w 0x1aec46387030a0e 0x1c1c01b871d0b3a 0x1c6a1d8c0370762 0x1c1c01b83b112e2) (w 0xd3c49b43f9806e 0xdc20282910e06 0xdc38383b107f2 0x8ec11e86e8806f))) (q (q (w 0xec62808826869f 0x15021fcc6df0fb1 0x238a297c037051e 0x14bc3e6453b873a) (w 0x21a2297c4611052 0x42c0cd88270536 0x66e01b852f086a 0x2024405828f0a05)) (q (w 0x140e01b819b006a 0x130451587650995 0x1e5c27e889d1002 0x16dc2818555051e) (w 0x66c40587ff006e 0xd40cd87c9006a 0x41c01a819b1262 0x740cf419b806e)))))))) (q (q (q (q (q (q (q (w 0x21c4443826e803b 0x434307860d11ea 0x14be29382028a07 0x23c40a0844d0291) (w 0xb24395444d80ee 0x17fe2ba893e8bd7 0x44a319c5810c11 0x1cbe16480ad13e2)) (q (w 0x42a3b2c3ff0995 0xf14379486795de 0x232c54381ec90d3 0x149c2c085b10c42) (w 0xdce1b983148b63 0x221e5888a0b0f49 0x22761dd83b706bd 0x860ef82430041))) (q (q (w 0xc1a463c3bb095d 0x7b2117c2f5045e 0x128425448c98486 0x1b0c45e84051197) (w 0x17c50d48e382ce 0x1d56028875491f3 0xe4644688710721 0xc22010c0770041)) (q (w 0x152203bc2cd046a 0x11322a4c5d10432 0x238c2ce42438486 0x113623785070e4e) (w 0x132a471c0370e29 0xe0e1e7838306fe 0x73e0e7816713dd 0x1f7239ac4fb0e69)))) (q (q (q (w 0xa3c0e747dd815a 0x13c438a4931889a 0x22f40d7816d127f 0x244c2ce86c31262) (w 0x174a0d7c44d039e 0x2ac16041cf8a8e 0x151e07e8286889b 0x13c40d784611041)) (q (w 0x136c1aa84dc9263 0x6bc0cd893086ab 0x258e0d78a2092af 0x2ae0558a1d0be1) (w 0x24322a3c1bf0a8d 0x11844b149718156 0x15060d7854092c7 0x15044ab8abf0761))) (q (q (w 0x11844988963035e 0x150627a878e835f 0x1ab641684f50d59 0xda0d8c1af0361) (w 0xdc146879112ea 0x1764356858f056e 0x2e720d8c9cf0362 0x112423942b78af2)) (q (w 0x22c09d83810966 0x1ab6165898888e7 0x4400580150c9d 0xf7c213841a905b) (w 0x17962f289f89263 0x1e8245dc8bb0da1 0x22843f349578a0e 0x211c28388f692c7))))) (q (q (q (q (w 0x1ce247bc7d30526 0xbdc001473988de 0x4342e9804d0126 0x185c45a888d0226) (w 0x167436286bd0d76 0x2bc3f6850b0a1e 0x128c1798461100a 0x1c2a3f6c8f70e2e)) (q (w 0x211c3f6831f00a6 0x12d440280af14de 0x23dc38b82f308c2 0x25ce0a684a3102a) (w 0x1fb435e831f0ce5 0x201405781610b3a 0x10b421382f3108e 0x1c5c2ee89730ace))) (q (q (w 0xbce251881511ee 0x29f218fc501108d 0x210c18f8599085a 0xbce3e9881505e6) (w 0x130419e854b09c9 0x1e8441c882f0372 0x166428384f109f6 0x159e2a5865a863f)) (q (w 0xc7e280831f1085 0x21cc4fc828d0f75 0x1d4c17b85d30db6 0x20e419e841d0202) (w 0x142c287850909da 0x212c18f8847085a 0x5d430284768ce7 0x174c17b87530202)))) (q (q (q (w 0x12ec2dc86cb111a 0x19cc42183c10bbe 0x1664285850f0a12 0x10b4425836b06c2) (w 0x2054179831f108e 0x114c19642f38fa6 0x280c32783250652 0xf7c302893114ca)) (q (w 0x1e8218fc42d0efe 0xcb627f83258522 0x19ce14682cb0f75 0x19cc17b81571311) (w 0x19ce425850f0a12 0x174c3bfc88f13f1 0xa3454887bb05da 0x40c51c8a610b16))) (q (q (w 0x142c28785090c9e 0xdb2327cadf0b32 0x180414687bb016a 0x1eec4fc82cb0daa) (w 0x161c4168327051a 0x1d4c0808773151a 0xcb4417864f0ce6 0x10b456f831f100a)) (q (w 0x212c2cc850f0a12 0xcb61448956863f 0x1af44398af10f76 0x211c42587d30b3a) (w 0x205447b8717063e 0x20b218fc2f30fa6 0xbcc18f845508ca 0x6e4278883885e7)))))) (q (q (q (q (q (w 0x176c2cc85a0863f 0x1ab21b6c963108e 0x19ca327c15705ee 0x230a339c71706da) (w 0x212c33988471142 0x211a1b6c50b06da 0x1d4c1b6842d12c6 0x23dc17984790932)) (q (w 0x211a179c7d3102a 0x212a196c28d065a 0x27e444a843d0e72 0x9442c58577083e) (w 0x1434284831f1522 0x1b14300859b0b32 0x174c17686bd10e6 0x40423c850b0a1e))) (q (q (w 0x22343f3848b0ea6 0x208c38b859d0d76 0xbcc19687bb12ae 0xc7e3e9881511ee) (w 0xaf41b6c94307e1 0x183c47388f5116a 0x16427f8113105e 0x201405a82910f42)) (q (w 0x141419245098f76 0x270c42585091086 0x1d4c0808709100a 0xc963dd84790916) (w 0xc94285850f13b5 0x432192c84702da 0xc7c1924509816a 0x1c5c1798823065a)))) (q (q (q (w 0xbce3e9881511ee 0x27e218fc2d512a1 0x177c428432d8a32 0x77c17e450f9056) (w 0x13044fc85191536 0xdc432a87d110e6 0x8ec2d282ed0606 0xbf63c884f90f9e)) (q (w 0x133c26084ef0fa1 0x15d40ca83f50632 0x23fc3008a4704e6 0xa9c490811f0daa) (w 0xa9e27c87cf0e56 0xca4013820b09a5 0x1e408c80e90106 0xc240b286ed11ba))) (q (q (w 0x248458a86d50c7a 0x1f24229845f096e 0x1cac34c8179054e 0x1f5c27c87cf0476) (w 0x24e2013c7910fb6 0x4660a8808385ee 0x1f5c17e80270e8e 0x1cac3ed87cd0bbe)) (q (w 0x1a6414c82930536 0x3d41434027925a 0xbf60b784ac854f 0x137426d80450381) (w 0xfd6358855a86e3 0x2062277c28509b9 0x55c37344f98a02 0x257438d467382d2))))) (q (q (q (q (w 0x1ab646a87c08d33 0x1ac63d880350f65 0x1b9e0d780350cc5 0x81626682051535) (w 0x139238bc5991569 0x13962ca841b0b0e 0xc422bcc5790e81 0x102239cc10301f6)) (q (w 0xc323a0c8c316be 0xfdc1f880330036 0x27a3a9c10d0226 0x27e1f3826101f6) (w 0x15fe2bf858b0835 0x1dce18983150835 0x1f2215cc17b0571 0x2aea3f3c7cb006a))) (q (q (w 0x2de446147ed8592 0x20561658aba900b 0x992411c4f51005 0x452132c8010522) (w 0x11e4461482d82d2 0x15c419684d2911f 0xb2c139826f032a 0x21c444a8900865b)) (q (w 0x113c307860d11ea 0xb2c0c448a1815a 0x63c0c984e08313 0x1ecc0d786b091ef) (w 0x24c62ef8a5a9203 0x19ba4abc4eb0cb9 0x3c00480130526 0x18c24b1c7010f12)))) (q (q (q (w 0x7940c684c9157a 0x19b42ca84dd09c2 0x4c004878d0dce 0x1b9e0c78193001e) (w 0x4c17682a70cdd 0x165400780090322 0x14f40f942a7831e 0x63c0c9859509ba)) (q (w 0xa9e3be86e7054e 0x64c0c7800f15a5 0x1b9c2cb866e8dcf 0x3c004877d054e) (w 0x63426642a78026 0x13c4153477d8326 0x1082153c9630e02 0x166407a8129143e))) (q (q (w 0x1342380c42b07be 0x13460c9818d0a4e 0xfc24b1c3bb11d9 0x63404d497387b2) (w 0x262c492409b8326 0x262628087f692eb 0x194a4cdc4ed0d01 0x34c13e44e789ce)) (q (w 0x163c38640d38ec6 0x63c2aa8b868e1b 0x64e2c781e50326 0xaf416582d101a5) (w 0x34e0c6800f0322 0x2400981931335 0xd842a94191801e 0x8f40b483088327))))))) (q (q (q (q (q (q (w 0x240c8898883cb 0x10320c8c00f0026 0x2cc2f849a58202 0x8942a949a7814e) (w 0x100a112c4e109b6 0x163c11249cf8852 0xda418983170aaa 0x26264c4899b0322)) (q (w 0x242a0adc15b0cfd 0x22d447a8a47016e 0x4560b781148cff 0x242e47a8873164d) (w 0x1cba4cdc33d0acd 0x14a4265472f82c2 0x27c624e8a8c93db 0x9d61df82750229))) (q (q (w 0x273a501c3df139d 0xae1ef802f0056 0x108422183a71221 0x273e2ca83df13a2) (w 0x165426d83ad0835 0xea41d6841c940f 0x106020899e9423 0x2866236845b0015)) (q (w 0x11462ca833d08a1 0x26a250dc4c10d4d 0x59418449a987c6 0x2d6c5174a1d85a2) (w 0x124c5464a1f957a 0x1804439832c9443 0x1a32513c6c50d7a 0x1ea251cc697152e)))) (q (q (q (w 0x13cc4204a3b89ea 0x21c444685429487 0x23b4477887c8a87 0x11fc1dd83b70c76) (w 0x1a5c2d480cd095e 0x185430b88730cb2 0x28a4292487d8c1e 0x199c41885a70b72)) (q (w 0x1a7c1dd83bd076e 0xc1a34fc873116a 0x1a5c31e80cd05de 0x16a4477869f095e) (w 0x11fc44e42ef90e6 0x17d4177868d095e 0x1f8409b80dd0be2 0x5b443e876904ba))) (q (q (w 0xbbe3dd87ad026f 0x1f022fac8cf095d 0x1414292469f8b3a 0x8bc2dc85ef0d3a) (w 0x3342d487bb0b4a 0x1a5c31e84ff02da 0x262c48647e190e6 0xdac23a4831845e)) (q (w 0x120c4bd487d86c2 0x233e14887aa913b 0x1414280878f0f82 0xe8c1c08b1292f7) (w 0xa4c3d54a578886 0x2a1e27a87b894fb 0x296a0adc23902b5 0xa72549c037086a))))) (q (q (q (q (w 0x2c4a54bc5a10862 0x17644ea4aa588ba 0x1e3c2a087b91526 0x233c3e184050d62) (w 0x1c41e589dc8a83 0x2a4e1e58b9093bb 0x26ee1df89bb16e9 0x22aa555c97b0f7d)) (q (w 0x3e43b948ab8916 0x226a557c9d101fe 0x268436c8a350632 0x233c3c780590f86) (w 0x1e3c2aa84f502c6 0x1ca40838b33119e 0x268413587be9343 0x1e3c02c81071666))) (q (q (w 0x58e3948163119e 0x352135c8cf13ad 0x29bc13540d5800a 0x1ecc0b187b10852) (w 0x1e3a0b1c7c30a82 0x27524d0c8cf150e 0x1c1421889a10216 0x15043d987c302c6)) (q (w 0x2a920b1c8cf0f1e 0x18ba2a0c54b08e2 0x150451b89d5919e 0x58e3e1816304d6) (w 0x150607881010539 0x233c3c78163150d 0xf041e38b1282c7 0x1f0c23086b0878f)))) (q (q (q (w 0x1682552c1630f6a 0x176c5528591085a 0x58e3e181630f6a 0x1f02552c4e90f6d) (w 0x4043024ab58172 0xd0c3bd4abf8b32 0x2b0608087aa8ef7 0x147204ec09d0389)) (q (w 0x11626d84dd008a 0x1144229845f1625 0x107c225858c88a3 0x163204bc095012e) (w 0x100c22389cf0132 0x13042ca83df012e 0x2662ca899a812f 0x2444223c529145d))) (q (q (w 0x25c04c8b130a3b 0x1efc17287df0d26 0x141c28084c10f1e 0x12ba4cdc7630172) (w 0x266c36345af8b5e 0x1af443985b89337 0x1f0c28c859d0b4a 0x13ec1ff889b0996)) (q (w 0x2e4260850109e2 0x114244dc99b0d8e 0x1c04b445187be 0x109e21384509337) (w 0x114608085990849 0x273e029804d1359 0x2e436385950cb5 0xe8648083a50742)))))) (q (q (q (q (q (w 0x141c2938a1f0f1d 0xe041e780b90d8e 0x4b61d08b5d025a 0xe863da83b50be9) (w 0x1ed41d0816d0e09 0xe8428388f28743 0x115c3608a448743 0x1f0c28087bf078e)) (q (w 0x1ee2096c3a1025a 0x1efc27683a194b6 0x1f0425984b7078e 0x2ccc16243c7825a) (w 0x114c22b87b10d82 0x58c2d28a7d078e 0x1682162c12d0f82 0x1f0416287b30b22))) (q (q (w 0x1ed425984b7025a 0xa744fa8450858b 0x1643f087450636 0x1984467878f05de) (w 0x12bc3d8868d0d1e 0x111452b83b50852 0xb140b6810702c6 0x12aa177c12d0f82)) (q (w 0xf1e24582f71152 0xf1c32dcac10e89 0xed42c882ef151a 0x5b43e0816314ae) (w 0x1b02177c12d058a 0x1ec449083c788b6 0xf423f0c48310c2 0x35c0a2814b00fe)))) (q (q (q (w 0x223442f82ed0fc2 0x1a2c3a2887310e2 0x120c25586950d1a 0xed40b682ef0f66) (w 0xb14251838114ae 0x58c2d2844906d6 0x1c1203fc12d0f82 0x3c454642ef94fa)) (q (w 0xbba255c5910862 0x1fe09687c100fe 0x164421483df0835 0x18bc51b87b885df) (w 0xe94467878f09ea 0xb141c0807f1626 0xdf203fc12d0f82 0xa443c7412d8b4a))) (q (q (w 0x106e44d87c0858b 0x18be24582f70bad 0x1a5624e849f1625 0x26922a4c5490ba9) (w 0xedc25345d582e6 0xc341f744a7890e 0xd0c526430d8166 0x226c49687c08fc3)) (q (w 0x16d421385e290c3 0x1ee2213c1630b6e 0x672213c4271706 0x2a943dc419d819e) (w 0x16416287aa8f73 0x12a434b86170226 0x67443e42c582da 0xb1423c8a650dae))))) (q (q (q (q (w 0x16dc43087050142 0x109c2ef87b502c6 0x1ce43d546d78b6a 0x22ba43ec7630e12) (w 0x12a43a2868b05ee 0xca443e84790d2a 0xf7c36b8a5d0806 0x1ee40b681630b4a)) (q (w 0x16d421385df0f6a 0xb12201c8610e0a 0x1ed4430870508f2 0x28421385b50bbe) (w 0x195c17b865a858b 0x1c240ce80d70d82 0x58c05082c514ca 0x16d42ef87b502da))) (q (q (w 0x67621388610e0a 0x1eac080897d0e89 0xcf4589845b0d82 0x5b40b182ef0e12) (w 0x1eaa162c8610e0a 0xe9c2a584df050a 0xb142218b1314a6 0x1ed4201819d14ba)) (q (w 0x16442da84270bbe 0x122c538419d87be 0x35600680d4858b 0x106a0cec19d0835) (w 0x12220cec19d0852 0x169418f4403876e 0x2dc4a18618863f 0x1a3445a86970c02)))) (q (q (q (w 0x109e11485528837 0x122601483890655 0x2ac21c8c4830721 0x3744d6465782ce) (w 0xfa449e465b81b2 0x17de14285f687d3 0x6f42a28229050d 0x2b4435342298b2e)) (q (w 0x1b5e1f3800d0982 0xaec13c8b55099d 0xf8c2c180070982 0x1b5c26e427987ce) (w 0x13042cb82790506 0xa0e07d841484f3 0x1a9c26e82870752 0x9e42c682b5001a))) (q (q (w 0x1b5e2cb84c104b2 0x17dc060827b100d 0x165c13c81c50dae 0x30440341c58982) (w 0x69c266820904fa 0x96426081bd03da 0x109a060c1c50026 0x7b413d84cd0a56)) (q (w 0x96404a8229050e 0x1a9c1d481c50026 0x165c26080c109ba 0x1334104827c812b) (w 0xa0c1144209834e 0xea404a820903da 0x71406086a709ba 0x13042cb800d0026))))))))) (q (q (q (q (q (q (q (q (w 0xfac31c400d84b2 0x14ac1b5827d03da 0x6ac2668415100e 0x2d4c2654095800a) (w 0x8a42a985270183 0x1a9c26e80430682 0x130412c8597037e 0x198c180866c838b)) (q (w 0x716144800d038a 0x6340c88abd0f09 0x1a9a13dc78d04f3 0x6f42a28551082a) (w 0x6ac403827d05be 0x96426081c5000a 0x14e416d81ec838b 0x201c193820904fa))) (q (q (w 0x6ac04a84cf099a 0x15140c781bf0626 0x13042cb84dd09b6 0x82204ac00d04b2) (w 0x96426081a7100e 0x163422283ea8413 0x1a9c0218287056a 0x9642608597037e)) (q (w 0x141c3fb4283801a 0xd0625f828d0603 0x7b400682830d6a 0x111400542838412) (w 0x14e4157854b0b1a 0x1334403832704fa 0x7b414181ab099e 0x25412c84c10b2e)))) (q (q (q (w 0x1a9a0e2c209038a 0x6f42a88229108a 0x25412c84c1038a 0x7cc1b38a4a838b) (w 0x9ec197828d0f12 0x63c3b8876d11ee 0x165c04a853d038a 0x27b4008409584b2)) (q (w 0xad42c683e11222 0x136420a8043050e 0x243c51281ed04b2 0x165c04a86e70982) (w 0xc0425f418f8a96 0xc420e2c1bf0356 0x71213dc4cf0562 0x6fc13d8a9f051a))) (q (q (w 0x1304006818f09c2 0x63e2cb80950dce 0x6fc18981ab04f5 0x3426084dd09b6) (w 0x7162cb80950dce 0x6ac141c9890cd5 0x8a4264430184f6 0xc040df86a70086)) (q (w 0x1b9c00682590982 0x63c0e28597012a 0x6ac1a04095838a 0x3413d81a3031f) (w 0xa2425f41c58982 0x2414687890a0e 0x2bfa0e2c00d038a 0x14e213dc5970686))))) (q (q (q (q (w 0x133400582db0a96 0xb43f9832704fa 0x133a016c4c10622 0x7b433a802d031e) (w 0x136c47b81bd0412 0x9642cb84e1153e 0x25413d81c5001a 0x171429c402d8982)) (q (w 0x7b42c681bd168e 0x9f4005867507ca 0x133c2668807064e 0x165c10483130356) (w 0x9ec0e2800d04b2 0x254016833d0982 0x63404d8a6a801b 0x9ec0e2800d0012))) (q (q (w 0x1e12006c4c1012a 0xf9417f402d8322 0x63e1e48682812b 0x7160938495147d) (w 0x82628b836b0aa5 0x151a12cc5f30e3d 0xd43cc42db8b2e 0x69c58342ff8f2e)) (q (w 0xc0648884ca834f 0xd0640580351035 0x2444180853514f5 0xe2451743678982) (w 0xf5c2204389871a 0xf264398ad6871b 0x117c58f44418d7a 0x8e450e44d988a6)))) (q (q (q (w 0x8441bc88ec8a6b 0x16a418483050b7e 0x2b45674379819a 0x1d542e389ac8a8b) (w 0x28bc46d8abc8a8f 0x6445b645518a4e 0xc3618683f68323 0xb3c18181f70b75)) (q (w 0x217c10c88c283ef 0x16fe3c583f28433 0x1716229845f0d35 0xb20a3c125028d) (w 0x126455f402d89a2 0x12ae24e84aa89a3 0x21b22fbc17b11b9 0x6442d846398b32))) (q (q (w 0x16c619e8a068323 0x14ea331c595155d 0x5cc206450b8a16 0x14ee260870c881b) (w 0x284a0b5c16b1375 0x5bc13a466b94a6 0xc2e185862884eb 0x1f0a1bcc79506f1)) (q (w 0x289a314c71f016a 0x2a12336c59d1102 0xc64592890b0a32 0x15da341c2cb10e6) (w 0x1af417680d710b6 0x16742d281f31496 0x8c43ad46a787aa 0xc6406b80df163a)))))) (q (q (q (q (q (w 0xcbc0dc89031496 0x1ad601a878d153e 0xdf4286830f1611 0x28f435e85a50d4e) (w 0x21c4204848f111a 0xc3e1ea859d0d76 0x18a2286c9eb0d79 0xf041d946d78512)) (q (w 0x1c3627887368767 0x15da3aac00b0505 0x1b7a359c6b31612 0x13044aa84050c96) (w 0x1e162cd87191306 0x130439081a316a9 0x1b7c07e867c8e43 0x10ec3b586b304a2))) (q (q (w 0x124424689490e42 0x1e1400281bb0e82 0xdf4438888d0faa 0x16942ce86bd0d76) (w 0x1c644af84c309aa 0xd41f689551306 0x1a9a21dc3d50b36 0x2ba42cb832f0a7a)) (q (w 0x6144814491953e 0x12443e9835f16ee 0x1d041be87d5091a 0x9542b9857107aa) (w 0x223443886bd0ed6 0x1ad22b9c59d0d76 0xa3c33ecab30dae 0xc401a85730fb6)))) (q (q (q (w 0xc3c33e45738376 0x165c197853d051e 0x135401a8a9f15d2 0x123431d430f8986) (w 0x22340c58ae10e82 0x1aec1be857710e2 0x1f4c2d2859d0d7a 0x15cc18787c50fb6)) (q (w 0x135421d83d5006a 0x1eaa187c1bb0986 0x123431d818b0922 0x21c4446874115c2) (w 0x167435e86bb06fa 0x1eec3e187ad0b4a 0xfb40dd8721061e 0x1426a83d5006a))) (q (q (w 0x141c3d4418b8986 0x1e44006878e8377 0x19b40dd430f8a0e 0xd7a248c30f006a) (w 0x15dc24682690f02 0x61435486430a92 0x1f5418784910ed6 0x21cc1be8871111a)) (q (w 0x16942ce86bd0d76 0x135421d855507aa 0x62c0dd84c30062 0x1104363418b806a) (w 0x167435c83210512 0x62e0c580350d92 0x9a619082950d8d 0x1a8c0e382d30a49))))) (q (q (q (q (w 0x9a40c2c5a5030a 0xdf4439843b0aaa 0x1b242ce85a50d7a 0x13ec38987e5006a) (w 0xd7c246854884d3 0x2cec13442958d52 0x20bc3f2829516ae 0xf5443887d509f6)) (q (w 0x1af41be86bb111a 0xd436485a50b3a 0x9a621d855509aa 0x292c35c80e11105) (w 0xc8427d8269066e 0x141c22088f284d3 0x1014325859d0e0e 0xb4e13484c10316))) (q (q (w 0x26ac0f7852513f1 0x884487869d0e4e 0x1e443a181790c06 0x1c0c3af87a1061e) (w 0x1f54246837d05a6 0x130c21d85550b4a 0x1af443982690982 0x292c06b8507111a)) (q (w 0x21c41ea840908f2 0xcdc071859d0d76 0x1aec438800107aa 0xcdc52540018b3a) (w 0x1f4a000c00101c2 0xa52071c7a10c96 0xc3c32587c51676 0x10140718069016a)))) (q (q (q (w 0x1f5428384c109aa 0xf5435d888d10e2 0x167435e85a506fa 0x9a40c5843b0aaa) (w 0x23cc38340e38002 0x614187864b0443 0x130c2aa840500d2 0x141c43986ff0982)) (q (w 0x167435e85a506fa 0x9a407180010316 0x2c0c14a40018876 0x6ec32587da81c7) (w 0x62c13484c1080a 0x16aa000c0350002 0x427884e301ca 0x39405a806881cb))) (q (q (w 0x138c2d582890172 0x1c5c33740018002 0x16f2034c313062a 0x235c53b40b98b4e) (w 0x7dc42640e58436 0x21cc370863d0b4a 0xb5421141858db6 0xd40d788028317)) (q (w 0x9a64e789e083ef 0x162412f8b1b03d9 0x1ea40d78796852b 0xdf60b8856485a7) (w 0x1ea4211c2910fb5 0x124627a88408877 0x10ea2a4c2930fb5 0x3424845659212))))))) (q (q (q (q (q (q (w 0x10ec3ed81630aca 0x15ce248843a8acb 0x71410f818f162d 0x6fc01f804309ba) (w 0x164c11286cd15d6 0x10b42b984c10fb6 0x2c5c2948a9c831f 0x63c2ef83cd08ae)) (q (w 0x1304133843b0386 0x10320c7c5650ae6 0x152c4c284dd050a 0xf0c24d85930bbe) (w 0x2594150832a838b 0xd841e18079038a 0x1be439f875b031e 0x1e340b4816102ae))) (q (q (w 0x10cc3ed85490e3e 0x2d8c0a685730982 0x10b440e843b00b2 0x15942a4871f016a) (w 0x10ec4848433101a 0xa8620a8224831f 0x16821e1c5050875 0x128c0c783c30a1e)) (q (w 0xe420c7c7db0b26 0xf0e30686170d2e 0x143e0c7800110a5 0x20ac42984831491) (w 0xd2c50245498a1e 0x167448186bb10e2 0x1524287882b10a6 0x20ac48988528697)))) (q (q (q (w 0x6ee42981bb0a1e 0x214c279828f0f51 0x6ec420834b0e3e 0x24cc33c41bb8fb6) (w 0xd4c2e0434b8c82 0x5b402c862b0226 0x34149871f0c52 0x1ea40dd83d5106e)) (q (w 0x1f6c51d88410906 0x1ea427f850f1056 0xd840028b5886a7 0x13ce2608225133e) (w 0x6ee1a984230375 0x127421284510081 0x2dda1a9c3e50b2a 0xfdc1f883d707b2))) (q (q (w 0x114602c89b68847 0x190402580390b8d 0x282201cc0b31676 0x85c01c83f10696) (w 0x23b44778b01042a 0xf540b6835f0c76 0x17e201cc47b0902 0x1a32025c16d116a)) (q (w 0xfbc1bb84af025a 0x6ec1ea816d0096 0x12e3d887b30d62 0x3342e389a7114d) (w 0x1eb43dd863d0c2e 0x16a41ea83f102da 0x1ecc35887b10376 0x4b63d9816d0e46))))) (q (q (q (q (w 0x22f42e38ae50951 0x4b436a86d30c2e 0x1eec1f880a70166 0x1ecc1ea816d0f5a) (w 0x432053c04b0f62 0x11ec203835f1676 0x12a42d480390902 0x1a3436980cd0b8e)) (q (w 0x22d447f863d0c2e 0x6ec02580a70cf2 0x1eb43dd87b10d62 0x267201cc7b302da) (w 0x12e11a82cf0a46 0x2872053c4830431 0xfb401c412d847a 0x8560b684ae8073))) (q (q (w 0x144a10bc10712b1 0x58c3948b330d82 0x92446442198e0a 0x115c0e28b12847b) (w 0x146429489e31346 0x6cc3a284c10ec6 0x164c54c87b107aa 0x1c140b185a50bbe)) (q (w 0x2a7408487bf14fa 0x1efc46785df079a 0x2c4a0d9c4c10212 0x14ac294824d170a) (w 0x1fc2608457153a 0x6cc37582390432 0x13fc3db84c1121e 0x177c53e8a990f62)))) (q (q (q (w 0x233c3c781090f7e 0x1c1410b89a10b26 0x1fe467878f14fa 0x275c03f8a670f65) (w 0x122c4bb407f919e 0xe82084c2f702ba 0x14942aa84170bc6 0x58c2d2807f0b6e)) (q (w 0x1d1434a837509fe 0x27842f787690d3a 0x185c44682c3045e 0x1a2c4a881fb0c7a) (w 0x5b425488790d2e 0x1ed43d687bb0e0a 0x11e4467878f00fe 0x58c0ce87b10b4a))) (q (q (w 0xe3404789ae8367 0x249426b861d07ae 0x2a8434682c3059e 0x12a44a8865712ee) (w 0x29f40d9408f8b4a 0x7162d281088367 0x231c2d480cd1061 0x18f434686d30952)) (q (w 0x5b433c88b511fe 0x1fc3da87ad0f76 0x233c3c7892b02c6 0xa1c0358a8683f7) (w 0x2a3c26781a905f2 0x161c0fd83ef0632 0x107c20e858b07a6 0x1d144ea829d0a82)))))) (q (q (q (q (q (w 0x41c0ce87b1026e 0x233c3c781b31256 0x1eb43dd87630b22 0x4de0b1807f0f6a) (w 0x12f2082c1050f7d 0x1a341cc850b04ae 0x252c16182f501b6 0x22744bb86110952)) (q (w 0x16940b689db0096 0x2454370404b8906 0x1e8a0cec7eb11da 0x6ce1678235114a) (w 0x1fc3da87bb0095 0x235c053404b82c6 0x22f41c840a7845e 0x2c4a0fdc6530cb2))) (q (q (w 0x44c0508a5d08b6 0x1fbc4f089ad00a2 0xe3c1e185c703f6 0xf6c1ee80a7033a) (w 0x1ca40d9804b07a6 0x1694241887b0cae 0x1ecc0b687ad0f76 0xe43d8826b0aaa)) (q (w 0x1ed409b88cf0f1e 0x2a1a01cc16300fe 0x120c461853d146e 0xe43db888d0f66) (w 0x58c09b88cf0f1e 0x5b44a3807f0f6a 0x1ecc03f87b50906 0x178c52d4039826e)))) (q (q (q (w 0xe601c892a8097 0x1d84028c53d13b5 0x58c3d985a50906 0x1fc3da870502da) (w 0x1a2c4468804814f 0x1fc3da816d0952 0x1a34463413782c6 0x6ce26189d4833b)) (q (w 0x6144398a291249 0x61635085a50db6 0xb3c2ea82750dd5 0x23bc492821903de) (w 0x262c0c285e70ba6 0x1ec43d687bb0ec6 0x58c2d280390852 0x1ed4245874508f2))) (q (q (w 0x27d20b1c78f00fe 0x2c4c34783530cc2 0xdd41dd831b118e 0x10a43d8807f0f6a) (w 0x58c3d540398072 0x5b43c780590072 0x1c1409b848b0e8a 0x1fc3da8a370a7a)) (q (w 0x6cc3db80990aaa 0x1eac08287ab0522 0x13044ea4039814e 0x67201cc92d0072) (w 0xe44d0407f90ca 0x16e451488d08073 0xc3423e88ff0da6 0x5b41dd8349011e))))) (q (q (q (q (w 0x169408483330672 0x24940e7890c811f 0x22d44468423134e 0x1a3434582c3059e) (w 0x16940b6821512d6 0x29c1de808e814f 0x1b0a047c3330672 0xe434f41059366)) (q (w 0xe442487c08213 0x58e01c86ac826f 0x58c0dc887f050d 0xbb429e840f01ae) (w 0x223442f88c3072e 0x1f0c2cb86bb10e2 0x16742478107006e 0x248a0b1c0390f82))) (q (q (w 0xdd42908b13078e 0x7bc3db89250c76 0x7b414a8a3d0ba6 0x21fc5a3853d0a96) (w 0x1eec3b1858904be 0x58c2d285970f5a 0x223435e88730372 0x43d881090d76)) (q (w 0x1f0408380370f86 0xb6c32541638072 0x137429e85d305da 0x6160dc84050b2e) (w 0x67601c86c70f81 0x1d140ce84c10309 0x1aec44685a50be6 0x41c01b87c30212)))) (q (q (q (w 0x1efc0b180390f82 0x58e03785c28213 0x1f043da810911a9 0x42609b897b0072) (w 0x163209bc4c30339 0x3ec1308287056a 0x68434981ed07ce 0x18e20c2c763034a)) (q (w 0xbb417b8745052a 0x61455e87c303e6 0x2ba430f8b470a7a 0x2aac09b87b70982) (w 0x1ecc2cb87630372 0x42601c87c10212 0x1edc01c830f0f81 0x4243c784fd0212))) (q (q (w 0x2aa2084c0390f82 0x184a09bc33d092e 0xe43e081c3061e 0x426084870511e6) (w 0x44c08880dd1675 0x9741af8667139e 0x37623f88c70806 0x2ad2061c0c30395)) (q (w 0x12ba01cc1090072 0x372084c2d106f2 0xe43d540dd82b2 0x5660b381088073) (w 0x13042d98b1b03c5 0x6761d58514830b 0x4120d9c5dd1209 0x119440b410582ba)))))))) (q (q (q (q (q (q (w 0x130451241cf88aa 0x7ee4e1803883e7 0x200210ac0f30fc1 0x157c0fe421789d6) (w 0x5141d7814083fb 0x40c07d82828283 0x2bc02a87e281f7 0x1e6439886f10b3a)) (q (w 0x3f40a040558ffa 0x2244fb813500ca 0x1961e280791126 0x22a07ec1f71025) (w 0x794376817b096e 0x1d1c0e886d50c7a 0x1694327853b13f2 0x77c5b98a5b0bc6))) (q (q (w 0x146458d820b0fae 0xb2c0d084cd0402 0xe426086210fb6 0xc8c29c4103852e) (w 0x5062608a7b099a 0x51652d84530bc5 0x7464fc88b304e5 0x178c0a2845f1629)) (q (w 0x137420c83a914b6 0x516260858f039a 0x25c58a838b0601 0xdc3e582e51312) (w 0x106426e83a9028a 0x1d9c260858f039a 0x1f7c3eb82970536 0x13342e48140828b)))) (q (q (q (w 0x40c52d84c1028a 0xe1c2e48538828b 0x296c2608a7b099a 0x262c4cb41e58206) (w 0x1bb45b080571652 0xcac2448375010a 0xe0c1de85c90996 0x1f142ed87cd02da)) (q (w 0x1f5c5b98a5b0fa6 0x5143e4829b1642 0x7540d282970072 0x8ac10783a903a6) (w 0x73426e84190992 0x74e260858f03ca 0xb2c0fbc75d04e5 0x7940ca81d30fb6))) (q (q (w 0xa6c0a287c91642 0x1f2a0a2c2970072 0x19141a1888d1596 0x944131826d0cde) (w 0x6141f084190b1a 0xc043ef8195039a 0x15742a587c9099a 0xb2c3b089c30a7a)) (q (w 0x177c0f187db0f9a 0xe408181450bb2 0x13042c7829716e6 0x502081ca5b0ece) (w 0x242c36d4141835a 0x15742668acb032a 0x1d8429e82cb0096 0x1f2c52d84c10f9a))))) (q (q (q (q (w 0x13ca0a2c7db0072 0x13042c783710992 0x14e20c2ca5b0bbe 0x6140ef8a9b0716) (w 0x177c14e802708c6 0x296c26081450946 0x40c4cc41458206 0x1420e9c7d7030b)) (q (w 0x1694241876102da 0x24ac0e985df0f9a 0x13043e5814504ce 0x1f82028c7db14b6) (w 0xd9a020c3430082 0x25c58a89111352 0x1042d887670cde 0x163c260810307be))) (q (q (w 0x10401582b08083 0x1d843e640418982 0x25e26085df0aba 0x14e40ef855306e1) (w 0x29ec2668387012e 0x144cf833d14b6 0x144081858f0982 0x296c04b89fa828b)) (q (w 0x130408181a91536 0x258204bc1450356 0x13043b087cd0bbe 0x516081879114b6) (w 0x6143eb855d0181 0x1440208097028a 0x2582020ca5b0982 0x40c3c880410bb2)))) (q (q (q (w 0xa5c4cc404194b6 0x1f2c01b88670fae 0x14602084350852 0x1174238838f1629) (w 0x185c45a872b0ea6 0x1a5c3468a390636 0x1f5c1de892f119a 0x2c840b687d30aa2)) (q (w 0x1043f384310e0e 0x25e02887c90072 0xa5c3c8855112c1 0x1f9a028c051012e) (w 0x1443e68433085a 0x1142b540518082 0x2c5422b8b2e808b 0x25e28c838b13c6))) (q (q (w 0x25c265804f0999 0xa7425980450a96 0x1f2c1ea84370b1e 0x10421987c9085a) (w 0x13042d287cd0bbe 0x24d2022c0510fb6 0x1144fd404f805e 0xe459089b8808b)) (q (w 0x1f2402887db052e 0x1043e684370866 0x7ec5b94045808a 0x1f2402887db052e) (w 0x3061fa8308812f 0x14642d2877f1595 0x9b2081c0390fb6 0x1b7430089530bfe)))))) (q (q (q (q (q (w 0xcbc0a2cacb0dc2 0x13340ca81cd0832 0xa5c01c82cb0206 0x10404b84290f96) (w 0x1d8429e80510fb6 0x25e4fd84c1008a 0x2b2c36d88731381 0xe426087610a7a)) (q (w 0x1443ed85a5008a 0x1c1c4e187c88207 0x40c3e584310852 0x1443ed80410072) (w 0x2c541c284468207 0x28940f6825b0cea 0x163c04b854b0a9a 0x130402287610ece))) (q (q (w 0xa6421c40978206 0x40c02284a30082 0x120c4ed4103812e 0x40c21a870702da) (w 0x1143b0853d0082 0x169404b87cb0982 0x1542020c0510fb6 0xedc315404590ce)) (q (w 0x5b4117883111da 0x14415f886e80a3 0x1a5c0cb88c701ce 0x185430b88f50cb2) (w 0x14605a81130c1e 0xe7204bc05902da 0x38c0cb85e7045e 0xeec47a888d0cb2)))) (q (q (q (w 0x183c30686150786 0x1640b681130c56 0x2ca40cc40e38906 0x2942f88ab9045e) (w 0x120c42b80e30162 0x25c4068429103a 0x1c7c0b6884b0ff2 0xa4452d87a90526)) (q (w 0x14f4006803909aa 0x38e26085550ec2 0x1cfc406845b0601 0x152c02c872f012e) (w 0x13340ca884b0ff2 0x13043b080e30aba 0xa443d4800d0072 0x1d22071c2930e3e))) (q (q (w 0x1612081c0f707fe 0xee420083fb138a 0xdfc40a81030656 0x13342b6802f0fe6) (w 0x7f401c854b0b1e 0x13043b0800d0522 0x6161f480148207 0xca400586750871)) (q (w 0x14a40f681850622 0x128c2c781030a56 0x13043b0854b121e 0x3401c89c3020e) (w 0x9ec1ff84388207 0x41c26084a30206 0x2b2c3fe41038b3e 0x163436583e1111a))))) (q (q (w 0x169433a85b313f2 0x1464295800b03da 0x40c5178a5113da 0x152c487853d0b1e) (w 0x270c26087610522 0x1d2a081c00d0072 0x246c040873102e6 0xec01f8145102a)) (q (w 0x6541bf83d104f6 0x13342b682050fe6 0x1064295832f0996 0x98412f827f03da) (w 0x163c2cf810304a2 0x152c487853d0946 0x1d8414881fd0596 0xee00680390982)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,123703179010133),(1,25994340227052891329839108),(5,119860593524869),(6,127008962437301),(8,119860593524871),(10,119860593524883),(11,139102516789276),(14,10773348923201055662093),(16,596749970605233053198351302801),(19,9482761497892474789984),(21,1121514519010779269),(22,139103590449315),(26,16979255381),(27,1139537711398584407),(28,1474612),(29,41377110001517503756432966353018429465),(32,136904701681846),(34,1139547611097522405),(35,59847953106111429574983815),(37,9298280541413728583896),(39,8892344070006422151333),(40,2150175604046807304453661076430856),(42,4340960592538754928511564288098329),(50,328066599340286577424035227018312321007761),(52,65289927088808932613865604),(53,1121523314164293729),(57,193520556818461),(59,1441176622521909277),(61,68009715161149554038136982),(62,77380440041887594685456518),(63,4612140935321771155488),(65,68723503530015),(70,3136185199805092503558),(71,2535563674878316944399026048483353),(73,1531270604228059155),(74,9335160511064878801074),(75,32040113270980228550041625),(76,1085494519158989007),(77,15369609379),(78,9076816015442857910427),(79,968374535534575763),(83,20771337624602265271407738498419204102),(84,1139543212245418021),(85,1002816059063645395572853194758),(92,208915598630972),(94,6678478045741919027240),(96,34156213174242234534854688),(97,65287897924442826694860933),(101,6198795141428650868776),(102,1711543788650209312),(105,117108928127037),(106,810733705035423879),(110,871594416375427377095166386201),(113,623997044324473770163573850209),(114,562997786203906073),(115,193520556793888),(116,87421443301508),(117,972895731307806868),(118,4612122915425703395350),(125,1080982120351064196),(126,1139537163924217958),(130,207264452165663),(132,63145470000283397004500115044417404957),(133,1139547611097522392),(138,1441205211099373585),(139,138551150149788),(140,68723503521821),(143,1927609364018274324),(145,968373436358566035),(148,999917329071923353),(150,1441220607818833937),(153,125358687567913),(155,8523409190181364228249),(159,9224480046622017249447),(160,5111761501162993580262940938141828),(163,67102393593621030745907342),(172,7708187255893969360900892949757981),(173,562997784928837649),(177,72845455256526777952116878),(181,53327991832593),(190,725163654659670032),(194,74357276762474696936931475),(195,175925887238175),(196,563016477431971876),(197,11363757328498918924313),(199,138555177050236),(200,77380587638373577205080233),(201,131957436031150),(205,1139537711398125655),(206,15436669071),(207,10773348923201055662084),(211,9335083949869669720237),(214,810742502202318980),(215,139102516093015),(216,1139536064345866327),(217,9335137999664482885840),(221,138546787311701),(224,819750800968704134),(226,8389402655),(227,25502392428),(229,65287897906426778783719557),(231,1139534415145844822),(232,37783433354932895502073876),(236,14906410425567597207584),(238,6198808653876867432469),(243,103915929854108),(244,1139547060267057236),(245,1441220603456757785),(246,102266259734690),(248,11807303344999421444116),(249,1085494519158710445),(251,562982942327210004),(253,98964435804185),(254,72846599206897212504547496),(257,8707903660211597377704),(258,8707894651362471116941),(260,9298289548613519884462),(266,8523368657784918974599),(267,1026937270185918505),(269,210015110225951),(270,67102098400679855119319182),(271,131957436039345),(272,100059048116248),(274,9076879075184429613254),(275,7047444454062500708488),(276,8523427186985741443222),(279,175925014896672),(280,596756921153919078720158818454),(286,1085469776657268881),(287,18610530701354691351287750754771795977),(288,626470505961001382714893738146),(289,40047537162667575893057693577821429896),(300,9297843628470816137247),(302,10330559504839942021139),(306,1121521665769398356),(308,262463237744553761984097697801),(314,53330340814865),(315,125358554021972),(316,139103724937379),(317,1040455773166428295),(321,131951194325124),(336,74357793383910847928713350),(339,1335320),(340,9298127387684947132540),(342,130870721258093759498174490),(344,1031448573777313925),(347,76473819441644813566705826),(348,77380144799408473028944017),(349,5071174397523272421231499501068471),(352,1819512527667970077),(354,193520556302361),(361,6198664521646495924264),(363,9150589481488032718968),(366,1139514621251829917),(367,1139514621721690274),(371,562997787881807901),(372,10330415389651463372805),(373,3468379716618840866835),(375,1121518367436087494),(377,876630),(380,860288145685758111),(382,1585320401457250321),(383,1139528367697362984),(384,8707894651365021622478),(389,51177306289150288878322039418528088070),(392,887298196832829572),(393,896305396087570564),(394,950348591616016516),(395,124804368744580),(399,4612122919271846379549),(400,15302197369),(402,64986515123331206642147353),(405,116561924366468),(406,114859317089171251877290004),(413,12618036870511105556559),(415,8191327264457945718919),(416,1139547059529613432),(418,72845455265533977341075592),(419,126457663250566),(422,16107503737),(423,92368641335345),(424,125359358738473),(426,9076870067985174937806),(428,125355601100824),(431,15053020595190753755202),(433,923326993851793540),(434,62870636653085369849487502),(436,932334193106534532),(438,12545173125540996358164),(439,986377388634980484),(441,65894242622850078675615876),(444,7708107968795030046200775557218336),(446,67103463518287554891948182),(449,8855468603955100655822),(452,127008962617485),(458,76473634906643487004221587),(461,136904633950310),(462,1842030525603495980),(463,10810269458237556883522),(472,131956428709984),(473,72846562295392469364818062),(484,27985420341),(501,981902380739747986),(508,16644964534),(517,131951596871704),(518,549700692145365843257385468049),(520,138553767297148),(522,117661570228358),(524,1121523316177813670),(525,1589817401732931613),(529,12544263398417475207174),(531,131957436039359),(541,138555176222760),(544,25301065781),(550,262463237855234218180017823750),(551,1261023840260243476),(552,3579091711206761898004),(569,343040685466027991641699281211697637982344),(578,125354527105048),(580,14228693133),(584,138553901154345),(592,963862685744357416),(595,23623114831),(597,1121516718168203417),(607,756685010740740136),(612,131957435981998),(616,1013428127954034847),(620,1013427027972522024),(623,130857387475110),(625,15436415097),(626,71939609662750368669941926),(627,1445724207446810686),(631,9076870067985174683799),(636,131955757621334),(641,232759023736076107084845989908),(644,10330559516384881221654),(645,33854018585804027250196524),(646,1697925784700223548),(648,15384967400829514850329),(651,138555311210682),(653,136900540301336),(654,72846304058987637320040653),(655,68727060406304),(663,76473450461726243993059496),(666,1441220602986995729),(667,3136252754899148914708),(668,1135039063399170220),(669,9187559539626887987366),(672,968372887206748311),(673,124830667713750491963473951),(674,10330415388002196004872),(675,8052809885368284702762095335383058),(680,1139543212379906260),(681,131957436039342),(683,77380144799411771630887057),(684,1878069768117198868),(691,9076883578784258318534),(700,1130522268155822230),(701,228702579818544),(702,1387137825643929625),(703,999917878962077875),(706,9224480046622218576019),(721,3468267142023198539796),(725,15436529785),(727,3579028655863706599444),(728,8523413694331284504783),(730,140754200223957),(735,25692699239116721896062996),(738,1117016416941883512),(746,549710363957796167558068674705),(754,1697925787183579189),(756,68727665008700),(757,100066027610165),(758,9150598493085333971064),(760,1823994134176776196),(762,66526963695648),(763,8301967182756440096913),(765,959367336615452819),(766,136900472373288),(768,3547445),(770,9076811516241478590614),(771,85772108308513),(772,9445872513900143747260),(773,3579091735398031032340),(778,3514649),(779,3547417),(780,1531270608053510173),(785,3514653),(786,3547421),(787,3252517),(788,9297969744653746610197),(790,126459139850336),(791,210014103674911),(792,15302156409),(793,9445872508951536099516),(794,14794766178158820032578),(795,68725315698719),(796,7932955736241568268447),(797,14942340130748496445506),(798,3547457),(799,72846082459336082153635976),(800,15089828501747556081668),(803,15238051037014467027031),(804,1080961229026295973),(806,51177427936563469212387987540404125700),(807,4612235516959112028185),(808,9445872508950126370961),(811,563017030140936221),(813,14647012049144898576388),(814,1026900988382969956),(816,3449161),(817,69823657410009289765150852),(818,2150158270771006118239079124811820),(820,1134987379439861884),(821,4990042280206309504203040901742740),(823,100065357119620),(825,86871082541081),(826,9076816018191838306482),(827,66523674968095),(829,138550680191037),(831,1878047778421514269),(832,1035908187637710950),(833,1878126947084050485),(834,136900473200680),(835,981897982155882520),(836,1008926177124515936),(844,131952670867480),(845,1117012568181407864),(850,436900845062684704),(853,3481969),(859,7859069664260307075112),(860,15302312057),(863,125358553636948),(868,138553766936697),(870,9187491977934352736390),(871,193521630584857),(876,1531270607113789465),(879,16107618425),(882,6198831172421740118044),(883,135255434117283),(895,548888),(896,8486470664936548933766),(900,1121518367436087446),(901,3136252754899148898312),(902,126454307168284),(908,16108011641),(914,15384967400829514850324),(918,562996686692458516),(919,238710573406298120),(922,125354795540508),(924,7932987261437885997188),(937,6896712543703238274698767224741908),(938,8855419053362740609158),(944,1121527164602957921),(946,1062975421309198549),(949,66526158282805),(951,125355600699432),(953,609133602681357510002217107588),(955,9224493560170953719986),(956,136354743648369),(957,8523368657785120546951),(958,15839568035),(961,9187514495383337353363),(963,623994625845537117522585813128),(983,7969961827575153287318),(990,9150566962390518440056),(995,210014908588079),(1006,6491133728866618325270760431788057),(1008,8523368657784918950023),(1011,139102583947446),(1014,53329870970909),(1017,108312969494662),(1019,1116972980930379896),(1021,193520556310559),(1034,68725986730015),(1041,126458064961577),(1042,15385039467769401614361),(1046,1441184868859060241),(1053,1441256892508053536),(1060,66526963752985),(1066,1540287703718486098),(1067,423386195876323335),(1068,1139547059461750880),(1070,154487894032416),(1071,210015110283326),(1073,6383316631413488566420),(1076,8892339564757392293904),(1077,186923755413524),(1080,3383639),(1081,3416445),(1082,1715924790650994720),(1083,210564866326588),(1087,130857387319462),(1090,1139527817538895912),(1091,16108011688),(1092,186922815889428),(1093,4503130735267398844321275504083080),(1094,3383679),(1095,210021687205998),(1096,563001634629001245),(1098,1387154318519672857),(1099,4422035766125953499335997233741966),(1100,194071185047614),(1102,563003285574221856),(1103,2892061),(1104,3800421121490753363990),(1105,18135842874288826334003220),(1109,4058720589364582416415),(1110,84120693014568),(1112,549490835746947104),(1114,3416405),(1115,436896998315434013),(1116,1139543212245663940),(1117,3121273),(1118,3514721),(1119,2892097),(1120,2287666510258040471572),(1121,210015110414430),(1122,3449173),(1123,193520556679200),(1125,12987471690577268244512),(1126,3579051200253008281620),(1128,2271899778577775274351287710793772),(1129,210015110414398),(1131,3137857),(1132,3407993),(1135,66524480405536),(1136,66524614623264),(1137,9334863232799689334808),(1138,57429843203460139597349006),(1139,9335174030110769184956),(1140,67101249760377172994998414),(1141,210014103388211),(1142,262470492037476332793191841836),(1144,512564606734553706001419346056),(1145,10268082216),(1146,3416373),(1148,6198795139783477764136),(1149,2793781),(1150,1139547059462455416),(1151,3514709),(1155,131956429095008),(1156,138553766936617),(1157,1878069768117198884),(1159,1085494518957400239),(1160,1031444175731146949),(1163,25502916733),(1164,136354743648297),(1166,15302303785),(1167,210560637960224),(1168,25502392380),(1169,208915598770236),(1170,222108462866476),(1171,1531393203801333789),(1172,1139547058992291960),(1174,16711360564),(1176,1121528813870391512),(1179,125354526449688),(1180,68723637977120),(1181,554661822473859659052858130574),(1183,126454038732824),(1184,131951865307164),(1186,86871619936289),(1188,131951999524894),(1190,210019539468371),(1191,756695457309204614),(1192,4612235510914549776416),(1194,16644964520),(1195,8412372896833289904169),(1197,8412688192243149996164),(1198,92369178206232),(1199,138554572243065),(1201,2150175605558518093897895155974188),(1202,9298240002969432588484),(1203,4612172460518827065376),(1204,9445872508951535780027),(1205,4612235510913610252320),(1206,76171182104325592368906373),(1207,138549740404849),(1208,381133864561177878004133271037390616674310),(1209,186922681139219),(1210,32040113316021723254480940),(1212,67102098387169056237207694),(1215,9224412492627606724791),(1216,563003285574426694),(1217,16107995257),(1219,68916815471344631917691028),(1222,4612235516959112167456),(1223,186923755413586),(1224,117659019386966),(1225,1139527814987710492),(1226,131955758006358),(1227,29319919473846178935898120),(1229,571997517233665424539738456211),(1235,14942245541958624911366),(1237,4503148070659668846165739286274198),(1240,1873515038850056200),(1242,1697903792319922196),(1244,68725181423636),(1246,186926976639044),(1247,16913490106),(1249,68725181423641),(1251,15302311977),(1252,1585320400316309536),(1253,1085498366040080493),(1254,131956697530468),(1256,69823657410009289765077124),(1257,125356540076101),(1260,208923115102330),(1261,549499634189058080),(1262,72845344585069535083864209),(1263,6641584539998018142233),(1264,1783483730447679532),(1266,131956697530480),(1267,53198639737299335484866695),(1268,495447639278747679),(1269,1878069769795043388),(1270,1085493419445952708),(1271,139102516592668),(1272,9076784491345179041942),(1273,1261030437799796756),(1276,1711436586065690677),(1278,11363577184513824161817),(1279,3579028655863706583048),(1280,1139536614974136484),(1281,1121514519011033236),(1285,126455112409128),(1286,27985420348),(1287,138553901154425),(1288,1076479072627450006),(1290,14020556928097073471548),(1291,115456917283210310982418476),(1292,117111814070405),(1293,1040457421293019302),(1296,9076811514592278274198),(1297,126455112474664),(1301,129757876101284),(1302,563006584780415061),(1303,129757876101316),(1304,9076770979996407218326),(1305,9187519006128649724039),(1306,1531279404347662361),(1308,194069506990109),(1312,193520556761117),(1313,1135033558257049641),(1314,8389599292),(1315,1387155418031472669),(1319,14094852763865636397081),(1320,8449626707038980866180),(1321,9076770979996205965462),(1322,262472003526792244406432153644),(1324,9445818463005617553553),(1325,140754200355032),(1326,972894631594926228),(1327,1139547611433148632),(1328,9076798002144061571207),(1329,8191327264457945768071),(1330,1121518367436087431),(1331,136905372737751),(1332,1139543212245663908),(1334,9076770979996205637767),(1335,1139547611097399511),(1337,544953148775776276),(1338,544953148775776264),(1339,175925887229977),(1340,77380144848943664574234655),(1341,127008962543780),(1343,68725181423645),(1344,977398225181523992),(1345,72845344589573134576918664),(1348,1441205211233746973),(1349,126454038077464),(1350,9076798003793396162710),(1352,7932955736241568268438),(1353,9445872508949925068945),(1354,98967322140813),(1355,77380440041888692586315944),(1356,1153058410315129045),(1357,8707894651362471149736),(1358,633898146602641133520477913256),(1361,1121515609998917656),(1363,208915598319645),(1366,169882935812127),(1371,544953148775759880),(1373,6510051359),(1374,1139543212379906212),(1378,136900472274968),(1379,131957435777167),(1380,123708883837075),(1381,1720443784515035223),(1382,23623114769),(1387,25502392373),(1388,28992053301),(1390,1139523965959733272),(1401,116561924366485),(1403,626466879220458553219195666564),(1404,175925081923609),(1405,1842030525804879918),(1406,1860043277261791294),(1410,126457663250599),(1413,1139536065150615580),(1414,15436529705),(1416,16108011561),(1418,119860593524918),(1420,1035947774888738918),(1423,981897982156013608),(1424,819754098429173781),(1425,6641539518845151330325),(1426,208915598770229),(1429,756690507694317608),(1430,8264952076524132671509),(1431,819740904289640469),(1432,8855247886883912065045),(1434,74959046177398833338679416),(1436,1116971880478351369),(1438,1720550987703746607),(1439,9150409306713055330424),(1443,9076883578784056729766),(1444,1117016416471720056),(1447,136354877866085),(1452,76171182104325592301797508),(1459,9150598493082314055800),(1461,1139547060267761784),(1463,117661570228367),(1464,616566683931880379303698219143),(1465,16711491608),(1466,153933305774097),(1470,1950091627557322772),(1472,131952670466088),(1475,9076879075184429351078),(1476,136354877866025),(1477,136355548954665),(1478,136354877866097),(1481,9445818463005819134127),(1482,9187487474335262343351),(1485,549700692145365843807275499662)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2639297 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xec3b684290dcd 0x3401c858f1386 0x169443b8aca8077 0x2a8c01c82cb0103) (w 0x1d8429e80808207 0x3401c82cb0982 0x8144a784728103 0x51626084cd0406)) (q (w 0x14a42ea849d0d0d 0x1b8c0b981450a56 0x205413d86fd04ea 0x152c38186fb0e1e) (w 0x29fc1f682a703fa 0xe4165872d0142 0x3429e81030102 0x13043b082910076))) (q (q (w 0x198a01dc29301c6 0x1b6c565870f111e 0x205437e82cb1216 0x6540c6800d0072) (w 0x20626084cd005e 0x164397845b0e61 0x6543fe87990602 0x112c28b4145899a)) (q (w 0xf9c3bb841f032f 0x9ec39c87f304c2 0x270c0b6889d028a 0x63401781e10102) (w 0x157426584cd1536 0xec148829314b6 0x163c2a580e30596 0x1d8429e800d0072)))) (q (q (q (w 0x8ec060403b8982 0xca43cb8809077a 0xca41c58a2e8103 0x161414184c112da) (w 0x12a060c4c10b1e 0x40a025c03b0946 0x1d8429e800d07da 0x128c5ca804b0982)) (q (w 0xa4c38f40e38096 0x8242c240e381c6 0x7840ef84c10b1e 0xa0a081c00d0282) (w 0x5040ef810316e2 0xa4407181070872 0x13043b084a3001a 0x2a6a071c04b0076))) (q (q (w 0x64c5ac41038a72 0x3ec14182610452 0x1d84071842904f6 0x38e025803b0982) (w 0x50642889c31011 0x25bc0b685a51319 0x21434c8141069e 0x10a42a9821f0456)) (q (w 0xe2402587610862 0x130425183610706 0x8c51785190076 0x38c1938a7b034a) (w 0xd84150800d0072 0x1401d84c10b1e 0x2b1c3b0404b81c6 0xe941e741458982))))) (q (q (q (q (w 0x64c0a280848327 0x21625184c10ec2 0x2020a0c1410e35 0x5b44b782cb1386) (w 0x1d8429e814112ba 0xa44266851912da 0x130402589650fe6 0x38c00280070076)) (q (w 0xee149800d0072 0x156c35788bd095d 0x181c4d589448097 0xd3c1de804b029a) (w 0x8c3248081810a 0x29ec28c8533152a 0x9e43b0853d145e 0xec148800d15ee))) (q (q (w 0x93c04040858982 0xa42668a010a32 0xf9c04287f3004a 0xd841d6842515ee) (w 0x138411281bd050a 0x9e43b0853d0b1e 0x9ec00682910076 0x5244a240258982)) (q (w 0x11240a54029829a 0x1d0c17b88aa8103 0x2041de804b0476 0x1d0a014c4130052) (w 0x1aac2ad823b0c5e 0x12b43458691111a 0x27c423c8945077a 0x2541408029151a)))) (q (q (q (w 0x14642988af70016 0x109c0ef822b1536 0x163c012833d0992 0xec26087610a7a) (w 0xbfa012c00d0522 0xec14880250a0a 0xa4404b87a4804b 0xa600680390fe2)) (q (w 0x2022025c2851421 0xbcc012871b0052 0x10401d800d006e 0x2642012c0410526) (w 0x172454d40298522 0xf7c2d8855303be 0x3414884290b6a 0xa440c40818982))) (q (q (w 0x204006803b006e 0x13043b080250526 0xec02280410076 0x14bc47340258082) (w 0x1dda014c00d0522 0x9ec3f9826107ce 0xa14210403b8982 0xfac0038b58808b)) (q (w 0xd8400282a08103 0x29ec4b28207035a 0x16260858f145e 0x742042c42d120d) (w 0x2cc416580e38b4a 0x38a0a0c0391012 0x5020a2c2cb016a 0x6b4015818f0a0a)))))) (q (q (q (q (q (w 0x146453d8195040e 0x5060068293145e 0x50438181450f2d 0x21452d85e3031e) (w 0x65428c80390526 0x28bc10381ad0056 0x241a0a0ca7b001a 0x6b4298800b08aa)) (q (w 0x29ec0068a2f040e 0x12a0a0c141067a 0x138426d8225010a 0x12e260858f0282) (w 0x25426481df0205 0xa1420c833d0016 0x34260858f0502 0x3ec19384ef01f6))) (q (q (w 0x3ee02584c10b1e 0x25604a8a210bc5 0x241a0a0c3270015 0x2a6c0f085170bb6) (w 0xcac1f383870b1a 0x25448881410506 0x3413d8a5b04fe 0xcf426e80fb0096)) (q (w 0x214260858f09b6 0x77c2648578812b 0x13042668a9b0076 0x55c4f44141801a) (w 0x2a344f884790e9a 0x209c388823b0d12 0x77c26441458f36 0x5142ed8103044a)))) (q (q (q (w 0x296c5088141070e 0x3ec04a853d010a 0x13042c782930096 0x12e0208025001a) (w 0x20606080810b19 0x824519827f06d6 0x784264853b0aa6 0x163c2ed810303be)) (q (w 0x21652d800d0982 0x25640780370bc5 0x2d62042c3870109 0x82451983610182) (w 0x77c0f084c90aa6 0x2142668a9b005e 0x296c26080950bb6 0x27e2042c00d0526))) (q (q (w 0x9bc28c80958ae2 0x65430086d3099a 0xfcc2df867911fe 0x30616580b507aa) (w 0x203a07dc00d0009 0x2020a0c0370bb6 0xdac08181e10a2e 0x6fc13f841506c2)) (q (w 0x3ec04284dd09b6 0x163c1498a5b0282 0x4fa040c00d0982 0x1c0f083eb0a2e) (w 0xd841b5832b0206 0x3421986cd000a 0x163c26e81bf09b6 0x78428b40858982))))) (q (q (q (q (w 0xdac1fd81030eee 0x163c03e800506c2 0x178c13f84390982 0x136c0068081010a) (w 0x13042c784dd037e 0x2160c7882a80fb 0x8241f5827f0eed 0x40c5ac81e1000e)) (q (w 0x8940de836106d6 0x34260858f09c2 0xe1c08140fb8866 0x3ec26481df1536) (w 0x3ee00684c1000a 0x2a6c08183870009 0x1626084c903be 0x8243ff83fb0b19))) (q (q (w 0x40c18c81e10182 0x6f413f836112ca 0x1c4400284e1044a 0x13042c7807d01f6) (w 0x3401c80850102 0x265402080250096 0x1602082930096 0x1414980371329)) (q (w 0x16020800d0096 0x149c08587650051 0x1e1c50c40298982 0x1ccc31e882d0de6) (w 0x8c4fc872f0daa 0x294428c8195152a 0x1d341ff8a2f14f6 0xb2c2d280e500b2)))) (q (q (q (w 0x10a43cd8711101e 0x3401c82930866 0x8e01480850982 0x180413982931659) (w 0xb2c2d289f90daa 0x1b2a025c0390ffe 0x15c42ba89f90a86 0x1f655682cb04da)) (q (w 0x1f438785a50c9d 0x1d2459180e280fb 0x1f601c82cb00fa 0x51c00583ab0acd) (w 0x16cc15d408188ae 0x12c4040811708ee 0xbe400684c1096a 0x12c21b842d00fa))) (q (q (w 0x14ac0c6819503da 0x29ec52889ed0a32 0x243c006858f145e 0x8c01480850982) (w 0x13340278a9c8097 0x16cc2228776809f 0x25fc157813a80fb 0x12d403e83eb08ee)) (q (w 0xcac12f8007013a 0x14ac29481ed15e6 0x177c24486e7009e 0x243c006858f085a) (w 0x203a003c0290982 0x231421883ef07aa 0x24844e186d10e22 0xc6400387ff0596))))))) (q (q (q (q (q (q (w 0x3401c80230096 0x2742003c029010a 0xbc01d8739032e 0x78429584cb099a) (w 0x19d434440238982 0x2a6c0f6852904be 0x342c780990046 0x1dd401484c1121e)) (q (w 0x1632011c0071262 0x9b43ff825107fa 0x133418c81950182 0x78429589bf0996) (w 0xb2c49086d50c02 0x5cc032402f810a 0x97c03e868908ea 0x7b417c85290ac2))) (q (q (w 0x20b4379802f1536 0x1d3449086d50c7a 0xb2c011880f01ca 0x24c438887750f36) (w 0x214003829314b6 0x163c002890f0052 0x10400680390982 0x160208291004a)) (q (w 0xfca003c8990951 0x1f5a011cb2113a6 0x1414887cf09ee 0xa607f87e0804b) (w 0x9400284f71399 0x1b4c04a826e805f 0xb2c33c88ff0c02 0x10609982fe8077)))) (q (q (q (w 0x94002802f13c9 0xbe48e8038804b 0x1e6a025c00506a1 0x12e3e6804b0522) (w 0x16fa027c28d0071 0x8c165803b098a 0xf543e780391642 0xdc020402393a6)) (q (w 0x10627f87428077 0x992032c1330f31 0xa4401d818f03f6 0x177c54c828d0526) (w 0x12c002858f004a 0xee012804b14ce 0xa4c3818005126d 0xee01d807d8522))) (q (q (w 0x1f2c3f38023031d 0x2a640838a670f92 0x163c02580250bbe 0x1e42011c03b000a) (w 0x8c14b804b89fe 0x8e01d80050f9e 0x8c383829b0095 0x8e002803b0f9e)) (q (w 0x1e4201dc005138d 0x2272025c03b16e6 0x256165808182da 0xa5c01c80230096) (w 0x1caa04ec03b0f22 0x19bc23c80bf0cae 0xa43b3866312b6 0x1840eb402987be))))) (q (q (q (q (w 0xbbc376806b0496 0x25444b58479077e 0x20543a380290056 0x2743e584290b4a) (w 0xe416589c30f92 0x1e44025816d052e 0x1401180250076 0x10d414b80368053)) (q (w 0x1420287e70362 0xa43ed80250216 0xbdc245860a8057 0xc140f889248077) (w 0x19e432a863b0c02 0x1b6433f84a7118e 0x117439585eb1472 0x10fc0b687d30f8a))) (q (q (w 0xe43e7831d0e0e 0x271c3c882971642 0x1f2421880050046 0x42c01587cb0852) (w 0x12e01280290fb6 0x276125816b0dd9 0x1bb41da8057132d 0x14b404e8a930ada)) (q (w 0xec3a340bf82da 0x11e405f8b15093e 0x35c29b40bf82da 0xcf43b08587084a) (w 0x2fc0b6831d0a96 0x1e4414b8b210096 0x1c1c00287cf138e 0x1f2c21487c90862)))) (q (q (q (w 0x17642c7810b0056 0x9401180290fb6 0x2741c0856c817f 0x12c05f8b150a5a) (w 0x271c3c882971642 0x10a421887c90e0e 0x1764085802b0f96 0x9400280290fb6)) (q (w 0xae14880298046 0x8c2c7806b0089 0x2d401d40458052 0x1754393403b82da) (w 0x12a412a8479148e 0x180434686510006 0x1ba4029804d076a 0x1c2c4668679116a))) (q (q (w 0x104435853702d6 0x5b405a84050076 0x13fc3c9875f063a 0x1f9404b879c8077) (w 0xd6420282f30076 0xe4149802b0046 0x140128029051a 0x296c214841104ee)) (q (w 0x19201dc0050056 0xac1468005006e 0x2422020c0290526 0xac3d4804b800a) (w 0xee01d804100d7 0x106015800500c9 0x10421489c304ed 0xec52d802b000a)))))) (q (q (q (q (q (w 0xd64014828d0072 0xa4149802b000a 0x1f603e80288083 0x1694165816d12a1) (w 0x10403e84830072 0x8c014828d0076 0x152c19e84de8077 0x25e14980288083)) (q (w 0x277a04ec9c3005d 0x13fc38180bf851a 0x27438940c18052 0x25c01580c10f3a) (w 0x11e44a84097800a 0x10a41ef8101083e 0xb2c27f88010e9e 0x163c48e8039102a))) (q (q (w 0x25c2d28029000a 0xc4a04ec02302da 0x195c39385fb019e 0x1c24210898708f2) (w 0x20543a1810113e2 0x1143bd80390082 0x1e5c21483df051a 0x142c7809d0ebe)) (q (w 0x16940148023004a 0x1940028359012e 0xa40158293000a 0xec2ec804a800b) (w 0xa443d4402b804a 0x176401480050056 0x1aa002c0250076 0x254012803b0bb2)))) (q (q (q (w 0x1c0a002c023000a 0x1403e40238526 0x217a002c029009e 0xb2c44e402591ae) (w 0xae05c81088053 0xc5201dc2ab11d9 0x11608d80c300b6 0x1eba025c2cb1259)) (q (w 0x31c393406581e2 0x1f6005837280d7 0x1d5204bcb2b0f51 0x295204ec0150022) (w 0xa5c01c40c18636 0x1f6008807c8187 0x27622e84710139 0x612067c4790e11))) (q (q (w 0xc6419640e384c6 0xbdc2738a7681f7 0xf9c07c841e81ff 0x42600288868207) (w 0x1d4a085c0051415 0x1c9c0ee86d91392 0xc8208bc7030f42 0x272a08dc4e30132)) (q (w 0x122c08241338a7a 0x2e605c8378820b 0x4ee3cf80050f4d 0xe2035c06b0e05) (w 0x25c16580d181a2 0x2444517413f8b6e 0x2c1454841418a4e 0x2b64300826f04a2))))) (q (q (q (q (w 0x1c2423c85a305da 0x143c881011462 0x1d0c165859106c2 0x297405087a9102a) (w 0x1aa0a2c42907be 0x29740a2816702da 0x2b12035c42907be 0x1ea403587971386)) (q (w 0x1564307406b8bfa 0x51e2368726828b 0x11ec24081f50075 0x1cc098812f0422) (w 0x1a3431183050612 0xb2c2ac811f0caa 0x61601487988077 0x17f40c28167028d))) (q (q (w 0x27aa0a3c06b0f52 0x28b43cf41858d06 0x1e5c0358799000a 0x232a035c7a9028e) (w 0x222445a868d02da 0x59c01541478f32 0xe40628727012e 0x1a34369833b1372)) (q (w 0x22d447f863d10e2 0xf5444486790ce2 0x143cf87a90f26 0xdec098402b8142) (w 0x47c3468623095e 0x1c9c0b3803b0ab2 0x1e5c065813f018e 0x1ea43d087930056)))) (q (q (q (w 0x20543a1402b8142 0x3cc5298b1f093a 0x32c1ef86b714c2 0x26e42fe403b8f2e) (w 0x1e642c884310076 0x28403587a90056 0xee08087908057 0x1ea4062c9c30bf9)) (q (w 0x92063c02b0e06 0x12743a18a7705ee 0x1c245298479163e 0x92065c3df0b22) (w 0x9653b82f70916 0x32c012803b0e85 0x1ea40638797027e 0x96015870300d6))) (q (q (w 0x51c3cb813f1139 0xee0b680a10f32 0x1e4438180bf0f2d 0x1c0c01d80250852) (w 0x29a012c7a90056 0x1e7c3d08793009a 0x23c1ad402b800a 0xeec34786610056)) (q (w 0x1e4c03f831b118e 0xd74002879f0f42 0x1a3402589ea8057 0xac381831b118e) (w 0x114335402b8f52 0x1c0c07884310f06 0x5b43a187270dd2 0x5340ae816702de)))))))) (q (q (q (q (q (q (q (w 0xee2c880050ebe 0x22b2022c1770395 0x2342025c1491076 0x4b44b589670b4e) (w 0x12c0b886e5012e 0x22d4439898f019a 0x2b3434b868d0c7a 0x12fc02286e9077e)) (q (w 0x19419f83d3033a 0x1e0c1c7849f14a6 0x4f425580f1163e 0x142cd87a10f26) (w 0xec01587a90b22 0xae218806b004a 0x1ea401581c50e85 0x314381402b8f2e))) (q (q (w 0xae3cb87a90056 0xee221849f163d 0x3e425f83290edd 0x1d0c01d870914ca) (w 0x143cf87a9038a 0x940158a0300d6 0x7c4332826e804b 0xae18283090422)) (q (w 0x1ea4014816d1589 0xa62fe80250f32 0x7c2022c5df1531 0xe2025c161015a) (w 0xa2401c406584fa 0x1fe145803880d7 0xe2047c25b0071 0x68c01c40a785b2)))) (q (q (q (w 0x31e0d58038818b 0xa72065c2670549 0x99c14f40cd84ce 0x3e613381ac81e7) (w 0x277a096c2e10071 0xb7c01c413d84ce 0x48e0918038827f 0x79a05ec0bd0071)) (q (w 0x99c596414784ce 0x64e1208038831b 0x238a0cbc2670335 0x99c192419984ce) (w 0xde13380368337 0x2a5a0cec2670a81 0x99c31441a384ce 0x35613380d48353))) (q (q (w 0xe20d3c1a70071 0x7cc01c400d801a 0xfcc2ba89fc8073 0x6e00d80190357) (w 0x6b640580051005 0x57e378815f00a9 0x15c2a241bd8e1e 0x72e0508270838b)) (q (w 0x7460d680351025 0x29e04780a700c9 0xbaa0e9c875154d 0x21742a340a38146) (w 0x16720efc0a30fea 0xd40dd41e18882 0x1fea0ddc2e7006b 0x22d41b6415382a6))))) (q (q (q (q (w 0x13d440941e391ea 0xb2c0c241e5800a 0x79e082859c830b 0x1f61f183e100f9) (w 0x4fa0f9c8731429 0x4ba0fac5cb1726 0x1e9a0fdc4a9113e 0x15f4027410b8216)) (q (w 0x276c34b85710c02 0x7f629f81670952 0x17a2100c03505a5 0x80e2d285b7012e) (w 0xc8408d851d163d 0x46c26c420589c6 0x25c5224209869a 0x1e640d7820108c6))) (q (q (w 0x21243cd42098412 0x23cc381420b8412 0xefc17e420b8416 0x21cc56b82008433) (w 0x806105859d0d7a 0x80610082050f31 0x2b5c102c07f0f21 0x806100834c8417)) (q (w 0xe4c039421f88b6 0x1b0c31e88bd02b2 0x169c2ce85f50d8a 0x87c39380970b7a) (w 0x1e4c105870302da 0x22ec2db82090f36 0x1ea422c820080e7 0x4243d3407380e6)))) (q (q (q (w 0x10a4537807302b3 0x1e42100c0730f4e 0x1c0c07f874309a2 0x1e942318097004e) (w 0x1ea43cd8a671532 0x1e7c2c88201004a 0x9603987a7000a 0x17f2013c0730215)) (q (w 0x183c5ba40ff8ab2 0x3fe03987a701fe 0x1ba407f80ad0bf9 0x12ec0bc817b0e06) (w 0x136423183c10e4e 0x10cc01387a50bbe 0x25a07fc0730f4e 0x3fe2db80ff08c6))) (q (q (w 0x1e9c07f8461031d 0xbdc48f40ff80e6 0x63e0a8810b8436 0x118c3d48727012e) (w 0x1e6407f874308c2 0x1e40a54097804a 0x35c08e86e905da 0x1d0c0fd816b0d4a)) (q (w 0x2b41648503110a 0x1c0c3c8804f0fda 0x59c0148799086a 0x9425080730f4e) (w 0x1e9207fc0970f36 0x1e442c98a5f03fa 0x1e9c01480050f3e 0x3fc250802300e6)))))) (q (q (q (q (q (w 0x1e6c01280730f4e 0xa44c98791012e 0x1cc3d380970f36 0xe8c1d685628047) (w 0x17640118527110a 0x1cc3d380270f4a 0x8e01287990362 0x1e42012c6850f4d)) (q (w 0x1e6c21985a10b26 0x1cc3d380230052 0x9c2ef8b80804f 0x1e7c01180290f36) (w 0x8e03987a7000a 0xb7420689dd0075 0x1e643d4875f05c6 0x9e0118797006a))) (q (q (w 0x1442039c0b516e9 0x21cc16580b501f6 0x3ee0c288d8812f 0x143d38791001a) (w 0x25a07fc0230f2e 0x25e36286bd0c02 0x133418c81950355 0x9a0a5c0b50996)) (q (w 0xb9c2fe402782e6 0x4245338799006a 0x42639380230f2e 0x6ae08482030f4d) (w 0x43cc809912a9 0x8c3cb81090f4e 0x1ea42328455163e 0x4243d384e30356)))) (q (q (q (w 0x291416582048213 0x1453388868357 0x11a43d481ab0f4e 0x401241ab8212) (w 0x1e62012c0230f2e 0xa8a012c0250356 0x1ea4381813d001a 0x4f6011879708d2)) (q (w 0x28405e80310845 0xc601187970f42 0x943d3813d1445 0x2fc3d440bd8212) (w 0x8c3cb870308d2 0x9408480bd0f22 0xf5c18d839e804b 0x138a00fc01f033e))) (q (q (w 0x16dc01487a701fe 0x562014c0250f36 0x1e9a05ec5550a02 0x2c7c05e87a50236) (w 0x1e643d4845d08e2 0x8c3cb8029006a 0x1ba40ce8026817f 0x2aec05a816b0e86)) (q (w 0x10c40d182bd0e06 0x164453785d911ce 0x1e6c05e87a5017e 0x1e5c01a8799004a) (w 0x9e01487a90046 0xa4c01588fb022d 0x231c3c886550c1e 0x28e40f184a701ce))))) (q (q (q (q (w 0x1e4c3d081670592 0x8c3cb8727016e 0xfdc253801e8057 0x78c45e81f90c32) (w 0x1af436189b5116a 0x2dc01587a70b3a 0x1e4c3d080270e4e 0x1e5c012879b0986)) (q (w 0x1f1c470401f8046 0x1e840b389250582 0xb342ce86bb111a 0xfdc18d863b0ade) (w 0x1af445a83f107ae 0x1b0c45e84a70f42 0x943cd87a70b3a 0x9e3c980230f2e))) (q (q (w 0x76c0908167025d 0xac4928a888057 0x18d431d861b004e 0xfdc1ec83d70636) (w 0x18f43c987a107e2 0x1af445a86c50c4a 0x1b0c45e8153094e 0x1e9c012879b0b3a)) (q (w 0x772013c0230f2e 0x7c393802711e6 0x89a013c0230f2e 0x23a44bc813511f2) (w 0xec07880790292 0x1d0c37286e90246 0x1b0c45e8105159a 0xd43cc812b0b3a)))) (q (q (q (w 0x943cd87a7003e 0x11c458f80230f2e 0xa43d4802708ba 0x15fc19e84e28057) (w 0x298c25f80c700ca 0x3743a181230076 0x1e4c3d08703087a 0x1b1430b80350f32)) (q (w 0x22d400f8031025a 0x1b0c45e84a70d7a 0x943cd87a70b3a 0x11c458f80230f2e) (w 0xa43d4802708ba 0x8c03f802a8047 0x7e00f85fd003e 0x8e1fb83770ea5))) (q (q (w 0x961c982cb0171 0x242a013c9bd00c9 0xb2c59289eb098e 0x13a409d402990e6) (w 0x7e00f879d0642 0xae34d80051631 0x1a6a018c4610681 0x18c0d8403b8926)) (q (w 0x18402e87f68173 0x94c15640bd803e 0x31e28d801e817f 0x1f2a035c06b003d) (w 0x3763e687c90002 0x1dc42e681f5039d 0x30e061801e81cf 0x79400f82910f95))))))) (q (q (q (q (q (q (w 0x426286859c81ff 0x15a4493854f027d 0x1af41168601116a 0xf042ce88df0d8a) (w 0x1dc423481cf0e62 0x206c15e85dd0a4e 0x45e23087fd01fe 0x167405b81e30d79)) (q (w 0x1d2c3788021027e 0x1cc41e0815102ca 0x1ff42348465039e 0x206c3b8811708c2) (w 0x64a08bc2bd01fe 0x167402a86bd03c6 0x5e40bd870f015e 0x73c0a682bd0ee2))) (q (q (w 0x11843fe81390e62 0x230202ac0ff1036 0x223429e80b711d6 0x61c32981b301ce) (w 0x1ff402a874b05ee 0x4e423084b90e62 0x15608b814d057a 0x206c0bc817b0379)) (q (w 0x1f2a057c73101fe 0x1cc40af870f00fe 0x21c24481a680ff 0x8403c823d03da) (w 0x180445a892700fe 0x2bc2ce86c50d7a 0x160423289690ee2 0x6441e084690e62)))) (q (q (q (w 0x1ff42ee8609039e 0x3fc40d805508c2 0x1d2c0a88a788043 0x73c39883c10042) (w 0x206c2ee852708d2 0x31400f402181fe 0x1fe27d865c80ab 0x42043c4ed0fa1)) (q (w 0x1a22057c46b08b2 0xe72062c49f093a 0xc1418482f1046a 0x2042073c22f15f6) (w 0x140427d88190042 0x12c108864c8043 0xcc31e8601060a 0x2adc53988df0d8a))) (q (q (w 0x45e05682c90b3a 0x46e2768501107d 0x25143a681570e21 0x48e07a81010243) (w 0x4d63ac81570e39 0x4e639e81610e39 0x4ee3e581af0fcd 0x4f6238845d1629)) (q (w 0x1e2400284e90d01 0x26e04d832a827f 0x19ba0a4c6310621 0x4fa0a8c01f0522) (w 0x52632e83110292 0x1af443980d31245 0x1fcc53486690b3a 0x1df428c8283062e))))) (q (q (q (q (w 0x1d9a069c1490622 0x1a0427a801f0522 0xc440698789000a 0x52404d831081a7) (w 0xb4318409b81a6 0x197409f86690136 0xb6334809b005a 0x26c18b88b90505)) (q (w 0xaa069c66900fe 0xd8c1b780d309d2 0x22e432e802d06d2 0x19a404d83170506) (w 0xb607e81d08057 0xd2062c4990189 0x141cd40d39302 0x5261b0851c827f))) (q (q (w 0x7d20a9c5a51679 0x2cc00d41598b9a 0x2ce14d801e8037 0x7a0afc245003d) (w 0xa4400f4165848e 0x5e6125801e82d7 0x7a031c063003d 0x17400f406180c2)) (q (w 0x61e147801e80bb 0x7a0c8c1b5003d 0x68400f41938372 0x67e0d2801e833b) (w 0x7a0d0c1cd003d 0x6dc00f41a383aa 0x7e0eb801e834b 0x3e20d3c1c30381)))) (q (q (q (w 0x70c12640f98386 0x6c60e182a28357 0x332065c1c30195 0x70c07940cd8386) (w 0x6ce0b681de81e7 0x3e20dac055099d 0x3e626584cf040e 0x6242ce85710bc9)) (q (w 0x6de0da865c8313 0x132c0ca85190311 0xac18b809b099e 0x13ec0db402b80fe) (w 0xac28383170136 0x1fc05987f680ff 0x3e607c89568313 0x1a0418b809b125a))) (q (q (w 0x62403f87f7000a 0x6de274865c8313 0x1434080f902a1 0xc5c04d802b0fee) (w 0x1427a86808057 0x3e40da81b681f3 0x1a0401583170136 0x1fc015c7f7000a)) (q (w 0x5e40c0863e80ff 0x64c00f409b80da 0x283a0a8c17901f3 0x290a0c0c6c91436) (w 0x7a0d2c1a5037e 0x9620b2c165033a 0x594118875b030e 0xd0c021803d103a)))))) (q (q (q (q (q (w 0x1b2450781810a0e 0xf63c6895f034a 0x1fc2b881cb013d 0x22340ca819f0ba6) (w 0x1b1435d801f0c02 0x55c470859d045a 0x61c17682b30e3e 0x3411882870eb6)) (q (w 0x7b412f84dd0a7a 0x165c2608b4702ca 0x19cc33b409f8f1a 0x67c00f8151045a) (w 0x404154871f0eb6 0x29d200fc09f01ea 0x1d6c03086f902aa 0x3d408082a90e3e))) (q (q (w 0x1812030c04901ae 0x223440685d708f2 0x2adc41586bb0352 0x1c7c0ab81e70b3a) (w 0x14ac515409f85ee 0x27c3ad823102a3 0x12403081a3030e 0x14f41d48415003e)) (q (w 0x165c00684c109ba 0x1b2450781810a0e 0x2df200fc78d12be 0x45c55b86c50032) (w 0x6605682c90b3a 0x64c00fc03d003d 0x1860b08018807b 0x17c204fc7f91096)))) (q (q (q (w 0xea08bc9a712e6 0x6bc016403b892e 0xac2016c405006e 0xd1a0aac4c1033e) (w 0x3561b08a5d01aa 0x286a075c32901d5 0x1744f341658326 0x6060c88b4680bb)) (q (w 0x2c008801500fd 0x4623284550017 0x54200ac63314d1 0x57c1064151833a) (w 0x13320d1c19d00de 0x1caa0cec533033a 0x27c39f413d827a 0x11a439b409f8e3e))) (q (q (w 0x6a603c800a834b 0xa601481850f9d 0x9a0d1c5330345 0x134c26683190b12) (w 0x1fa0dbc519004f 0x260098009001e 0x42435e831903e5 0xaf40db400f8b3a)) (q (w 0x1bc0af808a8027 0x23c33a410982e6 0x614165857a811f 0x15e02b823e82bf) (w 0x2c03f807100b9 0x62202ec1731432 0x9ec49f40718192 0x2a0c0d480888313))))) (q (q (q (q (w 0xf14005408982e6 0x2260bc8a830112 0x18c03c821d1115 0x4ac3ed86ed027a) (w 0x4ac3ed813d093e 0x61c3a3406381e2 0x2b340c380628257 0x21cc2fa802502e2)) (q (w 0x1b0c45e84a90d7a 0x4ac2ce86c50c7a 0x7a09ec6ff03ce 0x64c04c80fb15ba) (w 0x1c1c205893f090a 0xa4031413d827a 0x167409586bd030e 0x4f40a6815d02de))) (q (q (w 0x8c40ce871e8053 0x128c090812301f6 0x121400484c10326 0xa4383840b127e) (w 0xd5c1f94029827a 0x22d400d800307b2 0x1af408280330c02 0x1dac5398ab70d8a)) (q (w 0x2d4202816d0b3a 0x61c37d401b8052 0x180445a89270e56 0xa62ce86c50d7a) (w 0x18e29384c10295 0x1cd43868601116a 0x6436286bd1282 0x270c04f859d0ed6)))) (q (q (q (w 0xbcc014810702da 0x8c200dc01b080a 0x1d244068101033a 0x64c260810515ae) (w 0x242ce86bd10e6 0x13c440488030f92 0x6e00d86bf0a02 0x1e40b1849f1735)) (q (w 0x240b98101078a 0x1294073835e8053 0x7c204fc47d0776 0x222073c63d0c02) (w 0x1bb4024808982e6 0x2a207dcb750226 0x1c9413988350632 0x2a647a80b5104a))) (q (q (w 0x17ec0bc802900b9 0x4160b587d680bb 0x1f72090c1870fb1 0x48e31e86170c02) (w 0x1a6a095c16b0f91 0x1f3209ec0990292 0xb8c0d1414982d6 0x53628281868297)) (q (w 0x2a0aec2170359 0x27fa0b7c46d08b6 0x5ce37b8b39077e 0x844155809104d1) (w 0x4bc18485af0226 0xb240568a890096 0x2b5c42941a382da 0x1b3c346887308de))))))))) (q (q (q (q (q (q (q (q (w 0x68c39e8829109e 0x18f430b86010c4a 0x213c1de86cf0d2e 0x68e42387f51052) (w 0xcc04985750615 0x14241f8886b0226 0x68c40580b5119a 0x1a3430b8601116a)) (q (w 0x5b41de86cf0d2e 0x24e38e8829109e 0x2a2425488c712e9 0x23d432c86970096) (w 0x5b430786150c2e 0x244451404b8592 0xcc029800304aa 0x1fb4025844f0226))) (q (q (w 0xe05682c902da 0x1cf43fa8847080a 0x12ba019c8290e3a 0x196434b84a9004a) (w 0x183c30a861710e6 0x12e22e805c804b 0x44c10980d900ad 0x18f430b8307021a)) (q (w 0xb1416380070d2e 0x5b455d82f70916 0x11f424389628123 0x25ac17a82f101ce) (w 0x169449c86d512a2 0x12c42982cb1242 0x211c0b980910eb2 0x12e2aa816d0fea)))) (q (q (q (w 0x15c4f0865b0221 0x18f430b8af90426 0xb1c15f80070d2e 0x2aec17b848b058a) (w 0x116c02e400782da 0x16944b583bf0dee 0x1d6423788530596 0x12c05880a5000e)) (q (w 0x20a40b687f5108e 0x24a2003c7d90aaa 0x214c04887590052 0x202c05a89c302e6) (w 0x20a40b687f5000e 0x24c01987d90aaa 0xedc04f40078e3a 0x185c32c8697095e))) (q (q (w 0xa622881130c2a 0x12e3fa884700b2 0x1b541db863d013d 0x1694490896b12a2) (w 0x11bc429805d8596 0xcc0b687f5108e 0xce00388290e3a 0x202c0b680b50095)) (q (w 0x1c414871d0066 0xce00481ec800f 0xbe2025c00905b9 0x244d540918012) (w 0x2c600482308127 0x103206cc009056d 0x243b941738012 0x6a600485d48347))))) (q (q (q (q (w 0x1a20d6c0091335 0x240ac40698012 0x193447d81168013 0x76418482370466) (w 0x13402981e30caa 0x202c0f1860f0226 0x1c3fa884708c2 0x1c740568139109e)) (q (w 0x7da08bc73d0592 0xaac4f08627003a 0x4c40f583050466 0x147c3118655025e) (w 0x45c429811f0ab2 0x4e442788470986 0x1cf4164871d015a 0x45e0f48006803b))) (q (q (w 0x76427801d0ef1 0x6a2097c469000d 0x11a400e41598932 0x118400341b7800e) (w 0x6f64e1880a8373 0x6f20e0c463000d 0x740db885308c6 0x1bda00ec71d000e)) (q (w 0xf04039856d02f2 0x202c0548b6b0c1e 0x1c2ee852708c2 0x1d62054c01d0e3a) (w 0x20c0dbc7d909a2 0x1cf41648139000e 0x2a442981bd0107 0x2a639e82c90e3a)))) (q (q (q (w 0x1f640ca80f9169d 0x12459c827302f2 0xc7433c870b0c02 0xb2438e80ad146a) (w 0x20e041885281f3 0x20d407c880b022e 0x7439e81390152 0x214c0e081bc803b)) (q (w 0x7438e800708d2 0x18f453b81b6803b 0x1c7400389210daa 0x1e42981bd0596) (w 0x202c4f981e30c1d 0x2a40dc80828153 0x1cf409c80ad0592 0x1c097871d003a))) (q (q (w 0x6b401540078e3a 0xae06480ea803b 0x1a041c41b095d 0x213c28280a98242) (w 0x4f4015801c8193 0x10140838a81042a 0x5dc44b401d87be 0x27c417686f70c72)) (q (w 0x74c3ac8891077e 0x29b439e81670fda 0x214c23c8a31007e 0x41c5408a53015e) (w 0x166407a83df080a 0x1f6400387010252 0x195404f402b9052 0x78c04184a9094e)))))) (q (q (q (q (q (w 0x2dc0b382c90836 0x1fd44238187007f 0x1f64414802b1016 0x23f2015c0070e7a) (w 0x10ac0948a31074e 0x211c3fa803f1016 0xac2ca88290e7a 0x1c3ec80f50152)) (q (w 0x211c3fa805c8057 0x20a4054873d02ce 0x214a015c02b10a6 0x134423087590232) (w 0xfe015873d0592 0x173c0ff81470355 0x294c2ab85690b06 0x2dac01d8a110782))) (q (q (w 0x3242ee852708ca 0x1c07a802b085e 0x2a427f88350b32 0x29fc429402b8fb2) (w 0x1f6401f880b0056 0xdf434d402b8e7a 0x13d4054403b85ae 0x3c401d403f907e)) (q (w 0xf7c52987bc8077 0x20d2041c59513e2 0x11bc064803f0aa2 0x13fc054409f8056) (w 0x20a04fc09f015f 0xd6a041c0f10856 0xcbc18c83b50392 0x218c21284d30ada)))) (q (q (q (w 0x5cc1f281270a56 0x2de11682d70d36 0x8b405b852914b1 0x6a423c85d0816f) (w 0x15b42b182490a7a 0xbb401d85290796 0x16942f080b702be 0x26407881710b2a)) (q (w 0x1f640c286db0cbe 0x28416582750dee 0x20c40588291372 0xfc42980070056) (w 0x2a404f80af106a 0x7448c403b8192 0x2a40648007007e 0x20542a88852803b))) (q (q (w 0xfc00e80af106a 0xec3ac80c91052 0x139411181a6803b 0xcf424b833f0766) (w 0x2a45a481370a96 0x1c00e842f0192 0x1f42003c03f0056 0x13b400ec00502d6)) (q (w 0xae0038105000e 0x299408180eb0345 0x35c06784a88077 0xfe2ac810d0d1a) (w 0xaa041c46d01a9 0xae00380051622 0xb240b081e31361 0x28401d409f816a))))) (q (q (q (q (w 0x1d1c4a8803f08f2 0x205416585a5004a 0x10a43e285910fb6 0x29bc0b587cd02da) (w 0x3ea012ca670852 0x78c395845d0c1e 0x2aec05a80030e8e 0x5ac15e87c50f92)) (q (w 0x94179816d11ce 0x270c0954003880a 0xe01280030876 0x522012c9c30109) (w 0xe0638a670006 0xee3f4805d1081 0x29bc002803f89ea 0x5b420282f30852))) (q (q (w 0x20c062405d8006 0x1d3408087091462 0x16f436a863d14ee 0x17404285a50596) (w 0xf7c2148a6f019a 0xc5338591000a 0x1fa4028880280bb 0xa2028c05902da)) (q (w 0x142014c05902da 0x1014179805189ea 0x20e02e8003000a 0x153c03988690ac5) (w 0x11740f1800b0c1e 0x149c15e804b08e2 0x27c39985d911ce 0x9453387ff00b2)))) (q (q (q (w 0x17404187ff031a 0xc545800314ce 0x13a43e74003800a 0x20ba005c0050fa2) (w 0x72012c83909d2 0xc0b587cf09d2 0x29bc216862c803b 0xaa025c003000a)) (q (w 0x176003842914de 0x14005819b007d 0xc02e800702da 0x2e003802b003a) (w 0x9401480b502b9 0x9600380050f8a 0x14012819b00a1 0x1c005801d0006))) (q (q (w 0x13443a8400b8056 0x29dc27a88210fa2 0xb2c49086d50c7a 0x1c002805d010a) (w 0x2c003802b003a 0x1bbc15c8748804b 0xd4421685df1386 0x1b5431e882d14ee)) (q (w 0x12c04282cb1242 0x74001800b004a 0x7454580070056 0xe0158007000a) (w 0x2cc005c0051619 0x1c001801d8526 0x214c01b8b8c8007 0x1e001881b109e))))))) (q (q (q (q (q (q (w 0x64c09184630e79 0x20a40de87d90b2e 0x1b5436988bd0d9e 0x141442782cb1242) (w 0x1c427811b109e 0x64c26e40078e3a 0xb5428140258982 0xae06f80ad029e)) (q (w 0x23d4438889510a9 0x2bf201fc60f0c1a 0x1a5c34580e7124a 0x120c01f80ab0952) (w 0x36c07080ad02da 0x211c3fa803f9142 0x12e001881b0e3a 0x146429846f0681))) (q (q (w 0x14202ec0bd0111 0x20a4025873d012a 0xc40d883f0e3a 0xb2c040871c8097) (w 0xc40d803710a6 0x1ce0858758806f 0xde41480370095 0x214c01b80030061)) (q (w 0x21c444a84088097 0x44c307860d11ea 0x206c39e8139015a 0x183a040c71d0006) (w 0x4c2041c04b0792 0x19c165811f0c46 0x5ec1e681790116 0x71408986f70092)))) (q (q (q (w 0x2b401b80070106 0x12c38e81390e7a 0xc40d813900e6 0x1ea033c04b0596) (w 0x249449c407385f6 0x1a6c039809303de 0x17c41af837508b6 0x35c07086411016)) (q (w 0x44417480b5014a 0x1c7442387f50226 0x1f6401b81750596 0x123c246804b08f2) (w 0x183a03dc0031036 0x12c165807b141a 0xd1459f809280f7 0x26c1e680838212))) (q (q (w 0x1f6403d80491672 0x5d423c80070e3a 0x17203dc03700ce 0x2d440585fb08b6) (w 0x43a02ec0070e3a 0x2b22045c2cb028a 0x4241b280bd00f2 0x22c06b809f82e6)) (q (w 0x11e402587d900ba 0xdc1e6806702ea 0x1ec0b486f702f2 0x20a02ec0070e3a) (w 0x17402487d90136 0x1ec0b486f7079a 0xdc003871d02ea 0x42a02ec06708f2))))) (q (q (q (q (w 0x174033c759026a 0x12c16580031036 0x7bc50b405d8196 0x2040c983310162) (w 0x62c42a8571107e 0x23d4438888d112a 0x1f6406b860f0c1a 0xac28181130eb2)) (q (w 0x206c39e8139015a 0x1c7400180070aaa 0xae02e804b0596 0x1ee16581450225) (w 0x1ec05a84631015 0x1c7402580370056 0x2cfc05e809a80f7 0x5d404f408181ee))) (q (q (w 0xf340bc808116ce 0x1f6403d81690dee 0xdc015871d000e 0xb2c001881b00ce) (w 0x230a015c0cb0096 0x1b5437085bb0266 0x22c42f8892501ce 0x1cf409c80ad0146)) (q (w 0x17416588470fea 0xdc1e68053009a 0x1640038b3902f2 0xc40d871d0056) (w 0x5ca026c04b0b4a 0x2240848081092a 0x3943ac87d9009a 0x12c16580031036)))) (q (q (q (w 0x2ce41e680590092 0x1c01b871d0056 0xae0c980b0800f 0xde49d83ab16dd) (w 0x1f64003814d109d 0x12e05d80708093 0x1363ec8187000d 0x22fc08a405389ea)) (q (w 0x6fc023405d8432 0x202c47888fc808f 0x8b445b831f10a6 0x2a2417681670612) (w 0x3bc52086970c7a 0x17437b81770fb2 0x206c241804d0592 0xc00387ed0eb2))) (q (q (w 0x24441ca807e80cf 0x149c51784c10ace 0x19c05c805f00b6 0x18f454482ed006e) (w 0x1bdc0bb8a410d2e 0x14c41f859700ba 0x1d64405885301de 0xb243f688b7063e)) (q (w 0x1f64241800702ce 0x12425180031036 0x25342044053809a 0x2234438832f006e) (w 0x16e02f8b34806f 0x11bc02fc78702dd 0x16c023807f00da 0x1bdc39e80490bf6)))))) (q (q (q (q (q (w 0x5f43ec80ef006e 0x1c029804d00ba 0x128c2418abb0eb2 0x26e2023c0031036) (w 0x3b40698337011a 0xc40d880b006a 0x248442940679576 0x19c023846f0d96)) (q (w 0x90a023c0530e7a 0x128c02f406785f6 0x1d409288e480bf 0x1bc3fb80910066) (w 0x19c237805f00da 0x34c40585fb00b6 0x3bc023883f066a 0x1743ac86f702fa))) (q (q (w 0x1f6424180071576 0x12425180031036 0x11e029873d009a 0xc02382cb00a1) (w 0x132023c0530e7a 0x2e24026405181e6 0x14d4506865480a7 0x214c16a804d0dee)) (q (w 0xc40d8047032e 0x54c05f850a80b7 0x223446981ef023a 0xbb404881430c7a) (w 0x17dc03c86d50d96 0x1714490838f0936 0x6ec3ac880b01de 0x169402d8183031e)))) (q (q (q (w 0x13540cb885305aa 0x1c001881b00a6 0x155402880471052 0x5ca02dc73d0092) (w 0x3bc2f6807902c6 0x119c5a486370eb2 0x14f443b88c280bb 0x13fc41a84c106aa)) (q (w 0x169416584790936 0x56c3ac80530b2e 0xc4429881b0dee 0x11c414804d0006) (w 0xbc4060405f80a2 0x54c1818a1707de 0x18f444688c503de 0x1b2c36883d50126))) (q (q (w 0x202c1c780730daa 0x17c2318b491242 0x8e40ad875901de 0x13442387f50dee) (w 0x169440d82cb0aaa 0xc0bf803110a6 0x11c414804900b6 0x14c26a800700a2)) (q (w 0x1341e6805c809b 0xc442982cb1036 0x12402d800302fe 0x1c02880471052) (w 0x1c0028086800f 0x2c440b540318fae 0xc600380050062 0xe003800301fd))))) (q (q (q (q (w 0x1f443e2803f13dd 0x1f3400387d3000a 0xfe3e487db0006 0x1f3401f80950005) (w 0x183c0738970807f 0x156436a82f505e2 0x2b416589211272 0x1f1445080db01c2)) (q (w 0x1f44231872b0fa6 0x128c2308085000a 0x1cac0b080070006 0x5ac01f87c908c6) (w 0x270c01a403f800e 0xfe01f8003006b 0x41c066404789ea 0x2b40144049807e))) (q (q (w 0x13623787368053 0xfc3f488390052 0x5b401d8007000a 0x1c0028839007e) (w 0xa402288208053 0x1242c98031000a 0x208a014c047000e 0xfc0148007000a)) (q (w 0x2a2a001c003006a 0xa60038003000a 0x1c00180b3018d 0x1c09f80290007) (w 0x1cea001c00309ea 0x641d48851013a 0x165c012816515ae 0x260c36f87f11086)))) (q (q (q (w 0x21cc0b685010e32 0xec4001859d0d7a 0x141c001840b0006 0x3f442040078006) (w 0xa628080028033 0xc63e88a2b0f9d 0x202201ac0610005 0x29dc412875709a2)) (q (w 0x1674362863d0d7a 0x1184404403b8006 0x97402b403f816a 0x55c57c81f10226) (w 0x2e1c4048949041e 0x1f5c0c9846f02b2 0x1bd44c184c10296 0xd439d803f16ea))) (q (q (w 0x210c3f8800710a2 0x185c31e883d0b2a 0xa42ce86c50c02 0x25c404403f8006) (w 0x1d5c01d84d11066 0xfc1658a770fae 0x1674362863d000e 0xa01dc0030052)) (q (w 0x1cea01dc03b0a0e 0x1fc4421803508c6 0xc40c80011012 0x13c4014803b000e) (w 0x6001840b0006 0xc410801b1025 0x1ffc00d87fc800f 0xd4026403b8006)))))))) (q (q (q (q (q (w 0x692003c7e9000e 0x283c3f48007006a 0xd44f740078006 0x5a01ac7db0f8a) (w 0x64c00f80410246 0x16743628595006a 0x5e00080070006 0x152c019807d12fd)) (q (w 0x165c012890f01b2 0x54451783230f96 0x207440884c10a4e 0x1c00184fb002e) (w 0x18c40f40178002 0x18c408401f9056 0xec00f801b103a 0x1b1430084fb002e))) (q (q (w 0xc2ce86bd116a 0x1f6a00bc001000e 0xc230801f807a 0x64c0918b0a806b) (w 0x842ca85510d72 0xc2ce86c509f6 0x1c00b8035003e 0x1e17980010006)) (q (w 0x1d6a00bc1930c8d 0x105452780430056 0x940b2853d0a96 0x21c40a887db0b2e) (w 0x642ce86bb111a 0xb43648003080a 0x141c00180070002 0x78400140078006)))) (q (q (q (w 0x16742208006803f 0x4ec3ed40078006 0xc27880068043 0x25fa012c707000f) (w 0x364019807f07ce 0x1c7c55e819d033e 0x167401281890882 0xc24284c10302)) (q (w 0x1c5438785950002 0x110438f4001800e 0x42ce80070332 0x600184f10006) (w 0x2003c0990281 0x61c000c0030a0e 0xae00186b9004b 0x38a016c0250f95))) (q (q (w 0xcc10a807f08be 0x10bc0aa815107be 0x165426081810132 0xd42a887da806b) (w 0x7c3e687d70002 0x1f440158025005a 0x1ae2014c029004a 0x7840104035830e)) (q (w 0xa40128003080a 0x6b452e8b14804b 0x8540c380690096 0xb421583df0b62) (w 0x401581550982 0x137c0d084cc8053 0x248c29e80370a32 0xb2c5538acb02fa))))) (q (q (q (q (w 0x1d1c01080e90432 0x130424181e7002e 0x1014251800102aa 0x1b0c45e86bb111a) (w 0x942ce86bd10e6 0xd4001802909aa 0x8200bc0030002 0xc000801f030e)) (q (w 0x135401280170036 0x61c00185ab0006 0x600185070002 0x5e283800391e6) (w 0x1f64000800d1711 0xe00b8003003a 0x24440198001011d 0xe404c8181036a))) (q (q (w 0x5e00085950982 0x257c283881d141e 0x840068a0e8037 0x6e000801b080a) (w 0x16ac00ec00100d5 0x7436f4017802e 0x13c400c4017802e 0x6c00b8055157a)) (q (w 0x6c0d784f90002 0x11640034017802e 0x5e2838016800f 0x124200cc0010185) (w 0x5c4298019000a 0x7400c87d88037 0x8600e87d8803f 0x2e2200fc017003d)))) (q (q (q (w 0x7c00b801b000e 0x1e00f80171716 0x142148a6f1621 0x1e00f801b000e) (w 0x8200dc06b0fb1 0x16b44584021802e 0x2ac4f0844d124a 0x185c03b822f0226)) (q (w 0x28c25486970c7a 0x211c24188570366 0x1cf40b680590fea 0x206c001871d08de) (w 0x8400b8853000e 0xe00b885310b2 0x4002804f1619 0x192001c003003e))) (q (q (w 0x6442a682bd10fe 0x54428c80331246 0xc26187d10062 0x402a80d1014e) (w 0xc428c89230cf6 0x1af443984f10dbe 0x16dc26180550b3a 0xe28380010006)) (q (w 0xe00185070039 0x20fc27a80010036 0x400187d9001a 0x2c00080c30007) (w 0x58006 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,53),(1,16644874453),(2,15369674934),(4,9335137983170331779124),(5,16711598121),(6,127008962437172),(7,8449347444825461006396),(8,16980385998),(9,102767144014679506801893428),(10,9445872508951535780004),(12,2039848),(14,1499176),(17,6896712543703238288210665618481172),(19,102767402561873950525792308),(23,15301247017),(39,16711606324),(42,125905154768936),(97,16710533160),(110,963886880704634976),(150,139100905775156),(216,136351656902697),(227,25502392428),(272,100059048116248),(508,16644964534),(779,3547417),(860,15302312057),(879,16107618425),(1081,3416445),(1114,3416405),(1118,3514721),(1163,25502916733),(1260,208923115102330),(1331,136905372737751),(1431,819740904289640469)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2639297 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (w 0x4002804f0005 0x1600080268007 0x1e0078013038d 0x1a007c0010441) (w 0x141c3ec40078002 0x4b4002400f801e 0x1600080550a4e 0x121c0028b2f0045)) (q (w 0x1c25484af0fb6 0x185c45a8873117a 0x167436286bd0d86 0x5b400187c90fa6) (w 0x402a800f020e 0x1b7c00781070362 0x21cc4ec8026800b 0x1f62003c001116a))) (q (q (w 0x40618005800a 0x3c0058004801f 0x3e000804e800b 0x32009c001005d) (w 0x4004400d8002 0x600080548013 0x5400883c10011 0x1a004c0010bba)) (q (w 0x1f6c2d28873122e 0x167435e80010012 0x299c3ec80030f92 0x141c00287cd0fae) (w 0x1f343eb8a670fb2 0x2c00c4001800a 0xc00080dd0fb2 0x641fc4001800a)))) (q (w 0x428280010aaa 0x141c001c01d0003 0x20fc27a8002800b 0x3c0028001001a) (w 0x1f6435c80018002 0xc009801c8007 0x400980190002 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h28 h32 h36 h44 h52 h58 h59 h63 h64 h92 h100 h110 h122
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2639297 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z4116,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u85 Z1106 85),Z2158,Z3339⟩,⟨Z400,(R u92 Z1370 92),Z2387,Z3722⟩,⟨Z557,(R u32 (R Z1627 u28 28) 32),(R u52 (R u36 Z2664 36) 52),Z3921⟩,⟨Z818,(R u110 (R u101 Z1933 101) 110),(R u121 Z2939 121),Z4008⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4134,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1166 85),Z2220,Z3454⟩,⟨Z459,(R (R u92 Z1443 92) u96 96),(R Z2429 u127 127),Z3816⟩,⟨(R Z644 u5 5),Z1729,Z2770,Z3940⟩,⟨Z922,(R u101 Z1985 101),(R (R Z3099 u116 116) u122 122),Z4028⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4152,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1215,(R Z2299 u46 46),Z3546⟩,⟨Z495,(R u32 Z1503 32),(R u121 Z2516 121),Z3861⟩,⟨Z771,Z1810,(R u63 Z2814 63),Z3961⟩,⟨Z983,Z2045,Z3186,Z4047⟩⟩,⟨⟨Z179,(R u121 Z1277 121),(R u110 Z2367 110),Z3654⟩,⟨Z521,Z1545,(R Z2644 u116 116),Z3886⟩,⟨(R u32 Z789 32),(R u101 Z1889 101),Z2900,Z3983⟩,⟨(R u85 Z1062 85),(R u121 Z2096 121),(R (R Z3313 u96 96) u127 127),Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4120,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1111 85),(R (R Z2191 u44 44) u59 59),Z3424⟩,⟨Z404,(R u92 Z1422 92),Z2391,Z3756⟩,⟨Z566,(R (R u32 (R Z1632 u28 28) 32) u64 64),(R u37 (R u21 Z2710 21) 37),Z3926⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1938 101),(R u121 Z2943 121),Z4012⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4138,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1170 85),Z2252,Z3495⟩,⟨Z469,(R u21 Z1458 21),(R (R (R Z2458 u44 44) u46 46) u64 64),Z3825⟩,⟨(R Z669 u69 69),Z1758,Z2791,Z3944⟩,⟨Z928,(R u101 Z1996 101),(R u57 Z3112 57),Z4032⟩⟩,⟨⟨⟨Z141,Z4157,Z141,Z141⟩,Z1224,(R u110 (R u101 Z2311 101) 110),Z3566⟩,⟨Z500,(R u32 Z1512 32),Z2586,Z3868⟩,⟨Z775,(R u36 Z1819 36),Z2829,Z3970⟩,⟨(R u52 Z1008 52),Z2052,(R u110 Z3198 110),(R Z4054 u27 27)⟩⟩,⟨⟨Z262,Z1294,(R u110 Z2371 110),Z3666⟩,⟨Z539,(R Z1550 u96 96),(R u52 (R u36 Z2650 36) 52),Z3900⟩,⟨(R u32 Z794 32),(R u101 Z1894 101),Z2909,Z3992⟩,⟨(R u85 Z1068 85),(R u121 Z2109 121),Z3320,Z4089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4125,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1131 21),Z2198,Z3434⟩,⟨(R u1 Z417 1),(R u92 Z1429 92),(R u63 Z2401 63),Z3761⟩,⟨(R (R Z590 u28 28) u44 44),(R u101 (R u65 Z1692 65) 101),(R u101 (R u85 Z2736 85) 101),Z3931⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1959 37),(R u121 Z3028 121),(R Z4018 u27 27)⟩⟩,⟨⟨⟨Z88,Z4143,Z88,Z88⟩,(R u32 Z1190 32),Z2259,Z3514⟩,⟨Z473,(R u85 Z1484 85),(R u110 Z2462 110),Z3832⟩,⟨(R Z697 u46 46),(R u36 Z1770 36),Z2796,Z3951⟩,⟨Z936,(R u101 Z2000 101),(R u121 Z3138 121),Z4039⟩⟩,⟨⟨⟨Z155,Z4163,Z155,Z155⟩,Z1235,(R u101 Z2322 101),Z3602⟩,⟨Z504,(R u32 Z1516 32),(R Z2592 u122 122),Z3876⟩,⟨(R u32 Z780 32),(R u52 (R u36 Z1828 36) 52),Z2851,Z3974⟩,⟨(R u92 Z1023 92),(R Z2059 u100 100),(R (R u63 (R Z3232 u59 59) 63) u64 64),(R Z4058 u27 27)⟩⟩,⟨⟨Z288,(R (R Z1312 u28 28) u58 58),(R u110 Z2375 110),Z3707⟩,⟨Z545,(R u63 (R u32 Z1557 32) 63),(R u52 (R u36 Z2655 36) 52),Z3908⟩,⟨Z804,(R u101 Z1901 101),(R u57 Z2925 57),Z3998⟩,⟨(R u21 Z1077 21),(R (R (R Z2140 u44 44) u46 46) u58 58),Z3325,Z4095⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4129,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1144 21),Z2214,Z3443⟩,⟨(R u65 Z446 65),(R u92 Z1436 92),Z2415,Z3773⟩,⟨(R u92 Z599 92),Z1712,Z2753,Z3935⟩,⟨Z898,(R u37 Z1970 37),(R u121 Z3041 121),Z4024⟩⟩,⟨⟨⟨Z113,Z4148,Z113,Z113⟩,(R u32 Z1199 32),(R Z2271 u100 100),Z3521⟩,⟨Z479,(R u85 Z1493 85),(R u110 Z2476 110),Z3854⟩,⟨(R u110 Z713 110),(R u36 Z1775 36),Z2803,Z3955⟩,⟨Z971,(R u36 Z2017 36),(R (R (R Z3179 u46 46) u58 58) u64 64),Z4043⟩⟩,⟨⟨(R u36 Z161 36),(R u121 Z1265 121),(R u110 Z2361 110),Z3618⟩,⟨Z513,Z1532,Z2639,Z3881⟩,⟨Z784,(R u52 (R u36 Z1837 36) 52),Z2863,Z3978⟩,⟨(R u21 Z1044 21),(R u57 Z2074 57),Z3301,(R Z4062 u27 27)⟩⟩,⟨⟨Z335,(R u92 Z1325 92),Z2382,Z3715⟩,⟨Z551,Z1591,(R u52 Z2660 52),Z3916⟩,⟨Z810,(R u37 Z1908 37),(R u121 Z2935 121),Z4002⟩,⟨(R u21 Z1081 21),(R u110 Z2144 110),Z3331,Z4099⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4117,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1107 85),(R Z2167 u122 122),Z3340⟩,⟨Z401,(R u92 Z1372 92),(R u63 Z2388 63),Z3724⟩,⟨Z558,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R u52 Z2665 52),Z3922⟩,⟨Z821,(R u101 Z1934 101),(R u121 Z2940 121),Z4009⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4135,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1167 85),Z2221,Z3456⟩,⟨Z460,(R (R u92 Z1445 92) u96 96),Z2435,Z3817⟩,⟨Z645,Z1755,Z2771,Z3941⟩,⟨Z924,(R u101 Z1986 101),Z3105,Z4029⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4154,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1218,(R u110 (R u101 Z2304 101) 110),Z3557⟩,⟨Z496,(R u32 Z1504 32),Z2541,Z3863⟩,⟨Z772,Z1811,(R u63 Z2815 63),Z3963⟩,⟨Z989,Z2046,(R u110 Z3187 110),Z4048⟩⟩,⟨⟨Z184,(R u121 Z1280 121),(R u110 Z2368 110),Z3661⟩,⟨Z530,Z1546,(R Z2645 u116 116),Z3895⟩,⟨Z790,(R u101 Z1890 101),(R Z2906 u116 116),Z3984⟩,⟨(R u85 Z1064 85),(R u121 Z2100 121),(R (R Z3314 u96 96) u127 127),Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4121,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1112 85),(R (R Z2193 u44 44) u59 59),Z3427⟩,⟨Z405,(R u92 Z1423 92),(R u63 Z2392 63),Z3758⟩,⟨Z567,(R u37 (R u1 Z1666 1) 37),(R u37 (R u21 Z2716 21) 37),Z3927⟩,⟨(R u21 (R u1 Z849 1) 21),(R u110 (R u101 Z1939 101) 110),(R u121 Z2944 121),Z4013⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4139,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1171 85),Z2253,Z3505⟩,⟨Z470,(R u21 Z1461 21),(R (R Z2459 u46 46) u64 64),Z3829⟩,⟨Z671,(R Z1760 u100 100),Z2792,(R Z3945 u27 27)⟩,⟨Z929,(R u101 Z1997 101),(R u63 (R u57 Z3117 57) 63),(R Z4034 u27 27)⟩⟩,⟨⟨⟨Z149,Z4158,Z149,Z149⟩,Z1227,(R u101 Z2316 101),Z3569⟩,⟨Z501,(R u32 Z1513 32),(R (R Z2588 u116 116) u122 122),Z3873⟩,⟨Z776,(R u52 (R u36 Z1821 36) 52),Z2838,Z3971⟩,⟨(R Z1010 u28 28),Z2053,(R u110 Z3200 110),(R Z4055 u27 27)⟩⟩,⟨⟨(R Z270 u5 5),Z1296,(R u110 Z2372 110),Z3668⟩,⟨Z542,(R Z1552 u96 96),(R u52 Z2651 52),Z3901⟩,⟨Z795,(R u101 Z1895 101),(R Z2910 u116 116),Z3995⟩,⟨(R u85 Z1073 85),Z2112,Z3321,Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4126,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1133 21),Z2201,Z3436⟩,⟨(R u1 Z421 1),(R u92 Z1430 92),Z2409,Z3762⟩,⟨(R (R Z591 u28 28) u44 44),(R u101 (R u65 Z1698 65) 101),(R u101 (R u85 Z2742 85) 101),Z3932⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1960 37),(R u121 Z3029 121),Z4020⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4144,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u32 Z1191 32),Z2261,Z3515⟩,⟨Z474,(R u85 Z1487 85),(R u110 Z2472 110),Z3833⟩,⟨(R u110 Z701 110),(R u36 Z1771 36),Z2797,Z3952⟩,⟨(R Z962 u27 27),Z2009,(R u121 Z3150 121),Z4040⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4165,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u57 Z1242 57),(R u110 Z2356 110),Z3614⟩,⟨Z505,Z1518,(R (R Z2593 u116 116) u122 122),Z3878⟩,⟨Z781,(R u52 (R u36 Z1830 36) 52),(R Z2856 u127 127),Z3975⟩,⟨(R u92 Z1026 92),Z2064,(R (R u63 (R Z3233 u59 59) 63) u64 64),(R Z4059 u27 27)⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z1314 u28 28) u58 58),(R u110 Z2376 110),Z3708⟩,⟨Z547,(R u32 Z1561 32),(R u52 Z2656 52),Z3909⟩,⟨Z805,(R u101 (R Z1904 u69 69) 101),(R u57 Z2927 57),Z3999⟩,⟨(R u21 Z1078 21),(R (R Z2141 u44 44) u58 58),Z3326,Z4096⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4130,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1156 85),Z2217,Z3446⟩,⟨(R u65 Z449 65),(R u92 Z1440 92),Z2417,Z3774⟩,⟨Z613,(R u36 Z1723 36),Z2764,Z3936⟩,⟨Z901,(R u37 Z1971 37),Z3052,Z4025⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4149,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u32 Z1200 32),(R Z2273 u100 100),Z3522⟩,⟨Z489,Z1496,Z2486,Z3858⟩,⟨Z718,Z1782,Z2804,Z3957⟩,⟨Z972,(R u36 Z2022 36),(R (R Z3180 u58 58) u64 64),Z4044⟩⟩,⟨⟨Z172,(R u121 Z1268 121),(R u110 Z2362 110),Z3619⟩,⟨Z516,Z1533,(R Z2641 u116 116),Z3882⟩,⟨(R u32 Z785 32),(R (R u36 Z1840 36) u44 44),(R Z2883 u64 64),Z3979⟩,⟨(R u21 Z1046 21),(R u57 Z2076 57),Z3302,(R Z4063 u27 27)⟩⟩,⟨⟨Z346,(R u92 Z1328 92),Z2383,Z3716⟩,⟨Z554,Z1596,(R u52 (R u36 Z2661 36) 52),Z3918⟩,⟨Z812,(R u37 Z1909 37),(R u121 Z2936 121),Z4003⟩,⟨(R u21 Z1085 21),Z2145,Z3333,Z4100⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4118,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1108 85),Z2170,Z3341⟩,⟨Z402,(R u92 Z1375 92),Z2389,Z3733⟩,⟨Z559,(R (R u32 (R Z1629 u28 28) 32) u64 64),(R u52 (R u36 Z2666 36) 52),Z3923⟩,⟨(R u21 (R u1 Z836 1) 21),(R u110 (R u101 Z1936 101) 110),(R u121 Z2941 121),Z4010⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4136,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1168 85),Z2222,Z3458⟩,⟨Z462,(R (R u92 Z1446 92) u96 96),Z2444,Z3820⟩,⟨Z647,Z1756,Z2776,Z3942⟩,⟨Z925,(R u101 Z1987 101),(R u63 (R u57 Z3106 57) 63),Z4030⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4155,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1220,(R u110 (R u101 Z2307 101) 110),Z3563⟩,⟨Z497,Z1507,(R u52 Z2554 52),Z3864⟩,⟨Z773,(R Z1813 u100 100),(R u63 Z2823 63),Z3964⟩,⟨Z1001,Z2047,Z3193,(R Z4051 u27 27)⟩⟩,⟨⟨(R Z191 u100 100),Z1282,(R u110 Z2369 110),Z3663⟩,⟨(R Z533 u27 27),(R Z1547 u96 96),Z2646,Z3896⟩,⟨(R u32 Z791 32),(R u101 Z1891 101),(R Z2907 u116 116),(R Z3985 u27 27)⟩,⟨(R u85 Z1065 85),(R u121 Z2102 121),Z3318,Z4087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4122,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1128,(R (R Z2194 u44 44) u59 59),Z3432⟩,⟨(R u1 Z408 1),(R u92 Z1424 92),(R u63 Z2394 63),Z3759⟩,⟨(R (R Z588 u28 28) u44 44),(R u37 (R u1 Z1677 1) 37),(R u37 (R u21 Z2719 21) 37),Z3929⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1941 101),(R (R u121 Z2945 121) u122 122),Z4014⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4141,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1182,Z2255,Z3510⟩,⟨Z471,Z1470,(R (R Z2460 u44 44) u64 64),Z3830⟩,⟨Z692,(R Z1761 u100 100),Z2793,Z3948⟩,⟨Z930,(R u101 Z1998 101),(R u63 (R u57 Z3118 57) 63),Z4036⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4159,(R u36 Z150 36),(R u36 Z150 36)⟩,(R Z1229 u96 96),(R u101 Z2317 101),Z3570⟩,⟨Z502,(R u32 Z1514 32),(R (R Z2589 u116 116) u122 122),Z3874⟩,⟨Z777,(R u36 Z1822 36),Z2839,Z3972⟩,⟨(R u92 Z1017 92),Z2057,(R u110 Z3204 110),(R Z4056 u27 27)⟩⟩,⟨⟨Z284,(R (R Z1310 u28 28) u58 58),(R u110 Z2373 110),Z3670⟩,⟨Z543,Z1553,(R u52 (R u36 Z2653 36) 52),(R Z3902 u27 27)⟩,⟨(R u32 Z796 32),(R u101 Z1896 101),(R Z2911 u116 116),Z3996⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2117,Z3322,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4127,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1140 21),Z2205,Z3437⟩,⟨(R u65 Z434 65),(R u92 Z1434 92),Z2412,Z3763⟩,⟨(R u92 Z594 92),(R u101 (R u65 Z1703 65) 101),(R u101 (R u85 Z2745 85) 101),Z3933⟩,⟨Z883,(R u37 Z1961 37),(R u121 Z3039 121),Z4021⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4145,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u32 Z1193 32),Z2265,Z3517⟩,⟨Z475,(R u85 Z1488 85),(R u110 Z2474 110),Z3835⟩,⟨(R u110 Z706 110),(R u36 Z1773 36),Z2798,Z3953⟩,⟨Z969,Z2011,(R Z3155 u127 127),Z4041⟩⟩,⟨⟨Z158,(R u57 Z1245 57),(R u110 Z2358 110),Z3615⟩,⟨Z506,Z1519,Z2594,Z3879⟩,⟨Z782,(R u36 Z1831 36),Z2859,Z3976⟩,⟨(R u92 Z1029 92),(R u57 Z2067 57),(R (R u63 (R Z3234 u59 59) 63) u64 64),(R Z4060 u27 27)⟩⟩,⟨⟨Z331,(R u92 Z1315 92),(R u110 Z2379 110),Z3710⟩,⟨Z548,(R u63 (R u32 Z1562 32) 63),(R u52 (R u36 Z2657 36) 52),Z3914⟩,⟨Z807,Z1905,(R u57 Z2928 57),Z4000⟩,⟨(R u21 Z1079 21),(R (R Z2142 u46 46) u58 58),Z3327,Z4097⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4131,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u85 Z1157 85),Z2218,Z3447⟩,⟨(R u65 Z450 65),(R (R u92 Z1441 92) u96 96),Z2421,Z3810⟩,⟨Z618,(R u36 Z1726 36),Z2767,Z3937⟩,⟨Z903,(R u37 Z1974 37),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4026⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4150,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u32 Z1202 32),(R Z2275 u100 100),Z3524⟩,⟨Z491,Z1500,(R u57 Z2490 57),Z3859⟩,⟨Z724,Z1808,Z2806,Z3958⟩,⟨Z980,(R u36 Z2028 36),(R (R (R Z3181 u46 46) u58 58) u64 64),Z4045⟩⟩,⟨⟨Z173,(R u121 Z1271 121),(R u110 Z2365 110),Z3620⟩,⟨Z517,Z1536,(R Z2642 u116 116),Z3883⟩,⟨(R u32 Z787 32),(R u37 Z1873 37),Z2887,Z3981⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u57 Z2080 57),Z3304,Z4081⟩⟩,⟨⟨Z372,(R Z1339 u122 122),(R u63 Z2385 63),Z3718⟩,⟨Z555,(R (R Z1601 u96 96) u127 127),(R u52 Z2662 52),Z3919⟩,⟨Z814,(R u37 Z1911 37),(R u121 Z2937 121),Z4004⟩,⟨(R u85 Z1103 85),(R u110 Z2148 110),Z3335,Z4114⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4119,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1109 85),Z2188,Z3372⟩,⟨Z403,Z1393,(R u63 Z2390 63),Z3735⟩,⟨Z565,(R (R u32 (R Z1631 u28 28) 32) u64 64),(R u52 (R u36 Z2667 36) 52),(R Z3924 u27 27)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1937 101),(R u121 Z2942 121),Z4011⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4137,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1169 85),Z2250,Z3491⟩,⟨Z463,(R u21 Z1449 21),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3823⟩,⟨Z648,Z1757,Z2790,Z3943⟩,⟨Z927,(R u101 Z1995 101),(R u57 Z3111 57),Z4031⟩⟩,⟨⟨⟨Z139,Z4156,Z139,Z139⟩,Z1221,(R u110 (R u101 Z2310 101) 110),Z3564⟩,⟨Z498,(R u32 Z1511 32),Z2560,Z3866⟩,⟨Z774,(R Z1814 u100 100),(R u63 Z2824 63),(R Z3965 u27 27)⟩,⟨(R u52 Z1005 52),Z2051,(R u110 Z3194 110),(R Z4052 u27 27)⟩⟩,⟨⟨Z247,Z1288,(R u110 Z2370 110),Z3665⟩,⟨(R Z538 u27 27),(R Z1549 u96 96),(R u52 Z2649 52),Z3897⟩,⟨(R u32 Z793 32),(R u101 Z1892 101),(R Z2908 u116 116),(R Z3986 u27 27)⟩,⟨(R u85 Z1066 85),(R u121 Z2106 121),Z3319,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4124,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1129,(R (R Z2195 u44 44) u59 59),Z3433⟩,⟨(R u1 Z411 1),(R u92 Z1428 92),(R u63 Z2399 63),Z3760⟩,⟨(R (R Z589 u28 28) u44 44),(R u37 (R u1 Z1678 1) 37),(R u37 (R u21 Z2720 21) 37),Z3930⟩,⟨(R u85 (R u65 Z868 65) 85),Z1958,(R u121 Z3027 121),Z4017⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4142,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u32 Z1187 32),Z2256,Z3512⟩,⟨Z472,(R u85 Z1482 85),(R (R (R Z2461 u44 44) u46 46) u64 64),Z3831⟩,⟨(R Z694 u46 46),Z1765,Z2794,Z3950⟩,⟨Z932,(R u101 Z1999 101),(R u121 Z3137 121),Z4037⟩⟩,⟨⟨⟨Z152,Z4162,Z152,Z152⟩,(R Z1230 u96 96),(R u101 Z2320 101),Z3596⟩,⟨Z503,(R u32 Z1515 32),(R (R Z2591 u116 116) u122 122),Z3875⟩,⟨Z778,(R u52 (R u36 Z1824 36) 52),Z2842,Z3973⟩,⟨(R u92 Z1020 92),(R Z2058 u100 100),(R Z3206 u122 122),(R Z4057 u27 27)⟩⟩,⟨⟨Z287,(R (R Z1311 u28 28) u58 58),(R u110 Z2374 110),Z3680⟩,⟨Z544,(R u32 Z1556 32),(R u52 Z2654 52),Z3907⟩,⟨(R u32 Z797 32),(R u101 Z1898 101),(R u57 Z2924 57),Z3997⟩,⟨Z1076,(R (R (R Z2138 u44 44) u46 46) u58 58),Z3323,Z4093⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4128,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1143 21),Z2207,Z3439⟩,⟨(R u65 Z440 65),(R u92 Z1435 92),Z2413,Z3764⟩,⟨(R u92 Z597 92),(R u101 (R u65 Z1704 65) 101),(R u101 (R u85 Z2746 85) 101),Z3934⟩,⟨Z894,(R u37 Z1969 37),(R u121 Z3040 121),Z4023⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4146,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u32 Z1197 32),Z2268,Z3519⟩,⟨Z478,(R u85 Z1490 85),(R u110 Z2475 110),Z3840⟩,⟨(R u110 Z712 110),(R u36 Z1774 36),Z2799,Z3954⟩,⟨Z970,(R u36 Z2016 36),Z3158,Z4042⟩⟩,⟨⟨(R u36 Z159 36),(R Z1256 u27 27),(R u110 Z2359 110),Z3616⟩,⟨Z512,Z1525,Z2636,Z3880⟩,⟨(R u32 Z783 32),(R u52 (R u36 Z1834 36) 52),Z2862,Z3977⟩,⟨(R Z1038 u116 116),(R u57 Z2070 57),(R (R u63 (R Z3236 u59 59) 63) u64 64),(R Z4061 u27 27)⟩⟩,⟨⟨Z334,(R u92 Z1316 92),(R u110 Z2380 110),Z3713⟩,⟨Z550,(R u63 (R u32 Z1563 32) 63),(R u52 (R u36 Z2659 36) 52),Z3915⟩,⟨Z808,(R u37 Z1906 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4001⟩,⟨(R u21 Z1080 21),(R (R (R Z2143 u44 44) u46 46) u58 58),Z3328,Z4098⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4133,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1159 85),Z2219,Z3452⟩,⟨Z455,(R (R u92 Z1442 92) u96 96),Z2426,Z3813⟩,⟨(R Z639 u5 5),(R u36 Z1727 36),Z2768,Z3938⟩,⟨Z906,Z1983,(R u92 Z3097 92),Z4027⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4151,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1205,Z2276,Z3525⟩,⟨Z492,(R u32 Z1501 32),Z2511,Z3860⟩,⟨Z743,Z1809,(R u63 Z2811 63),Z3959⟩,⟨Z982,(R u36 Z2029 36),(R (R (R Z3184 u46 46) u58 58) u64 64),Z4046⟩⟩,⟨⟨Z178,(R u121 Z1274 121),(R u110 Z2366 110),Z3653⟩,⟨Z519,Z1544,(R Z2643 u116 116),Z3885⟩,⟨Z788,(R u37 (R Z1888 u5 5) 37),Z2889,Z3982⟩,⟨(R u85 Z1060 85),(R u121 Z2093 121),Z3307,Z4082⟩⟩,⟨⟨Z388,(R u92 Z1369 92),Z2386,Z3719⟩,⟨Z556,(R u32 Z1609 32),(R u52 (R u36 Z2663 36) 52),Z3920⟩,⟨Z816,(R u101 Z1932 101),(R u121 Z2938 121),Z4007⟩,⟨(R u85 Z1104 85),(R u110 Z2154 110),Z3337,Z4115⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
