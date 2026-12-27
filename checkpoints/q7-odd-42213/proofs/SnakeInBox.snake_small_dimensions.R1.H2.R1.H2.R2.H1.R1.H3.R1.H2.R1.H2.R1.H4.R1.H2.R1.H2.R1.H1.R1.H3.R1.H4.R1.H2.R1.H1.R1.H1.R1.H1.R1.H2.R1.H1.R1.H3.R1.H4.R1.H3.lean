import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s2574671 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 1941739) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 47832446984211) (lf 3424615) (lf 47832446984211) (lf 47832446984211)) (node (lf 1053944579064430754) (lf 13087604776) (lf 1053944579064430754) (lf 1053944579064430754)) (lf 1646665)) (node (node (lf 11074183301) (lf 210014103650366) (lf 11074183301) (lf 11074183301)) (node (lf 1286173) (lf 92368640737296) (lf 1286173) (lf 1286173)) (node (lf 12617949348) (lf 524342) (lf 12617949348) (lf 12617949348)) (lf 53331750412361)) (node (node (lf 110511187370117) (lf 3490073) (lf 110511187370117) (lf 110511187370117)) (node (lf 88521357631641) (lf 15771828248) (lf 88521357631641) (lf 88521357631641)) (node (lf 68723839311917) (lf 876608) (lf 68723839311917) (lf 68723839311917)) (lf 53332555816989)) (node (node (lf 117110136283283) (lf 3522881) (lf 117110136283283) (lf 117110136283283)) (node (lf 10920940888539839889416) (lf 12080930868) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 1441187618913386528) (lf 14227865684) (lf 1441187618913386528) (lf 1441187618913386528)) (lf 6376054815))) (node (node (node (lf 1597573) (lf 16040714415) (lf 1597573) (lf 1597573)) (node (lf 87421443301511) (lf 3482023) (lf 87421443301511) (lf 87421443301511)) (node (lf 4228259887) (lf 11275075624) (lf 4228259887) (lf 4228259887)) (lf 110514207752328)) (node (node (lf 11208302727) (lf 3326211) (lf 11208302727) (lf 11208302727)) (node (lf 1302559) (lf 9664692240) (lf 1302559) (lf 1302559)) (node (lf 103366241058964) (lf 14227767350) (lf 103366241058964) (lf 103366241058964)) (lf 14027448465)) (node (node (lf 9961593105864873598982) (lf 3178789) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 319523) (lf 98966515908636) (lf 319523) (lf 319523)) (node (lf 103916332482716) (lf 14228676692) (lf 103916332482716) (lf 103916332482716)) (lf 68725987057693)) (node (node (lf 117108257235077) (lf 3293515) (lf 117108257235077) (lf 117108257235077)) (node (lf 96768366002340) (lf 1335360) (lf 96768366002340) (lf 96768366002340)) (node (lf 1613893) (lf 1925206) (lf 1613893) (lf 1613893)) (lf 1585320401457348640))) (node (node (node (lf 1335443) (lf 130857723101360) (lf 1335443) (lf 1335443)) (node (lf 1261025489527685140) (lf 3359103) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 35737416622121) (lf 12080037940) (lf 35737416622121) (lf 35737416622121)) (lf 1695949)) (node (node (lf 40134925950981) (lf 3514795) (lf 40134925950981) (lf 40134925950981)) (node (lf 35736342749213) (lf 98966247473176) (lf 35736342749213) (lf 35736342749213)) (node (lf 170427993604118) (lf 1925174) (lf 170427993604118) (lf 170427993604118)) (lf 14765695124)) (node (node (lf 7674638256168252850316) (lf 3326251) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 10773132750418740527108) (lf 10469998620) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 35738356211743) (lf 1597536) (lf 35738356211743) (lf 35738356211743)) (lf 53332690034775)) (node (node (lf 1237015) (lf 3473751) (lf 1237015) (lf 1237015)) (node (lf 10994736881380318609442) (lf 1335382) (lf 10994736881380318609442) (lf 10994736881380318609442)) (node (lf 14295801989) (lf 1015915) (lf 14295801989) (lf 14295801989)) (lf 1933476))) (node (node (node (lf 2483200005) (lf 1711436585126035516) (lf 2483200005) (lf 2483200005)) (node (lf 87971199107220) (lf 3539327) (lf 87971199107220) (lf 87971199107220)) (node (lf 11879702673) (lf 12080300084) (lf 11879702673) (lf 11879702673)) (lf 1053962173398220994)) (node (node (lf 92919001325703) (lf 3522833) (lf 92919001325703) (lf 92919001325703)) (node (lf 53328528777241) (lf 109961363914776) (lf 53328528777241) (lf 53328528777241)) (node (lf 68723839311931) (lf 13422362688) (lf 68723839311931) (lf 68723839311931)) (lf 188022327394326)) (node (node (lf 86321931657363) (lf 3522871) (lf 86321931657363) (lf 86321931657363)) (node (lf 6641602578041397330052) (lf 109961766567966) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4228309023) (lf 13422559304) (lf 4228309023) (lf 4228309023)) (lf 53332690001951)) (node (node (lf 47830836387863) (lf 3440993) (lf 47830836387863) (lf 47830836387863)) (node (lf 1532079) (lf 98967321215016) (lf 1532079) (lf 1532079)) (lf 47833655336967) (lf 196819964198950)))) (node (node (node (node (lf 1106053) (lf 1958123) (lf 1106053) (lf 1106053)) (node (lf 47832447049751) (lf 3457383) (lf 47832447049751) (lf 47832447049751)) (node (lf 3288703013) (lf 109962437656616) (lf 3288703013) (lf 3288703013)) (lf 12101532526851584983048)) (node (node (lf 1006706695) (lf 3162371) (lf 1006706695) (lf 1006706695)) (node (lf 85837127663781805736230924) (lf 13087408144) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12617949332) (lf 548918) (lf 12617949332) (lf 12617949332)) (lf 53331750395977)) (node (node (lf 110511187435657) (lf 3522841) (lf 110511187435657) (lf 110511187435657)) (node (lf 88521357598865) (lf 10201563160) (lf 88521357598865) (lf 88521357598865)) (node (lf 68723839311901) (lf 1925184) (lf 68723839311901) (lf 68723839311901)) (lf 68725987057749)) (node (node (lf 99516339658901) (lf 3547567) (lf 99516339658901) (lf 99516339658901)) (node (lf 10920940892388331929608) (lf 442403) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 581699) (lf 15772319828) (lf 581699) (lf 581699)) (lf 14967062686))) (node (node (node (lf 1204359) (lf 1941713) (lf 1204359) (lf 1204359)) (node (lf 86871553228934) (lf 3449251) (lf 86871553228934) (lf 86871553228934)) (node (lf 4228243471) (lf 11275165736) (lf 4228243471) (lf 4228243471)) (lf 114362699792520)) (node (node (lf 13355786375) (lf 3350935) (lf 13355786375) (lf 13355786375)) (node (lf 86441664369572614550798358) (lf 85772107743256) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1396149973036613654) (lf 704566) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 14027432137)) (node (node (lf 113810124972175) (lf 3375401) (lf 113810124972175) (lf 113810124972175)) (node (lf 1351843) (lf 109961632350236) (lf 1351843) (lf 1351843)) (node (lf 35738356244535) (lf 704579) (lf 35738356244535) (lf 35738356244535)) (lf 121510733455517)) (node (node (lf 117110136316053) (lf 3342667) (lf 117110136316053) (lf 117110136316053)) (node (lf 92919873962120) (lf 13423108168) (lf 92919873962120) (lf 92919873962120)) (node (lf 14295834821) (lf 1015894) (lf 14295834821) (lf 14295834821)) (lf 1585320401457250336))) (node (node (node (lf 1597587) (lf 1024085) (lf 1597587) (lf 1597587)) (node (lf 1261025489527685128) (lf 3383707) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 35737416605737) (lf 12080119860) (lf 35737416605737) (lf 35737416605737)) (lf 1679555)) (node (node (lf 40134926016521) (lf 3547567) (lf 40134926016521) (lf 40134926016521)) (node (lf 35736342749209) (lf 10200989720) (lf 35736342749209) (lf 35736342749209)) (node (lf 1396149973036613654) (lf 1015862) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 14295793812)) (node (node (lf 1812111379) (lf 3359031) (lf 1812111379) (lf 1812111379)) (node (lf 99517413531813) (lf 92369580261406) (lf 99517413531813) (lf 99517413531813)) (node (lf 4362592311) (lf 1597564) (lf 4362592311) (lf 4362592311)) (lf 6510338139)) (node (node (lf 30238247673875) (lf 3490135) (lf 30238247673875) (lf 30238247673875)) (node (lf 1433773) (lf 786467) (lf 1433773) (lf 1433773)) (node (lf 1630279) (lf 1925244) (lf 1630279) (lf 1630279)) (lf 1605796))) (node (node (node (lf 4630814725) (lf 25636487262) (lf 4630814725) (lf 4630814725)) (node (lf 84122707067016) (lf 85771570872336) (lf 84122707067016) (lf 84122707067016)) (node (lf 11879686289) (lf 12080382004) (lf 11879686289) (lf 11879686289)) (lf 5436448781)) (node (node (lf 110511187370119) (lf 3277077) (lf 110511187370119) (lf 110511187370119)) (node (lf 53330676293661) (lf 116558433779736) (lf 53330676293661) (lf 53330676293661)) (node (lf 35738221977629) (lf 14227767360) (lf 35738221977629) (lf 35738221977629)) (lf 1540282755446259734)) (node (node (lf 99516071190675) (lf 3375425) (lf 99516071190675) (lf 99516071190675)) (node (lf 3691323431) (lf 10603905054) (lf 3691323431) (lf 3691323431)) (node (lf 1441187619047702576) (lf 15772221512) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 6510338127)) (node (node (lf 30238247673863) (lf 3490145) (lf 30238247673863) (lf 30238247673863)) (node (lf 1925295) (lf 11274731560) (lf 1925295) (lf 1925295)) (lf 113812943986823) (lf 196819561267238)))) (node (node (node (node (lf 1204357) (lf 909391) (lf 1204357) (lf 1204357)) (node (lf 47832446984199) (lf 3539303) (lf 47832446984199) (lf 47832446984199)) (node (lf 7315267629) (lf 116559507521576) (lf 7315267629) (lf 7315267629)) (lf 12101532530700077023240)) (node (node (lf 2617319431) (lf 3187075) (lf 2617319431) (lf 2617319431)) (node (lf 121508719763613) (lf 109960827043856) (lf 121508719763613) (lf 121508719763613)) (node (lf 12148048020) (lf 1597494) (lf 12148048020) (lf 12148048020)) (lf 53331750363153)) (node (node (lf 110512261243017) (lf 3391773) (lf 110512261243017) (lf 110512261243017)) (node (lf 88521223381137) (lf 86871887822876) (lf 88521223381137) (lf 88521223381137)) (node (lf 103916399665309) (lf 1015872) (lf 103916399665309) (lf 103916399665309)) (lf 53332555767837)) (node (node (lf 117108525703317) (lf 3375433) (lf 117108525703317) (lf 117108525703317)) (node (lf 10920940892388331913224) (lf 1335350) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 1614019) (lf 14228095060) (lf 1614019) (lf 1614019)) (lf 14966964382))) (node (node (node (lf 1335431) (lf 1941681) (lf 1335431) (lf 1335431)) (node (lf 1253401) (lf 3391869) (lf 1253401) (lf 1253401)) (node (lf 11879702695) (lf 15771959336) (lf 11879702695) (lf 11879702695)) (lf 114362699776136)) (node (node (lf 13356032135) (lf 3449251) (lf 13356032135) (lf 13356032135)) (node (lf 86441664369572614550765582) (lf 10939990040) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 170428463505446) (lf 786486) (lf 170428463505446) (lf 170428463505446)) (lf 1744981)) (node (node (lf 113811198713999) (lf 3424553) (lf 113811198713999) (lf 113811198713999)) (node (lf 1368227) (lf 116558702215196) (lf 1368227) (lf 1368227)) (node (lf 4362592315) (lf 1597526) (lf 4362592315) (lf 4362592315)) (lf 121510330736797)) (node (node (lf 117110136348821) (lf 3359063) (lf 117110136348821) (lf 117110136348821)) (node (lf 96768366002312) (lf 14228414548) (lf 96768366002312) (lf 96768366002312)) (node (lf 117111478853765) (lf 1925216) (lf 117111478853765) (lf 117111478853765)) (lf 1585320401323032608))) (node (node (node (lf 873787397950718084) (lf 1024053) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1261025489527668744) (lf 3441023) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 35737416572945) (lf 13087703092) (lf 35737416572945) (lf 35737416572945)) (lf 1794255)) (node (node (lf 40134926082057) (lf 3383707) (lf 40134926082057) (lf 40134926082057)) (node (lf 53328528793625) (lf 10201071640) (lf 53328528793625) (lf 53328528793625)) (node (lf 1548349) (lf 548928) (lf 1548349) (lf 1548349)) (lf 188022797295686)) (node (node (lf 1220629) (lf 3424567) (lf 1220629) (lf 1220629)) (node (lf 12148088997) (lf 98966650126366) (lf 12148088997) (lf 12148088997)) (node (lf 4362592303) (lf 116561655005256) (lf 4362592303) (lf 4362592303)) (lf 53332690001999)) (node (node (lf 47830433718291) (lf 3318163) (lf 47830433718291) (lf 47830433718291)) (node (lf 1417379) (lf 1335392) (lf 1417379) (lf 1417379)) (lf 47834058006599) (lf 7449944135))) (node (node (node (lf 10000343173) (lf 25636487230) (lf 10000343173) (lf 10000343173)) (node (lf 87971199107208) (lf 86871082516496) (lf 87971199107208) (lf 87971199107208)) (node (lf 797232803100295312) (lf 15772057652) (lf 797232803100295312) (lf 797232803100295312)) (lf 8781650092566125265038)) (node (node (lf 84122371432581) (lf 3375385) (lf 84122371432581) (lf 84122371432581)) (node (lf 53330676293657) (lf 10201251864) (lf 53330676293657) (lf 53330676293657)) (node (lf 68723839311925) (lf 704576) (lf 68723839311925) (lf 68723839311925)) (lf 1810525)) (node (node (lf 117108257235091) (lf 3440961) (lf 117108257235091) (lf 117108257235091)) (node (lf 96218610196615) (lf 10604216350) (lf 96218610196615) (lf 96218610196615)) (node (lf 1441187619047702560) (lf 13422788680) (lf 1441187619047702560) (lf 1441187619047702560)) (lf 6510338079)) (node (node (lf 47830433718279) (lf 3514795) (lf 47830433718279) (lf 47830433718279)) (node (lf 1532067) (lf 11274813480) (lf 1532067) (lf 1532067)) (lf 109964519030918) (lf 7047028777)))) (node (node (node (node (lf 1335429) (lf 909359) (lf 1335429) (lf 1335429)) (node (lf 87421443301523) (lf 3285391) (lf 87421443301523) (lf 87421443301523)) (node (lf 15906218149) (lf 11274993704) (lf 15906218149) (lf 15906218149)) (lf 114362699792580)) (node (node (lf 10134560903) (lf 3260675) (lf 10134560903) (lf 10134560903)) (node (lf 121508719730829) (lf 9664380944) (lf 121508719730829) (lf 121508719730829)) (node (lf 103366241058964) (lf 13422362678) (lf 103366241058964) (lf 103366241058964)) (lf 14027448521)) (node (node (lf 7379454313395251101828) (lf 3490079) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 303139) (lf 92369446043676) (lf 303139) (lf 303139)) (node (lf 103915996946589) (lf 13423370312) (lf 103915996946589) (lf 103915996946589)) (lf 68725987057741)) (node (node (lf 99516071190661) (lf 3424585) (lf 99516071190661) (lf 99516071190661)) (node (lf 97318121808009) (lf 524323) (lf 97318121808009) (lf 97318121808009)) (node (lf 1630403) (lf 786518) (lf 1630403) (lf 1630403)) (lf 1585320401457348688))) (node (node (node (lf 1597575) (lf 1712305) (lf 1597575) (lf 1597575)) (node (lf 13745439023113) (lf 3416479) (lf 13745439023113) (lf 13745439023113)) (node (lf 1450033) (lf 11275305000) (lf 1450033) (lf 1450033)) (lf 12175328519692063703106)) (node (node (lf 1122313) (lf 3482023) (lf 1122313) (lf 1122313)) (node (lf 1318945) (lf 92369177608216) (lf 1318945) (lf 1318945)) (node (lf 170428463505430) (lf 876598) (lf 170428463505430) (lf 170428463505430)) (lf 14765695172)) (node (node (lf 82209907429036952849072136) (lf 3309867) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 24741763391493) (lf 10469687324) (lf 24741763391493) (lf 24741763391493)) (node (lf 35738356211759) (lf 786499) (lf 35738356211759) (lf 35738356211759)) (lf 121510666272924)) (node (node (lf 6641530511650192507012) (lf 3424599) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 96768365985928) (lf 704547) (lf 96768365985928) (lf 96768365985928)) (node (lf 13490495621) (lf 1015904) (lf 13490495621) (lf 13490495621)) (lf 1933508))) (node (node (node (lf 1409359877) (lf 696373) (lf 1409359877) (lf 1409359877)) (node (lf 720660063086346376) (lf 3506559) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 11879702697) (lf 116560312827956) (lf 11879702697) (lf 11879702697)) (lf 1794243)) (node (node (lf 84122371432583) (lf 3293455) (lf 84122371432583) (lf 84122371432583)) (node (lf 53330676293663) (lf 13087473688) (lf 53330676293663) (lf 53330676293663)) (node (lf 35738222026781) (lf 1597504) (lf 35738222026781) (lf 35738222026781)) (lf 188022797295638)) (node (node (lf 83418980840616371454885892) (lf 3506487) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12148056197) (lf 10603642910) (lf 12148056197) (lf 12148056197)) (node (lf 4362592287) (lf 13422477384) (lf 4362592287) (lf 4362592287)) (lf 6510338135)) (node (node (lf 30238650343447) (lf 3375457) (lf 30238650343447) (lf 30238650343447)) (node (lf 1925293) (lf 1335420) (lf 1925293) (lf 1925293)) (lf 5839069255) (lf 7449665575))) (node (node (node (lf 13221568645) (lf 25636356158) (lf 13221568645) (lf 13221568645)) (node (lf 87971199090824) (lf 10939924496) (lf 87971199090824) (lf 87971199090824)) (node (lf 1482805) (lf 12080611380) (lf 1482805) (lf 1482805)) (lf 1712209)) (node (node (lf 92919001325701) (lf 3408153) (lf 92919001325701) (lf 92919001325701)) (node (lf 53330676293649) (lf 10201333784) (lf 53330676293649) (lf 53330676293649)) (node (lf 35738221912093) (lf 786496) (lf 35738221912093) (lf 35738221912093)) (lf 68725987057755)) (node (node (lf 117108525670547) (lf 3506497) (lf 117108525670547) (lf 117108525670547)) (node (lf 95668720124038) (lf 11275624488) (lf 95668720124038) (lf 95668720124038)) (node (lf 1441187619047604256) (lf 14227783764) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 6376087639)) (node (node (lf 47832447000599) (lf 3539297) (lf 47832447000599) (lf 47832447000599)) (node (lf 1925307) (lf 11274838056) (lf 1925307) (lf 1925307)) (lf 113263053914246) (lf 909419)))))
set_option maxRecDepth 65536 in
private def p2574671 : Prog := (q (q (q (q (q (q (q (q (w 0x2c6058815102b9 0x87a1bac1770369 0x9b40dd437782b2 0xde6049823d046a) (w 0x9941bdc29304d9 0x5dc0fe81830376 0x8bc14181fa86fb 0xa4c129422f84e2)) (q (w 0xdda1c0c23d06ff 0xa3c146437783ba 0xe0e03f8090851b 0x9bc1168295043d) (w 0xe16041812e845b 0x521c3c2930521 0x6da1c4c0870112 0x78604181e1045a))) (q (q (w 0x6c2122c28f0489 0xa4c13b428f80d6 0x87a1c5c2910527 0xa4612d82350522) (w 0x6d4149c29304d9 0x9ee13e827a871b 0x96a1c7c153043d 0x1ac166439186fe)) (q (w 0x1ac17c42c98592 0x9d413442f9860a 0xe4e078818f049e 0x9421cac0610245) (w 0xc5a128c0f10456 0xb26164806300ca 0x3c21cbc0c105a5 0x9b40db40f1849e)))) (q (q (q (w 0xb6a127c277046a 0x9b6178834d0712 0x5721c4c39102b9 0x10c04b439982a6) (w 0xe6e021809c812f 0x4b2095c3910255 0x8d4129839182a6 0x54c1c4812c846b)) (q (w 0x934145825c84a7 0x9760b581f2849b 0x6d21c4c0bb04a5 0x9cc0da439d83ae) (w 0x75c09682570462 0xa2c137423182a6 0x99a1cfc29504df 0x6160c282790516))) (q (q (w 0xa2c12a426783d6 0x87c0968255852a 0x9e610982c2825b 0x8a21d0c38b043d) (w 0x83407742298456 0x79a115c0d503e2 0x9f413943a384f6 0x54c096427384ae)) (q (w 0xe9e10982ba874b 0x4c21c6c38d03d1 0x8cc121413184e6 0x8ce11982588487) (w 0x51e0a381450201 0x96609983810125 0x88e11282230001 0x6e2112c217063d))))) (q (q (q (q (w 0x7140f441318262 0xe0605c81e884e7 0xe321d4c1510265 0x5c40f943ab83ae) (w 0x6ec14981ea875b 0x55c0ee821e8527 0xec60eb8306875f 0xb421d5c1bf0755)) (q (w 0x5640f041c5838a 0xece109832883c3 0xa52095c12b02bd 0xa0a140c2810516) (w 0x1ac0d942838512 0x8a611480008513 0x22a07cc0f90291 0x982002c0050006))) (q (q (w 0x5ac0d9408b84c6 0x7e00f81b284c3 0xa2e16e80830665 0x37a0bfc16702fd) (w 0x59c0be40cd819a 0x36606580d881bf 0xea2063c0c701a1 0x89c00040d18106)) (q (w 0x5f6134818e8003 0x9020c7c26b031d 0x9f4123422784fa 0x8e613182388483) (w 0x8da000c2870001 0x9d40be423784ea 0x5960b2801482fb 0x520b3c1670029)))) (q (q (q (w 0x65c00a41938326 0x91e1808014832f 0x52131c3470029 0xcdc00a42698692) (w 0x9d61a9801484d7 0x5213ec34d0029 0xadc00a4287864a 0xc061a88014856f)) (q (w 0x5218ac3150029 0x4c0cc40158546 0x2600481988027 0x91a007c00f0331) (w 0xbac131419985be 0x98e1768268848f 0x9d2134c2e904d5 0xbc413e426b85ee))) (q (q (w 0x9f6172828684eb 0xc02143c2ad056d 0xb8418a42a385ea 0x5614f8014856f) (w 0x4ba14fc1510709 0x49216fc2990466 0x74c10f42e581aa 0xba61c581e883a7)) (q (w 0x7ea000c0010475 0x402b423b81b6 0x6600c80e08003 0x12e02581a900a1) (w 0x146088811301e1 0x4c004800f04e9 0x934071401386d2 0x184130405782be)))))) (q (q (q (q (q (w 0xbb6045815c85d7 0x5720c2c18503d9 0xe1c1c742f58522 0x96c1bf812e8603) (w 0x87a192c15f062b 0x8cc142421f85d2 0x8d611a824a850b 0x482174c1c903d1)) (q (w 0x54c19243378196 0xd1e03081b2864b 0xd2603b8151025d 0x2b603b81510159) (w 0x27a139c0bb04e5 0x6621a6c04100ce 0x7a20ccc0870112 0x5dc1c6424f849e))) (q (q (w 0xd4e01e809e86a3 0x9e04c8027013d 0x8721c2c3b1049d 0x1fc0dc42818502) (w 0x75c0a9822c8373 0x9ce0eb8272845b 0x3621c5c0bb0731 0x30c04b4399820e)) (q (w 0x7a605b81e8812f 0x95a1d4c11502bd 0x54405582418482 0x8c203bc0770692) (w 0x75c1c740ab81b6 0xe741cf833504af 0x2cc03b416382c6 0xc8c0b1834a80ef)))) (q (q (q (w 0x2ec0ae4163869e 0x7cc1cc81ee8647 0x17602e8260866b 0x4921a4c06b0249) (w 0x4ba1a5c0d500b6 0x86a097c37f00fe 0x75c1d2434f83ae 0xbcc17782e30192)) (q (w 0x2cc05640c985ce 0x78c0ca81e4815b 0x31e08180c683c7 0x56a081c06706a5) (w 0xb920adc153062a 0x20c099406180c2 0x324111415982b2 0x88e064822883cb))) (q (q (w 0x942078c0c901e1 0x3241c942298192 0x146064805084a3 0xaa2000c0c90001) (w 0xa62064c35d034a 0x2dc0ab83af05da 0x5840a5805085c7 0x2ec174405182ba)) (q (w 0xba60e181e885cf 0xd8a176c06b0245 0x85c1b142ef8426 0xc5610a837285e7) (w 0xc9605e807f0649 0x6ee0eb822d0375 0xd4e10080d503e1 0x4f41b94363863a))))) (q (q (q (q (w 0xdee1bd83748727 0xe4c0ad807f06d1 0xd0c198810f063a 0x2940a4415b86a6) (w 0xa3c073809f0246 0x3fc07b834900d6 0x39e18a831c814b 0x56c16082f3014a)) (q (w 0x4940318148814b 0x2941b140ff8242 0xd6c021818a814b 0xc940b981770582) (w 0x83c1b683690462 0x3dc08e8343021e 0xcc418680db01f6 0x50412840a5814a))) (q (q (w 0xb7c11040f78272 0x3ee0eb807f02a6 0x6c414b81bd0745 0xd0c0358331071e) (w 0x80c0528211033e 0xbbc1b481d70402 0x2961b680e706e6 0x75c0dd81f70259)) (q (w 0x39e03f815301f6 0xd0c198836906da 0xdd2052c0a50582 0x75c1a7829504de) (w 0x6cc03281ce81f7 0x934072410f835e 0x81410d40e582c2 0x77c0da411d83b6)))) (q (q (q (w 0x1f4111412d82ee 0x7241c0407580ea 0x5540a680f080fb 0x56e05f83a8829b) (w 0x31e07080c701c5 0x62071c03b04d5 0x42c0244019802e 0x40605281008093)) (q (w 0x22085c0a5028d 0x2940074009814a 0x296043826a801f 0xa6a0a3c143058d) (w 0xa720b9c0c10186 0x5ce0b982c5018a 0x6e20cfc397058d 0x2dc12741b5845e))) (q (q (w 0x6da041c08303b2 0x9f20dbc1d7045a 0xe413541b9810e 0x42c09441bb807e) (w 0x6ec115412980c6 0xcca0efc2130696 0x84c1b741f78426 0x2d605a824e8403)) (q (w 0x9e410080e703ed 0x7dc109834483ef 0x21c15b41df83be 0x80e109831e83ef) (w 0x76405a41df83be 0x1fc0db8312816b 0x29604480a48423 0x7e20dcc0890371))))))) (q (q (q (q (q (q (w 0x43406641f98502 0x1e40598090821b 0x5bc06b81f28167 0x86e0bb80aa82df) (w 0x2d2097c12f0479 0xa140fd407980f2 0x2ec05e82aa816b 0x8b606d838883f7)) (q (w 0x262118c2550265 0x2d41c841b98372 0x2240fb40b581b6 0x4dc09f80f08113) (w 0x4de1bf829e81e3 0x6d2029c05300ed 0x2ca03bc0db02ee 0x1da059c151025e))) (q (q (w 0x3c4028407783fa 0x53c088815e80a3 0x464080405180a2 0x2e605c838281e3) (w 0x91a088c33705c1 0x36c1294119807a 0x6340158186825f 0x69c0d580088057)) (q (w 0x4fe07383268013 0xc3a0a7c15305f5 0x5c048415f842a 0x50407240178126) (w 0x342072c0bd0226 0x8c01280ad0482 0x5c04982e90002 0x2cc11e827700a6)))) (q (q (q (w 0x603f81d9026e 0x10414e80870029 0x21c08c40158086 0x9c00a82d9054a) (w 0xeb200ac09f0132 0x6fc0c7401781ae 0x9610a83648047 0x3fa021c13d05c5)) (q (w 0x14e07e80cb01ea 0x14c15b821505ed 0xab40088007001a 0x24e065825c80a7) (w 0x444092806d0291 0xb8407e80cb01ea 0x2ce1098262815b 0x9aa065c21504d5))) (q (q (w 0x1a40d940d18166 0x16c033827481af 0xe401f827480cf 0x3f60f1819c81eb) (w 0x3fe0d181c703d9 0x44606d81770261 0x44e0ea81a10525 0x6c206bc16d01ad)) (q (w 0x6540e741198396 0xb240d841318322 0x5260d681bd0392 0x1ba0c8c30104b5) (w 0x95c18840038006 0x7e034801e80df 0x1a60ee83a103d1 0x56a001c00b0005))))) (q (q (q (q (w 0x8541b5400b82a6 0x44e0ba8112832b 0x2a079c0f301f1 0x5cc1cd40f98116) (w 0x9ec00582730552 0x88414c82970116 0x2ac0fe81f506ba 0x6dc0f082c300e2)) (q (w 0xdbc0eb80e702a6 0x2ae199830f068a 0x5d61b780e70689 0x87a020c04101c5) (w 0xdbc03182d10176 0x2bc08a805681c7 0x26c04c82a9005e 0x7140714057812e))) (q (q (w 0xd140a9805700c6 0xc3c06d80ab06de 0x1c411281750586 0x8bc1ba40578516) (w 0x2ac02b835d02ee 0xd1202bc30f01b6 0x75c1b78057036e 0x85c0ef833306de)) (q (w 0xd34013826a80af 0xdc135409785d6 0x4d40914037807a 0x4cc1bf825b0162) (w 0xb7403880db02a2 0xccc172830f014a 0x27c03081ba807b 0x5a41be40ab80d6)))) (q (q (q (w 0xdac1a382dd03b2 0x7c1ae826b014a 0x27c04b8071005e 0xdbc0358099004e) (w 0x102017c0ab061e 0x106035809b05d6 0xaa409a8395006d 0xde1b7815b02ba)) (q (w 0xdc12d813706d5 0xb7401780af02a2 0xd14035809b061e 0x1840dd809a806f) (w 0xdc199406180d6 0x454095403780c2 0xb4406280db0552 0xd140a88005007a))) (q (q (w 0x1c416e80af00d6 0xc3c199802f006e 0x1403582e4800b 0x13c11b8048800b) (w 0x22c11c815b00a2 0xa4c0f5817904fe 0x75c0198113022a 0xb441b8835d0192)) (q (w 0x6ca01bc2a9068a 0x2bc1b7803702da 0x29403880c30152 0xdac172830f0666) (w 0xbc00280c100d6 0x10410d835c800b 0xc3c1a2800506de 0xdac199806b05ca)))))) (q (q (q (q (q (w 0xd9402b836a800b 0x84c02b4005800a 0xde06d81f8805f 0x3c201ec2110621) (w 0x55c03440418236 0x13e07c82988093 0xf618c803d0635 0x95a028c0cf01c9)) (q (w 0x22404c404f809e 0x87c0b882d5015e 0x54c0a481b300d2 0xc5c164831103ae) (w 0xc4c18f831b0406 0xf601e82b10632 0xa5c13d81d705cd 0xc6c189831f00de))) (q (q (w 0x33201ec03d0632 0x54c01b40618052 0x1a61008360806f 0x61a037c21306c1) (w 0x14161408982f6 0x26e10a8344812f 0x8a2052c21506dd 0x84c18740ab8282)) (q (w 0x86408281608163 0x8fc113828d04be 0x51c18740c38282 0x50c16740c985fa) (w 0x70412740cd867a 0x39c1af40cf83a2 0x39610a82f881c7 0xf2078c30504c2)))) (q (q (q (w 0x2e415740f985da 0xf205cc05505f2 0x32409e810580da 0xec403e411385fa) (w 0x1f208ac25f04f6 0x30c128827f03aa 0x52c05c80cf0486 0x58408482fb00fe)) (q (w 0x7ec0e4811502ba 0xbe403682af058e 0xbf418582ff0226 0x1f601e81ad060e) (w 0xbea03fc07f05f5 0xf2041c2fd0106 0x2c4072406380c6 0x66c03e40b9861e))) (q (q (w 0x72410a80a303da 0xc1408982fd017a 0x8fc12280550162 0x1b4163824304fe) (w 0x2c41828215007a 0x1b403f809080db 0xbf405e8055060e 0x15618780b9055e)) (q (w 0x20a036c3510605 0x3c4036407d8386 0xbf405b81b1037a 0x1b603e830503b2) (w 0x1e40e4800105f5 0x2dc17f806d055e 0xbf4169804305fa 0x6f402a81b08003))))) (q (q (q (q (w 0x10e18781c3060a 0xf404c81030331 0x154183800102be 0x2fc15080af061e) (w 0x1b617e80bd055e 0x27c04c801f0331 0xc1405080a9033e 0x1fc1c2830680f3)) (q (w 0x40588079055e 0x10c1878055060e 0x53c17e400180da 0x10c14883228087) (w 0x32416382fd0762 0x34c01e40018002 0x156092803c8087 0xf2035c06b0079))) (q (q (w 0x16c01e406d824e 0x1e60a2803c80b7 0x36203ec0d50079 0x8ac01e407f823e) (w 0x246085803c8107 0xf2051c2890079 0xd2c01e40a9869a 0x2de1a4803c8163)) (q (w 0xf205cc1210079 0x5bc01e40c38252 0x5e00b803c8193 0xf2067c11f0669) (w 0x47c00140d3868e 0x16002803c8007 0xf204bc0970079 0x26404e803b00ce)))) (q (q (q (w 0x19e03c806c807b 0x15a036c1390155 0x41c03f4057842a 0x7cc0f781b30042) (w 0x26004818c8043 0x85405880f50105 0x314066407f86d6 0xcf40058253054e)) (q (w 0x36c1bb82990116 0xc1c1b3836b0656 0x4ba005c0af00fe 0x30419580cd015e) (w 0xb6c19e807f060e 0x3f2005c36b0016 0x12c0d4804d0412 0x11c06f80130082))) (q (q (w 0x2440e680a7003e 0x6c404f802700f2 0xbc41af80f90232 0x84c031800b00fe) (w 0x4e0c0836b032a 0x33405d812f0655 0xc1c1b38013059e 0x8c2009c36b00fe)) (q (w 0xcac0ab837701b6 0xf4054807104da 0xc1c1b3801306ae 0xcf40ca800b00fe) (w 0x61c01d81668017 0x1140674013831a 0x17404981670312 0x7e06b816b0146)))))))) (q (q (q (q (q (q (w 0x28c010820f01d9 0x24c02e80d70026 0x5ac01d8189005a 0x82c0f74013803e) (w 0x5ac0c3816b003f 0x7600e82608043 0x86010813102fd 0x4c010800304c1)) (q (w 0x6ba001c16b035e 0x69c044402182d6 0x7c0c3400f801e 0x24c130805f02ce) (w 0x840e681cb001e 0x22013c16b0006 0x840e58027003a 0x982001c16b0006))) (q (q (w 0x6ba004c003020a 0x34c0498193039e 0x26004816b0006 0x2400781ab0055) (w 0x2600180c902d6 0x240cb801f0055 0x24c00180d30192 0x4184400382d6)) (q (w 0x1cc03d81e48003 0x3e07780008013 0x15200ec07d0001 0xe4000401f80b6) (w 0x9e00983268043 0x592015c0eb0001 0xe606880cb015a 0x201dc0430001)))) (q (q (q (w 0x114000403d822e 0xfe01f80008083 0x2021c0dd0001 0x43c059400181d2) (w 0x65c0c9826b0072 0x9a201cc08d00a6 0xa8c01c828701ce 0x2da01cc27504fa)) (q (w 0x1a40528045803a 0x3c086802a808f 0xb4107818a8097 0x104015800f0096) (w 0xdbc009806e8057 0x5dc0fe80b4805b 0x11c0168359065a 0x81c10e402d867e))) (q (q (w 0xec007404182aa 0x402180290202 0x8401f80ca8053 0xee01683668043) (w 0xa4007803f0071 0x18c0618067007a 0xe200fc01d003e 0x1e0088007001a)) (q (w 0x82006c03b057d 0x31a008c09f010e 0x64004808f0492 0x9dc1c3811c8013) (w 0x660d081db03d6 0xa609d81910715 0x82003c007003d 0x7e04e809900b2))))) (q (q (q (q (w 0x60008061001d 0x3e0bb81fd04cd 0x3a010c1d70051 0x3e05f8033034a) (w 0xa605d81c90719 0xb0a013c0270565 0x2c15e40138026 0x304008801e8067)) (q (w 0x4e009835c8023 0x7e0e381a30309 0xdba01cc0570329 0x26c10a833301ce) (w 0x194008403b832a 0x4401082d08023 0xec01982c30666 0x46012809b042a))) (q (q (w 0x85416e81e10665 0x46008803b0066 0xec019821b0665 0x4604d8011042a) (w 0x4a010c21b0651 0x9400882150076 0x4601c803b001a 0x112009c1c70045)) (q (w 0x4400240238022 0xdac0ba8332800b 0xd62002c0050586 0x50c1164025827e) (w 0x57407f80f68073 0x97c13f804103a6 0x8f41138243070e 0x8d4004403b8032)))) (q (q (q (w 0x7f401d8259012a 0x2f401a816301b6 0xda004c01102a6 0x260fe800903fe) (w 0x414079820d0001 0x7405c805503e2 0x241b340018022 0x4002800306ae)) (q (w 0x2619e80330656 0xae400ac1730029 0x41406d821b02b2 0xa64119804f0142) (w 0xb2a019c01104ae 0x34019821b0072 0x1dc00180248067 0x1400080030066))) (q (q (w 0x6e416b40258012 0x3c014804902e6 0x5c01681d70292 0x9c0bb806b000a) (w 0x400480110566 0x1440a6400f804a 0x63c03a806d05ea 0x7c1bc820702fa)) (q (w 0x75c07d80190756 0x7f40bb8035017a 0xc9c1978163065a 0x400480050006) (w 0xad2007c00f004a 0x6c0c140178046 0x994125803101c2 0x9c4141823a8033)))))) (q (q (q (w 0x79c0d1818f025a 0x9dc00c82230026 0x75c07d837b040a 0x2140fe80db02ee) (w 0xce400b81110102 0x240b180050006 0xce2009c00f0682 0x3c001800100ee)) (q (w 0x32009c0090026 0xc19c800100ee 0xc8400780130012 0x4404b4001801e) (w 0x4400e802a8007 0x56416480148013 0x2406d804f0072 0x2c12b82990466))) (q (q (w 0x419d83290576 0xc10980110302 0x1c01482cc8013 0xd54010817703ae) (w 0x4400580010676 0x2c0018009005e 0xe0018001074e 0x419d800101c5)) (w 0x41d940078426 0xe0018005000e 0x1800100d1 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2574671 : (runProg 5 (evenMask 217) (s2574671,get4 s2574671 0) p2574671).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  intro h28 h44 h51 h58 h59 h63 h64 h92 h108 h114 h115 h120 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u116 := (R u124 (R u120 (R u114 Z2684 114) 120) 124)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u123 := (R u124 (R (R (R (R Z3102 u92 92) u108 108) u116 116) u122 122) 124)
  have u128 := (R u124 (R (R (R (R Z3104 u92 92) u108 108) u116 116) u122 122) 124)
  have u127 := (R u63 Z3211 63)
  have u126 := (R u128 (R u124 (R u120 Z3301 120) 124) 128)
  have u112 := (R u128 (R u124 (R u120 Z3307 120) 124) 128)
  have u96 := (R u128 (R u124 (R u120 Z3308 120) 124) 128)
  have u5 := Z3893
  have u69 := Z3894
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u107 := (R u124 (R u123 (R u121 Z3028 121) 123) 124)
  have u91 := (R u124 (R u123 (R u121 Z3029 121) 123) 124)
  have good : Claims4 f s2574671 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u101 (R u85 Z2736 85) 101),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z528,Z3787,Z528,Z528⟩,⟨(R u85 (R Z1075 u69 69) 85),Z4021,(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,Z1818⟩,⟨⟨(R u65 Z69 65),(R (R u63 (R Z3236 u59 59) 63) u64 64),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z671,Z3900,Z671,Z671⟩,⟨(R (R (R Z1336 u89 89) u92 92) u122 122),(R (R Z4050 u91 91) u96 96),(R (R (R Z1336 u89 89) u92 92) u122 122),(R (R (R Z1336 u89 89) u92 92) u122 122)⟩,Z2016⟩,⟨⟨Z182,Z3437,Z182,Z182⟩,⟨Z804,Z3935,Z804,Z804⟩,⟨Z1515,(R Z4073 u96 96),Z1515,Z1515⟩,Z2333⟩,⟨⟨Z495,Z3619,Z495,Z495⟩,⟨(R Z1013 u28 28),Z3984,(R Z1013 u28 28),(R Z1013 u28 28)⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z4115 u112 112),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,(R u63 Z2401 63)⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u120 Z2842 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z543,Z3830,Z543,Z543⟩,⟨(R u21 Z1131 21),(R Z4025 u112 112),(R u21 Z1131 21),(R u21 Z1131 21)⟩,(R (R Z1868 u108 108) u116 116)⟩,⟨⟨(R u65 Z117 65),Z3327,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z724,(R Z3916 u126 126),Z724,Z724⟩,⟨(R (R Z1340 u92 92) u122 122),(R Z4054 u91 91),(R (R Z1340 u92 92) u122 122),(R (R Z1340 u92 92) u122 122)⟩,(R u120 Z2047 120)⟩,⟨⟨(R Z326 u5 5),Z3488,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u21 (R u1 Z842 1) 21),Z3944,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R (R Z1550 u96 96) u126 126),Z4082,(R (R Z1550 u96 96) u126 126),(R (R Z1550 u96 96) u126 126)⟩,Z2345⟩,⟨⟨Z500,Z3668,Z500,Z500⟩,⟨(R (R Z1037 u92 92) u116 116),(R Z3988 u96 96),(R (R Z1037 u92 92) u116 116),(R (R Z1037 u92 92) u116 116)⟩,⟨Z1712,(R Z4128 u107 107),Z1712,Z1712⟩,(R (R Z2458 u44 44) u64 64)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u120 (R Z2908 u116 116) 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z588 u28 28) u44 44),Z3880,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨Z1187,(R Z4034 u91 91),Z1187,Z1187⟩,(R u101 Z1889 101)⟩,⟨⟨Z157,Z3337,Z157,Z157⟩,⟨Z780,Z3923,Z780,Z780⟩,⟨(R (R (R Z1365 u25 25) u28 28) u59 59),(R Z4060 u91 91),(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R (R Z1365 u25 25) u28 28) u59 59)⟩,(R (R (R Z2166 u105 105) u108 108) u122 122)⟩,⟨⟨Z403,Z3525,Z403,Z403⟩,⟨(R Z908 u50 50),(R Z3959 u126 126),(R Z908 u50 50),(R Z908 u50 50)⟩,⟨Z1559,(R Z4086 u112 112),Z1559,Z1559⟩,Z2383⟩,⟨⟨Z512,Z3721,Z512,Z512⟩,⟨(R u21 (R Z1059 u5 5) 21),(R Z3998 u107 107),(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,⟨(R u114 Z1758 114),(R Z4158 u126 126),(R u114 Z1758 114),(R u114 Z1758 114)⟩,(R (R (R u114 (R Z2589 u113 113) 114) u116 116) u122 122)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z3182 u61 61) u64 64),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z614 u92 92) u108 108),Z3886,(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,⟨(R u120 Z1218 120),(R Z4040 u107 107),(R u120 Z1218 120),(R u120 Z1218 120)⟩,(R u101 (R Z1904 u69 69) 101)⟩,⟨⟨Z175,Z3399,Z175,Z175⟩,⟨Z790,Z3928,Z790,Z790⟩,⟨Z1504,(R Z4067 u96 96),Z1504,Z1504⟩,(R (R (R Z2194 u41 41) u44 44) u59 59)⟩,⟨⟨Z486,Z3579,Z486,Z486⟩,⟨Z930,Z3969,Z930,Z930⟩,⟨(R u63 Z1572 63),(R Z4105 u112 112),(R u63 Z1572 63),(R u63 Z1572 63)⟩,Z2389⟩,⟨⟨Z519,Z3760,Z519,Z519⟩,⟨(R u85 Z1066 85),Z4017,(R u85 Z1066 85),(R u85 Z1066 85)⟩,Z1774,(R (R u51 (R Z2616 u49 49) 51) u59 59)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u101 (R u85 Z2742 85) 101),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z531,Z3789,Z531,Z531⟩,⟨(R u21 Z1077 21),Z4022,(R u21 Z1077 21),(R u21 Z1077 21)⟩,(R Z1842 u44 44)⟩,⟨⟨(R u1 Z89 1),Z3317,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z697,Z3905,Z697,Z697⟩,⟨(R (R (R Z1337 u89 89) u92 92) u122 122),(R Z4051 u91 91),(R (R (R Z1337 u89 89) u92 92) u122 122),(R (R (R Z1337 u89 89) u92 92) u122 122)⟩,Z2022⟩,⟨⟨Z185,Z3439,Z185,Z185⟩,⟨Z808,(R Z3938 u126 126),Z808,Z808⟩,⟨Z1516,(R Z4074 u96 96),Z1516,Z1516⟩,Z2341⟩,⟨⟨Z497,Z3620,Z497,Z497⟩,⟨(R Z1014 u28 28),(R Z3985 u91 91),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z4119,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R (R (R Z2431 u107 107) u112 112) u127 127)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u128 (R u120 Z2899 120) 128),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z564 u91 91) u107 107),Z3861,(R (R Z564 u91 91) u107 107),(R (R Z564 u91 91) u107 107)⟩,⟨(R u21 Z1143 21),Z4028,(R u21 Z1143 21),(R u21 Z1143 21)⟩,(R (R Z1869 u108 108) u116 116)⟩,⟨⟨(R u65 Z118 65),Z3328,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z747,Z3918,Z747,Z747⟩,⟨(R (R Z1362 u25 25) u28 28),(R (R Z4055 u91 91) u107 107),(R (R Z1362 u25 25) u28 28),(R (R Z1362 u25 25) u28 28)⟩,(R u120 Z2049 120)⟩,⟨⟨Z335,Z3508,Z335,Z335⟩,⟨(R u85 (R u65 Z862 65) 85),Z3949,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1554,(R Z4083 u107 107),Z1554,Z1554⟩,Z2362⟩,⟨⟨Z501,Z3670,Z501,Z501⟩,⟨(R (R Z1039 u92 92) u116 116),Z3994,(R (R Z1039 u92 92) u116 116),(R (R Z1039 u92 92) u116 116)⟩,⟨(R u114 Z1752 114),(R (R Z4131 u107 107) u126 126),(R u114 Z1752 114),(R u114 Z1752 114)⟩,(R (R Z2460 u44 44) u64 64)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u58 (R u57 Z2952 57) 58),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z590 u28 28) u44 44),Z3881,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨Z1193,(R Z4035 u96 96),Z1193,Z1193⟩,(R u101 Z1890 101)⟩,⟨⟨Z160,Z3339,Z160,Z160⟩,⟨Z783,(R Z3924 u91 91),Z783,Z783⟩,⟨(R (R Z1366 u28 28) u59 59),(R (R Z4063 u91 91) u126 126),(R (R Z1366 u28 28) u59 59),(R (R Z1366 u28 28) u59 59)⟩,(R (R (R Z2167 u105 105) u108 108) u122 122)⟩,⟨⟨(R u1 Z411 1),Z3572,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z920,Z3963,Z920,Z920⟩,⟨(R u63 Z1560 63),(R Z4100 u126 126),(R u63 Z1560 63),(R u63 Z1560 63)⟩,(R u63 Z2385 63)⟩,⟨⟨Z515,Z3722,Z515,Z515⟩,⟨(R u85 Z1060 85),(R Z3999 u112 112),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨Z1765,(R Z4159 u126 126),Z1765,Z1765⟩,(R (R (R u114 (R Z2591 u113 113) 114) u116 116) u122 122)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z615 u92 92) u108 108),Z3896,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨(R u120 Z1224 120),(R Z4041 u112 112),(R u120 Z1224 120),(R u120 Z1224 120)⟩,(R u37 Z1909 37)⟩,⟨⟨Z176,Z3417,Z176,Z176⟩,⟨Z793,Z3929,Z793,Z793⟩,⟨Z1512,(R Z4068 u96 96),Z1512,Z1512⟩,(R (R Z2195 u44 44) u59 59)⟩,⟨⟨Z488,Z3614,Z488,Z488⟩,⟨(R u51 Z945 51),(R Z3971 u107 107),(R u51 Z945 51),(R u51 Z945 51)⟩,⟨(R (R Z1628 u28 28) u64 64),Z4109,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,(R u63 Z2390 63)⟩,⟨⟨Z520,Z3762,Z520,Z520⟩,⟨(R u85 Z1068 85),(R Z4018 u91 91),(R u85 Z1068 85),(R u85 Z1068 85)⟩,Z1798,(R (R u51 (R Z2618 u49 49) 51) u59 59)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u63 (R u51 Z2823 51) 63),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z532,Z3792,Z532,Z532⟩,⟨(R u21 Z1080 21),Z4023,(R u21 Z1080 21),(R u21 Z1080 21)⟩,(R Z1843 u44 44)⟩,⟨⟨(R u1 Z91 1),Z3318,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z713,Z3906,Z713,Z713⟩,⟨(R (R (R Z1338 u89 89) u92 92) u122 122),(R Z4052 u91 91),(R (R (R Z1338 u89 89) u92 92) u122 122),(R (R (R Z1338 u89 89) u92 92) u122 122)⟩,Z2029⟩,⟨⟨Z187,Z3452,Z187,Z187⟩,⟨Z814,Z3940,Z814,Z814⟩,⟨Z1532,(R (R Z4077 u96 96) u126 126),Z1532,Z1532⟩,Z2342⟩,⟨⟨Z498,Z3652,Z498,Z498⟩,⟨(R Z1015 u28 28),(R Z3986 u91 91),(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z4122 u126 126),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R (R (R Z2433 u107 107) u112 112) u127 127)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u128 (R u120 Z2900 120) 128),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z565,Z3874,Z565,Z565⟩,⟨(R u85 Z1156 85),Z4029,(R u85 Z1156 85),(R u85 Z1156 85)⟩,(R (R Z1870 u108 108) u116 116)⟩,⟨⟨(R u65 Z130 65),Z3333,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z749,Z3921,Z749,Z749⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R Z4056 u91 91) u112 112),(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩,Z2117⟩,⟨⟨Z336,Z3510,Z336,Z336⟩,⟨(R u85 (R u65 Z868 65) 85),Z3950,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u63 Z1557 63),(R Z4084 u107 107),(R u63 Z1557 63),(R u63 Z1557 63)⟩,Z2373⟩,⟨⟨Z504,Z3716,Z504,Z504⟩,⟨(R (R Z1040 u92 92) u116 116),Z3996,(R (R Z1040 u92 92) u116 116),(R (R Z1040 u92 92) u116 116)⟩,⟨Z1753,(R Z4136 u112 112),Z1753,Z1753⟩,(R (R Z2461 u44 44) u64 64)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u58 (R u57 Z2953 57) 58),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R (R Z591 u28 28) u44 44),Z3883,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨Z1199,Z4037,Z1199,Z1199⟩,(R u101 Z1895 101)⟩,⟨⟨Z161,Z3341,Z161,Z161⟩,⟨Z784,(R Z3925 u96 96),Z784,Z784⟩,⟨Z1500,(R Z4065 u96 96),Z1500,Z1500⟩,(R (R (R Z2191 u41 41) u44 44) u59 59)⟩,⟨⟨Z459,Z3575,Z459,Z459⟩,⟨(R u114 Z924 114),Z3964,(R u114 Z924 114),(R u114 Z924 114)⟩,⟨(R u63 Z1562 63),Z4103,(R u63 Z1562 63),(R u63 Z1562 63)⟩,Z2387⟩,⟨⟨Z516,Z3756,Z516,Z516⟩,⟨(R u85 Z1061 85),(R Z4000 u112 112),(R u85 Z1061 85),(R u85 Z1061 85)⟩,Z1770,(R u51 Z2600 51)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z616 u92 92) u108 108),Z3897,(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,⟨(R Z1229 u96 96),Z4045,(R Z1229 u96 96),(R Z1229 u96 96)⟩,Z2009⟩,⟨⟨Z178,Z3432,Z178,Z178⟩,⟨Z796,(R Z3930 u107 107),Z796,Z796⟩,⟨Z1513,(R (R Z4069 u96 96) u107 107),Z1513,Z1513⟩,Z2329⟩,⟨⟨Z489,Z3616,Z489,Z489⟩,⟨Z968,(R Z3979 u126 126),Z968,Z968⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z4112 u126 126),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,(R u63 Z2392 63)⟩,⟨⟨Z521,Z3763,Z521,Z521⟩,⟨(R u85 Z1069 85),(R Z4019 u96 96),(R u85 Z1069 85),(R u85 Z1069 85)⟩,(R (R Z1815 u107 107) u115 115),(R u51 Z2657 51)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u63 (R u51 Z2824 51) 63),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z539,Z3823,Z539,Z539⟩,⟨(R u85 Z1109 85),(R Z4024 u107 107),(R u85 Z1109 85),(R u85 Z1109 85)⟩,(R (R Z1865 u108 108) u116 116)⟩,⟨⟨(R u65 Z116 65),Z3323,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z717,(R Z3908 u107 107),Z717,Z717⟩,⟨(R (R Z1339 u89 89) u122 122),(R Z4053 u91 91),(R (R Z1339 u89 89) u122 122),(R (R Z1339 u89 89) u122 122)⟩,(R u120 Z2043 120)⟩,⟨⟨Z190,Z3465,Z190,Z190⟩,⟨(R u21 (R u1 Z836 1) 21),Z3943,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1543,Z4080,Z1543,Z1543⟩,Z2343⟩,⟨⟨Z499,Z3654,Z499,Z499⟩,⟨Z1027,(R Z3987 u96 96),Z1027,Z1027⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z4124 u107 107) u112 112),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R (R Z2456 u44 44) u64 64)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u128 (R u120 Z2905 120) 128),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z567,Z3875,Z567,Z567⟩,⟨Z1182,(R Z4032 u126 126),Z1182,Z1182⟩,(R u37 (R Z1888 u5 5) 37)⟩,⟨⟨Z141,Z3335,Z141,Z141⟩,⟨Z777,Z3922,Z777,Z777⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),(R Z4059 u91 91),(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,(R (R (R Z2164 u105 105) u108 108) u122 122)⟩,⟨⟨Z378,Z3524,Z378,Z378⟩,⟨Z895,(R Z3951 u107 107),Z895,Z895⟩,⟨Z1558,(R Z4085 u112 112),Z1558,Z1558⟩,(R (R Z2379 u112 112) u126 126)⟩,⟨⟨Z506,Z3719,Z506,Z506⟩,⟨(R (R Z1041 u92 92) u116 116),(R Z3997 u107 107),(R (R Z1041 u92 92) u116 116),(R (R Z1041 u92 92) u116 116)⟩,⟨(R u114 Z1754 114),(R (R Z4139 u112 112) u126 126),(R u114 Z1754 114),(R u114 Z1754 114)⟩,(R (R (R u114 (R Z2588 u113 113) 114) u116 116) u122 122)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u58 (R u57 Z2956 57) 58),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z613 u108 108),Z3885,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u120 Z1215 120),Z4039,(R u120 Z1215 120),(R u120 Z1215 120)⟩,(R u101 Z1898 101)⟩,⟨⟨Z172,Z3388,Z172,Z172⟩,⟨Z787,Z3927,Z787,Z787⟩,⟨Z1503,(R Z4066 u96 96),Z1503,Z1503⟩,(R (R (R Z2193 u41 41) u44 44) u59 59)⟩,⟨⟨Z484,Z3578,Z484,Z484⟩,⟨(R u114 Z929 114),(R Z3965 u91 91),(R u114 Z929 114),(R u114 Z929 114)⟩,⟨(R u63 Z1563 63),(R Z4104 u107 107),(R u63 Z1563 63),(R u63 Z1563 63)⟩,(R u63 Z2388 63)⟩,⟨⟨Z518,Z3758,Z518,Z518⟩,⟨(R u85 Z1064 85),(R Z4014 u126 126),(R u85 Z1064 85),(R u85 Z1064 85)⟩,(R u51 Z1773 51),(R u51 Z2613 51)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z617 u92 92) u108 108),Z3899,(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,⟨Z1288,(R Z4048 u126 126),Z1288,Z1288⟩,Z2011⟩,⟨⟨Z181,Z3433,Z181,Z181⟩,⟨Z797,(R Z3931 u112 112),Z797,Z797⟩,⟨Z1514,(R (R Z4070 u96 96) u112 112),Z1514,Z1514⟩,Z2332⟩,⟨⟨Z492,Z3618,Z492,Z492⟩,⟨(R (R Z988 u91 91) u115 115),Z3982,(R (R Z988 u91 91) u115 115),(R (R Z988 u91 91) u115 115)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z4114 u107 107),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,(R u63 Z2394 63)⟩,⟨⟨Z522,Z3764,Z522,Z522⟩,⟨(R u85 Z1073 85),Z4020,(R u85 Z1073 85),(R u85 Z1073 85)⟩,(R (R Z1817 u107 107) u115 115),(R u37 (R u21 Z2716 21) 37)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2574671 ok2574671)
