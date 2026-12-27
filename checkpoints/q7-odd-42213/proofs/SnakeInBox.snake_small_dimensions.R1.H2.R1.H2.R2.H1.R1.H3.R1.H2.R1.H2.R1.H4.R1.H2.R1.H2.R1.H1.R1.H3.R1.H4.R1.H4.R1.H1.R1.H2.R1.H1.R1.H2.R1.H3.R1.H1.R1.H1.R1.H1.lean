import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s2749055 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326269) (lf 57349) (lf 57349)) (lf 127005875298439) (lf 46734143692805) (lf 141302345474257)) (node (node (lf 112710479126669) (lf 92369446043676) (lf 112710479126669) (lf 112710479126669)) (lf 7449600047) (lf 745549) (lf 128108608430249)) (node (node (lf 14429642887) (lf 1736788) (lf 14429642887) (lf 14429642887)) (lf 30239992635415) (lf 123709085524113) (lf 16980549813)) (node (lf 6509830173) (lf 139100905906333) (lf 68725718556749) (lf 141304359002305))) (node (node (node (lf 11074084997) (lf 3260747) (lf 11074084997) (lf 11074084997)) (lf 92919941079177) (lf 125908377182341) (lf 59930162520101)) (node (node (lf 26939175854089) (lf 109962437656616) (lf 26939175854089) (lf 26939175854089)) (lf 35737416605737) (lf 7315496973) (lf 138554371571884)) (node (node (lf 10404369013426366930962) (lf 138553766936676) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 4094124083) (lf 522468140014665748) (lf 8255135803)) (node (lf 15100813457) (lf 69823216705591) (lf 139103322218701) (lf 3178761))) (node (node (node (lf 13355786375) (lf 3228003) (lf 13355786375) (lf 13355786375)) (lf 1433773) (lf 127007486189767) (lf 1892455)) (node (node (lf 1204243) (lf 139650057355316) (lf 1204243) (lf 1204243)) (lf 3959857203) (lf 6375989319) (lf 1007715)) (node (lf 51131384569877) (lf 68723839311931) (lf 1108007568553951382) (lf 563017030879117372)) (node (lf 95119098552453) (lf 1144019321196298414) (lf 69825498701903) (lf 3326235))) (node (node (node (lf 11342520455) (lf 3309947) (lf 11342520455) (lf 11342520455)) (lf 12684992677) (lf 468418346611163204) (lf 8781695141208057757862)) (node (node (lf 46731190509573) (lf 126456722931776) (lf 46731190509573) (lf 46731190509573)) (lf 29140480991253) (lf 8781650092566125265038) (lf 1859795)) (node (lf 6375612431) (lf 95509714816837451367415836) (lf 14698569883) (lf 69827243532351)) (node (lf 30239321546759) (lf 141300197744801) (lf 140202699579599) (lf 3244331)))) (node (node (node (node (lf 1106053) (lf 3227973) (lf 1106053) (lf 1106053)) (lf 1035927981531652230) (lf 11953868503918762827780) (lf 1013431976714698912)) (node (node (lf 918828892453732493) (lf 109961632350236) (lf 918828892453732493) (lf 918828892453732493)) (lf 11879702671) (lf 1794253) (lf 128108541313192)) (node (node (lf 963870385950048390) (lf 125358687682646) (lf 963870385950048390) (lf 963870385950048390)) (lf 30239925518358) (lf 14430150867) (lf 17114783975)) (node (lf 35736342732817) (lf 9298010295745849426076) (lf 105180088500219139439820828) (lf 141304291885248))) (node (node (node (lf 13221798021) (lf 3211601) (lf 13221798021) (lf 13221798021)) (lf 97318121808009) (lf 1630279) (lf 4280131071041755430980)) (node (node (lf 44533509398537) (lf 126455112319016) (lf 44533509398537) (lf 44533509398537)) (lf 11215841098488869093392) (lf 14027432077) (lf 1648386740300070990)) (node (node (lf 119857237680274) (lf 139653412798566) (lf 119857237680274) (lf 119857237680274)) (lf 4228341787) (lf 134154714497220) (lf 16980598971)) (node (lf 1351717) (lf 8523341879) (lf 121510330736797) (lf 3326217))) (node (node (node (lf 11208417415) (lf 3195245) (lf 11208417415) (lf 11208417415)) (lf 1417261) (lf 127007083520135) (lf 61029808365607)) (node (node (lf 1812127763) (lf 117659958689846) (lf 1812127763) (lf 1812127763)) (lf 3959840787) (lf 6375989263) (lf 2023669)) (node (lf 121508719763613) (lf 35738221977645) (lf 1794139) (lf 141304224719037)) (node (lf 125905424130181) (lf 35738356162593) (lf 6376087639) (lf 3195173))) (node (node (node (lf 110510650499205) (lf 98965710602256) (lf 110510650499205) (lf 110510650499205)) (lf 15906349229) (lf 114912455614661) (lf 1908841)) (node (node (lf 10182981046450943836164) (lf 116561655005256) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 522450545680990228) (lf 53331750395977) (lf 1024117)) (node (lf 6375858203) (lf 103916399665309) (lf 53332555817045) (lf 69827176415294)) (node (lf 56628540137479) (lf 141300197630113) (lf 1843297) (lf 3178801)))) (node (node (node (node (lf 1089541) (lf 3162439) (lf 1089541) (lf 1089541)) (lf 57727112241189) (lf 125907840344261) (lf 1153045214430625952)) (node (node (lf 5301739535) (lf 125354795368476) (lf 5301739535) (lf 5301739535)) (lf 16040452263) (lf 5436448837) (lf 68726792429613)) (node (node (lf 1310870) (lf 139652339056726) (lf 1310870) (lf 1310870)) (lf 855784546461073558) (lf 14430134419) (lf 16577781943)) (node (lf 10625756967207516209168) (lf 69823350956091) (lf 139103322218715) (lf 3187075))) (node (node (node (lf 4764803079) (lf 3195229) (lf 4764803079) (lf 4764803079)) (lf 1044931881915957412) (lf 47833655336967) (lf 130307766132933)) (node (node (lf 2951695242168969052172) (lf 100067638165556) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 106114751783057) (lf 15906611405) (lf 140203773452463)) (node (lf 33537051025429) (lf 12819341499) (lf 52232641372183) (lf 68727732019293)) (node (lf 55528894308389) (lf 140200686117051) (lf 9298167940976811278492) (lf 3326223))) (node (node (node (lf 1122313) (lf 3244399) (lf 1122313) (lf 1122313)) (lf 4094009381) (lf 127008023044231) (lf 495453140528414758)) (node (node (lf 12013723795) (lf 1490998) (lf 12013723795) (lf 12013723795)) (lf 12148170899) (lf 16040730831) (lf 2007219)) (node (lf 990895282651873420) (lf 68723839311917) (lf 8255168603) (lf 139104127525053)) (node (lf 125906229436549) (lf 35738289143840) (lf 8523604055) (lf 3326245))) (node (node (node (lf 11342585993) (lf 116557896908816) (lf 11342585993) (lf 11342585993)) (lf 3288719399) (lf 114912455598217) (lf 7047274569)) (node (node (lf 47832446984211) (lf 126457259802696) (lf 47832446984211) (lf 47832446984211)) (lf 103366241173668) (lf 12396576851988690042896) (lf 8389566565)) (node (lf 6375858191) (lf 106115557138589) (lf 51133398294557) (lf 140203773386943)) (node (lf 100617059377319) (lf 9445602264933595480224) (lf 53332622934096) (lf 3227955)))) (node (node (node (node (lf 4630683653) (lf 3342663) (lf 4630683653) (lf 4630683653)) (lf 3837138962656239321096) (lf 125907571875973) (lf 15504023779)) (node (node (lf 113811198713999) (lf 139648446742556) (lf 113811198713999) (lf 113811198713999)) (lf 1450033) (lf 7315497029) (lf 139104127590605)) (node (node (lf 1946378259) (lf 138553498501216) (lf 1946378259) (lf 1946378259)) (lf 1107989974220062870) (lf 51132995510293) (lf 8389615707)) (node (lf 106113677893777) (lf 4362592303) (lf 139103053766813) (lf 3260675))) (node (node (node (lf 4765048839) (lf 3342685) (lf 4765048839) (lf 4765048839)) (lf 385069) (lf 12027664488512367419398) (lf 8707908163813707907236)) (node (node (lf 7674638247921714299016) (lf 125356405981236) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 106114751733905) (lf 1695823) (lf 131407076245678)) (node (lf 51129505521685) (lf 9224227824150620029082) (lf 51682885550102) (lf 68726792364093)) (node (lf 55528894275589) (lf 140200551866551) (lf 6510338139) (lf 3293461))) (node (node (node (lf 40134926016521) (lf 3252619) (lf 40134926016521) (lf 40134926016521)) (lf 11879686309) (lf 1646665) (lf 128108608413863)) (node (node (lf 29139004465171) (lf 116561118134336) (lf 29139004465171) (lf 29139004465171)) (lf 837769598330101906) (lf 13893165199) (lf 2023603)) (node (lf 6375612443) (lf 68723570810909) (lf 16846135515) (lf 9445872513899808129212)) (node (lf 1368103) (lf 106115691421857) (lf 123710025162959) (lf 3309863))) (node (node (node (lf 9887797121271134789636) (lf 126453501706256) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 4228243495) (lf 1044945627757707400) (lf 57731139051561)) (node (node (lf 47832446984199) (lf 117661971955796) (lf 47832446984199) (lf 47832446984199)) (lf 1098981675319574692) (lf 123709085573265) (lf 7852564533)) (node (lf 423372451980951566) (lf 139101174472861) (lf 53332555767837) (lf 9445881521099197104318)) (node (lf 127005875314855) (lf 46734412161093) (lf 53332622835744) (lf 3195197))))) (node (node (node (node (node (lf 155653) (lf 3244351) (lf 155653) (lf 155653)) (lf 819750800968704134) (lf 55530236715013) (lf 123709890896033)) (node (node (lf 112710479093893) (lf 98966515908636) (lf 112710479093893) (lf 112710479093893)) (lf 4058562945784431820814) (lf 745551) (lf 128108474212521)) (node (node (lf 14429905047) (lf 138552693194836) (lf 14429905047) (lf 14429905047)) (lf 34638307581975) (lf 1008921229322191048) (lf 16443547861)) (node (lf 4362346513) (lf 7084401006900703232156) (lf 51132995575837) (lf 141304358772929))) (node (node (node (lf 13221568645) (lf 3293515) (lf 13221568645) (lf 13221568645)) (lf 128104447402149) (lf 954875284611965060) (lf 55531981545509)) (node (node (lf 44533509398543) (lf 117659019165736) (lf 44533509398543) (lf 44533509398543)) (lf 26941055115281) (lf 14027432133) (lf 1957999)) (node (node (lf 102814874558611) (lf 139653278580836) (lf 102814874558611) (lf 102814874558611)) (lf 4094124059) (lf 1098999269653364932) (lf 13946306041455445753914)) (node (lf 15101075617) (lf 8523341883) (lf 123709890863261) (lf 3211529))) (node (node (node (lf 10134610055) (lf 3309923) (lf 10134610055) (lf 10134610055)) (lf 1532077) (lf 113812943986823) (lf 61029942616135)) (node (node (lf 1543675923) (lf 105565330604086) (lf 1543675923) (lf 1543675923)) (lf 3557187603) (lf 7449731143) (lf 1007667)) (node (lf 51131384569869) (lf 33539064504349) (lf 1108003719927611542) (lf 4612235521360850026556)) (node (lf 125905692598437) (lf 1581121) (lf 6510338127) (lf 3244321))) (node (node (node (lf 13490004103) (lf 3342715) (lf 13490004103) (lf 13490004103)) (lf 11611185293) (lf 468414498119122952) (lf 9076843046387410583718)) (node (node (lf 46732801187861) (lf 1572928) (lf 46732801187861) (lf 46732801187861)) (lf 33538661720085) (lf 1712209) (lf 1859763)) (node (lf 6375858209) (lf 106115557187765) (lf 16846119067) (lf 69826438225983)) (node (lf 56628540153895) (lf 106115557105825) (lf 1008928926708973774) (lf 3260715)))) (node (node (node (node (lf 1204357) (lf 3260741) (lf 1204357) (lf 1204357)) (lf 1384489) (lf 11953940561512800755716) (lf 1153045214564941984)) (node (node (lf 918828892453707908) (lf 116558702215196) (lf 918828892453707908) (lf 918828892453707908)) (lf 16040468655) (lf 1794255) (lf 128108407095464)) (node (node (lf 10805764233) (lf 126458199326806) (lf 10805764233) (lf 10805764233)) (lf 34088551759894) (lf 14698586323) (lf 17114783959)) (node (lf 53328528777233) (lf 1564735) (lf 105181121531399715726917660) (lf 141304291655872))) (node (node (node (lf 882795696314450053) (lf 3293521) (lf 882795696314450053) (lf 882795696314450053)) (lf 128104984289445) (lf 47834058006599) (lf 4280131071041755430948)) (node (node (lf 44533509529617) (lf 1376296) (lf 44533509529617) (lf 44533509529617)) (lf 11215908654132681342992) (lf 14832738501) (lf 1648378493358686254)) (node (node (lf 119859250954395) (lf 2064508) (lf 119859250954395) (lf 119859250954395)) (lf 8254906427) (lf 1098999269653364932) (lf 17114816731)) (node (lf 29140078370853) (lf 8523341871) (lf 139103053717661) (lf 3244301))) (node (node (node (lf 13355901063) (lf 3309933) (lf 13355901063) (lf 13355901063)) (lf 3288703013) (lf 127008023109831) (lf 56631493189671)) (node (node (lf 3422740499) (lf 123157516910646) (lf 3422740499) (lf 3422740499)) (lf 11289668611578937106450) (lf 4058707078566841466894) (lf 2056437)) (node (lf 846764701413228684) (lf 35738221977629) (lf 6376104027) (lf 141304224653533)) (node (lf 99517413499013) (lf 35738221944865) (lf 8523604059) (lf 3227941))) (node (node (node (lf 11342520453) (lf 100065222246416) (lf 11342520453) (lf 11342520453)) (lf 15906218125) (lf 110514274869385) (lf 7047274597)) (node (node (lf 1237015) (lf 117661166649416) (lf 1237015) (lf 1237015)) (lf 522446697188851732) (lf 53331750395921) (lf 958565)) (node (lf 4228046863) (lf 139100906021045) (lf 68725987057755) (lf 69826371108926)) (node (lf 10846928735012546469894) (lf 869299194305052832) (lf 53332690051153) (lf 3211569)))) (node (node (node (node (lf 1409359877) (lf 3211591) (lf 1409359877) (lf 1409359877)) (lf 26940786663433) (lf 112713432342661) (lf 1859683)) (node (node (lf 3154239495) (lf 126454307012636) (lf 3154239495) (lf 3154239495)) (lf 12819226767) (lf 6241787981) (lf 1639378441399468108)) (node (node (lf 1228936) (lf 125359358771296) (lf 1228936) (lf 1228936)) (lf 1107989974220161190) (lf 14698569875) (lf 16577650871)) (node (lf 10805813393) (lf 35738356211759) (lf 123709890977949) (lf 3195139))) (node (node (node (lf 4764852231) (lf 3244381) (lf 4764852231) (lf 4764852231)) (lf 1044928033423917192) (lf 56629748359175) (lf 130307497435301)) (node (node (lf 2951695242168969035784) (lf 105565196386356) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 106114751766697) (lf 14832738445) (lf 131407143362735)) (node (lf 51129237069845) (lf 12685107355) (lf 6308945990) (lf 68727732019261)) (node (lf 55528088969221) (lf 106115691372719) (lf 1826911) (lf 3178773))) (node (node (node (lf 22541129293831) (lf 3285391) (lf 22541129293831) (lf 22541129293831)) (lf 7315234853) (lf 963883583378350214) (lf 468430992672604198)) (node (node (lf 14161207443) (lf 138550679928886) (lf 14161207443) (lf 14161207443)) (lf 12550856883) (lf 14027448463) (lf 2056439)) (node (lf 990895282853224588) (lf 68723839311901) (lf 8255135771) (lf 9445872513900345131228)) (node (lf 810742502202318980) (lf 35738289045536) (lf 8523604047) (lf 3162407))) (node (node (node (lf 13490069641) (lf 117657408552976) (lf 13490069641) (lf 13490069641)) (lf 4228259887) (lf 1044949476249747652) (lf 7047274537)) (node (node (lf 3691175943) (lf 1638472) (lf 3691175943) (lf 3691175943)) (lf 1098981675319574692) (lf 12396644407632502292496) (lf 8389566549)) (node (lf 279240770828025870) (lf 139101174472885) (lf 68725718605853) (lf 9445881521099734106334)) (node (lf 96218610196615) (lf 1153027620231053472) (lf 436900847076114464) (lf 3309875)))) (node (node (node (node (lf 4630814725) (lf 3162443) (lf 4630814725) (lf 4630814725)) (lf 468396903785332744) (lf 125908377247941) (lf 15436906723)) (node (node (lf 113261375774854) (lf 98967321215016) (lf 113261375774854) (lf 113261375774854)) (lf 35737416622121) (lf 5167947789) (lf 139104127590573)) (node (node (lf 3959660571) (lf 139653010145376) (lf 3959660571) (lf 3959660571)) (lf 9076653868811560468630) (lf 63777849122884) (lf 8389615675)) (node (lf 123705863938193) (lf 69823350956079) (lf 123709890928845) (lf 3293443))) (node (node (node (lf 9597689991) (lf 3318163) (lf 9597689991) (lf 9597689991)) (lf 483373) (lf 12027736546106405347334) (lf 9003056068993060733092)) (node (node (lf 7674638256168252850316) (lf 126455917625396) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 797232803100295312) (lf 5436465223) (lf 139654017433774)) (node (lf 51131384602653) (lf 1548349) (lf 122609976533143) (lf 563017031416119388)) (node (lf 10773348923201055662084) (lf 140200551833775) (lf 53332690001999) (lf 3326229))) (node (node (node (lf 9740061023700435124228) (lf 3187075) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 12685025453) (lf 44535120453701) (lf 131407143297191)) (node (node (lf 46731190509587) (lf 117660629778496) (lf 46731190509587) (lf 46731190509587)) (lf 1482805) (lf 16040845519) (lf 2056419)) (node (lf 2214780943) (lf 68723570745373) (lf 14832853147) (lf 9335178535360133824700)) (node (lf 30239724216359) (lf 141300197744829) (lf 140202833862871) (lf 3326247))) (node (node (node (lf 86321394720901) (lf 1179664) (lf 86321394720901) (lf 86321394720901)) (lf 3154436111) (lf 1044949476249747592) (lf 7047028777)) (node (node (lf 12282159251) (lf 123159530176596) (lf 12282159251) (lf 12282159251)) (lf 134153036538020) (lf 123709085556937) (lf 7852433461)) (node (lf 1318945) (lf 103915996946589) (lf 68725987057741) (lf 9445881518900173848766)) (node (lf 127004935774343) (lf 55530505183301) (lf 53332488618016) (lf 3244349))))) (node (node (node (node (node (lf 155655) (lf 3350935) (lf 155655) (lf 155655)) (lf 1035923583082487942) (lf 55531042086981) (lf 141302345474209)) (node (node (lf 112711552966797) (lf 100066027552796) (lf 112711552966797) (lf 112711552966797)) (lf 11879702695) (lf 181425459019852) (lf 128108541542600)) (node (node (lf 118209782145171) (lf 139652204838996) (lf 118209782145171) (lf 118209782145171)) (lf 34088551858214) (lf 941365585509941392) (lf 16443547829)) (node (lf 6509830161) (lf 9298023808194401697964) (lf 68725718556701) (lf 141304224555201))) (node (node (node (lf 11074117765) (lf 3342667) (lf 11074117765) (lf 11074117765)) (lf 97318121824393) (lf 1026932878649892996) (lf 59930430971973)) (node (node (lf 18143082815497) (lf 123156577386536) (lf 18143082815497) (lf 18143082815497)) (lf 35737416605713) (lf 14832771277) (lf 69826438291535)) (node (node (lf 120407060603027) (lf 1884262) (lf 120407060603027) (lf 120407060603027)) (lf 8254890043) (lf 120960574963908) (lf 17114833147)) (node (lf 123708011454609) (lf 4228309039) (lf 139103322218653) (lf 3227913))) (node (node (node (lf 11208351879) (lf 3342691) (lf 11208351879) (lf 11208351879)) (lf 1532079) (lf 127008023060679) (lf 57731273252903)) (node (node (lf 1812111379) (lf 109963377180726) (lf 1812111379) (lf 1812111379)) (lf 3959873587) (lf 5302181903) (lf 811059)) (node (lf 3394471143134332141580) (lf 68723570860085) (lf 1108007568553853078) (lf 563013732344234044)) (node (lf 99517145063557) (lf 35738356260913) (lf 8523620447) (lf 3326241))) (node (node (node (lf 110512261111943) (lf 85771570872336) (lf 110512261111943) (lf 110512261111943)) (lf 15906218149) (lf 468418346611163144) (lf 9076870068535266164902)) (node (node (lf 46732801122309) (lf 138551351017536) (lf 46732801122309) (lf 46732801122309)) (lf 270245118056103956) (lf 53331750412361) (lf 1728691)) (node (lf 1812127759) (lf 106115557187741) (lf 9224371956933029675162) (lf 69827176546398)) (node (lf 56627600613383) (lf 141300197728433) (lf 1144037465621479630) (lf 3309867)))) (node (node (node (node (lf 1204359) (lf 3293509) (lf 1204359) (lf 1204359)) (lf 26940786663461) (lf 11953940565911115702276) (lf 9445746397716005126304)) (node (node (lf 1171471) (lf 117658213859356) (lf 1171471) (lf 1171471)) (lf 12819226791) (lf 14631420108) (lf 1941613)) (node (node (lf 10738647176) (lf 1753174) (lf 10738647176) (lf 10738647176)) (lf 100617327796375) (lf 14295916691) (lf 17114783927)) (node (lf 53330676293661) (lf 35738356244535) (lf 105181121517887267174711324) (lf 141304157438144))) (node (node (node (lf 1105927) (lf 3342673) (lf 1105927) (lf 1105927)) (lf 128104447385737) (lf 56630151028807) (lf 4280113054993776934948)) (node (node (lf 2951623176328392572936) (lf 138549740404776) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 106114751783081) (lf 15906480325) (lf 1648386740299874350)) (node (node (lf 119859250946194) (lf 2080894) (lf 119859250946194) (lf 119859250946194)) (lf 8254873627) (lf 134155184283844) (lf 17114816699)) (node (lf 55528357437477) (lf 96114251527134608856891438) (lf 139103053652125) (lf 3244303))) (node (node (node (lf 13356032135) (lf 3342701) (lf 13356032135) (lf 13356032135)) (lf 4094042157) (lf 118211393151111) (lf 61029808136231)) (node (node (lf 225194276496244755) (lf 125356540198966) (lf 225194276496244755) (lf 225194276496244755)) (lf 12282405043) (lf 14027448519) (lf 2007267)) (node (lf 990879889489084556) (lf 68723839311925) (lf 8255152219) (lf 141304224653501)) (node (lf 125906229502117) (lf 292768064666468384) (lf 69825364418639) (lf 3260709))) (node (node (node (lf 13490004101) (lf 105562780467216) (lf 13490004101) (lf 13490004101)) (lf 8707709976289488437388) (lf 114912455614601) (lf 57731273498697)) (node (node (lf 3691175955) (lf 123158724870216) (lf 3691175955) (lf 3691175955)) (lf 522450545680875540) (lf 53331750363153) (lf 958549)) (node (lf 6375530511) (lf 139100906021021) (lf 53332555816989) (lf 141304358887615)) (node (lf 10847144907794660253702) (lf 1153027620231151792) (lf 53332690051105) (lf 3244337)))) (node (node (node (node (lf 4630585349) (lf 3227975) (lf 4630585349) (lf 4630585349)) (lf 26940786647049) (lf 125908377215173) (lf 6913040483)) (node (node (lf 9961593105863934074886) (lf 1277980) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 16040583343) (lf 7315529805) (lf 1639370194458083372)) (node (node (lf 10738647176) (lf 126458870415456) (lf 10738647176) (lf 10738647176)) (lf 1107989974220161174) (lf 981902380739747986) (lf 2056315)) (node (lf 12953329821) (lf 4362592311) (lf 139103053766869) (lf 3227907))) (node (node (node (lf 2617434119) (lf 3277149) (lf 2617434119) (lf 2617434119)) (lf 1044931881915957384) (lf 56630687948871) (lf 9003074085041039229124)) (node (node (lf 6493974569610265067656) (lf 109963242962996) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 97318390276241) (lf 15906480269) (lf 140203773255855)) (node (lf 51131384569883) (lf 16845873339) (lf 6308945942) (lf 68727731888189)) (node (lf 29140078338053) (lf 140200686117047) (lf 53332690034775) (lf 3227925))) (node (node (node (lf 40134925950983) (lf 3309935) (lf 40134925950983) (lf 40134925950983)) (lf 7315365933) (lf 1035941177416278150) (lf 495453140528185382)) (node (node (lf 14161240211) (lf 139650191573046) (lf 14161240211) (lf 14161240211)) (lf 12282388627) (lf 14966972615) (lf 2023651)) (node (lf 2214813719) (lf 33538661785629) (lf 549490837760466970) (lf 9445872513900345131196)) (node (lf 1026915284316102788) (lf 35738154827808) (lf 123710025195735) (lf 3211559))) (node (node (node (lf 13490266249) (lf 123154966773776) (lf 13490266249) (lf 13490266249)) (lf 3288719375) (lf 936859236700815496) (lf 7047258185)) (node (node (lf 5838659591) (lf 138551887888456) (lf 5838659591) (lf 5838659591)) (lf 134153036538034) (lf 123709085573321) (lf 8389566517)) (node (lf 423372451980984342) (lf 106115557073053) (lf 53332555767885) (lf 9445881521099734106302)) (node (lf 127005338443943) (lf 1153027620096835744) (lf 53332622934048) (lf 3326259)))) (node (node (node (node (lf 2508919334607006007301) (lf 3195211) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 468400752277372936) (lf 117111747289221) (lf 1876069)) (node (node (lf 1187857) (lf 100066832859176) (lf 1187857) (lf 1187857)) (lf 26941189333009) (lf 7315628109) (lf 139104127393965)) (node (node (lf 6107144219) (lf 126459138850916) (lf 6107144219) (lf 6107144219)) (lf 1531963) (lf 63777849122836) (lf 8523833435)) (node (lf 123708011454621) (lf 8523358271) (lf 139103322218709) (lf 3326211))) (node (node (node (lf 10134560903) (lf 3162467) (lf 10134560903) (lf 10134560903)) (lf 483375) (lf 12027736550504854511622) (lf 9003074083391570215076)) (node (node (lf 7674638256168252850312) (lf 1474612) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1466419) (lf 6376005711) (lf 1007733)) (node (lf 33537050976269) (lf 35738222026805) (lf 1108007568553951430) (lf 563017031416119356)) (node (lf 10773348927599370608644) (lf 864796144299327662) (lf 69825498701911) (lf 3244315))) (node (node (node (lf 9740205138888510980100) (lf 3219847) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 11879686285) (lf 40136939708425) (lf 9076870068535266394310)) (node (node (lf 46732801122323) (lf 123158187999296) (lf 46732801122323) (lf 46732801122323)) (lf 33538661834789) (lf 14966972559) (lf 2056403)) (node (lf 4228128791) (lf 95507501207548606221221916) (lf 16846151899) (lf 9445872510601273245884)) (node (lf 25841275035655) (lf 106115691323553) (lf 140202833862863) (lf 3162411))) (node (node (node (lf 95117487743109) (lf 138548129792016) (lf 95117487743109) (lf 95117487743109)) (lf 7449468967) (lf 1044949476249731208) (lf 128108608659657)) (node (node (lf 14429642899) (lf 125358553464916) (lf 14429642899) (lf 14429642899)) (lf 1499191) (lf 114912724066449) (lf 16980549861)) (node (lf 2214830097) (lf 139100905971885) (lf 53332555702301) (lf 9408965512754617893054)) (node (lf 127005875364007) (lf 42336097181701) (lf 123710025212065) (lf 3277117))))) (node (node (node (node (node (lf 141838207991812) (lf 3178821) (lf 141838207991812) (lf 141838207991812)) (lf 1035927981128999046) (lf 55531042021381) (lf 1153045214564942032)) (node (node (lf 918828891648401540) (lf 105563585773596) (lf 918828891648401540) (lf 918828891648401540)) (lf 12819243183) (lf 1695949) (lf 128108541542568)) (node (node (lf 118209782145159) (lf 123159664394326) (lf 118209782145159) (lf 118209782145159)) (lf 34088551858198) (lf 1008921229322190992) (lf 16443416757)) (node (lf 6510092321) (lf 9298023808194401632412) (lf 68725718491165) (lf 141304291885280))) (node (node (node (lf 13221601413) (lf 3178833) (lf 13221601413) (lf 13221601413)) (lf 128104447402121) (lf 1026937276964839556) (lf 59930162274341)) (node (node (lf 26940249612297) (lf 125355600674856) (lf 26940249612297) (lf 26940249612297)) (lf 35737416572945) (lf 15906513101) (lf 69826438291503)) (node (node (lf 102265051635858) (lf 138553901154406) (lf 102265051635858) (lf 102265051635858)) (lf 4228341811) (lf 134155184283858) (lf 16980599003)) (node (lf 1008911880453062800) (lf 69823216672815) (lf 139103053717709) (lf 3293449))) (node (node (node (lf 13355835527) (lf 3178861) (lf 13355835527) (lf 13355835527)) (lf 12483674284) (lf 118210990497927) (lf 61029808365639)) (node (node (lf 3422724115) (lf 116560447045686) (lf 3422724115) (lf 3422724115)) (lf 3691405331) (lf 7449862223) (lf 67077994725426)) (node (lf 103914654638235) (lf 68723570860061) (lf 9076798001593970114710) (lf 141304224768189)) (node (lf 125906229469349) (lf 35738356260897) (lf 69825364451415) (lf 3178789))) (node (node (node (lf 9731907717) (lf 92368640737296) (lf 9731907717) (lf 9731907717)) (lf 12684992653) (lf 468418346611146760) (lf 9076870067985174806694)) (node (node (lf 10182836931262867980292) (lf 139650862661696) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 522450545680990244) (lf 53331750412305) (lf 9224480056518695862450)) (node (lf 4228079639) (lf 139101174472891) (lf 1810525) (lf 69827176546366)) (node (lf 56628540203047) (lf 141300197728417) (lf 1144036915530088654) (lf 3326251)))) (node (node (node (node (lf 9798992004) (lf 3342661) (lf 9798992004) (lf 9798992004)) (lf 22542605918217) (lf 117111747322053) (lf 1153045214564843680)) (node (node (lf 3154255887) (lf 123155772080156) (lf 3154255887) (lf 3154255887)) (lf 11745419407) (lf 1679437) (lf 68726792429645)) (node (node (lf 10738647176) (lf 138552827412566) (lf 10738647176) (lf 10738647176)) (lf 105015642742935) (lf 14698602707) (lf 16577781975)) (node (lf 53330676293649) (lf 4362592315) (lf 123709890978005) (lf 3162371))) (node (node (node (lf 1543577607) (lf 3178845) (lf 1543577607) (lf 1543577607)) (lf 792726454291169416) (lf 56630687899719) (lf 4280131071041755185188)) (node (node (lf 2951695233922430500872) (lf 139649252048936) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 97318524493969) (lf 13758931085) (lf 140203773452495)) (node (node (lf 1286173) (lf 139654889193596) (lf 1286173) (lf 1286173)) (lf 4501284810151336230938) (lf 1761367) (lf 2072701)) (node (lf 29139809902597) (lf 106115691405495) (lf 8265136760400524181660) (lf 3293455))) (node (node (node (lf 7305658333200028598407) (lf 3211631) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7315267629) (lf 127007486173319) (lf 495453140528414790)) (node (node (lf 10403111059) (lf 126456051843126) (lf 10403111059) (lf 10403111059)) (lf 12550840499) (lf 14966989007) (lf 2007251)) (node (lf 990895282853224602) (lf 35738221912093) (lf 6241869851) (lf 141304224522429)) (node (lf 125905692565637) (lf 35738289143856) (lf 6376054863) (lf 3309861))) (node (node (node (lf 110512261111941) (lf 109960827043856) (lf 110512261111941) (lf 110512261111941)) (lf 1433647) (lf 128106595147913) (lf 57731273498665)) (node (node (lf 5838659603) (lf 125357748158536) (lf 5838659603) (lf 5838659603)) (lf 134702859460773) (lf 12396644407632502292552) (lf 958517)) (node (lf 6375858199) (lf 106115557138605) (lf 68725718605909) (lf 141304358756543)) (node (lf 10847144912193109417990) (lf 1153027620231151776) (lf 53332555735073) (lf 3326257)))) (node (node (node (node (lf 2483200005) (lf 3293511) (lf 2483200005) (lf 2483200005)) (lf 468400752277372964) (lf 117111478853765) (lf 194620404039779)) (node (node (lf 113809185431687) (lf 138548935098396) (lf 113809185431687) (lf 113809185431687)) (lf 16040452239) (lf 6241755205) (lf 1639378441399271468)) (node (node (lf 1310856) (lf 1835104) (lf 1310856) (lf 1310856)) (lf 1107986125593821334) (lf 1744981) (lf 8523849851)) (node (lf 15100813469) (lf 69823350956087) (lf 121510733455517) (lf 3252619))) (node (node (node (lf 4764917767) (lf 3293533) (lf 4764917767) (lf 4764917767)) (lf 1044931881915941000) (lf 56630687883271) (lf 9003074085041039229092)) (node (node (lf 7674566190327676371080) (lf 123157382692916) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 106114751766673) (lf 8707854109071898083468) (lf 139654017630414)) (node (lf 33537319477269) (lf 12819325083) (lf 5839044630) (lf 68727329366109)) (node (lf 55528894341157) (lf 140200686117039) (lf 69825498701915) (lf 3277077))) (node (node (node (lf 40134925950981) (lf 3342703) (lf 40134925950981) (lf 40134925950981)) (lf 3984766962290204639244) (lf 1035945575865442438) (lf 131407277777095)) (node (node (lf 945853788618670227) (lf 109964048269376) (lf 945853788618670227) (lf 945853788618670227)) (lf 12550824083) (lf 16040714439) (lf 2023635)) (node (lf 4228128795) (lf 68723570810925) (lf 14967087323) (lf 9445872513900345000124)) (node (lf 1026919682631049348) (lf 106115691421873) (lf 140202833862875) (lf 3227943))) (node (node (node (lf 7379454313395251101828) (lf 125353990062096) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 7449485359) (lf 8560226109437932765320) (lf 7047258153)) (node (node (lf 5838921751) (lf 139651399532616) (lf 5838921751) (lf 5838921751)) (lf 134152566751396) (lf 114912858284177) (lf 7852564565)) (node (lf 423372451980984334) (lf 139101174472877) (lf 68725987057749) (lf 9445881521099733975230)) (node (lf 100616656707719) (lf 1613893) (lf 436900847076114464) (lf 3178813)))) (node (node (node (node (lf 9463472261) (lf 3244363) (lf 9463472261) (lf 9463472261)) (lf 468400752277356552) (lf 125907840311429) (lf 59930162520133)) (node (node (lf 9346855575561) (lf 105564391079976) (lf 9346855575561) (lf 9346855575561)) (lf 35737416622097) (lf 6241755149) (lf 130307430383788)) (node (node (lf 6107389979) (lf 1867876) (lf 6107389979) (lf 6107389979)) (lf 4228358203) (lf 63777379221524) (lf 8523833403)) (node (lf 12953329809) (lf 4228341815) (lf 123709890928797) (lf 3350935))) (node (node (node (lf 11208302727) (lf 3195235) (lf 11208302727) (lf 11208302727)) (lf 163831125229612) (lf 118211393167559) (lf 9003074085041038983332)) (node (node (lf 7674638256168252833928) (lf 138550545711156) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3691421747) (lf 7449747535) (lf 958515)) (node (lf 51129237020685) (lf 35738222026781) (lf 999917328870719638) (lf 563017031415988284)) (node (lf 99517413531813) (lf 1144019871287689390) (lf 6510338135) (lf 3293467))) (node (node (node (lf 9731907719) (lf 3277179) (lf 9731907719) (lf 9731907719)) (lf 15906250925) (lf 44535120453641) (lf 9076870068535266394278)) (node (node (lf 29139004465157) (lf 125357211287616) (lf 29139004465157) (lf 29139004465157)) (lf 33538661834773) (lf 16040714383) (lf 2056371)) (node (lf 6375612439) (lf 95509714830349899919622172) (lf 14967070875) (lf 2089087)) (node (lf 56628003282983) (lf 141300197744817) (lf 140202699612375) (lf 3195179))) (node (node (node (lf 95118293082253) (lf 139647641436176) (lf 95118293082253) (lf 95118293082253)) (lf 4228243471) (lf 647245) (lf 128108608659625)) (node (node (lf 12282159239) (lf 126458065109076) (lf 12282159239) (lf 12282159239)) (lf 34638307680279) (lf 123709085556881) (lf 16980549845)) (node (lf 4362346525) (lf 139100905971869) (lf 68725987057693) (lf 141304359002337)) (node (lf 127005338427527) (lf 55531042054213) (lf 141302345490593) (lf 3309885))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x24c60bf839507a1 0x14ca499c42f0a65 0xc6249ac4350b76 0xbea188c3110db2) (w 0xdec178c2f10da2 0xb3418a43198396 0x24e60e282f0926f 0xea449dc7170ed1)) (q (w 0x984131814a927b 0xec41db8246927f 0x250e3c186109283 0x1d663ae86cb0eb1) (w 0x14f23aec37105e9 0xc224a2c70b0bc2 0x14e24a3c6530d8a 0x171449e4949885e))) (q (q (w 0x1dd4148831a9297 0xdb41c082470776 0x1b3431f494d8eb2 0x76c18246398c72) (w 0x1f840dd823f074e 0x1e543c887970f8e 0x197a31fc0070f1e 0xef24a7c6d90dc6)) (q (w 0x25463b987790e1a 0x254e36b86dd0ee5 0x5340a983330259 0x255e361830692ab) (w 0x1b3c29249598ed2 0x1b7429345258a5a 0xc1a296c6ff0ea6 0x257607b895b857e)))) (q (q (q (w 0x257e37f87250ea5 0x1cfa4b0c70b0a81 0x3dc29b49638e2e 0x14fc36b854492cb) (w 0x15162ec843f0a7f 0x193a4b3c4170a51 0x1e043ab49698c2a 0x217440e496b8e4a)) (q (w 0x25be392875692db 0x25c61b9870112d5 0x1d5a4b9c7830c15 0x25d63bf872506fa) (w 0x18d24bbc447009d 0x111433149798d06 0x25f6222854292f7 0xbaa4bfc7170ec9))) (q (q (w 0x1bb42904981857e 0x148a4c1c5790a43 0x1c5c3b34985881e 0x26263928754930f) (w 0x14fa4c5c7070a4d 0xe5c3b4498d888e 0x25be3bf896e931f 0xbd24c8c1bf048d)) (q (w 0xacc12349938db2 0x26063778980932b 0x9fe13f827b0609 0xf4a4cbc40f0a49) (w 0x1afc17249998716 0x1b0431642e585da 0x1f9441d882285db 0xbd235fc23f090a))))) (q (q (q (q (w 0x1314299499b85a2 0x267e223800e933b 0x1d5a4d0c1bf05e1 0x1e7c3f349a386e6) (w 0x142429347e7847e 0x269e3868314934b 0xfb24d4c1f70621 0x26ae1b981bf1282)) (q (w 0x1d5a4d6c6c50c59 0x91a4d7c37f0e02 0x1bfc29349b18e52 0x11ea4dac5ab1367) (w 0x17e24dbc4790946 0x96412349b98b66 0x103c2d485249377 0x26fe16a800e937b))) (q (q (w 0xc424e0c37f05e9 0xee412349c383e2 0x26e64dc8540938b 0x271e45b81a31165) (w 0x23724e4c6150c59 0x1d5a4e5c197032a 0x1a343ac49cd8bfe 0x2746376851e939f)) (q (w 0x43a4c6c5d51319 0x1c743b449d3832e 0x1b5c372831693ab 0x2766393856493af) (w 0x8fa4edc70d062d 0x7ec11a47e58fca 0x16944d749dd8d02 0x27864df831693bf)))) (q (q (q (w 0x25364a686d10ea5 0x278e28981250ac9 0x279615981bf046d 0xc5a4f3c195022d) (w 0x1c044e049e98e26 0x3ec00749c1859a 0x23544f6c0ff13d7 0x6541bc83f493df)) (q (w 0x15fc1ac873e93e3 0x1b9a4fac6f513e7 0x1cc08749f78ab2 0x27ee1cb830493f3) (w 0x25b6242896d109d 0xe741e949fd8d56 0x2806392877293ff 0x1f84501c8590f29))) (q (q (w 0x9943504a05800e 0x91a503c6350c76 0x207a504c36b06fa 0x280e24280071406) (w 0x207a505c2bf05cd 0x1b043154a0d90b2 0x28462de8532941f 0x18da509c6990c69)) (q (w 0xafc1824a158d32 0xdb41c08246942f 0x1e763cf879c9433 0x85a3cfc2d30dcd) (w 0xb4c1234a1b8362 0x287e38b873a943b 0x1472510c397142d 0x1bec2bc8a2381c6)))))) (q (q (q (q (q (w 0x237c1ff88d6944b 0x28a63968246944f 0xf52515c34d07a9 0x1e540034a2d8532) (w 0x1bcc39f47958f2e 0x22d41ff88b88f2f 0x28c61a68796945f 0x2312519c7e710ad)) (q (w 0x1cea51ac8cd07fe 0x287418a4a378932 0xb341794a3983fa 0x28f60fa82469477) (w 0x28ea502ca05047d 0x13b42fd4a3f839a 0xd3436182e89483 0xba2518c6f31462))) (q (q (w 0x1f8411f4a438de6 0x291636283048fc3 0x1212523c6c10c51 0xd8c123481f903e) (w 0xdec1b482469493 0xbd2525c88706d3 0x1ec0a94a4d84c2 0x294634d8636949f)) (q (w 0x146a529c6c30ed1 0x1e3c0034a558aea 0x15e42fa478f8f22 0x295e2d985f48f23) (w 0xc2a52cc3f70a35 0x1c943ba4a5b872a 0x297e2bc888494bb 0xa0435583911465)))) (q (q (q (w 0xc22530c7650ed2 0x159c2934a63857e 0x299e210863a94cb 0x1cfa534c07f0175) (w 0x16cc4b04a6b8d86 0x228c2de88ae94db 0x143416a86e69147 0x230c0fc889e94df)) (q (w 0x29ce03380b694e3 0x2f405a84a90a05 0x29d61ca8a168a07 0x146a53bc1810be9) (w 0x14242a04a79944e 0x29f614780b494f7 0xe12539c07b14e5 0x1d408b4a7f8666))) (q (q (w 0x2a0e15383d49503 0x2922542c359110d 0x9841c34a4986de 0x2a261fb8524950f) (w 0xf42545c5090a51 0xe743b44a8d82f6 0x1b143154a8f8ba2 0x1472549c2eb1523)) (q (w 0x2a5637a80e30b0a 0x14e254bc28f0135 0x292254cc42f0ba2 0x2a6e1f983ef0562) (w 0xfbc1fa82b71281 0x1b7c12c82f2953b 0x1afa54fc25f0eaa 0xefa08ec11b023a))))) (q (q (q (q (w 0x198a550c2410486 0x1ac41234aa38c32 0x2a9e2ec853c954b 0xfbc12d8365048d) (w 0x175429e4aa987e6 0x14442a14aab8a1e 0xbc2556c713020a 0x1dda557c3f504b2)) (q (w 0x2ac638983b50bb6 0x2ace1b28375048d 0x289c55ac6f70a3d 0x18543284ab791be) (w 0x1c5c2c2873e9573 0x13418b4abb8de6 0x135c35d4abd8096 0x1a9435386be957f))) (q (q (w 0x2b0e30c865e9583 0x452562c28d0409 0x2af45624ac7807e 0x40c2a18317062a) (w 0x45c01082f6958b 0x2b2e2e8893c9593 0xfcc1fa83b31565 0x2b3e27d8610959b)) (q (w 0x3fc1024ad18b42 0x2b4e1898315050a 0x47256ac06d022d 0x10a43334ad7811e) (w 0x159c2924ad98d46 0xbd41988a8695b7 0xa141f94a8785ee 0x1d5c36f82f495bb)))) (q (q (q (w 0x2b8628d856715bf 0x194a571c1fd0625 0x193a572c615085e 0x1ba44b14ae78d46) (w 0x194a575c56715d3 0xebc1234aed8852 0x1c341da831295df 0x2bce01082f095e3)) (q (w 0x2ac257ac6a30cb9 0x1ba428e4ab18f06 0x1241014af78b0a 0x23ca57cc28d061e) (w 0x14da57dc90d085e 0xa1c4dd4afd885e 0x2bfe02086629377 0xbd417d82cf1375))) (q (q (w 0x49c2b242fb87ea 0x2c0e2e885349603 0x1c2433386db0ee9 0x1b3437182f2960b) (w 0x2c263848662960f 0x2c2e36686e305ed 0x2a2a586c28b07e5 0xa2c3ba4b0f8e0e)) (q (w 0x2c4e4a083f31623 0x1a58ac4a70c21 0x175429f479d8f3a 0x2c662ed853e962f) (w 0xfba58dc05908cd 0xc4a58ec33b0716 0x247a56ec3b315ba 0x3dc4684b1f8cee))))))) (q (q (q (q (q (q (w 0xefe19883be9643 0xe1a4e2c3bb1389 0x74417b4b23848a 0xa441894b258e0a) (w 0x1c941dd8775164f 0xa3418b4b298e1a 0x2b8a595c2cd126e 0x1c4449b4ae38e22)) (q (w 0x2cbe2148532965b 0x2cc649b8b2b077d 0xbda599c44908f5 0x176c4b04a4d949a) (w 0x2c0048108966b 0x2ce6153887a966f 0x238259dc3531575 0xa141884b3d885e))) (q (q (w 0x2d064e28936967f 0x2a3a5a1c6150ca5 0x2cc417a4b458e2e 0x1c345a04b31859a) (w 0xed438689369683 0xb345948a08968f 0x14a420a81d49693 0x11405a4b4b85ee)) (q (w 0x16742934b4d807e 0xddc1b38246969f 0x2bd62148af496a3 0x2d4e12082450711) (w 0x2d565a8828b14b9 0xfca5abc6df0ee9 0x199a59fc3b3167e 0x8c2944b598d46)))) (q (q (q (w 0x18c6318875296b7 0x2d7629b842908e9 0x2d7e46983531109 0x2d8649383531125) (w 0x102c2428a0d1011 0x2d8e33d88f2941b 0x18f25b2c0f711a5 0xfba5b3c7530db6)) (q (w 0x1dea17dc37305f6 0x24823bcc7790da6 0x4223bdc8f507fe 0x7525b4c2cd05a2) (w 0x2a5a5b5c02504c6 0x1c044ba4045808a 0x277603289dc92eb 0x294250ac6fd1429))) (q (q (w 0x64c5394a518dfa 0x299e3818a6694e7 0x296a54bc66d15c9 0x1bf45b34ae581ee) (w 0x2a7e1be8a9e96cf 0x267251cc7111471 0x15fc53b499d8b9a 0x2d561f28b5496db)) (q (w 0x2b824a6c7251299 0x1e6c0034ae18e02 0x1e4e3c980068f37 0x8fa003c799000d) (w 0x1f7c11f47998fba 0x8fe3f1823e8fbb 0xb2a3efc7f10595 0x1fd416547e38fe6))))) (q (q (q (q (w 0x1fc640d84848597 0x12123f9c81d0909 0x208c24247f59042 0x121641284849037) (w 0x185a40ec8410c2d 0x20fc30b4821908a 0x209642186169047 0x1c8a30bc83d0c2d)) (q (w 0x218c391483d90be 0x1c8e4308722907f 0x20423e9c85b0fa5 0x216c3cc481190b6) (w 0x1fc642d87f08f33 0x1f2230bc85b0c2d 0x21743fc47c990ba 0x20c642e88308ff3))) (q (q (w 0x1e4a420c85d1091 0x21743ee479390ba 0x1fce42e87f28fbb 0x1e92411c85d1045) (w 0x21643da47a590b2 0x1f2e42c87ca8f6b 0x20223ebc8590fad 0x216440a480990b2)) (q (w 0x1f7e42c87de902b 0x1f3240ec8591039 0x214c40547cd90a6 0x1e42980069017) (w 0x1fd211fc853047d 0x20ec3d347f590a6 0x1ebe41d87ae8f4f 0x1efa3dcc83b0f71)))) (q (q (q (w 0x20ec40647bf9076 0x205e41d8816901b 0x20da415c83b1055 0x20ec3cd48379076) (w 0x206e41d881a8f37 0x1f423d8c8050f61 0x20143e047d1900a 0x1f6e40287da8f83)) (q (w 0x1eea3d4c8050f51 0x201440047bb900a 0x1f1640287c49003 0xb2a3f7c8050fdd) (w 0x1c0454f42cb900a 0x20ee51c8310900b 0x2b121ebc3d716a9 0x1c344a648438e26))) (q (q (w 0x21260d88a92908b 0x214e3a2868d0c79 0x149429485670dc2 0xe544ae48598e06) (w 0x21760d8862e90b7 0x217e0d889ad05cd 0x1434430c417001d 0x1bfc2ce85270a4a)) (q (w 0xd2c1a6889690c7 0x28e601081d4929b 0x217a549c2f7149a 0xd2c1ea485f8df2) (w 0x2b1607b8306953f 0x1c443314b55872a 0x12325b8c1f916df 0x2dd62eb8b738bba)))))) (q (q (q (q (q (w 0x1a7c5bbc2690ead 0x2dee25686dd16f3 0x14b437f85270a4a 0x9640eb4b7d8b3a) (w 0x7ec34089dd0466 0x2dfe1d4895c93bb 0x1cb4526838705e9 0xafc17443878dbe)) (q (w 0x2e0e4e289a69703 0x269a5c2c39d07a1 0xd2c5c24b8781fe 0x93c24c86be9713) (w 0x22ea5c5c62b0c5a 0xef25c6c8b5085e 0x1c945008777052a 0x173c2e4881a971f))) (q (q (w 0x248c1ff88f69723 0xe741ca88d49727 0x2e5e07f800e972b 0xb345ccc1c505ed) (w 0x19d44624b9b8e02 0x1b2c1c34b9d919a 0x2e7e3358924870f 0x2e861a683531105)) (q (w 0x24825bccb790ea5 0x3a5d1c6e90dd6 0x2e9e4c58ba58a1a 0x22e25d4c3951189) (w 0x2de25d5c6eb0dde 0x5e25d6c523095a 0x5e4048817515ae 0x2b5e1a9893082eb)))) (q (q (q (w 0x2ebe0d886f905cd 0x2d441eb83b707e5 0xac415b8aee87af 0xfca577c3f507de) (w 0x2d441588bb18766 0xfdc2954bb395de 0xf5e1eb83ee976b 0x2ede14382930169)) (q (w 0x2ee61788b6b02a5 0x1bc431586c10e75 0x2ef637b851a9777 0x12c45dfc2650d3d) (w 0x2f0e2d985469783 0x1d643ab825f1361 0x1e5c3618a429363 0x77c0f28a048f2f))) (q (q (w 0x2f1639287769487 0xbd217dc70105f5 0xac41234bc7859e 0x17142fa4bc9856e) (w 0x2f361c583ea9797 0x27525e7c3a9060d 0x1b742a14bd18b6e 0x2f560f18ab897a7)) (q (w 0xc1a5ebc5b90be9 0x187c3634bd9858e 0x2f762b48bd697b7 0x17d25efc5690a35) (w 0x7bc10b4be18b6e 0x2f963858bc497c7 0x1a7a4e7c567139d 0x8fc3fe4be78962))))) (q (q (q (q (w 0x2f862b68be0847f 0xf4a5f4c25903a9 0xd3c1ea4beb872a 0x2fbe2d9876897db) (w 0x1daa5f8c1e30ca5 0x1d5a5f9c3a90b8a 0x10fc4a24bf58962 0x26162d3898497ef)) (q (w 0xc225fcc6c30609 0x1e045e24bfb83c2 0x2ffe2b3851c97fb 0x1714600c3a30ed1) (w 0x170c2424c038e3e 0xfac1da8786980b 0x170c2fc4c0787ea 0x12bc01384249813))) (q (q (w 0x303616286c69817 0x1cfa607c39907a5 0x304e1a38c118e36 0x259a60ac70b0ef9) (w 0x9dc3b34c178e0e 0x9dc3b54c1984e6 0x1e044c44c1b84e6 0x1fc44238696983b)) (q (w 0x30861278495183f 0x307a611cb930a35 0x2fe460c4c25849e 0x1fa25fcc27304e2) (w 0x30a61558c278f32 0x209a615c0190c5d 0x30be2788c2d8fe2 0x30c638784450a79)))) (q (q (q (w 0x203a619c24f0d2d 0x30d600c84090f3a 0x194a61bc2cd05e9 0x9c41854c398d8a) (w 0x9cc1824c3b84e6 0x30fe30a86c6987b 0x146a620c24d0e89 0xd046084c43880a)) (q (w 0x311e01b8652988b 0x312613b82711571 0x312e37586150c55 0x1304626c4c70c9d) (w 0xdcc1b88896989f 0x1c041b98c3698a3 0x311e01a8c4698a7 0x18a262ac38b0609))) (q (q (w 0x4840bb4c578c2a 0x30ae0d98c2a98b3 0x316e3808a0905f1 0x28ea62ec4e5103d) (w 0x18ba62fc70106e6 0x1d5a630c497093a 0x2132631c2f90dbe 0x319e6198c658fce)) (q (w 0xe44634c71f0ed1 0x31b63c088e298d7 0x31c64958c6f925a 0x318a639c49d0c51) (w 0x111432e4c638e02 0x31de30a8c4698eb 0x1cf263cc6910c5d 0xf4263dc691049a)))))))) (q (q (q (q (q (q (q (w 0x18843634c7d8722 0x291c39e46218e62 0x31fe014800e948f 0x32061a0838f07a1) (w 0x5ca62cc27518b1 0x31ea641c27304ea 0x86a63dc691141e 0x93c6204c85802e)) (q (w 0x321e3c687769883 0x24ea644c50912f9 0x1c4c49b4c8b8b8a 0x323e1c58768991b) (w 0x1502648c1a90c5d 0x124428d4c938dca 0x325e38f8766992b 0x16c264cc5b90909))) (q (q (w 0xc6a64dc5290956 0x212c34a4c9d83b2 0x215c3554c9f9036 0x328e2b38bca9943) (w 0x1cfa652c5770be9 0xd0463e4ca78e32 0xa6c15087e498fb 0x32ae1cd83d29953)) (q (w 0x1c1c1688a4d1695 0x41c2a14b4b982e 0x86a656c713088e 0x31ac35f4caf83b2) (w 0x32ce09885549963 0x263a65ac7290eb5 0x1aaa65bc3070d86 0x130c3294cb990aa)))) (q (q (q (w 0x78c30a866f17aa 0x32ee127862a97ab 0x14fa618c5091861 0x111423d4cbd8852) (w 0x14a42558424997f 0x330e0058cc18a4e 0x1232662c57f0be9 0x331e29385290956)) (q (w 0x206a576caed0a8d 0x1daa2dbc5c10b6e 0x159c2fa4cc98d46 0x333626b877c9997) (w 0xbda275c4eb0bf5 0x6641fa4ccf8dbe 0x151c370866299a3 0x33562bb88d299a7))) (q (q (w 0x305a66bc43f0919 0xd441ea4cd98a12 0x26dc213847899b7 0x32de1cb8cb699bb) (w 0x198c32e82910405 0x11ec4db85068407 0x11ec01184728a0f 0x3386213847299bf)) (q (w 0x1ae2671c2650eb5 0x2f945008ce5852a 0x14fc075830a99cf 0x104c27e847499d3) (w 0x1444007406980d2 0x33b6040815299d7 0xbe2677c36905e9 0x134435d4cf185a2))))) (q (q (q (q (w 0x303e14f8c0e99e7 0x313267acc4907a5 0x1a3c314442d885a 0x1092626c6f107f6) (w 0x13946044cf7895a 0x313e62785f89813 0x224a21cc0390871 0x20344254cf995ae)) (q (w 0x6467dc6950816 0x33fe56b889099fb 0x33f628e825519f9 0xc12680c6f11885) (w 0x193a681c39303ce 0x313e62784bf0976 0x33d2682c1a905ed 0x7c41894cf58732))) (q (q (w 0x34262ef853c9a0f 0x1152685c34d0e79 0x343e32b8d0d89ae 0x12c26a853b08a5) (w 0x344e067812c9a23 0x22a68ac5bf0be9 0x22e05d80bd003e 0x183a68bc18d0f21)) (q (w 0x18c0074d1989ea 0x25041b78aae9a37 0x1e1417d4aaf8f06 0x17f62fe89cc9a3b) (w 0xf5a4e6c59d0a49 0x2ef21ebc3b50e1a 0x1bc45234d1f87fe 0x34860818110948f)))) (q (q (q (w 0x1e0c1da8b3f1551 0x349602084549a47 0x44a57fc03f15fd 0x1502693c317007e) (w 0x3ac29a4d298206 0x2db62e28b6c9a57 0x29721ebc78107ad 0x19c08b4d2d8f02)) (q (w 0x40c4eb85429a5f 0xdd45898ab29a63 0x34ce168800e9627 0x150469ac4d508a9) (w 0x34e62d987909a6f 0x14d269dc1e71571 0x3dc29a4d3d8b7e 0x35062e287909a7f))) (q (q (w 0x350e088803d022d 0xa408b83e705e1 0x2c2c31d4d458046 0x1e3c403840a9a8f) (w 0x352e52681d49a93 0x1fc05f4d4d85ee 0x3546261843a9a9f 0x17d26a9cd2b0219)) (q (w 0x1a6c3ad4d5582f6 0x356615b83ea9aaf 0xbd26adc5bf0be1 0xdd41f54d5d8e0e) (w 0x35862bb8ae89abf 0x17e26b1c05f010d 0x4326b2c1870b7e 0xa545934d6780ce)))))) (q (q (q (q (q (w 0x35a62848542964f 0x7f43588b5715e1 0x35b602482049ad7 0x28a2265c99d0995) (w 0x27143bc8777164e 0x35be4b888ac933b 0x2eca6b8c4150a45 0xdec51f41a5834a)) (q (w 0x2ece1ff8520947f 0x35ce2b585b50be9 0x35d61a88c4107a9 0x26ea6bbc54b0a39) (w 0x35e61fa83ef066e 0x31fa6bdc06b022d 0x35f617882f505a2 0x29da6bfc5bd1a2d))) (q (q (w 0x360e2bf8d818b7e 0x256a6c2c4170a49 0x36260758d87872a 0x1c2435784410cb9) (w 0x36360e382f09b17 0x25526c7c34d1261 0x1c3c63a4d918106 0xa9c0c189fe9b27)) (q (w 0x365e2ee87789b2b 0x3666071834b05d1 0x4a26cdc6ed057e 0x1c3c2a14d9d832a) (w 0x216620a88589b3f 0x36726d0c3790eb1 0x36760898117019e 0x36726d1c0750225)))) (q (q (q (w 0x1c3c4be4d9d80ea 0x1bf41bc875692fb 0x35e41784da58f02 0x369e319852a9af3) (w 0x1d6a6d4c4150a51 0x33826d5c6ff0b56 0xddc3aa4ce199be 0x36b634d86fd0e4a)) (q (w 0x1d6a5a7c6ff169d 0x7c0874daf8d32 0x13e43074db182a6 0x150426a85429b67) (w 0x36de0d181109b6b 0x14a26dcc0710219 0x149a6ddc5270956 0x112c4a24c9b9936))) (q (q (w 0x36fe0c385f49b7b 0x263a6e0c2a707a5 0x166c2924dc38e2e 0x14f402585409b8b) (w 0x3726256869e9b8f 0xf4a226c44d0a7d 0x150a6e5c395030e 0x33943bb4dcd8092)) (q (w 0x16f46e14ce58ee6 0xafc37a82e89b9f 0x374e03082349ba3 0x26126d4c7031b51) (w 0x375628489858dfe 0x371a6ebc5091369 0x1d626ecc6d30dba 0x68c3054b15962a))))) (q (q (q (q (w 0x13ec3044ddb8f0a 0x13ec20884749bbb 0x378620a85249bbf 0x3f4168851101ad) (w 0x15144c6848c9bc7 0x37962868526931b 0xa36118828d07e5 0x11362ec81010899)) (q (w 0x4042238ddf1319 0x9ac350498d80c6 0x379e2868da89bbf 0x27626f4c6190c75) (w 0x1e144d149d98baa 0x37ae1cb83ce9347 0x37b62eb872b0ac9 0x37be26784d10ef1))) (q (q (w 0x1d4a6f8c0eb060d 0x128c25385230dba 0x1b423a4df38dfe 0x37de0d1860e9beb) (w 0xafc6fcc397060d 0x37f613486a09bf7 0x29426ffc50f1b8d 0xd341734e0184b2)) (q (w 0x3816288897c9c07 0x18e2703c0751525 0x6341e84e098352 0x3836031810e9c17) (w 0x14f2707c023022d 0x122c2ab8e1188aa 0x2fda709cdbb0b62 0x6540a74bf78a12)))) (q (q (q (w 0x385e2bb851a9c2b 0x150270cc18707a1 0x7e41194e1b8a1e 0x387e07f8e0c9c3b) (w 0x442693c0ff1a4d 0x63c1ea4e21832e 0x389613e86ac9c47 0xc42713cc8f0621)) (q (w 0x1dfc4af4e29876a 0x7e418b4e2b8b3a 0x38be38382f69c5b 0x1d62718c0230225) (w 0x1046984e338662 0x1792698c713007e 0x1c4c53d4e358912 0x2e260bf8b889c6f))) (q (q (w 0xbda71cc5670eb5 0xbda71dc2cd0e0a 0x45271ec705038e 0x381c0894e3f80ea) (w 0x390619583ce9c0f 0x74a721c7d703dd 0x20ac3ec4e4584c6 0x71c71d4e4789e6)) (q (w 0x392e09183389c93 0x33aa726c34d07a1 0x1c3c29f854108a2 0x393e14586ba99d7) (w 0x39460e382cf05e5 0xc4a4cac2ad1329 0x1c2432e4e538e22 0x12742a584849cab))))))) (q (q (q (q (q (q (w 0x32263878c889caf 0x1afa3cfc7110f3d 0x74a72cc3a1074e 0xdfc4434e5b8052) (w 0x397e30c8b709cbb 0x32d61238a191969 0x398606e80e50f39 0x27662c8850f13b1)) (q (w 0x398e27a84fb0919 0x91a732c6711249 0x1d5c3a982690662 0x16a42cb848c9ccf) (w 0x1c2c2878d089cd3 0x27ce38b89f29a13 0x17e2735c3570e7d 0x2a8a736c4ed030a))) (q (q (w 0x2c7c3398925088a 0x14fa551c66916c6 0x19fc72f4e6f8206 0x3e45fd81ba9cbf) (w 0x1f943f0879b0f96 0x39ce12987449ce3 0xa5e14b84df0d71 0x39ce1ab8e7305cd)) (q (w 0x2acc58986df15b9 0x1c341da878307de 0x90412283849627 0xc2401c8536870b) (w 0x12ec21d4e7581f2 0x39e640d87229cef 0x26d273dc84f0d55 0x96c1174e7d8a1a)))) (q (q (q (w 0x2e663838b989cff 0xf42740ca4d1681 0x3a161a98e8382fe 0x39ba743c18d1989) (w 0x26644d34e898bb6 0x1df42d985349d17 0x2b0e0fe8ac29d1b 0x29da747c6ed0a39)) (q (w 0x171453b4e918af2 0x45274ac5791d27 0xcec4984d319a62 0x1c042ce89a49d2f) (w 0x3a6e37282f69d33 0x1d5274ec0f70611 0x294274fc5a10d3e 0xea44ac4ea1839a))) (q (q (w 0x3a8e2848da892b3 0x118263ac61918e9 0x1b742a34ea58932 0x68c1f94ea78efa) (w 0x1c5c2de87649d53 0x3ab634a873c9d57 0x262a757c0510435 0x2a02758c5090b3e)) (q (w 0x14345a54eb38346 0x1c141b18e509697 0x3ade22d85f09d6b 0x3ae632f84d708a5) (w 0x3fc75dc0610219 0x2dc675c8b709d7b 0x3ae60fd84490cc5 0xc4a75fc4a70c69))))) (q (q (q (q (w 0x10a472f4ec185a6 0x12d4135869e9d87 0x1d640a986fd1d8b 0x202c3fe4ec78eae) (w 0xfca3fec35f0816 0x133c3084ec9833e 0x3b3638e86c69d97 0x28422c6c4930b19)) (q (w 0x1c445614ecf8976 0x1c341da8d2c9587 0x3b4e12f869e9da3 0x2d0a76ac42908f1) (w 0xcec4e74b438cd6 0x381607e8e04939f 0x2c5276bc50912cd 0x32f43294b158b42))) (q (q (w 0x3b662848b4e997b 0x149476dc7031815 0x119a76ec52702a6 0x64c6dc4edf8932) (w 0x167c38185269dc3 0x4541f083109dc7 0x377e25a8dde87c3 0x26926d6c7811b59)) (q (w 0x19ac55c49a58e0e 0x31de3358c769dcb 0x35c251fc705147d 0x12946f94ee78e06) (w 0x268e38089a29be7 0x394270ac3711c29 0x1be442e4e518e0a 0xe1e392838690bb)))) (q (q (q (w 0x330a625c66b1895 0x16046804cc38e0e 0x303e0c18c0e9a03 0x26aa4f9c6f513e5) (w 0x244ee49ab8f02 0x3ba637d851e93bb 0x3252775c6f30a35 0x1c1c6774eed8dee)) (q (w 0x339e3858ce699df 0xa3256fc70115bd 0x1c446b5428d855a 0x6963c281a49ad7) (w 0x2122589c1951625 0x1bcc64a48498df2 0x31ee1258c7a992b 0x348a310c7370c41))) (q (q (w 0x1c344ce4737833a 0x321e3848c86933b 0x198633086d50cc9 0x330a332c2d11c79) (w 0x1944ee4cc38a1a 0x2e063778b8093bb 0x35aa691c4931dd9 0x160464a4d6b8776)) (q (w 0x31ee3788c7a992b 0x121271ec1b11301 0x18b2776c5690aea 0x3bbe30a81b10df2) (w 0x1d6463186dd1b4d 0x3bc61bf85ab0eae 0x1b741328dc90a55 0xdfc4d78c630eb2)))))) (q (q (q (q (q (w 0x3bba779c6ff0b56 0x273c42e4ef58cd6 0x3bde33a885f1a3e 0x1d64762cec502a5) (w 0x3bee37782e89df3 0xc7c0618c471409 0x85c17582e704e6 0x78c15f8a170612)) (q (w 0x85c12682e69dfb 0x3bf60f182bf1dfa 0xbaa77fcc49042d 0x86c15f8efd0026) (w 0x3c0641086c69dfb 0x10bc07882ff0f3a 0x14cc29a893b0862 0x1bcc1ff84011e07))) (q (q (w 0xbaa782c6f30a36 0x1dfc5004f078372 0x3c2e0f183089e13 0x3bb2786c5a5110d) (w 0x1bec68f851f1cc2 0xc7c19083049e1f 0x3c4e52286509e23 0x3a78ac27704e6)) (q (w 0x10bc3274f1780c2 0x1c9438686e69e33 0x3c763c08da09e37 0x1c8408f816b065d) (w 0x1840fb8232823f 0x3c8607e800e9e3f 0x159c2fd4f238202 0x1c2c28785469e4b)))) (q (q (q (w 0x3ca62b7851a9e4f 0xb1c1844f2b890a 0x28dc28d4f2d81e2 0x1ecc0734f2f8b02) (w 0x92c0de4f318f1e 0x3cd615184f29e67 0x38ba79bc0fd0221 0x45a6a5c7071a96)) (q (w 0x7d47094f398346 0xf8c59b822f1492 0x1c1c08b85270226 0xb3436c806b0012) (w 0x714178837106e6 0x384e5cc86e5182e 0x224a79dc4b30111 0x62c2fd4f3d952e))) (q (q (w 0x8ba79fc57f09da 0x16fc4a44f418522 0x17142df89109e87 0x17d42df890c9e8b) (w 0x247c33a88f29e8f 0x3d26276887a8ceb 0x17d27a5cdd3001d 0x3dc5814f4d9e8a)) (q (w 0x3d460f9822e9e9f 0x3d2a7a9c6651985 0x8a408b4f4b9c26 0x1d46614f5587c6) (w 0x3d540e382351e96 0x3d5622b85069e97 0x1844ca8f51048d 0xdbc1b182d1001e))))) (q (q (q (q (w 0x384c38382f105ee 0x91c0fa8f549ea3 0x330c07e8c9b0916 0xdcc1b1800f0a1a) (w 0x6fc0e38e130e0e 0x45c0cf89e70446 0x3d4411081130092 0x35f45878b689eab)) (q (w 0x44c0248f5505ea 0x3d567a887070442 0x262c2b38f47122d 0x44c0808d4302f6) (w 0xb44372800f00c2 0x3d5e3838e1305ea 0x1b5c2d987771e89 0x15fc4874f598dba))) (q (q (w 0x262c7ac8535111a 0x245c0808f470ace 0xf640bd837306e2 0x44c075811707ce) (w 0x3d547ab8f4b045a 0x3f47a34f599ea2 0x3d645d3800f0ace 0x8b408b811302f6)) (q (w 0x3d447aa8f571e96 0x2192709ce13122e 0x199a7a3c181030a 0x23ca7a5c709154a) (w 0x1b247164f5189da 0x3b2c3054f558da2 0x3c407c8f309d97 0x3d662eb848c9eaf)))) (q (q (q (w 0x14fa7adc3510e7d 0x14fa7aec049009a 0x2aaa7afc03d0082 0x1d92555c70f088a) (w 0x1d9a7b0c71d0b8e 0x206421d4f6392ae 0x13fc27c848c9ecb 0x3da634d87529ecf)) (q (w 0x3dae2fc84930be9 0x1afa7b6c5570bc5 0x7dc11a4f6f89ca 0x1a944924f7180c2) (w 0x1e6c3ec81ec9ee7 0x16343fa88349eeb 0x3dde1ce8e188b1b 0x31d27bcc5570bc9))) (q (q (w 0x2540bb4c758cfa 0x3df607a85349ef7 0x18640fc867f0cbd 0x3e0673084849eff) (w 0x3bbc31584990d2d 0x3e0e0d886f90c2a 0x2c012812d02a1 0x3e163c787a082a3)) (q (w 0x3e1e0dd879b0f9d 0x1e543f287bd18b1 0x1f5c0f54c598f36 0x17343b541eb8fc2) (w 0x14742a68e789f13 0x16f43b54e798d8e 0x280a7c5c6c7107a 0xe346544f8d8976))))))))) (q (q (q (q (q (q (q (q (w 0x19427c7c3d107aa 0x15027c8c3090d8a 0x3e4e2888713020a 0x8c27cac1b105d5) (w 0x18427cbc2350042 0x1a0432f4f998346 0x54a7cdc6e30db2 0x19827cec26b04d2)) (q (w 0x3d7c0874f9f947a 0x3d7c4bb4fa18202 0xc524bbc1011eba 0x3e8e37286d70206) (w 0x162271bc1031c6d 0x3e1a2c4c7f1105e 0x3e9617382e9002e 0x19c5e4807d0169))) (q (q (w 0x173421585329f4f 0x10c473088209f53 0x30c7984fab885e 0x16ec2da881e9f5b) (w 0x3ec613b86aa9f5f 0xc445c181f11439 0x3ece4e2877c943b 0x280a6ccc6fb1b31)) (q (w 0x1c447164fb587f2 0x3ede2bb8dbe9c5b 0x3ee636d86e30671 0x197a7ddc0e30a41) (w 0x1c447bf4fbd83b2 0x3f062bb851c9f7f 0x19727e1c04108a5 0x10ea7e2c65f009a)))) (q (q (q (w 0xc5a7e3c81f102a 0x19241824fc98206 0x3f360f183049f97 0x3c1638b85bd1e09) (w 0x3f327e7c1e30439 0x172c5604fcd857e 0x3f4e2bc85fa9fa3 0xc527eac3a90615)) (q (w 0x352a6b6c3131ada 0x1b479c4fd7982e 0x3f6e7598e129fb3 0x18d27b2c79d1ec9) (w 0x24f272dc6371cb6 0x3c429a4fdd8b66 0x3f863848d2c9fbf 0x44a7f1c17f13fd))) (q (q (w 0x40c08a4fe581fa 0xb3438082f69fcf 0x3fae07b85389fd3 0x43a65bc0f7196d) (w 0xb346a54fed8326 0x3fbe52983049a97 0x1afa7f8c9d70a81 0x3bc3ce4ff38726)) (q (w 0xc2a7fbc4851feb 0xaf45aa4ff98a62 0x94412a862a9ff7 0x3ffe08183109ffb) (w 0x1f9a800c02712a9 0xc4a801c33d0692 0x30e44fd50058da2 0x1e7440c4c3983c6))))) (q (q (q (q (w 0x40261ff8eeea00f 0x172805c1af043d 0x3e429b4f859f0a 0x15bc39d500d886e) (w 0x16cc7f7500f8e32 0x150c692810ea023 0x404e52182169a4b 0xe5c61c8ff91fdd)) (q (w 0x60c1ea4ff983c6 0x37360268dcca02b 0x115280bca330d59 0x1c5c39e5019809a) (w 0x40760d482e4a037 0x45280fc5bd0be1 0xfdc56d502180be 0x11e023845495b7))) (q (q (w 0x24ca811c5771a3d 0xb0417350258b7a 0x17043528764a04f 0x31de63b879aa053) (w 0x86a794c3ff1e51 0xa8410f502b8c9a 0x30b4279502d835a 0x6cc203862c985b)) (q (w 0x79421b8b42a05f 0x40c600b862c83cb 0x261a819c391192d 0xb1c3635035863e) (w 0x40e62808608a06f 0x40ee3f081e10f29 0x40f638c854b0e75 0x40fe38d83450e79)))) (q (q (q (w 0xcba820c3f713a1 0x15d42fd50438582 0x411e01c879ca08b 0x41260f687dd0fa9) (w 0xe461cd83910fc9 0x3cba65bc5d1196d 0x8c292504b8dd2 0x413e2618484a09b)) (q (w 0x36863c285a51b41 0x5bc828c15f07a1 0x41561ff885ea0a7 0x1afa82bc6c10ca1) (w 0x1ac0865059897e 0x41760f08f30a0b7 0x13aa82fc5bf1a7d 0xa0432844eb8af6))) (q (q (w 0xaf464e506184f2 0xb9a64ec2e7042e 0xf3c831ca17041a 0x139c35f5065857e) (w 0x138c23a5067981e 0x6c430a8efca0d3 0x41ae0ca81109dfb 0x18da836c18f1b81)) (q (w 0x3943ca506f8dfa 0xc401c821ca0e3 0xd3c1c850738876 0xdc7d6507587aa) (w 0x41e629a853320ef 0x39c83980c30a6d 0x121440f87bb102a 0x4c0d9821ea0f7)))))) (q (q (q (q (q (w 0xf4c09b83cea0fb 0x401e8038e76a0ff 0x2f12840c0f90f39 0xe447c450838efe) (w 0x42162058a0d101a 0x1f8c1938321079d 0x1014639851aa10f 0x2d0c26186ac98e7)) (q (w 0x30cc625820d1572 0x3126624884d10ae 0x3cae407840b1e55 0x2b02844c54d0d8d) (w 0x422e55c8217035a 0x14cc846c4c312fd 0x20d42c5508f8b9a 0x120c2c550918fea))) (q (q (w 0x425673b8532a127 0x329e376856f194d 0x17d425d8569103d 0x425e2fc85331ed6) (w 0x20642428f290875 0x426e348873ca133 0x42760f18f2d1405 0x221a72ec3731cb9)) (q (w 0x427e44c8885168e 0x86c10f827103dd 0x164c2d1848ca143 0x42963c183eea147) (w 0x86a853c4c10fe1 0x1e1456f50a98072 0x20bc2c550ab86e6 0x1d6c38a8764a15b)))) (q (q (q (w 0x42c638d8eaca15f 0x15bc3f886bf108e 0x42d638d873ca167 0x6f410e823903dd) (w 0x428285bd0a11e66 0x130c24290b98fb6 0x1e0c46550bb8c9a 0x1fc485990aca17b)) (q (w 0x42c61a090b0a17f 0xe3c1e8832302e5 0x430614d8ca9012a 0x42da861c7230d8d) (w 0x1e4c3cd87d50f9e 0x3f3c799821aa18b 0x1e6c7b287cf03c6 0x234c4b888d4a18f))) (q (q (w 0x6741da90a4a193 0x2334489892306e2 0x3ccc10e50a59122 0x11746a450cb8436) (w 0x1c3449450cd802a 0xf4a867c3170e22 0x31ac83acca920ea 0x434e1a582e4a1a3)) (q (w 0x93411fc23f06bd 0x435e326876aa1ab 0x1afa86cc64d2141 0x1afa86dc97f0986) (w 0x1e6c3f150dd886a 0x1c5c79784848fc7 0x428286fc5c70b9a 0x1f7426387d50c9e))))) (q (q (q (q (w 0x86c10f82710d7e 0xd240db82e4a1c3 0x1dac2a6904ea1c7 0x1e6c827c3910ed2) (w 0x24ec14090daa1cb 0x8e41af50db92fe 0x2dac678800ea1cf 0x36c4087815300c6)) (q (w 0x23940cb87011cba 0x33c646e88d7110e 0x15c42b78a8f1166 0x159c29a80eb0a9a) (w 0xe42874c3ff0c3a 0x4ec02e83cf205a 0x1ea465490d10312 0x43ae63584851036))) (q (q (w 0x3e2284dc3512135 0x230c38889370716 0x14cc21a88e10986 0x6b465d8216a1db) (w 0x1c7c18183a70fca 0x43b43b28f890d82 0x1e6c3ce84850986 0xdc07586ed01de)) (q (w 0x42b265dc4070a66 0x85a856c7f121d6 0x32a40f790eb835a 0x413e63587d9209e) (w 0x42b4261839d1f11 0xdc24b8cbb215b 0xffc20385350a66 0x32c61f843a9977)))) (q (q (q (w 0x121440f879d102a 0xdc4bf87170986 0x32ec85688b2a1db 0x147424b90e921da) (w 0x101c29a8533006e 0x32ee376851f07fe 0x1e6c3ce8c49210d 0x421e30a86c70196)) (q (w 0x9e4856c361079d 0x85c0f7823d0472 0x188c850805d054e 0x1b1c3fc87db0f52) (w 0x10ec06588131032 0x421e01b90871eca 0x42b2874c4970a66 0xb146548217035a))) (q (q (w 0x18540f186c705fe 0x3c43cd8f650ffe 0x159c0758cf121d2 0xbfe30e8533006e) (w 0x65c7658ad10919 0x22fc46088830efe 0x15bc17f88b7145e 0x120c2a4854d0ae2)) (q (w 0x18742b385350dda 0x2ae217fc3ff080e 0x30943568c4b041a 0x147424b8ff6984b) (w 0x1bb428f8407006e 0x42b64ba8b4099e3 0x43a647288c311ce 0x24b44ba8b4111a1))))))) (q (q (q (q (q (q (w 0x4d465483cca1db 0x162c0bf81770236 0x1e6c3c7838b105e 0x234c38480ef126e) (w 0x43a48768927125e 0xdc24b856701d6 0xbfc20385350a66 0x33c421a84c51a7e)) (q (w 0x1bb428e851f05fe 0xbfe29985351976 0x246c678c2cd1d01 0x3a0469f88ca9d03) (w 0x3ac17f89190e02 0xbfe45e8cbb0a6a 0x225265dc37b1771 0x245c29a80eb1c42))) (q (q (w 0x245a17fc2ff15ee 0x3a0629a80eb1b6e 0xbfa5dcc3711771 0x191c36342ff9d02) (w 0x120c2a68f610876 0x42dc0c4805c9d03 0x28342c5843521a2 0x1f443d488331d02)) (q (w 0x203440487d31022 0x102c0658807101e 0x14cc01b84971a92 0x1f1c3eb90b68313) (w 0x3522408c7f1103e 0x3c485b483381de 0x12143e887db0f3a 0x10ac22e842f21db)))) (q (q (q (w 0x10bc78190b6a1df 0x1f4438b8a0d08ba 0x3f1a781c4850fb6 0x100400a801b2056) (w 0x15bc4bf84c31e06 0x1b1c18090caa1e3 0x1e6c41087cf21e7 0x270446180f10f3a)) (q (w 0x22cc2a68571110e 0x10ac22e842f21da 0xdc24b88e51066 0x1f1c3ed90b6a1db) (w 0x62287ac6171042 0xdc24b8d4901e2 0x2a3c2a690ef0a66 0x43b42998037092e))) (q (q (w 0x62629985350dda 0xe2c38890d711c1 0x7641668311062e 0x43be6648660a1db) (w 0xc0c0f188e10cfa 0x237c46b90ed1186 0x14cc21480eb1166 0x3a0486e50f783b2)) (q (w 0x1f543f087df03de 0x35443b547df8fba 0x205c3ef83971ff2 0x43dc63582a11952) (w 0x6c10f821b04e2 0x6240018401002a 0x14cc01b84970dda 0x125c37690f10a6a))))) (q (q (q (q (w 0x62629a8533006e 0x1f7e01b84971065 0x43d4363854d1021 0x43ca408d0c50196) (w 0x354641087cf0a9a 0x3c43ce879b090a 0x10ac22e842f1022 0x3a0601b84970fbe)) (q (w 0x22cc46e80f721d1 0x276c46850dd81d6 0x153436382bd125a 0x4741c78176a1e3) (w 0x1ec42c5809502fe 0x1fc424286bf105e 0x192c85c8820823b 0x46c0bb50b98436))) (q (q (w 0x1f742c5817f071e 0x10d485087d51062 0x42e4878811d098a 0x764138803701d6) (w 0x87c15082a70436 0x1b1c40b8824823b 0x20c6241854d0876 0x6c86e8d3f0239)) (q (w 0x14d43768e81002a 0x62429984970ace 0x33c63828cf0823b 0x22cc46f88e71186) (w 0x1afc1a090be9d03 0xd0485a50bf8ade 0x210485887dca1bb 0x42fc21a90a10faa)))) (q (q (q (w 0x87c10d82710542 0x210624b80150036 0x10ac22e842f1021 0x1bb474088410fbe) (w 0x1f7e01b849701d6 0x78c6a4801b0435 0x280a420d0cd085e 0x1f7a858c4010856)) (q (w 0x62408e8af71a7e 0x14cc376851d0a3e 0x432a08ec2ff0a6a 0x203c36387d10c96) (w 0x283420580cb0a9a 0x62601b84971a92 0xdcc5248b3f11a5 0x1e1449547df87ea))) (q (q (w 0x22f448b81a30fbe 0x1f7e00d821f0532 0x14d407586ed0312 0x6262998435085e) (w 0x153436386471ec1 0x548668a0d0196 0x1bb421784350312 0x14d42998037092e)) (q (w 0x1f4c3e890b68313 0x1f7c2058807101e 0x100421588108fbf 0x125c07586ed0fbe) (w 0x3bc86647df806e 0x125c0c487df21e3 0x62629a8533006e 0x20c47e384c31f11)))))) (q (q (q (q (q (w 0x6c10d83030602 0x3c442090cd1a92 0x35423efc497006e 0x1004858879d0f36) (w 0xdc0788841219a 0x6243ef8831892e 0x62629a85330dda 0x246c49786d31345)) (q (w 0x43241668b47062e 0x230471488b08fbf 0x3bc3c747df8fbe 0x86c00d8f330f8e) (w 0x7648788037043a 0x125c2b380eb0fbe 0x1e141fa47df806e 0x34fc3ef4d5186e6))) (q (q (w 0x62629a85330312 0x100400d902b0875 0x130c40f8f03102a 0x14cc01b86ed12fe) (w 0x42f446a47df8a6a 0xdc43828d79186e 0x427c85289cb1c2a 0x1cdc4414f038786)) (q (w 0x3c0c45b88c11162 0x19f430c8b088e6f 0x1f7c69f87369613 0x14d424b856701d6) (w 0x1cda3efc1890ade 0x283407884c312fe 0x1f7c00a845d219a 0x4740c48af70ade)))) (q (q (q (w 0x147c24b856701d6 0x14cc01b86ed0a3a 0x439208ec2ff0a6a 0x270446141898f3a) (w 0x3e2217fc8e5110e 0x12ec26185f90792 0xf26635829b0d7e 0x1cde21a81df0d7d)) (q (w 0x3e241cd8e430fc1 0x87439b8fc70986 0xbfc635902d0792 0x1f940d6821a8fbf) (w 0x3e241d383a10606 0x1e743cd8eed0986 0x14cc01b87df01e2 0x15e42bb85690a6a))) (q (q (w 0xf2615083c88fbf 0x1ea47fe8e2300b9 0x10d48458eed0e6e 0x388e2b486ed0c2a) (w 0x1743d487a7209d 0x17e47c4818f0736 0x388c7e384bb0986 0xdc17f8c6b0792)) (q (w 0x15dc2b485350a66 0x1f821e4c7df0af2 0xe9c1d0830321d6 0x130c2fc8f89014e) (w 0x1e743ca8eed0976 0x1f7c1e480f11f0a 0x22f429a8533006e 0xf261ff8407092e))))) (q (q (q (q (w 0x206c7e388551849 0x270446a47a78536 0x12ec6b247a99132 0x39023d3c7a70fbf) (w 0x206c8438723064a 0xdc17f87a70fbe 0x1e9e19286c68e47 0x125c3768d3f0e45)) (q (w 0x15dc2b485350a66 0xf241ff84070af2 0x20c440843c9917a 0x24cc200842b08ba) (w 0x3e22391c037092e 0x6c261821b0606 0x21048668d491f8e 0x22ca408c03701e2))) (q (q (w 0xa9c278483185fe 0x5400d8d65043e 0x125c3f88a0d104e 0x388e3ef8c258ad2) (w 0x247c4798b091249 0x1c8c71188e29613 0x14d429986ed0792 0xdc7fa8eec8793)) (q (w 0x221459688929c47 0x3e240bd838b1772 0x24d425d84c30bf2 0x159c29980eb1c46) (w 0x43aa720c61d0af2 0xc0c1f587e10532 0x5ec1c583a1074e 0x12ec26185f91f12)))) (q (q (q (w 0x3c43ce87951dda 0x14cc01b8c511c82 0x42ba720c5790aee 0xfac41d86d104be) (w 0x3e24388838b062a 0x388c49a84c31176 0x159c29980eb1162 0x15e44418379032a)) (q (w 0x390469f8577117e 0x6545dc4e238a6a 0x39061da83149773 0x2ee444b89711131) (w 0x390469f88b09c87 0xde43ab86c90da2 0x230444187250f02 0x101c7118e43117e))) (q (q (w 0x14d42b380eb0c3a 0x388e1e485790aee 0x20ce29980371065 0xfac18881951109) (w 0x130c3268fc69e07 0x764781838b0ed6 0x6c10f821b0532 0x3ac6288833002a)) (q (w 0x22f429980371022 0x20ce166875c9023 0x34fc1e1909f2192 0x159c0758e430e0a) (w 0x3c0e2bc85770a6a 0x22e444187251b49 0x204478188bf1182 0x1bb41e48e230e46)))))))) (q (q (q (q (q (q (q (w 0x125c2b385330a6a 0x4742bc85770ad2 0x476376851d0a3e 0x198a1e4ce4305fd) (w 0x323c18a47238402 0x91a408c6d30e2a 0xc54647c3af0766 0x318c3468c909b4b)) (q (w 0x160c5014c638eb2 0x3212648c0e10ae2 0x34fc4614c858026 0x4c00b821e9c47) (w 0xa845198fb09c87 0x9f464890791c86 0xe5c3b58fef0986 0x14cc01b80c31ff2))) (q (q (w 0x2382519cc6b0a6a 0x2cc46488711086a 0x1c0439788c305fe 0x47406180eb1a7e) (w 0x1d7c29a8533006e 0x1f6418190d885ff 0x4c00b881b0436 0x25fc49d90790986)) (q (w 0x23942c285810ade 0x14cc01b811d05fe 0xe7486b42ff8a6a 0xa843f087d72142) (w 0x5c721821b0536 0x2e12781c0370026 0x3c0c7d681390282 0x47417f8c6b1466)))) (q (q (q (w 0xbfe29a8533006e 0x276c0098017195d 0x230c2c282cd20f2 0x14d4075856721d2) (w 0x28ce46e8d3f11ce 0x232c442877f13bd 0xb344ed4caf8e4a 0x40ae3d48caf1feb)) (q (w 0x40b64698ff5125d 0x10d4325902f217d 0x16040ec82cd219e 0x10ac6168466a09f) (w 0x40b482788d0a10f 0xa6c15081d92056 0x4c00b8e430436 0x14d407586ed20f2))) (q (q (w 0x2c402e502b8a66 0xe3c0f78ca9043a 0x10ac21a81770732 0x1f5464884bb098a) (w 0x4cc3c9879b0f46 0x40ac0708139027e 0x14d429980370186 0xbfc5198d3f0267)) (q (w 0x3fd4468413f823a 0x3ac81680eb0f52 0x22143c289f085ff 0x2d6448a4a339196) (w 0x1e1436c86e30ed6 0xc0c0f18ae105ea 0x1c041b98c531466 0x76429984290dda))))) (q (q (q (q (w 0x2d663828c369467 0x314444b88d31772 0x15bc85d897e98a3 0xdc2b38c510b02) (w 0x41e400980170436 0x14d429982db023a 0x86c14c8a331a7e 0x41e400980171c86)) (q (w 0x4fc29a811d0a32 0x1e1448b4a3385b6 0x1464376837315c2 0x40ae6db891895c3) (w 0x3ac519858515c2 0xb6c08e8535027e 0x28ce0bf90d0827f 0x6a408990ed1d5d))) (q (q (w 0x1c0446182cd05ee 0xdc3cd80eb1466 0x1446a94ae18a66 0x413e1fc84849d5f) (w 0x3eb40618d3f15c1 0xdc09f851b0032 0xb6c08e85350a66 0xa043f04ae18dda)) (q (w 0x25fc49d8c1306b6 0x28cc472908b9576 0xdc3cd87950dda 0x3eb457085350a66) (w 0x1bb409f851b0032 0xdc16d811d0186 0x3472570c5350a66 0x427e62988cb0346)))) (q (q (q (w 0x3542852c29d0fc1 0x34fc84f50af8346 0x3ac6db50bb95c2 0x42f48458918a17b) (w 0x14cc01b87950dda 0xc0c4ea508b8a6a 0xffc1fc90cb2162 0x14cc01b879b0f9e)) (q (w 0x42ec84550bd8a6a 0x6401b8fad15c2 0x14d4061851b0a66 0x4fc16d811d0dda) (w 0x6ac1a482e4827f 0x87c1e28a5295c3 0x5400d82eb05ca 0x85c13e87e0a117))) (q (q (w 0xf3c3b582e30692 0x1e543cd8ca9073a 0x62285dc0e501ba 0x147c57084972116) (w 0x1e6c51941898dda 0x30c01b8f031f5a 0x4744598d3f18d6 0x28ce29a8533027e)) (q (w 0x3c0e0d5824d05c9 0x1f82600c71f1801 0x1212845cf031836 0x1dac3b484c30e3a) (w 0x1b147fe90cca1a3 0x6ac17582e5043e 0x422c86883ab0fc2 0x93c10f508b9802)))))) (q (q (q (q (q (w 0x147c24b908aa1af 0x1e743ca86ed0a3a 0x422e29a8533006e 0xa6c1e287e721a1) (w 0x1c742619090a1b3 0x872872c7690ed6 0x102c22e842f03de 0xe443f0880d0fae)) (q (w 0x366486c90e50736 0x3bc84550d998d6 0xe844ea50e98a6a 0x6ac6a4863f2162) (w 0xafc07889810362 0x125c29a8533006e 0x2756376851d0a3e 0x43a4001818911c5))) (q (q (w 0x14cc01b86ed0a3a 0x9541af50eb8a6a 0x42ea876c62f10be 0x14cc01b88e318d6) (w 0x3b32875d0eb0a6a 0xffc1fc90b11f56 0x43ac5194ecd81ba 0x641ff90c49467)) (q (w 0x43c60758110a1d7 0x117485e50f38a6a 0x271c87950bd8a66 0x4fe51983c3027e) (w 0xb9487ac2550d2d 0x275287bc1b11092 0x36924eac981035e 0x1d5c46886d30dbe)))) (q (q (q (w 0x1d6448f86fd0d36 0xb9419d90f98f0a 0x3ac87481af080e 0x14742b3851f0a6a) (w 0x43287dc9d50dda 0x3d8424250fd8346 0x428410d84350c9a 0x3d8620290fd00a2)) (q (w 0x146c42e89cf10bd 0x1bb40d88f61139f 0x169487c4f618f0a 0x38c87cc89506f2) (w 0x3943c987d51ec2 0x14cc01b8e6101ba 0x42827b0c53501d6 0x43ea87fc45d085e))) (q (q (w 0x2c47c24f619ec2 0x3bde1ff8ef6a1f7 0x18fa880c3a118d1 0x3d8231fc2bf0356) (w 0x28ce09f8a331a7e 0x101c17582c32115 0x3d86376851f0362 0x245a31fc1b10c7d)) (q (w 0x43644724a339466 0x125c29a8533006e 0x1bb4174851d0a3e 0x15bc1a290daa1b3) (w 0x422c16182e921b2 0x14cc0d781b10356 0x1bb428e851f092e 0x15bc1ab90daa1b3))))) (q (q (q (q (w 0xb0c160818911ca 0xdc86c82eb05ca 0x147c24b85350a66 0xd7a86cc6ed0a3a) (w 0x193439b897f0ae2 0x1e643eb87f72142 0xb041388f030fc2 0xbac172821b043e)) (q (w 0x14cc01b81af002a 0x147428f84970a6a 0xf0c87490db8dda 0x15bc2aa50d9a1b2) (w 0x3cbc0b384c3103e 0x43a638b893b12fe 0x1bb460090bb11ca 0xdc07280dd0f2a))) (q (q (w 0x42ec874902aa177 0x436407280dd0f2a 0x14cc01b80eb0dda 0xe9c3f0502b8a6a) (w 0x40aa85dc93b06ae 0x4fe519813f1a7e 0x1f8439b87d72141 0x5742fc4a338436)) (q (w 0x1934617876b2057 0x40aa86cc9351266 0x1fcc815d0d10976 0x436485087d50fb6) (w 0x15d46008a330546 0x86c28d8bdf1836 0x4c00c80171c86 0x14cc01b8e9120f2)))) (q (q (q (w 0x13c286cc5350dda 0x62c85e84bb0922 0x1e44416851b0be2 0xdc7d6879d0af2) (w 0x14d406186ed0a66 0x21547d850bda1b2 0x15d43b584c31036 0x146c5ef830303c6)) (q (w 0x6400b8e430436 0x47486c90bd0026 0x4fc37685330a6a 0x24d44998a0ca17b) (w 0x1c7c18f8768a1b3 0xe4413e876aa1d3 0x117460d835f043a 0x3f1c40d86bf1002))) (q (q (w 0x15dc2ba85691dda 0x42143fe5103a1d2 0x43a488184c30856 0x422c16182e921b2) (w 0x14cc01b81af0356 0x15a428f8a250a6a 0x14742bb8f610aea 0x436c84547fd8dda)) (q (w 0x1ff417582c30312 0x1bb429980370a3a 0x40ac77641898a6a 0x124486847fd8aea) (w 0x146c2fa85f102ba 0xdc0c48e610ffa 0x62629a86ed0a66 0xc0c1af824d042d))))))) (q (q (q (q (q (q (w 0x130c3554303872e 0x3f3450b876b03b6 0x18fc17390bb0606 0x1e5442b87fb2202) (w 0x3c44ea80e51cc2 0x42f45128189057e 0x14d43768533006e 0x314445f413f827e)) (q (w 0x28644b789168313 0x247c37e892d112a 0x32a41cc83ce8607 0x1b1c16082dd0fc2) (w 0x10bc85888250a9a 0x6c43ca879b1a92 0x275601b8497035e 0x303c87f8f85043d))) (q (q (w 0x1e6c3f087d51952 0x314601b87950f26 0x1ebc241854f1ef5 0xa9c1e283cb1466) (w 0x86c10f82711952 0xb941608c51002a 0x125c57089d505d6 0x1c3472043c5806e)) (q (w 0x24bc46988e50797 0xb043f0826f0606 0x15c42b786c7057a 0x10bc85888250a9a) (w 0x6ac3ca879b1a92 0x125c2b381af0362 0x3ff439c86968607 0x1f5487f8d491092)))) (q (q (q (w 0x125c3ce8793109a 0x14cc01b851d0a3e 0xbac36282e50a6a 0x15bc1af44838dda) (w 0x1e6451987f70ae2 0x86c10f8f0304e2 0xb941608483002a 0x3ac1e2830305d6)) (q (w 0x1bb428e851f092e 0xc0e29a8533006e 0x1fc4405842b0815 0x125c2c5882f106a) (w 0x10bc40d88248907 0x10d430b47af8856 0x1ebc2058a0d100e 0x125c24187350d8e))) (q (q (w 0x17427780b08fef 0x206c86149d5843a 0xc0a720c42b0f5e 0x4fc08e853501de) (w 0x3e140c183cc8607 0x32a43f0821d0732 0xcba7b0c79b0f2a 0x20943258f61071e)) (q (w 0x15342a786c71f56 0x6c407280dd0f36 0x40ae17182e10356 0x20fa7b0ca431ec1) (w 0xb9c363833d0a9a 0x422e386831aa10b 0x42ee44283791185 0x42f64738db71235))))) (q (q (q (q (w 0x430e2c0856f103d 0x429286dc9c52115 0x169444a50a58546 0x95c7b05103922e) (w 0x1e6c16082df1952 0x3c3678688dca20b 0x244c4488b1311bd 0x6447bd5107919a)) (q (w 0x232c87e88c2a213 0x3abc4e58886a1fb 0x3ac3768c9d076a 0x3276386821f0a6a) (w 0x42941388f850435 0x409a757c7950fc2 0x30fc0f75027868a 0x428261fc23d064a))) (q (q (w 0xe643f0510b9f0a 0x3e1410e510d871e 0x1f840bb808f04f6 0x5fc1e6833f0262) (w 0xc42887c795221a 0x11748755111938a 0xd1c3a150eb885e 0x2d2417a43478e36)) (q (w 0x2d1c4685113859a 0x119a88ac8e3117a 0x162c1e78493042a 0x6ac171902b221a) (w 0x1464730883901c6 0xf3c1cc81eea22f 0xb0416f8ca9042e 0x398488b90852233)))) (q (q (q (w 0xcba842cfab085e 0x3d9488bc6ad20ae 0x83414d8ca902aa 0x162c1e783d108fe) (w 0xb84171902b221a 0x3943cd87950356 0x398441c88570186 0x424a815c0e3006e)) (q (w 0xb7c1ea509388fe 0x3e1432581830d8e 0x410a88dc21f042e 0xa84654910d067a) (w 0x1e542a6854f2236 0x32a480950438f36 0x44141738349067a 0x410c2c5849f093a))) (q (q (w 0x40ac8498f650f36 0x1e5407186ed210a 0x1f5473088390f36 0x30c01b80e50f26) (w 0xf3c85a8ca8a027 0xb9a815d10d0d2a 0x10d481581ab2232 0xd346538581090a)) (q (w 0x1e6c3ca86ed2026 0x1e4c3ea8e61109a 0x404e061803701ca 0x31841a683490d2d) (w 0x404c0d8885d10be 0x398442686ed0a32 0x32a41e75013806e 0x1b1c858910d0e42)))))) (q (q (q (q (q (w 0x43fc0d582e105c6 0x1e6c3ca8fab07f2 0x40ae07287930faa 0x8f41068155222d) (w 0x44347b083cf07a2 0x1e540d582e105c6 0xcf46284f618186 0x44141738c518692)) (q (w 0x126424d8f651ec2 0x3948158d4908fe 0xdc73088570186 0x4464654911a9ec3) (w 0x314417386c30582 0x146c7b081b11a3e 0x1f543cd86ed2026 0x30c01b80e50f26))) (q (q (w 0x119c02c910898a3 0x162c11e832b0926 0x20e42a6883f065a 0x9e413d81769ec3) (w 0x9d41398176a027 0x3dea815d013042e 0x4827bdd02b075a 0x1640c88f7b0a9e)) (q (w 0x1b1c16082e12142 0x10bc7d590c31ec2 0x200c73085330856 0x1e543e187bd0f5a) (w 0x38c07287930faa 0x5741414f618a32 0x8747c2808f13aa 0x5da821c7930f46)))) (q (q (q (w 0x429413a82730322 0x1f0c3f0904304eb 0x410e3ca87ab00f2 0x85427780ad0555) (w 0x47c197815d13aa 0x192c3239043047a 0x1e42a6854f0d8e 0x1e543f687ab0b16)) (q (w 0x424c7b287930f46 0x574058411f806e 0x8747c2808f0506 0x1b1c3238275011f) (w 0x20fc52187e10242 0xdc3ca87c30f7a 0x275687d821c89df 0xcbc325816502aa))) (q (q (w 0x2ba821c0370d8e 0x252057c19102b6 0x83c05781770166 0x410c360832d0ca2) (w 0x3d943ca87c30f5a 0x872059c23d006e 0x2c43638f850c96 0x2cc0ae816b0656)) (q (w 0x8f401b8f650d5a 0x8f435686508167 0x5740aa832e82b7 0x5ac0b2832e82ab) (w 0x1b041558155015a 0x2cc106821502b6 0x124c056c4ef047a 0xb8c08f8481093e))))) (q (q (q (q (w 0x215c41681ab05c2 0x424c7b287950fda 0x2ce06180371072 0x47e5218eaf042d) (w 0x2940aac69304ad 0x5dc04f8154814b 0x27e10f8f85014a 0x29685281911ef5)) (q (w 0x47c11c83ad013e 0x1eb440182c105be 0x27e7b287950f86 0x284852831f02ed) (w 0x192c7c28217014e 0x27c17386c72172 0x1e542c5854d0a9e 0x95a04fd0931eca))) (q (q (w 0xb7c090811f014a 0x1ef43d688030582 0x85a052c7950f86 0x20fc12686c70c96) (w 0x2840bb415586be 0x3e1410b80a1814e 0xc8c36390b90c96 0x5540adc325063e)) (q (w 0x127c24e80a505ce 0x3d94059809f0902 0x1fec42688392126 0x27e01b80c30f2a) (w 0x83c057c0af2025 0x23e3ca87c3011e 0x4294139819118b1 0x1c6c09087e1011e)))) (q (q (q (w 0x6ac17080790d8e 0x1e543e187bd0f56 0x764584408f8186 0x1e5421490a5042e) (w 0x42847c280eb217a 0x14cc01b87930faa 0x209404790270a6a 0x430c25d84c3086a)) (q (w 0x3d8404f85810ade 0x3943cd87951cc2 0x14cc62880370186 0x23e07185350dda) (w 0x1f8413a80af0439 0x1e436385530e42 0x43fc85881ab05c2 0x117422d8fab07f2))) (q (q (w 0x1e543e187ab01c6 0xdc07287930faa 0x1d1405640798186 0x215c0d582e105c6) (w 0xdc7b287950fda 0xd5c0aa409f8186 0x56c3ca87fb023e 0x3d9404f80a505ce)) (q (w 0x120424884990936 0x146c03c8d4908fe 0xdc0728e61011e 0x1bb42998c510186) (w 0x442203cc0e30a6a 0x1642a7823d063e 0x4284630858b21da 0xffc68f90552186)))))))))) (q (q (q (q (q (w 0x1f0c3d6842b085e 0x424a047c1b10ff6 0x3bbc42f8f650e72 0x394071851910ba) (w 0x7ba04fce611072 0x429410b8c9d21ce 0x42840288f8521fa 0x3ac85e81b10ff6)) (q (w 0x1e4c3ea8c51011e 0x3943ca8e611072 0xdc09f807901c6 0xc0c29a80c30a66) (w 0x14487e40a58dda 0x954127821f193a 0x42f40d88c4b023e 0x1f54628808f01d6))) (q (q (w 0x1e5473088390f26 0x4fc03c80e301ca 0x14d40618533006e 0x1b1a056c6ed0606) (w 0x187c64e82df0e66 0x3e145dd90fd214a 0x2b485080a500a2 0x146c07590bd0362)) (q (w 0x1f54628808f013e 0x1e5473088390f26 0x4fc03c80e301ca 0x14d40618533006e) (w 0x3e1204fc6ed0606 0xc8c50d821b0142 0xb041738c3f063e 0x1e40d8808f013e)))) (q (q (q (w 0x1e4c41c87d518a2 0x38c0728e610f2a 0xdc18180c3027e 0x1e629a86ed0a66) (w 0x428415384931c8d 0x4c00b8e4308ce 0x43ac28d8c9120f2 0x23e376842b085e)) (q (w 0x4434654833f07a1 0x5fc3cd8795221e 0x2861508bec813f 0x30c83c817f013e) (w 0x27e29a8533006e 0x22d443481a113f1 0x146c1538133116e 0x23c04f80191c86))) (q (q (w 0xc0c06180eb027e 0x14d43768533006e 0x3ac88a408f80f2 0x27e29a80eb217a) (w 0x10bc24287db03dd 0x4fc04f40a58856 0x422203cc08f00f2 0x6c424b90b1104a)) (q (w 0xafc4c0851d0a3e 0x119a047c42f0dda 0x1f8204fca17041e 0x3522056c21703b6) (w 0x2be28e851f092e 0x2ce2a68325107d 0x4ce07281af1301 0x1bb471e808f015d))))) (q (q (q (w 0x27a0aac1330f36 0x162c41f84930656 0x38c41c85190a9a 0x285c139821c813f) (w 0x12143908e7103b6 0x27c28d845d07f2 0x27e21582bf0356 0x9340adc45d043d)) (q (w 0xc94059835f0a36 0x38c15f809f05ce 0x596827851a813f 0x1b1c04f90c30e32) (w 0x10ac3fd82bf1f56 0x5ae24c8744813f 0x246212bc2730fc1 0x9d648d88b712e2))) (q (w 0x3c4418283290289 0x3e1405390a5058a 0x126c7b290c703c6 0x1e5428c8d4908fe) (w 0x14f 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(34,13825794191),(35,1035941177416278159),(52,923348437818286213),(60,415979288813396001076315340841),(69,515044718053547161499015979150),(71,549910762022876294933521524788267092951046),(79,1375120191303887133958101734147267003104640451601629316227445859434500),(80,292758717542432797),(82,1825632288867770111421064421892102),(83,637592981649071479105711160019591952522861362903202709508),(86,980479945325401194999694303268),(87,287232315395969352206083211268),(89,15053110685878018875453),(142,415979288739577498482359214100),(143,17282053211673979174780475922614108164),(153,382836208453361669),(159,50779570365235191695974441),(168,66498963705999737574629509),(170,1764780106784836520251241196044294),(173,31434764854408630052921380),(178,123314713659697925882232905),(181,4612208486566865707068),(186,232755699263818610753075855377),(196,623988277841110348516397842460),(210,1139534413736370321),(242,463926292795170823),(245,17531416839961858464342022),(257,609136625549358428175966994566),(287,37479061866046405432672284),(299,1783460090947706924),(314,67707963335075671623598132),(319,30239925592079),(326,77379812613877415105822880),(331,16040902799),(357,15089697890763104739346),(370,32988905898004),(374,4538421516870707871780),(376,12617949348),(381,1153060605781254304),(383,54710018224116168120303639),(392,104465886920854),(396,99517413433477),(419,4612208495363965280285),(436,103915996954781),(450,1135012671898681519),(451,1148555906575147164),(456,1819524072808636460),(479,1144019871287713966),(482,711155761588316248600036024994182989076171206546111496210),(484,4624934137959958435073392537681948),(485,1148524020133937302),(491,1148557006153900192),(496,9482495749231247278216),(534,3837386691975651647561),(540,12027664488512367419431),(550,123709488226439),(577,20605062413339159585956242541011763204),(578,224306412503116),(613,38387453479846891496267846),(629,563003284902903825),(641,554659404659050867546205044872),(643,70125962606845551457730696),(656,50583239688212),(658,14765695172),(662,1153060608667254997),(671,122060220711062),(674,1013428127551529110),(708,29017651170518961356374044),(710,307037240588872628475169177628),(731,1824027674583752780),(766,76473782561664169179316385),(779,213861857525859),(784,4612176966318350024741),(792,633901773896676369315980345541),(796,1062977070777794724),(799,2576009637333004807194080471728132),(816,1071984270166769830),(818,125906229469331),(826,15302459497),(863,3320765255823988736044),(913,74357498236005667501957255),(923,2089311044680134223620899460161575),(940,1153060608667254972),(942,1098984424098644125),(956,1153061708313116862),(957,9298185943824139460677),(967,213856219611140),(968,436900846605959197),(969,216055242866692),(970,218254266122244),(971,4612100396326377136148),(972,213858904293420),(973,222652312633348),(974,224851335888900),(975,75566866777478066511241399),(978,3252489),(979,522471436938862642),(980,9372085499664435429404),(983,30226798351064124178899015),(984,3350799),(986,3252501),(988,3318037),(989,3350805),(991,3318043),(992,3350811),(994,3350817),(996,3219749),(997,3252517),(998,3285285),(1000,3350821),(1001,3186983),(1003,3252519),(1005,3350823),(1006,216057927548972),(1007,436896997912928321),(1008,217707194990636),(1009,17531416866987303042596868),(1010,222105241501740),(1011,224854020571180),(1015,3350833),(1016,213861052039244),(1017,216060075294796),(1018,220458121805900),(1019,1293579350414166953962090917545197538262614020),(1020,3219773),(1022,1010197459030734808591603654679),(1024,3350845),(1026,1153060604975915181),(1028,3252549),(1029,3285317),(1030,3318085),(1032,9261089781600605954142),(1034,3252551),(1035,3318087),(1037,222657145061452),(1038,218259904036963),(1039,217709342736460),(1040,224307217989731),(1041,216060880781411),(1042,222108194734179),(1045,3318097),(1048,7084108205846258155548),(1049,1098984424232886429),(1051,3318109),(1053,1040435979809554582),(1054,14757962780698666025018),(1055,15053110685878018850874),(1056,141574580478012516496840492885108947304454),(1057,8486470663287281696936),(1058,633902378470230605125892939926),(1060,3984965149811403989012),(1065,4949474988140540958171541778694204),(1068,69218862391226613965422652),(1069,47833118335029),(1070,3984965149812410720297),(1071,3837377668281373466665),(1072,959377234770149510),(1073,1139534415078695046),(1105,9371909852130196578344),(1176,35738154885149),(1177,56631157776457),(1178,56631359103055),(1179,1107989974220185750),(1180,103366241099909),(1181,69827377741886),(1182,69827377741879),(1183,779213455983091866),(1184,140200686117036),(1185,9408852908468268966048),(1186,1148536116574019782),(1187,3837386676579804168214),(1188,463922444504735766),(1189,69827377766455),(1190,1134992872366907445),(1191,1071984270166614182),(1192,633902378359559148983006216366),(1193,1153061708313116883),(1194,8117549265122436989068),(1195,67624126308374),(1196,69825297047574),(1197,34088551882774),(1198,47832917008437),(1199,9445881522748330311893),(1200,1148539965200285846),(1201,572025879938170940),(1202,5839044663),(1203,1098995421161267333),(1204,495453140528439366),(1205,9408979022452780179644),(1206,201766424133708),(1207,9408979022453115945148),(1208,1148557007965921461),(1209,9408852909568585900192),(1210,9408979012007419617453),(1211,999917328266281095),(1212,73753182891143743537709225),(1213,74357498236005668642955430),(1214,1040449725517078678),(1215,69827377872990),(1216,30240126828564),(1217,436895897662758932),(1218,1139527817807634633),(1219,69827377872958),(1220,9445881522748867313852),(1221,120960574963893),(1222,1031448024156020871),(1223,572024229194113079),(1224,837769048171552933),(1225,135806062133429),(1226,106115355779241),(1227,120960574922953),(1228,105007722922016),(1229,134153036538003),(1230,9445881505702342967468),(1231,968384434159108228),(1232,103366241132713),(1233,9335178524913699397813),(1234,120960709206197),(1235,1148522370866495638),(1236,855784545856962695),(1237,77078355922228152618000549),(1238,4280113054991763529764),(1239,9445872513898734067869),(1240,77380587606836832189685934),(1241,139102986608850),(1242,139102516822173),(1243,1044947826982305928),(1244,74356870952089780981727264),(1245,105015844151461),(1246,117111747322013),(1247,100617327526020),(1248,139100503318685),(1249,855784546259771542),(1250,140200551833772),(1251,810736450055700532),(1252,4280113056093489889316),(1253,88521222914112),(1254,139103322153156),(1255,5192923291257392177451469111730217),(1256,5704810516),(1257,123705595445384),(1258,1159747652645032722915952963726920701702094852),(1259,116010759012502),(1260,1139534415481462938),(1261,1148518522240155798),(1262,8523422693281852891271),(1263,9445872513899069612189),(1264,9076622334266440728708),(1265,9224371956933029240979),(1266,8560158544446727987336),(1267,12953297032),(1268,968374537145335958),(1269,100615448477828),(1270,12282159236),(1271,1143997327339405366),(1272,1153060605781213341),(1273,572025878662783005),(1274,563017030140600349),(1275,74357940935342691024781490),(1276,110511657238673),(1277,571992890495352870),(1278,4095636601008770613294),(1279,69823350833184),(1280,9445881522749001547998),(1281,3320765255821304053764),(1282,2140029502323630850052),(1283,76171329691790631067287748),(1284,139100905971886),(1285,522450545815232548),(1286,30226466255621554296102916),(1287,4538421519069932724260),(1288,69825498636358),(1289,76473561146694288360972484),(1290,9335097462319832735908),(1291,34088551882790),(1292,139100905914525),(1293,3837377660034230853670),(1294,9408695262137929769110),(1295,572025879938302044),(1296,571992890495377446),(1297,522468140014542877),(1298,53332018634781),(1299,8412616123095850721344),(1300,140204578291884),(1301,562985691106377760),(1302,97311141625888),(1303,8412616116498780954676),(1304,4612100396326712680468),(1305,9500764294615695641006561732046626002703617163270),(1306,8412616117598292582454),(1307,4612235521359776161861),(1308,1026915284316102793),(1309,1098981675453816996),(1310,1040433780048076967),(1311,1031424932129906845),(1312,436899746289025041),(1314,54429986775078),(1315,4612172464368527114300),(1316,106115557138606),(1317,7084401004151520624668),(1318,134152566751405),(1319,8117414157133615865989),(1320,9335097462319832473764),(1321,69825297104947),(1322,522470888793808964),(1323,122602056810528),(1324,108309680717909),(1325,35737819201558),(1326,9445881522749001547966),(1327,6715317457704702353462),(1328,38387896237737305700835372),(1329,30240126844950),(1330,134154714497117),(1331,8560320698775009263749),(1332,62870636653085369849487502),(1333,563013731270230067),(1334,1148536116573552735),(1335,75566940623001156706558099),(1336,8523260544995784310824),(1337,936835043887792261),(1338,35737819324454),(1339,53332622934045),(1340,68916151280418253083156544),(1341,1108007568553975958),(1342,53199193175658590463164552),(1343,9298023808193998979227),(1344,13490266272),(1345,292766963879641105),(1346,7084252354570109820981),(1347,76171329511625752231428252),(1348,14765695045),(1349,134154848739524),(1350,88515048620092),(1351,69827176357953),(1352,4280131071041755045924),(1353,9003038028203050729609),(1354,68725181423645),(1355,463926292795432998),(1356,572013783363952662),(1357,9445602264933125587089),(1358,9445881489759759761553),(1359,292763116058705949),(1360,139650863194285),(1361,1108003716974059561),(1362,1148549312122667180),(1363,9076811512392852299974),(1364,9445602264932655825053),(1365,1040455223679312073),(1366,118210789040275),(1367,9408852893623721042080),(1368,9408965501208202059959),(1369,106115557081245),(1370,55531042013204),(1371,8412616123095850680340),(1372,495453140528439334),(1373,572025877857533981),(1374,1107994922022486151),(1375,139654017376430),(1376,38387490413869084560539692),(1377,8781695141208258961583),(1378,47832917008434),(1379,91819959566471),(1380,1098977826827403397),(1381,69827377684535),(1382,9445602261084499345565),(1383,9445746396615486808224),(1384,9445872500153832251552),(1385,74357424264358147099336872),(1386,13490192517),(1387,68723839262749),(1388,9076838540034976899143),(1389,14294949957),(1390,77380329122715877623849120),(1391,1153060607593250997),(1392,292763115857453076),(1393,1040435979809603759),(1394,47833118335014),(1395,1076417492459208774),(1396,69827377725500),(1397,121504558719036),(1398,4990022472863264745527480802885670),(1399,9445602263833748177041),(1400,1148524020133937318),(1401,103366240837765),(1402,9076843046387409870919),(1403,68725181227028),(1404,105014636109975),(1405,117661166788679),(1406,56630687899670),(1407,9076843046387410083975),(1408,619037123143232545580559597714),(1409,8523538454),(1410,77380661366797577248817318),(1411,124807187701924),(1412,9408731281584401711176),(1413,15235195044),(1414,9445809432165856174240),(1415,118211795779765),(1416,77380661420849018577494191),(1417,1148541612991111325),(1418,9445872500153832145056),(1419,1013430327111630998),(1420,1148541614467629206),(1421,3837283095438514528273),(1422,1153027618216861757),(1423,15301681193),(1424,12214525975),(1425,9298023808193663434908),(1426,125906229543045),(1427,1108016912255041711),(1428,9445881522744773197999),(1429,1107986125795221654),(1430,1040435979809628310),(1431,13355434071),(1432,76775866442597092170309782),(1433,8560329696077853819015),(1434,1148541614467727510),(1435,117659959222405),(1436,79169199677481),(1437,572025877857574941),(1438,8486367012868504215616),(1439,9445602261084432236694),(1440,1148518522441531542),(1441,56631627399206),(1442,69827377684545),(1443,1148524020133961878),(1444,9445881522745175892149),(1445,959377233696587923),(1446,6494006103054195196039),(1447,139103322153170),(1448,139101174472878),(1449,1135011022027219100),(1450,47833118335026),(1451,9445881518900173586611),(1452,125906699346101),(1453,1098995421160743045),(1454,7674750865949541982230),(1455,9297978754048064987190),(1456,9298194926832661831741),(1457,13422633001),(1458,1135007169977704471),(1459,77380587570812985120686244),(1460,963869838073323654),(1461,125355601207437),(1462,69827377766429),(1463,8560329705973257527462),(1464,40878466961410820634091620507504132230),(1465,1148541615004664012),(1466,140202833862860),(1467,77380587633871627382128813),(1468,77380587633871626778149068),(1469,633901773675283912484691009733),(1470,1153060608130425045),(1471,69824827285557),(1472,32989040254996),(1473,1148518522240204950),(1474,69823350931488),(1475,1148522370866495623),(1476,69823350874141),(1477,19275915559573569869821912760382242852),(1478,8486403092793753395252),(1479,633902378470275642222282490038),(1480,222657480679500),(1481,9371972920119111884869),(1482,139650191073343),(1483,100615448576132),(1484,959366238378991749),(1485,1139511323186765957),(1486,1026930678417924150),(1487,15435898981),(1488,810733703222796349),(1489,16913301621),(1490,117112149426308),(1491,990909028157669508),(1492,900819985864597567),(1493,15302295669),(1494,5192923331761572835450359744471250),(1495,454896551270432809),(1496,9445602261084499468448),(1497,454914145604149268),(1498,1098999269653364805),(1499,7047444454062500708488),(1500,8412706195644597207197),(1501,4612172464368527310884),(1502,55531511914564),(1503,130307430383781),(1504,130307430523045),(1505,9076766473646993752159),(1506,9445881522749001416894),(1507,134153036587189),(1508,106115355779217),(1509,69825498677280),(1510,869298093987987519),(1511,69822679760918),(1512,69825498669118),(1513,1130538760830238870),(1514,463926292258414633),(1515,53332488708128),(1516,34088551628819),(1517,4501528031472067846194),(1518,53332421550112),(1519,522470889196527684),(1520,572010485097168925),(1521,5963285945831363328468749115490310),(1522,9445881522747390746814),(1523,130307430523052),(1524,1026918033095172228),(1525,35737819283488),(1527,122604070322238),(1528,3837386691973973729321),(1529,69826371133495),(1530,77380587633871627382005948),(1531,1148536116775346377),(1532,69822679752751),(1533,247725470047715335),(1534,9408979023552426025150),(1535,121503820193812),(1536,8523595835),(1537,8523620411),(1538,1837521980657188940),(1539,76170591646364754343493792),(1540,53331616145440),(1541,125357748953229),(1542,549502932790763575),(1543,4362461201),(1544,563013731270230075),(1545,563013731270221853),(1546,9408965508355497582782),(1547,959382182841196677),(1548,69827176046639),(1549,69825296998447),(1550,9408979022453853921468),(1551,4575283472122610548780),(1552,4575283472122811891761),(1553,76775202161615766641410133),(1554,141574081956681726947967120564956850298921),(1555,167679415926828),(1556,2361444477154332344336),(1557,35062833733974056664997893),(1558,3542180230654153293840),(1559,3320778767723590647824),(1560,1040453574143418569),(1561,1639378441399271473),(1562,25390246441303524251942918),(1563,134153036554421),(1564,38387232159441056772317225),(1565,30239858483222),(1566,247725470584791078),(1567,5963315656090333026652715886108678),(1568,563013731270139949),(1569,522473088286892109),(1570,563013731270271035),(1571,468430992672219143),(1572,8275535116660319243546881163665449),(1573,59380540940324),(1574,4612154448320548937801),(1575,3837386691975785865248),(1577,139101174423733),(1578,105007051849766),(1579,4280131071041889673284),(1581,1139510223473852580),(1582,14610258205025279508553),(1583,1139516820879220900),(1584,4280113054993441464356),(1585,5192923322692562900741225894944836),(1586,200664764760108),(1587,37480722140567033904218156),(1588,69825297104955),(1589,69825297129531),(1590,141304359002176),(1591,141304223744064),(1592,141295700901952),(1593,4280113054993777074253),(1594,9076870067985376272585),(1595,14942326625993236824068),(1596,37783211976012153473048612),(1597,563007134804353069),(1598,572025876515348512),(1599,108312969494662),(1600,68723839295520),(1601,220702222412103702),(1602,468396903785209861),(1603,631425591586592153365460287678),(1604,1040449725718405270),(1605,69827377766462),(1606,968378385771700374),(1607,106115691372716),(1608,28110661603829374198628358),(1609,1108007568553697430),(1610,68725181653069),(1611,69826370846779),(1612,1837521980657090636),(1613,76171329655755785862004892),(1615,4021840617514677665836),(1616,1837529677708247086),(1617,121504558489632),(1618,563003286044188704),(1619,68725584339004),(1620,1819489987478298665),(1621,571992890025566240),(1622,968389382095954055),(1623,77078355872688551347273756),(1624,314465183056012789434441646124),(1625,36875705900513244815269909),(1626,76473561164703735578198173),(1627,69824827367479),(1628,1819515279198765102),(1629,68916889100672946746425501),(1630,67103315764160739926622246),(1631,8560329699926614810760),(1632,9003038045797384519812),(1633,1026937826452086931),(1634,563003286043754525),(1635,1098998170141737166),(1636,131400163115070),(1637,121502545199136),(1638,77078245480477032680317118),(1639,138005085331620),(1640,9445602263833278390417),(1641,609136625549340423124380074134),(1642,9297978721614351212598),(1643,981902929958609095),(1644,968391031363379333),(1645,562985690770808864),(1646,70126110207819738898301060),(1647,1044949476249747589),(1648,70126110207823587592184006),(1649,76473782561661418051313829),(1650,77380661420849021262217422),(1651,77380661434351023514378446),(1652,8191322751502737924134),(1653,1040453574142902404),(1654,8117490733720645378193),(1655,959366238379032733),(1656,1148543811343261846),(1657,139654017458350),(1658,3837386693622905561120),(1659,1067478469435760772),(1660,8486204904174585913399),(1661,32946918275626545650696196),(1662,2353029415178698056200855684161597),(1663,8412417927879613489207),(1664,68726255427661),(1665,463906499438460975),(1666,134152566751269),(1667,9076653868811560542377),(1668,140202431144134),(1669,4612235521360849805365),(1670,1076486768202145926),(1671,1076488417469587590),(1672,122608969900183),(1673,119859250946199),(1674,53332488675360),(1675,436900846606229533),(1676,9445746397715132653728),(1677,110510717608068),(1678,1139534413736353952),(1679,55531511914569),(1680,14429905056),(1681,55531042119757),(1682,609136020496080757307890466966),(1683,135252212596871),(1684,1108007568553951415),(1685,10134208599),(1686,9408979023553499766974),(1687,10738606213),(1688,968374535937245319),(1689,99517815898244),(1690,1035950523265114246),(1691,609136020496080754009288392838),(1692,1004356048922083357),(1693,4058752127208975163439),(1694,6510272534),(1695,6308945975),(1696,572010484694515741),(1697,1310855),(1698,1157533419083047045),(1699,9003056068991047344292),(1700,30225949719762040749342724),(1701,8412674664949647474820),(1702,9003038028203050729604),(1703,62870636653085369849487496),(1704,9335065917328211706016),(1705,87970057797719),(1706,88517196365916),(1707,76473782561666368001245357),(1708,7121298999746791473297),(1709,53332488675408),(1710,117110606307506),(1711,7121298993149721706653),(1712,572025878663045180),(1713,7527046278734169563268),(1714,53332153073729),(1715,87970997739653),(1716,1108003720128938134),(1717,9445881510650816422063),(1718,74357424264358147099312296),(1719,77077138437119287250354216),(1720,9003042553245503996105),(1721,563003285842878496),(1722,4612208486566060204064),(1723,522469789684899860),(1724,9445602263833613959323),(1725,11342708869),(1726,1098986623591686278),(1727,4685909891720541642781),(1728,53332488675357),(1729,68725987008541),(1730,120960574890117),(1731,35737819324438),(1732,83017490423861),(1733,9408884439714182586569),(1734,125906699329705),(1735,562985691240636445),(1736,66498963782546637051805829),(1737,8781695141208057897161),(1738,69823350775825),(1739,9445881514501254799550),(1740,382841706011574301),(1741,382841706145816605),(1742,981895232638754971),(1743,1040449725517054102),(1744,1139540463197888669),(1745,13490266262),(1746,9076667379610442629270),(1747,73753219784628593227350181),(1748,125908377288905),(1749,9335178530960543547549),(1750,1148557008569901229),(1751,76473782561666368001384636),(1752,8117414157133615906949),(1753,9445746397715132317841),(1754,1108003719927685270),(1755,15101075606),(1756,92919471194257),(1757,134154714497229),(1758,1148544913002610895),(1759,53332622934081),(1760,292768063391268881),(1761,572025878461554743),(1762,123709353992388),(1763,1108007568553951367),(1764,130307430326444),(1765,53330676473904),(1766,1108003719927357575),(1767,4686035998007800373303),(1768,562982942461566996),(1769,1044931881915957383),(1770,1139528917520589001),(1771,139102651064477),(1772,138003609215111),(1773,1139534415682830529),(1774,8302034753246612496544),(1775,16913375373),(1776,125908847075529),(1777,118209647952019),(1778,134155184283795),(1779,125908377215123),(1780,9003056070092773687460),(1781,571992890830938160),(1782,9408852908469007302810),(1783,1153061706366836926),(1784,83017289097266),(1785,1153060607123661005),(1786,936859236700815493),(1787,1153045214564843713),(1788,571992890495352854),(1789,571992890495377430),(1790,138554371571901),(1791,1108007568822427783),(1792,9335097462319832506541),(1793,4612208471721847963684),(1794,127008023060627),(1795,9003038039198368415894),(1796,1062977070777794597),(1797,436884902144081949),(1798,110511657238663),(1799,13221757061),(1800,609136020754357694537387278470),(1801,1008923427472842921),(1802,990898033041580186),(1803,563013731605979204),(1804,53330676531260),(1805,1108007568822427798),(1806,8560329682331811217544),(1807,110513200824455),(1808,15100780694),(1809,864791190322208832),(1810,1648386740299874343),(1811,6752256010987735302238),(1812,1148524020133838998),(1813,1148557009039925461),(1814,1040432131183288470),(1815,117110136520868),(1816,13221675141),(1817,9445872506202152755387),(1818,1144037465621381325),(1819,122060220833975),(1820,9335178535360133562461),(1821,125906363785380),(1822,454893802491289620),(1823,110512261300374),(1824,171522918315094781017062673499597010583602),(1825,468400752277233669),(1826,810740302977540228),(1828,125906363785385),(1829,75564874335441879278264467),(1830,562985691710398496),(1831,139654017433777),(1832,1031427681311695017),(1833,1040435979809603750),(1834,9408911461862038323398),(1835,1837528577726980174),(1836,38386715538020300621275180),(1837,604186074354943536044875022504),(1838,1139514621720789020),(1839,1040457421293019305),(1840,1842018980395655174),(1841,123709689569481),(1842,15435898953),(1843,77380587633871626241040558),(1844,121510330744989),(1845,4612235521359775965229),(1846,53332622778385),(1847,122060220711095),(1848,16617114660564635238629881849370001412),(1849,4612208486565254938669),(1850,47832447205383),(1851,12027736547755672788998),(1852,20937856239634988738454127936845266964),(1853,1765472083670319150),(1854,139102516387987),(1855,6973648475517619568776),(1856,58033973932232846176862260),(1857,35738289143837),(1858,68723839320093),(1859,563003286044024861),(1860,1148541614467629239),(1861,77075773310486788989911072),(1862,77078245480485827631570966),(1863,6174711828),(1864,53332622876701),(1865,69825498677277),(1866,69825498619933),(1867,103908211351581),(1868,1139534415213011125),(1869,134154580041892),(1870,47832447205414),(1871,5192923331761572794916313897599148),(1872,9335097462319832539309),(1873,125908511531209),(1874,4021858626415561875526),(1875,631423777755100336306609701014),(1876,1153045212618539184),(1877,572025879535558743),(1878,901258132033147823810859728940),(1879,17281424422311224789912552945005674500),(1880,1013428127954018461),(1881,123708548587689),(1882,1031430430090764457),(1883,3579091739247060246597),(1884,74357498236005667703169159),(1885,92919471194247),(1886,100616656650375),(1887,73753035317191154398240964),(1888,1107989974488637606),(1889,1040457420286271559),(1890,8744783632612264771741),(1891,77380587633858429953769629),(1892,1153027620231053457),(1893,1153045214430617760),(1894,172882717966555728109441203710819926450182),(1895,572010484829134927),(1896,1148557009173881015),(1897,130307430383793),(1898,1044945627622998087),(1899,1098996520874221701),(1900,139103322169557),(1901,1103499020117516429),(1902,66498779337645890406187165),(1903,4021858626415561875464),(1904,92919269867665),(1905,1031448024021876893),(1906,60480052568102),(1907,1031445275242807497),(1908,46733808017428),(1909,68725651447876),(1910,1837521980522930254),(1912,77380587606841781669765277),(1913,9445872501803636400285),(1914,463926291520200745),(1915,77380586962747860722294825),(1916,77380587534779238151618717),(1917,32988906012692),(1918,287233524986002377121798103078),(1919,31435871794148946349441060),(1920,15053092667080053653554),(1921,238717721305751572),(1922,314474552489432276285918879799),(1923,4280099517803394138117),(1924,9408979023553500029150),(1925,463901001544704022),(1926,9335047902374241239068),(1927,250093207523070283725406642182),(1928,33539064520742),(1929,4058752127206357917734),(1930,3837386668333064380454),(1931,92918531563652),(1932,4058752127208774099017),(1933,77078356151936474907336882),(1934,9408979018054733668509),(1935,1044935730206638215),(1936,118207634522244),(1937,14429642884),(1938,121502545084448),(1939,9408839397120100843670),(1940,4612208491515607687241),(1941,8275532638362241378527045663391748),(1942,47832447107091),(1943,563017031415930957),(1944,1918587496001439842308),(1945,10773348927599706152964),(1946,831924723608170158329017245737),(1947,14429716627),(1948,15101075592),(1949,995390086119030925),(1950,69518990466903570945196060),(1951,563003284634443793),(1952,8818336396986193051784),(1953,463924093772177430),(1954,139652338819167),(1955,85771571437601),(1956,79171347423305),(1957,77077544414117043620905126),(1958,1144031959606591520),(1959,8523538487),(1960,109957673000977),(1961,959376683940782227),(1962,1103508914581086358),(1963,26296165952668867930267652),(1964,1148541615004565708),(1965,4612235521359776063533),(1966,122060220457095),(1967,122060220211335),(1969,572017629976780822),(1970,30830486416546749686530052),(1971,123709689569425),(1972,77380587633871626845257901),(1973,53332622811168),(1974,1008928926910300366),(1975,240187571441019956135555612716),(1976,1044935730676441223),(1977,126452360929359),(1978,30829305680793252013326340),(1979,69825498456124),(1980,1144037465621504206),(1982,6308945927),(1983,9076870067985376010409),(1984,27203967239144242988359686),(1985,901257829137551587253078556713),(1986,2656412220204165152772),(1987,30224768984008543076139012),(1988,572017631654699070),(1989,544472392460468098191927588019136253870130),(1990,27203819656181702929203204),(1991,14905261978522136944672),(1992,4058752127205888016406),(1993,122060220588179),(1994,4280099517803394310164),(1995,1044931881915957381),(1996,1153045214430625985),(1997,8781690621112601616550),(1998,1067474069577007261),(1999,71939646596761015184359593),(2000,122060220399751),(2001,118211661512887),(2002,2353007120167293719528285115924486),(2003,58337533764411983830040709),(2004,69824827482185),(2006,1918587497101152796676),(2007,1783478785128718412),(2008,1648378493358686257),(2009,77078245480485829779841196),(2010,222854899623056136557652131844),(2011,563003286044188737),(2012,1022421581635739802),(2013,414377899526103069),(2014,9076870068535266394151),(2015,1071983720276615337),(2016,563013731605979156),(2017,963883583378350217),(2018,9076870068535266394247),(2019,30830929165428868883472390),(2020,1108003718115508390),(2021,4095641109555126394930),(2022,463904850171043881),(2023,3837386668332997222408),(2024,38387490413871833339609132),(2025,436895898468089885),(2026,69822679662614),(2027,68916630976875698041798824),(2028,123708548587653),(2029,959377234502000809),(2030,122604070346807),(2031,51682885427219),(2032,9408979019154983493822),(2033,69823350833181),(2034,14429610120),(2035,118209782218888),(2036,139100503318692),(2037,51682885550135),(2038,86321730297992),(2039,572008833883758630),(2040,9076798001592157913238),(2041,222852783929048802568889098284),(2042,1148518522441482390),(2043,27204041026120535813177348),(2044,38387232159450402621153321),(2045,98412129689655),(2046,4280113054993776877613),(2047,118210252169382),(2048,66498963746517840032841861),(2049,1842007985816510510),(2050,1108020211259728038),(2051,30830597097011191943839748),(2052,31435871794169839217975337),(2053,3837161484502867968005),(2054,56630687752199),(2055,563013732344225877),(2056,1004372540053184550),(2058,35738154827793),(2059,4649079449018291306540),(2060,1035941177416278183),(2061,572025879938302012),(2062,90713736257556),(2063,572010485164728400),(2064,87970997739655),(2065,563005485268770889),(2066,572013784035156041),(2067,563013729055580196),(2068,572024229798355023),(2069,31435539509557940829028378),(2070,76169005104756330836492342),(2071,35062686146509021791985669),(2072,35062686146509020650971141),(2073,69826370871355),(2074,572025879535263803),(2075,549502932790730771),(2076,8302034753246343725201),(2077,143617668984422448746939432964),(2078,563013732344258651),(2079,563013732343963701),(2080,13221142548),(2082,436895898468458528),(2083,1842011282874712068),(2084,30829748429675369062522886),(2085,68727664713805),(2086,120960574365829),(2088,427877702889340951),(2089,52231164887063),(2091,554003234286264358),(2092,33551012273072582468943916),(2093,92919471194245),(2094,136189121869855490242397749252),(2095,6510272567),(2096,468430992672546863),(2097,287220829678269266493870317609),(2098,35061247124809994245414953),(2099,240187571441019951737509085201),(2100,905332389907071057),(2101,12953297046),(2102,436884902143926289),(2103,9335115478367811158180),(2104,14647097629632178044934),(2105,807168341448865030987638505513),(2106,122106193546838133239447581),(2107,2619671861042086060036),(2108,3468379727614158479364),(2109,9500898103172103058312315274605533783402658045956),(2110,3837377657284981858309),(2111,292768063861006357),(2112,15089828495700107870212),(2113,9408979023552627589310),(2115,17281911279381360920289159400036368392),(2116,522471439086608434),(2117,9408695262138332397718),(2118,572025878461669447),(2119,69827377684559),(2120,37480242601799905253621788),(2121,12839492374438441771036),(2122,98531217857769513652125702),(2123,14610258207224705490976),(2124,67793163373464086426130702044970409990),(2125,4612235521360380043309),(2126,2089311044680208033113542966165508),(2127,1139516820744306742),(2128,727940178934492589958258294790),(2129,123709890871453),(2130,1783457341564592145),(2131,1751952487889862727),(2132,3837242545447534395399),(2133,1139534415548391605),(2134,77078356066364781640458390),(2135,1139534413736353968),(2136,1825632291587963895034968969199622),(2137,20771540441269452626571073393193762860),(2138,563013732343971899),(2139,400220582430492951235215441899464352120836),(2141,9334903781686459678748),(2142,1143996777180692544),(2143,1393954482543712550708968228298584932986748956),(2144,67131490230869530513710367312277798918),(2145,1783494178157273166),(2146,17282032998587809092419628023616159748),(2147,1159774876231794246943745608293071878906494980),(2148,66498041341771702936240182),(2149,722988418703555085364703068164),(2150,30225949715258441121996806),(2151,6752310062980900307046),(2152,15053115172981817532478),(2153,292763115253374996),(2154,37479061866046405634015260),(2155,4021858607171692167176),(2156,2089335806503898648633961909624836),(2157,9408663734191759081622),(2158,563013732344012859),(2159,123315119636700629517918293),(2160,9500853508487851755403542096947454462464077398022),(2161,454899300049461268),(2162,2576173057811192995662985037332508),(2164,69825297096763),(2165,1159757182711809136869281867479920290063073286),(2167,70126220825214540153864254),(2168,1310743),(2169,10738188375),(2170,1639378441399271485),(2171,901257829137542566309928443924),(2172,76472859994735662764310556),(2176,69825297080375),(2177,139103052759068),(2179,77077433166142965033648156),(2181,400189345531952896199415125784769471758340),(2182,217707664891948),(2184,1148518521837502614),(2185,9445881522748866879669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x161465387191965 0xc8e361873a8607 0x34fc03c4329860a 0xeb675b851a80f3) (w 0xb0c72087a705d1 0x147c24fc7af2162 0x15a42ba8eed1cc2 0x1bb41d684ef8856)) (q (w 0x153e29a8533006e 0x1bb42a785770759 0x185c7c543ad8a66 0x201c405833d078e) (w 0x130c20582e90bf2 0xc16189350976 0x14cc37683c5184a 0x14642ba85690a6a))) (q (q (w 0xdc0788154878b 0xeb42998535078a 0x433480541558a32 0x436441243c59a92) (w 0x20041af83250d8e 0xbac407880d0356 0xc161840b05d2 0xb041388a328a9f)) (q (w 0x4cc78182eb0436 0x352486683c5035e 0x1bb428c81550a9e 0x14d42998037144a) (w 0x5562ba8569075a 0x3943ca8187212d 0xf1629980370186 0x1bb40aa851f0a6a)))) (q (q (q (w 0x85c81581ee8a9f 0x154e16082e10242 0x20fc196832b02ed 0x3e2a2a9c5530d8e) (w 0x87c0f782e1047a 0x5740c28f85043a 0x1e543de80070aa6 0x3dc06187930faa)) (q (w 0x24d426184c5104a 0x14cc01b80c30f36 0xb84852910a8aa7 0x1e4c3ea87950582) (w 0x5dc0c282aa8c2f 0xcb4195823b047a 0x1fb430b86c7107e 0x30c3cd88250f2a))) (q (q (w 0x2cc1959062865b 0xcb415f86c7107e 0x24d42628553104a 0x39843cd854f1dda) (w 0x55428f80c301ca 0xdc51286ed0ad2 0x5561d685350a66 0x3946a484910be1)) (q (w 0x55428e851b0186 0x14d429980370dda 0x55609f8079075a 0x398425d84911e55) (w 0x147428d85f101ca 0xdc1d681550aee 0x4fc37685350a66 0xc947c7415580f2))))) (q (q (q (q (w 0x1ebc40d85ef0d8e 0xc9621584671c82 0x78c1928b091259 0x10a445e82ff0602) (w 0x5c10d853303b2 0x1bb429a90790026 0x15dc2ba8569027e 0x47428c80790af2)) (q (w 0x25c43d442ff82aa 0x22e46d691108603 0x62418088c11162 0x86c0ec80f71062) (w 0x41e40758013002e 0xbfc0aa811d0a6a 0x1e42bc85770ace 0x12442f94189827e))) (q (q (w 0x30c8758d490302 0x3e1217fc0370032 0x124486385f30316 0xbfc75b8d4908fe) (w 0x14cc00c803720f2 0x1bb429a80c30a36 0x6240aa811d00f2 0x14cc00c907682ab)) (q (w 0x62637685350a36 0xbfe4608c5311a9 0xb0c3ce884d21ed 0x15d42bb8301880e) (w 0x6c428e851f05d6 0x43d442f43258dda 0x21342ba851910ba 0x14d401b83251cc2)))) (q (q (q (w 0x3124850432b8a66 0x436c468432d843e 0x76417382bd125a 0x3e0c50d824904aa) (w 0x17cc73b80a91896 0x3ac1968f85030a 0x1f5442688190362 0x4fc07b80370f26)) (q (w 0xc9407280dd1cc2 0x347c2998535006e 0x1e4195851b080a 0x329a054c1550dda) (w 0x39dc08f8485068a 0x347c2f886910976 0x2a42bb8d011776 0x39473080dd1032))) (q (q (w 0x14d42998037064a 0x2a60aa80790362 0x211c3e980f703dd 0x185413880371866) (w 0x41f48178c2b0436 0x15e483c8013002e 0x55403c86ed0aea 0x14cc29a80a9023a)) (q (w 0x22cc62d88e4827f 0xcae52482f0864b 0x146c2038e9120f1 0x55403c86ed027e) (w 0x3e3209fc0a9023a 0x6242f884070606 0x4fc2bb8d010a36 0x14d40618533006e)))))) (q (q (q (q (q (w 0x4740aa80790dda 0xbfc49740798152 0x6bc869858a8153 0x12143fa879d106a) (w 0x4762e780ef01ea 0x1a6c38689c51789 0x1bf4392875311a2 0x5563bf8916827f)) (q (w 0xb0465442ff827e 0xd2c6cc817f079a 0x20d45e2858b0716 0x1dfc40d87f50e1a) (w 0x159c17f8913119a 0xc0e218849e85ff 0x14dc26082ff1255 0x125c6bb85b3023a))) (q (q (w 0x16fc376851f0a3a 0xbfe232840a823b 0x42c208ec11d1259 0x4fa196c3f90862) (w 0x16cc0aa891f2206 0x39821d6c5bf01c6 0xcb4242853701ea 0x173c2e480dd07f2)) (q (w 0x4741d6892a879b 0x424a08ec92d00f2 0xd2c42585bb106e 0xb946308697183e) (w 0x14744248d7715c2 0xc485443ad8362 0x398424fc0f50a6e 0x13162e785c9090a)))) (q (q (q (w 0x6c40aa89cf080a 0x86a2a7c6ed0b7e 0x153c4954553805e 0x1bb403c83ad0a9f) (w 0x1e208ec11d125a 0x310a08ec11d0ba2 0x24b21d6c48518c2 0x159c495891f027e)) (q (w 0x17ce63885b30a3a 0x238c4688b131129 0x38c30bc92d122e 0x17ce2e885f30b7e) (w 0x147c1758c610601 0x24b2180c1b10a3a 0x6c424f83010a9e 0x1bb403c811d0be6))) (q (q (w 0x171c2e683ac8a9f 0x127c1808e610a9e 0x1bb408e85f30362 0x94722411d80f2) (w 0x2ff21d6c63d0603 0x14da2a7c70d076a 0x1e1448d45f381ea 0x246458988968d27)) (q (w 0x1c8649788e511a6 0x23723d3d1071245 0x239a3d5c7810efe 0xb92349c7ab0d26) (w 0x1e723d6c1ab06aa 0x101c72b87bd8586 0x147428f884905d6 0x1e3a3e1c5cf0362))))) (q (q (q (q (w 0x120c417853701e2 0x3323e9c4970b16 0x195441247ed81e2 0x12140ed86c7098e) (w 0x18fc738883d011e 0x1c3cd80af0f3a 0x4cc1a181350fda 0xafc1748d771cea)) (q (w 0x1bb428e851f092e 0x14da003c9810356 0x28343ca830301e2 0x1f4c2dd85bd1f5e) (w 0x147c6bb8497000e 0x39d437681330a3a 0x78c7b24007857e 0xf3429b8309011f))) (q (q (w 0x37415f80f70b9e 0xc2404f808e8607 0x398415f80f70a6e 0x3c02047c0dd0f2a) (w 0xc2418381e30ec2 0x424c2e8808e813f 0x1bb442d83030a36 0x1c730883901c6)) (q (w 0xafc73a813300f2 0x1e03c85bf023a 0x23e630854b0b15 0x23c181c3030a35) (w 0x398441c80e30362 0x3ebc7768c42811f 0x39843ca808f0b76 0x1c0d8898101ba)))) (q (q (q (w 0x47415f81331cea 0x1212003c0790dda 0xb0c3ce808f8b9e 0x19541078464823b) (w 0x162e40788210816 0x85610a820f0505 0x1fdc29b85cf1fed 0x15dc54a811d05d2)) (q (w 0x147c6bb851d0b02 0xa74279411d8dda 0x20a40ee8465043a 0x1fcc35f843100aa) (w 0x212c75644f3941a 0xbc232840b101a 0x13cc26084bd0a6e 0x6ac36182c105ba))) (q (q (w 0x203441242dd893e 0xd423286550816 0x14dc25e84c7005e 0x1cd43fb84f30d8e) (w 0x6ac16e82e9068a 0x15dc54a811d093e 0x147c6bb851d0b02 0x28cc870411d8dda)) (q (w 0x1b14160835704e2 0xbac172821b043e 0x47400081af002a 0x147428f8d770b02) (w 0x1264262411d8dda 0xb7c36185190e86 0x160426242dd85c2 0xb8416e851b05bf))))))) (q (q (q (q (q (q (w 0x1dda16ec11d0dda 0x1d12170c70d076a 0x57c05844f385c6 0x85c02e853704f6) (w 0x47c75790a10876 0xb9c1a283570fca 0x1e3c3d0879b09e6 0x126424d87930faa)) (q (w 0xf34205847f0922 0x394730880f1032 0x146437682dd01ba 0xf34506411f823a) (w 0x1a543a244f381ca 0x1194205880d1096 0x130425e8537005e 0x6ac28c80e509e6))) (q (q (w 0x329c0b5849f05c6 0x146408f849f05c6 0x1e4003811d0dda 0x23e730808e823f) (w 0x1d86218805508c5 0x1e862c0829b2165 0x1f4e1e7816307a9 0x173c3d0c6ed0f42)) (q (w 0x9cc0c881728feb 0x1c6c35f8121053a 0xcc10e881d0d8e 0x14dc0188039086e) (w 0x12143e287c101ea 0x152c2bb86ed2186 0x23c3fa85cf0b02 0x160416f81ab05c6)))) (q (q (q (w 0xb7408f851b0a96 0x1e4376811d01ba 0x1f0a08ec007152a 0x6c4680849f098a) (w 0x1c03c86ed023a 0x131c3ce858a823b 0x14dc7fb80f1097a 0x160439a87f70d8e)) (q (w 0x26046bb82e90aee 0x4cc54a851d0a3e 0x47e15f8e750dda 0x430a16ec1e30ca9) (w 0x13163ca82df8b9e 0xafc73a811f01ba 0x1e408f83030266 0x39d43768133000e))) (q (q (w 0x285a08fc11d057e 0x1f940ed8a1b04e6 0x3741a283570f36 0x47c0d8898105ce) (w 0x47415f81331cea 0x42da003c6ed000e 0x47629b8afd08ba 0x47e205879d0196)) (q (w 0x232c46e8c5f116d 0x3bc06643039232 0x94c10f40cd8232 0x117621885f28233) (w 0x1f3a2c5c001141a 0x1194865840b101a 0x12f429b802f006a 0x14da2f9c0010982))))) (q (q (q (q (w 0x10c402a90cb006a 0x17cc40d8a0d0f9e 0x10dc83945f38002 0x1d8407a8f330a6e) (w 0x36c0708c91093e 0x1fcc84887cf1026 0x2d023e1c5191036 0x2c9452687f593da)) (q (w 0x234c4978705059a 0x280a3fdc8bf1242 0x200e2e485cf0be6 0x30c3e787d90239) (w 0x200c5c885f3141a 0x4762e485cf0032 0x554403c7012225 0x22f43fd892d11a2))) (q (q (w 0x22cc39282e082ab 0x127a405c8c11162 0x36c64848298352 0x20be682849e905b) (w 0x1c03c85d102a9 0x22cc3c0880a82ab 0x16fc0aa48359182 0x42c47e3415580f2)) (q (w 0x2d5429b81e3058e 0x20de07b85cf15ca 0x20f66f5813b07a5 0x33640182c70199) (w 0x35dc57281e1106d 0x1bb428e851f092e 0x1004420843a90d3 0x1fcc06688130006)))) (q (q (q (w 0x173c29b85f32122 0x147c24b8d7701ee 0x3c22001c6ed0a3a 0x33650487090d62) (w 0x23824e7c0f117b1 0x1c044b8896f019a 0x641968f64819b 0x28ce00984669407)) (q (w 0x124c4968f311612 0x280c28d87c3105a 0x273c0ec81e103c6 0x10a4376839515ca) (w 0x1232521c0f70a6e 0x22d43078b0989ea 0x164444180db065a 0x2f666ed85a10b4a))) (q (q (w 0x1d5c2c183791105 0x2f6428d85670f86 0x22cc4e386fd0e4a 0x1a4c45b88b91182) (w 0x239c0d182fa8f87 0xfba5ecc6931236 0x245c5f6c1a3155e 0x2f6434988e306e6)) (q (w 0x1bb407b85370f86 0x17442e785c91486 0x1f0e49585b30006 0x784521c0312195) (w 0x7845218536984b 0x290e3e4879301f2 0x30ce0a0813907a1 0x1c621c7c302a9)))))) (q (q (q (q (q (w 0x1abc2464c4980f2 0x2f665ec88c09897 0x312e3848c4b1e11 0x30ec852824b1851) (w 0x309483982c50f96 0x280c1968e75093e 0x290e00c8a431026 0x3122519c4931465)) (q (w 0x39a612c20b0e5e 0x3092624cf2d190a 0x309610580790b7e 0x8e4620825117c5) (w 0x20643fc87db06ba 0x3eb429b843b1026 0x1edc3e681bc8473 0x31463768e168ff3))) (q (q (w 0x316610585bf00f1 0x14dc01a802f2195 0x4c409b817298b7 0x1e6413987450263) (w 0x92c3dc80e7068e 0x432c10e87c70f9e 0x14dc01880330072 0xce002849f01ea)) (q (w 0xd1c7c290a50161 0x5b47d690c50f2a 0x1d12058c0c302be 0x208c363871b0472) (w 0x10ec06d80c71026 0xcc05885371406 0x12441fc84990936 0x642e785c9023a)))) (q (q (q (w 0x55403c86ed0a32 0x316a019c20b000e 0x1edc3f887cd0982 0x1400080e70f66) (w 0x3a0459289ec8163 0x185a0b6c8c3059a 0xcc28d85850ba2 0x82c03c86ed02aa)) (q (w 0xa2c524403398b2 0x1e0c0d18bed07e6 0x1e0c3dbc7790473 0x22f43e6c92d122e) (w 0x204e4e7838b11c6 0x174400c85b31006 0x82c03c800718b2 0x19f450348238066))) (q (q (w 0x238446b87050c32 0x1f32501c8b311be 0x16cc52189cf0716 0x280c2e485cf0ba2) (w 0x1e4411848f07f2 0xfdc01980f70a6e 0x82c0038c2518b2 0x1f361058007117a)) (q (w 0x119a411c71b1819 0x280e0098e431e6a 0x1f94501881301cd 0x7840ed8fc71046) (w 0x1ed440e88271892 0x16048618b910fe2 0x173c3e185370b0a 0x16cc00380f70ba2))))) (q (q (q (q (w 0x1f3428d854b18b2 0x82c03c86ed0066 0x2bf406180e68067 0x642428a0d0f76) (w 0x5b60b688de8f87 0x2c9454389ed134d 0x237c47382cd0e0a 0x2b746b647cd9186)) (q (w 0x2344166870d076a 0x204e48b81a30f06 0x23dc0d18ad513dd 0x1f34409891b217a) (w 0x1c08e83f9117a 0x1904612820b00f2 0x146c0978c590066 0x1e42e886ed0b0a))) (q (q (w 0x20cc44c47cd8416 0x68c447481391aa 0x20cc447481d832a 0x2abc3db48279196) (w 0x209c3c1881d0f6f 0x1e9c0b687051026 0xfcc36f8ad282db 0x1e0c38683b505c2)) (q (w 0x22c445989c71182 0x1f342e8816d116e 0x82c03c85b3000e 0x1f3662c80330c82) (w 0x58c0b880a713a9 0x2bf429b84910936 0x1e407b88030616 0x82c0038c851e62)))) (q (q (q (w 0x146c0f18f2d201a 0x40346428f310b0a 0x1bb43e681e31e5a 0x310c019820b000e) (w 0x82c003807918b2 0x29e2bb8e8e8067 0xb3457b875d111d 0x244c45b88cb0e0a)) (q (w 0x29c471820b000e 0x2c4c44141718066 0x2bdc0b688b11182 0x1e42d9800702e2) (w 0xcc05388e30416 0x1fb40b489ce82db 0x21047e34171858e 0x1c03c85f3065a))) (q (q (w 0x173c29b81710416 0x1e46bb851f01ee 0x5b428e85810416 0xa0b6c0330dda) (w 0x1e40b681550b7e 0xe019820b000e 0xa019c7050eb9 0xe10580790ba2)) (q (w 0x146c3a284990239 0x1e4376858506a6 0x556001820b000e 0xbd408e833b02d5) (w 0x221444882cd0e0a 0x5b607a8fac82d7 0x5c64898b591195 0x1424f87f901cd)))))))) (q (q (q (q (q (q (q (w 0x1f366a1800e8937 0x1f323fcc2f103a2 0x65c3fc88ef15aa 0x30445e816b02e2) (w 0xcec1a8849b1e62 0x4741fc84990e8a 0x55462c800700f2 0x82c001851b0032)) (q (w 0x2e1c007411d8dda 0xb343828b25150e 0x5ae44288911132 0x126e3d082a10fa5) (w 0x1b1c10b864b1049 0xd4439a8ca9037a 0x206c3e5849b0682 0x31c29b84c12186))) (q (q (w 0x1c3768f311f5a 0x82c03c854b0006 0x173c85f41bd8b02 0x390c3d0c29b0542) (w 0x160405881bd0fa7 0x1e4376811d0a96 0x3164001820b000e 0x2b5c00140b182aa)) (q (w 0x273c82e411d8162 0x146c00c839515ca 0x82c00180070dda 0x2b920aac11d0162) (w 0x2c400181bd03c2 0x16043e98155023a 0x1e4376811d02aa 0x2c662c80030416)))) (q (q (q (w 0x202408f87f70a6d 0x12143e787d901de 0x173c5c88803103e 0x173c24d411d8be6) (w 0x35dc28f8007023a 0x160457b80a700f2 0xc37680b10a3a 0x1e8410f411d8416)) (q (w 0x2bdc053801b002a 0x2c428e85810a3e 0x82c03c80030dda 0xe4c3f2411d823a) (w 0x2c4434811c823f 0xe105800300f2 0xe0018c251255 0x2c610e802f0a6d))) (q (q (w 0x4c429b827320e5 0x1e5404981e501ea 0x24e40f86bf102a 0x187c24f87e30d8d) (w 0x4762a8903d0c4e 0x6b431380930e89 0x304c40f8795093e 0x1e4003811d0b9e)) (q (w 0x340407080db0416 0x304c28d80031a3e 0x3ff41ae40938dda 0x1cdc77f86be823b) (w 0x55639b8efe8263 0x14dc26081311f8d 0x189c348849f1f5a 0x329c39f87450e36))))) (q (q (q (q (w 0x3404105800700f2 0x1bb428d84071a3e 0x1c6c08e41318006 0x31c7e386150d8e) (w 0x200429b80e7000a 0x207c242816d0f6a 0x1b1c0638f30837b 0x40f4313861f093e)) (q (w 0x173c0de449b8aa2 0x1e400381310936 0x347c68080930416 0xc376851b080e) (w 0x9e40b940939d1e 0x6f6641821704f6 0x6440de82ab17c5 0x18548508fc700b2))) (q (q (w 0x31c06286c70c42 0x1fbc29b80e7000a 0x5b43da87d70f8a 0x1cc42a5881f090a) (w 0x1f620b6c5cf0d22 0x40bc30a90a11722 0x5b40008013002e 0x160403c86ed148e)) (q (w 0x1c00185770b0a 0x5b604985190416 0x2560c8809502e5 0x87405180ab02e5) (w 0x30fc04a8b1b00b2 0x1f141ae823d063e 0x3f1c3d887db1002 0x31429b84c12132)))) (q (q (q (w 0x1e42a580050186 0x18a430a86c50b02 0x146439c862f035a 0x1c04985770b0a) (w 0x25600186ed0416 0x39c3d985cf0fe1 0x5b439c8c2b012a 0x160403c854b0dda)) (q (w 0x82c00380030b0a 0x9e44c340958126 0x1c5c60c821704fa 0x40bc30a90a08147) (w 0x39c0008013002e 0xb240aa87e482db 0x18ac39886910d8e 0x1cc45ed41558c2a))) (q (q (w 0x15dc2c2861682e7 0x189c0aa41918126 0x32c08e85370e7a 0x47630a86c70592) (w 0x31ec7d890350fc9 0x188c05181ef042e 0x32c0b986c70e7a 0x1408e8fc70a6e)) (q (w 0x28e40d88550e2e 0x1b1c39e83210595 0x1e7424f86230c4e 0x437c3ed88010146) (w 0xffc0c885cd0e2e 0x160404a851f080e 0x1bb4049854b0b0a 0xc105800700f2)))))) (q (q (q (q (q (w 0xa04836805c8127 0x140ef8ab9043a 0xd44073907b0fce 0x4c43d287b51952) (w 0x206c68f8c45080e 0x31440538faf090a 0x1bb42dd85b50aee 0xc680800700f2)) (q (w 0x17410e40958416 0x1afc3d28ca9181e 0x3f1c39b881f1036 0x30c29b84c100bb) (w 0x77405840a3800a 0x1fc43cc8ca90982 0x39c79887b30f72 0x101c1a8849b0146))) (q (q (w 0x347c28d8c450262 0x1c03c86ed1d1e 0x28e10580031a02 0xda4058cb271f65) (w 0xbdc17886cb06f6 0x232c447870d059a 0x172065c8b71236 0x5540d6862721ba)) (q (w 0x206c07785371f8e 0x1bb42e780050a96 0x28c1058d0100f2 0xc1ff84070126) (w 0x41cc86e8ca880bb 0x79424f85370c4e 0x206c40a879501ea 0xffc02e85cf103e)))) (q (q (q (w 0xc68086ed080e 0x1e404980a30a96 0x1884314405d8416 0x29208ec61502aa) (w 0x4c610b83cf04f2 0x43046548163065d 0x1cc439c80590262 0x1f5c40d862f2142)) (q (w 0x3f1c24287b1103e 0x852098c54b0982 0xf4c0b090870d52 0x1afc6548399181e) (w 0x6b43108a470682 0x215408e8fc70262 0x31429b84c11036 0x152c00280c3018e))) (q (q (w 0x1ed43eb816c818b 0x17428f80c505be 0xc68080070dda 0x1e404980a3012a) (w 0x82c03c85d10416 0x85c13c87e080bb 0x127c757879520fe 0x36c07086270d22)) (q (w 0x2bdc68f851b0e8a 0x1742c283531826 0x17604980030dda 0x78c049c5c91f8d) (w 0x347c68080051e5a 0x1e4260800300ba 0x95c10e40958416 0xc4162830b035a))))) (q (q (q (q (w 0x1ed473a81e1093e 0x14dc04a80e71e62 0x147428d84071eae 0x17410580070dda) (w 0xe7c35f40958006 0x28c0d68c788147 0x78c2608fc707fe 0x3cb44e7853703b6)) (q (w 0x3404376800501e2 0x1e42a5800300ba 0x127c26240c58416 0x254062820b00f2) (w 0x1e208ec003080e 0x254062820b098a 0x28a098c003080e 0x14dc18584c1074a))) (q (q (w 0x6b409880f903c2 0xc02e8d01023a 0x82c03c80950a96 0x34040518ac4823b) (w 0x76c2e7800300ba 0x1a443628f31190a 0x1c317862d093e 0x31410580790a96)) (q (w 0x17408e851f012a 0x1eca098c6ed0006 0x3d5c0738537214e 0x47428f8131002e) (w 0x1bb404a854b018a 0x3404105800700f2 0x2b204ac00300ba 0x1a4441180ad9d5e)))) (q (q (q (w 0x2b2062c7950c3e 0xd6c3a140ad8f2a 0xd1c31580ad0d82 0x207a056c49f018a) (w 0x1e46808627207a 0x36c07080ad0f2a 0x161468f851b15ee 0xc376820b012a)) (q (w 0x16143a240c580ba 0x9cc194411d8dda 0x47409b813d13aa 0x76c06284bd0992) (w 0x6b403c87950fc2 0x2b431386231046 0x347c57b80db01c2 0x2542c2851b0416))) (q (q (w 0x316376800300ba 0x189c06283231ce9 0x146c06d80e1015a 0x2542c28af71a3e) (w 0x176001805d0dda 0x20d204ac6c516a9 0x17444188721213e 0x1bb428e80db0b7e)) (q (w 0x82c03c85b3000e 0x35ac49340ad80ba 0x31684f832b11a6 0x1e0c062880b117d) (w 0x230a054c3030152 0x2a445988e51fd2 0x1e5424f81e50352 0x16cc2e785c9103e))))))) (q (q (q (q (q (q (w 0x2b42e880a98b7e 0x1c03c8407080a 0x146c02e80030416 0x130404940ad8dda) (w 0x3c4796853703c6 0x172440f4093800a 0x28a062c4050b9e 0x130483982730b92)) (q (w 0x79429b830b035a 0x1e5407c81e1093e 0x101c04980c5102a 0x1bb468f851b080a) (w 0x1e405680938006 0x9d446e40ad8416 0x47641a88be818b 0x3ec3bd8ad5001d))) (q (q (w 0x68c6db90ab01fe 0x2d2456f4131a192 0x239446188e70d26 0x36c07080a8827b) (w 0xf2409885830a3e 0x1bb4062811d027a 0x2b42df85670b66 0x1c001861d00ba)) (q (w 0x1e42e8820b00f2 0x20b428f40a98416 0x42ac4b9892e823b 0x3140d180790b66) (w 0x174056856718b2 0x22fa098c20b000e 0x1e42d981311bb6 0x2b42b38c59018a)))) (q (q (q (w 0x4c6105800700ba 0x794639902f2139 0xc376861517aa 0x239406688e6827b) (w 0x1c06281311166 0x31642b3805d0b66 0x2b42a580a9027a 0x1e42e8820b00f2)) (q (w 0x3e7434f40a98416 0x2b60a9875b096a 0x1a7a062c05d1255 0x25d4303875309f6) (w 0x4c6380877f0e4a 0xbd47d98b271411 0xb343868725149a 0x4f638088cb1236))) (q (q (w 0x16442d08c4b119d 0x36c3ca813103ca 0x18742d98caf118a 0x101c68f851d18b2) (w 0x146c20285cf103e 0x1e42e480030dda 0x29344ce41558416 0x1dfc0aa82cd02c3)) (q (w 0x1c0410580790b66 0xbdc414879482ab 0x23543d482cd01b6 0x172440f813d02aa) (w 0x1e42d987010b9e 0x1014203851d18b2 0xc376820b0a36 0x82c00388bd018a))))) (q (q (q (q (w 0x55610580790ba2 0x3f1c23c86410d0d 0x4c451a416d8852 0x1c2446786150c52) (w 0x1d4c1b5868d171e 0x23543bf872512de 0xf0c30e85b30dda 0x24b20c8c7010ace)) (q (w 0x130429b80eb215a 0x1dfc4ba899c835b 0x20bc41641bd859a 0x14dc24f816c83bb) (w 0xbdc54980eb0352 0xffc47b820b1c0e 0x160c0ee851f07ee 0xb340d681bd0f52))) (q (q (w 0x31438089170322 0x2a4001861d0dda 0x31640aa85670a96 0x22f410580790b66) (w 0x1e42e8820b000e 0x25463940078416 0x17400186ed2122 0x152c0038c590152)) (q (w 0x2b2001c20b00f2 0x1761bf87250e02 0x1c105809300f1 0x324441b851e8127) (w 0xc4e781e10b06 0x1bb42e7839515ca 0x24c2a580070152 0x245a001c20b00f2)))) (q (q (q (w 0x10dc3ca40078f06 0x207c29b80e101b6 0x1e63768d010a3a 0x3984049c2bf1ce9) (w 0x2a668f88f6812b 0x2b600188af1502 0x245a062c1a3122d 0x55600380c50f6e)) (q (w 0x5b63c181a30f6d 0xfd40c8c36f1281 0x25041f741ad87e6 0xab41598a4903bb) (w 0x24c44e41ad835a 0x12144408e611626 0x226c680851d152a 0xc37688ad114a))) (q (q (w 0x271c54a881c83cb 0xdd44a041ef8b7e 0x23ca10ac3f307ea 0x7be0f78a811a3e) (w 0x68c5408d1f11e9 0x5540f281ef1232 0x16fc2e785c90b66 0x246c0d180ac82ab)) (q (w 0x2b647185bf02aa 0x25020aac7051a8d 0x7961f783f50566 0x214a0f7c0031155) (w 0x2c2c19d851b07ee 0x24640e387051b1a 0x5b437685bf1226 0xf3428d416d8b66)))))) (q (q (q (q (q (w 0x22540ca8a8111e6 0x8f637688bd01c6 0x271c12bc0e31039 0x7bc0b6823c84eb) (w 0x14bc7a2416d815a 0x2c2c19d8852847b 0x9ee0e387051b1a 0x23dc13d83cd1181)) (q (w 0x16fc48d81a31502 0x24bc491851b07ee 0x7bc05686ed02da 0xf3446b416d9d1e) (w 0x38c44389cb1502 0x146c1fb827b1166 0xc44f88e511be 0x2b40b685bf0dda))) (q (q (w 0xb3c4ca40ad9d1e 0xdcc17882f51356 0xd9c4ca416d8e02 0x183c2c88b088557) (w 0x347c4508ddb15a2 0xb2600188a50346 0xb2e4a0899507e5 0x1e040f2837706ce)) (q (w 0x9d60b6827505bf 0x1472181c1a305bd 0x16fc164827584ea 0x16cc05687810dda) (w 0xde42d2896a8593 0x8e444d80e31102 0x36b44a087790a3a 0x1bb445388a50dfa)))) (q (q (q (w 0x16fc13a87810006 0x2b42d986ed0592 0x53c19b89948473 0xde42d289f107de) (w 0x1a4c5ec80e31132 0x3a7a13ac91b0346 0x26544d88eb50e52 0xdcc6a882ad100a)) (q (w 0xebc4ca42c98e02 0x2ec2191c3f507de 0xc8c1b38b51132a 0x8f413a851c8653) (w 0xc3768239115e 0xb3c5c74239815a 0x109c5ae423d8db2 0x1d409885a10c06))) (q (q (w 0x1c244708afd11ae 0x71c0e2836b171e 0x3dc11e82f705ea 0x1c0446e85b30a2e) (w 0xc44f88071186 0x1c0411e82f484eb 0x2bf44704347900e 0xdac5c780f70e12)) (q (w 0x9d454088d7068e 0x227c2d988071186 0x1c9476342758006 0x3c344e5860a86bb) (w 0x9d445980e3110e 0x239c74788dd0b66 0x8e42df80ad0d26 0x8e63648992815b))))) (q (q (q (q (w 0x9d66228d750fc9 0xf421e4c6270375 0x9d613a83d504e6 0x234c213c34d0e89) (w 0x9ec46644379162 0x1a0c0aa427b91a6 0x55649088f5038e 0x21fa24dc6c305cd)) (q (w 0x273c07344c5831e 0x12141ca8ad70f76 0x17ce038886e8993 0xe43cc83930615) (w 0x185e0738f310f66 0x187c32587e71041 0x273c79686c70726 0x3d5c29b8617018e))) (q (q (w 0x40f46538f5b06a6 0x31e2e784c90aa2 0xb6c0568c4511a2 0x3a3c376851b0032) (w 0x273c82385368993 0x12141ca80f715ca 0x234c2a8c5cf0b92 0x146c00c80ad0992)) (q (w 0x2d52264ce8f0dda 0x185e3768f2f0d86 0x10141fb827b02aa 0x556376851b07f2) (w 0x55445686171139 0x55605680030992 0x233a13dc67f1bd1 0x131c31c864f0cfe)))) (q (q (q (w 0x189c27988cd0982 0x1b0c36082e70352 0xd34346873f194e 0xc44e88b1086e) (w 0x55428d83f70a3a 0x3e92264c6ed015a 0xd3473982e70c4e 0x37404982bf084e)) (q (w 0x31c376851b0a3a 0x146c00c80030992 0x2b43768c450a3a 0x126430b8436818f) (w 0x2b40aa851b018e 0x192c0f640c78dda 0xcf41a487e4886f 0x234c42d88be8993))) (q (q (w 0x31e0568155018e 0x1a0444a80791249 0x1d45408479032e 0x23cc376851b07ee) (w 0x10a42608531122e 0x1e668f81ef0b7e 0x276c0ec8b431249 0x1e429b80eb1c5a)) (q (w 0x24b406381ef059a 0xc4c18c89c480f3 0x247475e81f9001e 0x36c0b587c3032e) (w 0x207c2c587950182 0x248c489870d0b9e 0xf0c0f78e4900f2 0x146c00c82fd0b7e))))))))) (q (q (q (q (q (q (q (q (w 0xb6c0568e8f0dda 0x2a0203cc0c7059a 0x229c4778891032e 0xd4c0b882f50e0a) (w 0xfe424c87450676 0x16fc0018079080a 0x1bb4056851b05fa 0x1e62e480c7059a)) (q (w 0x189c0aac49b0e7d 0x1bb445e8427069a 0x19f423288a082d7 0x193c31c802f1152) (w 0x12f426381a90a6e 0x1b0427982e70982 0x1cfc653808f0d86 0x109c1a6868d0932))) (q (q (w 0x5ac1fb889b114e 0x3a3c376851b00f2 0x22ea0b8c003015a 0x30c3e185371d86) (w 0x207c2c5879501b6 0x2e8218cc8b90032 0x22d43a28a81032e 0x172418c83f90932)) (q (w 0x1e40b588b70b9e 0x16fc74786ed0a36 0x5c60638171015a 0x1f3c017880d05fd) (w 0x130425e81bb0a6e 0x1b0c2798e7305ce 0x126439f8ca7011e 0x5ac0b88427069a)))) (q (q (q (w 0x3a3c28d801900f2 0x1e605680030dda 0x2c9c24381f90d71 0x27147d980890626) (w 0x71401582f104ce 0x65c07d8387001e 0x2a0469381130342 0x1dec03a82cd0e1a)) (q (w 0xc45683c307ee 0x16cc376861d0a36 0x1e448c892f015a 0x2482044c0c70b7e) (w 0x22b406380891c92 0x23d2044c00300f2 0x225c0cb8a81079a 0x22fc28e851b01c6))) (q (q (w 0x1e445689190112 0x1e600186ed0b7e 0x3632044c4310a6d 0x154444e40c786fe) (w 0x2d720b5c0ad0006 0x4c4089860301d6 0x235451a80751502 0x15440b8c3f7027a)) (q (w 0x16fc03c80ad0b66 0x1874202840702d6 0xbda0b5c6ed0a36 0xbfe0e38701047a) (w 0x227446588cd0efe 0xc661e1800311aa 0xbfc585874d0c79 0x13ce38081c71b1a))))) (q (q (q (q (w 0x277c1a38e971121 0x1c9427989130efe 0x3fec17b43478786 0x7bc1a38923038e) (w 0x146c1fb87010b66 0x1bb42df816b0632 0x2b603c80ad0b66 0x2c6392870d0161)) (q (w 0x22bc452877f02c1 0x58616687010006 0xbf409e877f100d 0x146c7038b92827b) (w 0x27bc16686ed1c92 0x16fc0b08b9b027a 0x16cc38080ad05fa 0x20434f407980f2))) (q (q (w 0x2b60a9875b00fe 0x22520b0c6a30ef1 0x38c48b816b832e 0xd1e54088f28633) (w 0xc641e685319156 0x1bb445e851d0a36 0x1e603c85bf0006 0xc4a058c0b11411)) (q (w 0x23d218cc00f03ee 0x1721e6c8ad1502 0x1e0c6bc40c7818e 0x227a2c5ce1506e2) (w 0xd443f246039ade 0x16045c883d1181e 0x16fc48b46178306 0x18a61a083d08c3f)))) (q (q (q (w 0x221c43283950c2e 0x5ec0d181970342 0x71c13d464b8b0a 0xfdc51386878e0a) (w 0x159c2c588e28d53 0x274400990868e53 0x1e42c0854b0802 0x185c47987318a6e)) (q (w 0xe545aa8551058a 0x7bc07b8a810e52 0x1604468864b0b7e 0x6b2394c0790c3e) (w 0x40e444447378f06 0xb1430b88650e62 0x221c1ca8b550aa2 0x7bc32587290e6e))) (q (q (w 0x16142c088d101ee 0x16fc03c85670b66 0x6a44e446178c3e 0xbfc17b88cd02e2) (w 0x8f4001889d0dda 0xdac5c78709119e 0x1e42b3870112de 0x234c864877f0b66)) (q (w 0x187c2df80790ace 0x24c444041718c2e 0x1dfc4b789af0676 0x22b430187250e02) (w 0x8f603c85670006 0xbfc57e813111ad 0x68c472877f019a 0x1afc1a78930819b)))))) (q (q (q (q (q (w 0x147c1968fc703ce 0x14dc01c82c501c2 0x2b945aa89cf0aa2 0x160c0668131872a) (w 0x16cc3768197112a 0x173c03c854b0ace 0x2392066c23d01ee 0x221a063c58b018e)) (q (w 0x31e063889712e2 0x108c47a84f311dd 0x31cc0088a8108ce 0xe43628f310026) (w 0x2d544e7851f0a6e 0x31c1e1839515ca 0x42442478493092e 0x3dc2b386ed0a2e))) (q (q (w 0xbfe3bf860a818f 0x160c098873711ca 0x3dc11e80cd018e 0x173c30f861702e2) (w 0x152c2b385b30dda 0x1fd2063c5bf00f2 0x2c2066c1bf038a 0x24643808a3b06fa)) (q (w 0x229406680cb0b0a 0x16fc03c85b30006 0x2c606382cd05fa 0x32e56a89ed0221) (w 0x14da098ca3f1975 0x2714683417181d6 0x1c34166837b1496 0x27140678318847b)))) (q (q (q (w 0x53c17882631682 0x24e438682cd02a6 0x27141b489a08633 0x8f418c44f38776) (w 0xda449c800e847b 0x24dc18980fb03e2 0x3af438682cd09e6 0x39fc1784319832e)) (q (w 0x42c4e281bf0aa3 0x1c3416689db0626 0x1d418781128b17 0x10bc35188890efa) (w 0x7e44498b431572 0xe1c448858b03b2 0x276a301c70d1c92 0x68c301461783ee))) (q (q (w 0x6fc03585508c07 0xc4c07d89c5001e 0x154638682cd13b6 0x15440ec81f91e79) (w 0x2a0475e88911112 0x7bc18c86031c92 0x31c03c85b30b0a 0x6f445646038162)) (q (w 0x1a8c772464b8006 0x1c34075830f1d1a 0x2a5c47a472983b2 0x7e449387291b46) (w 0x65c1c3858b03b2 0x192c17e87fb0346 0x159c0588603037a 0xe1e06385b300f2))))) (q (q (q (q (w 0x7640fc8a97124d 0x3af41e685510b17 0xe1c17e80030ff6 0x2c4301864b037a) (w 0x1e42b385b3018e 0xd941ba82ca8163 0x6f63c180c783ca 0x7963bf8a1906b9)) (q (w 0x1afa058c0b11179 0xa7c15282cb871e 0xa7e1a683d507a2 0x2e041d283570145) (w 0x28e242809512ba 0x39e21aec0ff1351 0x1e5416182e9067a 0xe1e28f84070c2a))) (q (q (w 0xb0412583990d7d 0x366417283d507a2 0xf360bf834b01c6 0x230a2a8c7c70375) (w 0x180e44e8885037a 0x192e4408b13113d 0x17a444289cb0c05 0x68c0cb88868c07)) (q (w 0x3d404488d68e53 0x2382044ce611502 0x1cc6513842f1cbe 0x1cc23a1ce3f11ad) (w 0x35ec4f6874308b2 0x10043ca47318852 0x3ac07780f50e86 0x2244e887310a6e)))) (q (q (q (w 0xc301864b037a 0xacc51440898e52 0xc8c17083f316a6 0x221c3d0c783076a) (w 0x160440f84850112 0xb6c03c854b0e5e 0x192c2d985cf0162 0x187c39480030c06)) (q (w 0x22417f87208113 0x1e42b385b30e52 0xa7a044c61f0bd2 0x1ef214fc1830b02) (w 0x23c28f82e90802 0x173c24286ed08ba 0x219c81c88a0811f 0x16041a6808f068e))) (q (q (w 0x159c2a585cf053e 0x23e0b580030b66 0x1e4058861f0112 0x2f141dd81e4853f) (w 0x79638688ad0efe 0x14121a3c2ff11e9 0x1dfc784860d09a2 0x1e8c02d809d1256)) (q (w 0xd1c22e84670f26 0x39406e81e51502 0x123c24984970a3e 0x1c3414f85cf2122) (w 0x16cc00186ed11a2 0x5ac2f4854b0ace 0x79603c80b10c3e 0x79404782ff112d))))))) (q (q (q (q (q (q (w 0x159c2d9808902d6 0x22630f80b100f2 0x3d542b280fb024d 0x13d427d86b9091a) (w 0x1b3c0d188d70c0e 0x23c22c8ab6811f 0xeec1dc8e670dfa 0x1dfc38687730eee)) (q (w 0x239444f88c30e4a 0x4bc2b385b30006 0x2242c280b101c6 0x23e30f81a300f2) (w 0x23c0f2c5cf0799 0x2242c180b10a96 0xb7c469408f80f2 0x153c44f429f9186))) (q (q (w 0x23921a3c8ad113a 0xd1c14f82ff0f42 0xb6c2b385b30006 0x1614058812f0c3e) (w 0x79404780790112 0x1e42a580890b06 0x173c05140898162 0x22403c85810a96)) (q (w 0x10dc363408f8162 0x2543c9883f0faa 0x125c28f80e501ba 0xc2429b83a5073e) (w 0x173c07b895d2122 0x1e42a58003011e 0xafc049861f0bd2 0x23e05886ed0112)))) (q (q (q (w 0x1f1c36386230375 0x1fb43ce878f107e 0x6c1a1813506aa 0x16144c082e90a3e) (w 0x24c15f808f01c6 0xc37680b10112 0x28ea03cc0790a96 0x24b2044c705038e)) (q (w 0xde4191407980f2 0x12d4043408f833a 0x1b7c0df80ad0eb6 0xbd46c6815305e2) (w 0x28e1598d5e812b 0x2b637683ff09dd 0x227c29a80eb168d 0x2c6001889b113a))) (q (q (w 0x239446188071165 0x79626b8772826b 0x17d41a3c17b0221 0x297426d85e28773) (w 0x271450e43cd978a 0x14d407583b8886f 0x22040ca83d68773 0x117644e889f115a)) (q (w 0xed421b81950145 0x2252051c8d3112e 0x3ac05182df032a 0x238c001845d0a6a) (w 0x34fc1dc85770af2 0x2cc36340a380f2 0x3c3a059c79d0c46 0x1bb4277842b015a))))) (q (q (q (q (w 0x3c1c05940ad8aee 0x2ce28f82eb05d2 0x13be38684f3126d 0x22b44698897117e) (w 0x22044e0889a89e7 0x270446844f5913a 0x6fc51d460d917a 0xdf65a0870106fa)) (q (w 0x13d430688851106 0xc07b80eb09e6 0x36fc2bc85770a6a 0x247a279c0790146) (w 0x11dc7e38683070e 0x17e484b84e30976 0x147c1fb85330852 0x23cc03a81870dda))) (q (q (w 0x15a42998037078a 0xdc05685750aee 0x36fc27985330a6a 0x28e0f780790146) (w 0x230c45881a30e6d 0x33419540ad9196 0x3361668af103e2 0x1bb47248da314f1)) (q (w 0x14d40758b47070f 0x10da23bc0b1015a 0xed41f982b31a56 0x271c45988b70f06) (w 0x8f2279c0b1015a 0x4d211ec12f1396 0x33411e88870b0a 0x221a066c567015a)))) (q (q (q (w 0x2d1c11e88e50b0a 0x334349853501d6 0x2b427984770ace 0x1aa459e40ad8162) (w 0x1164376851b0a66 0x28c69f80ac8163 0x1c642aa40ad80f2 0x1e6c0bf8274819b)) (q (w 0x14741a980c301c2 0xdc28e81890dda 0x4d629a86ed0a66 0x223c69f84ef1195) (w 0x10bc4494189914a 0xb3418c8e2d1112 0x4c211ecda311a2 0x22744408b41032e))) (q (q (w 0xc2c28567047a 0xb3430b413181d6 0x21dc332800e847b 0x9d6030807100d6) (w 0x4c218cc2991331 0x3ac001818901ee 0x4d42c285350a66 0x1ac4df8e2c8263)) (q (w 0x3af46d1810d171a 0x6260cb889b1162 0x4c445b888301ee 0x3ac29981350b0a) (w 0x232a098c0030a6a 0x14d4075837d01ee 0x4d600188a51232 0x175c1bec5a10919)))))) (q (q (q (q (q (w 0x2d0409e89750bba 0x4f6001889d115a 0x233c585867f0c75 0x28d4380842f038e) (w 0x11de1fb8b65118a 0x392452687010ef5 0x14cc23b82cd1682 0x368c07586ed0a36)) (q (w 0x14d4075813d01d6 0x4c409a853501ee 0x4f603c80a3015a 0x18f430c8b8d0a65) (w 0x28bc0e186fd0d36 0x226c376851b07ee 0x226c21b88bf0006 0x14d40758da30006))) (q (q (w 0x34fc001889b1162 0x28c0568131027a 0x399c49b413d80f2 0x1c043bf80eb1656) (w 0x22b429a870d0e4a 0x23d2277c003113a 0x234c3fd902d0b16 0x10ac23b811c89e7)) (q (w 0x32bc46280f50a66 0x368c279877f100e 0x3ac2b384ef0dda 0x4c409e81350a6a) (w 0x34fc03c80a3015a 0xcb408e40ad80f2 0x4762b886ed0856 0x220c08e8da31169)))) (q (q (q (w 0xc44d85330312 0x3ac45b80f501de 0x28c09e80ad0a6a 0x1e429a80f700f2) (w 0x245472f8912815b 0x1b1c31187f68263 0x14cc00d87350ade 0xba454a851d0a3e)) (q (w 0x44341e841359302 0x1cf431380ae827b 0x1b0c161801b065a 0x1bb417482e50a3e) (w 0x28c48b4189994e 0x1dec72f892688ef 0x22240de88d689df 0x2384589889289e7))) (q (q (w 0x430c68f87a71cbe 0x10bc21584310f2a 0x2a0427985330852 0x1e400186030c96) (w 0x1ca407280dd0146 0x34fc23b80ad01c6 0xb5471644f380f2 0x3ec6c889ec89eb)) (q (w 0x21147ce84368b17 0x17742eb848d0b16 0x1eac786888705fe 0x1174301872107ae) (w 0x38c2798d3f0e52 0x2b405180790006 0x1cc429942ff88ee 0x192c0de86ed0a3e))))) (q (q (q (q (w 0xfca0dec7290c06 0x11763c183b50566 0x10dc22e81bd110d 0x1ca4301864b1a56) (w 0x11dc03c8af70006 0xafc09a41bd85fe 0x28c03c86ed037a 0xf5a09ac2ff015a)) (q (w 0x227c44e88ad0346 0x159c37e8f68837b 0x368c279c51d156e 0x1c943d58d2b086e) (w 0x1bb40d188c311ca 0x13ca2c5c003037a 0x1d0c39287ab08b2 0x3ac21b845d11ca))) (q (q (w 0x6f42c5829f0a6a 0x3e1a0dec0030dda 0x147c00d82510166 0x3c44c082e90a3a) (w 0x6f415f80930a6a 0xc37682ff026a 0x11dc05680a300f2 0xcb4861851a826b)) (q (w 0x44320dec6ed0856 0x60c1ea83d1054a 0x219c0cb89f8853f 0x219217fc8811142) (w 0x21ba22ec1970342 0xbfc22e8e3f1b72 0x1e540de80eb053e 0x329c0c480dd01ca)))) (q (q (q (w 0xdc0018a95069a 0x303c264829e8313 0x198c0fa8a18837b 0x1bf433f861912de) (w 0x2f214fc7090b4a 0x1ac41578b050526 0xdb450c8381147a 0x1c423384e31df2)) (q (w 0x28d40de805b10d6 0x169421788cf053e 0x234c44288c50efe 0x1e6c07184290006) (w 0x3943c987a30f2a 0x3e7442242ff81ba 0x21f21b6c77f0b4a 0x38b444944f3837a))) (q (q (w 0x2224007842f05aa 0x1ac03884f306da 0xbfc75e8437021a 0xc455816b1c7e) (w 0x1e6c071818901d6 0x37401b80e50f2a 0x1e429a853301ee 0xbfe0568477026a)) (q (w 0x1e5405790e30279 0xb0c172832d0036 0x5ac6cc834b0ae2 0x147c28e803702f6) (w 0x38fc47a40af8dda 0x23141b68436827b 0x2224075813d1c7e 0x234a1b6c0eb1c7e)))))))) (q (q (q (q (w 0xa7c46744ef89de 0x1bf448e429f946a 0xc545948e2d1cce 0x2212279c7250e1a) (w 0x1b1c15e84f3053e 0x1dfc077879b104a 0x1004848854d09de 0x1164217842b07fe)) (q (w 0xdc21480eb06da 0x147c28e84970ace 0x10d471688f0853f 0x1e5471f881f118a) (w 0xb0c172832d0036 0x36641a58571057a 0x3ac05781ef053e 0x14d42998189006e))) (q (q (w 0x125c051847700f2 0x4d417f851f0a3a 0x3e1a051c6ed015a 0xba4059801b0692) (w 0x28c15f80f11302 0x62417f851d0a3e 0x4d429a8533006e 0xc37680ad08ee)) (q (w 0x15dc1dc407980f2 0x2b62bc88988147 0x2d4203cc0791259 0x38b2057c323167e) (w 0x9e40f640b3859a 0x62679689cf026b 0x25214fc5d100f1 0xb2204ac9390e02)))) (q (q (q (w 0x314c48c42c98f0a 0x314c44242ff9196 0x191c412436d912e 0x42d419381730d8e) (w 0x5ce38b876521d2 0x592047c785011d 0x1b1a0b2c82d0f3a 0x265411b43278f5e)) (q (w 0x10ae0e38eb50d06 0xbc417a81c51a65 0x38406d816488ef 0x15e469f836c81b7) (w 0x5960ca83b90146 0xcec0758239126d 0x2b2c581838b11a2 0xbfa1b6c93b1576))) (q (w 0x59440e836d1e9e 0x15e444a41658346 0xa7c0b2807885ff 0x36920b2c29f21e6) (w 0x277cebd13d6 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,57180443811881),(3,141304358510688),(25,1031430429688086685),(34,13825794191),(35,1035941177416278159),(46,77078356079875580388180125),(52,923348437818286213),(60,69276212584533),(68,1031427681043259561),(69,515044718053547161499015979150),(71,9335065917328345866397),(73,47832447229959),(74,76472675504793974593552541),(79,8275537590122398565071495404789782),(80,292758717542432797),(81,563003286044205141),(82,1825632288867770111421064421892102),(83,68725986992148),(84,9371846778645937619029),(86,9371648620262064889941),(87,77380587377132908953469078),(88,3894670829275926310040325935669312),(89,1040432131384615062),(98,12953329760),(99,9445881489758484693149),(101,13490380960),(102,563001636642578458),(109,287229293081447366368707125254),(140,4021858608821228085256),(142,230283144579932643653817876486),(143,14905261980171605827628),(152,67707151633324070153257056),(153,382836208453361669),(154,10847144917140509089798),(158,9297920209457637195848),(159,77380661434350473758605366),(168,66498963705999737574629509),(170,4612208486565724725284),(173,31434764854408630052921380),(176,1153061707239112815),(178,869294240864854101),(181,15100813340),(182,1148557006153883817),(184,10134151238),(185,67128589962677987482306750475953233979),(186,232755699263818610753075855377),(196,88859811269309687924940806),(200,1148524020670898357),(210,1139534413736370321),(214,9445881489759290073248),(222,1819671957122490385),(238,9445881489759759859872),(242,77380661420849020725223623),(245,17531416839961858464342022),(247,92365956767829),(257,609136625549358428175966994566),(266,9445881489758954455197),(284,16577429685),(286,9408663735840825065607),(287,37479061866046405432672284),(299,7121168344774156394517),(314,815244450481340432),(317,9003051565391419875492),(319,30239925592079),(326,77379812613877415105822880),(331,16040902799),(335,57180980699221),(341,1139516821281841321),(356,9335065917328211648672),(357,27203708975713965157236780),(366,4058752127206894788649),(367,1148557006153785504),(368,9445881521098123124919),(370,32988905898004),(374,4538421516870707871780),(376,12617949348),(381,1153060605781254304),(383,85768417288277),(384,98967322140813),(385,1148557008301465769),(392,104465886920854),(396,105015239254048),(401,9445602263833748250784),(402,58035007166108944424239156),(403,2474741203961084296099292263276594),(404,9445872482560169549984),(405,106115020210340),(406,27204041057644087159070738),(419,1228833),(430,104465886945415),(436,103915996954781),(438,54708579373558328688549917),(446,1139534415615705294),(450,1135012671898681519),(451,475424290120315940335436603456),(456,1819524072808636460),(470,604186074244249544311061151885),(476,53332622934103),(479,1144019871287713966),(482,240188780588241027647509028885),(484,88255606532848564664836100),(485,1148524020133937302),(486,633902378470275643323539177662),(491,1148557006153900192),(496,9482495749231247278216),(531,4612208495363965329461),(533,8449514115399096279176),(534,3837386691975651647561),(539,1148518521837527190),(540,12027664488512367419431),(550,123709488226439),(558,123705862881296),(571,1098981675319500934),(577,20605062413339159585956242541011763204),(578,224306412503116),(589,554006529867948068),(591,468422192754098183),(610,9371594577066536214561),(612,1819489987679658030),(613,38387453479846891496267846),(629,563003284902903825),(631,609124836751513567388759228548),(634,1040432130579153043),(641,554659404659050867546205044872),(643,70125962606845551457730696),(656,50583239688212),(658,14765695172),(662,1153060608667254997),(664,10738008104),(671,122060220711062),(674,1013428127551529110),(679,1148557008100139191),(680,14315123785353289572356),(681,3837107435809445961735),(708,29017651170518961356374044),(710,307037240588872628475169177628),(731,1824027674583752780),(761,900812843401150480),(766,76473782561664169179316385),(784,4612176966318350024741),(788,562985691710447648),(792,633901773896676369315980345541),(796,1062977070777794724),(799,2576009637333004807194080471728132),(816,1071984270166769830),(818,125906229469331),(826,15302459497),(835,1040457421158785193),(841,1157564200911634496),(863,3320765255823988736044),(913,74357498236005667501957255),(916,123705863176220),(923,9408852893623049855136),(929,7084310920612490575936),(940,1153060608667254972),(942,1098984424098644125),(944,3837314620635906121735),(956,1153061708313116862),(967,213856219611140),(968,436900846605959197),(969,216055242866692),(970,218254266122244),(971,4612100396326377136148),(972,213858904293420),(973,222652312633348),(974,224851335888900),(975,75566866777478066511241399),(981,1157565308946088000),(982,238715522013962260),(986,3252501),(989,3350805),(991,3318043),(992,3350811),(996,3219749),(997,3252517),(998,10738614404),(1000,3350821),(1003,3252519),(1005,3350823),(1006,216057927548972),(1007,436896997912928321),(1008,217707194990636),(1010,222105241501740),(1011,224854020571180),(1017,216060075294796),(1022,1010197459030734808591603654679),(1024,3350845),(1026,1153060604975915181),(1027,1153061709319430325),(1028,3252549),(1030,3318085),(1032,9261089781600605954142),(1034,3252551),(1035,3318087),(1037,222657145061452),(1038,106113677393948),(1039,217709342736460),(1040,224307217989731),(1041,563013731672875063),(1045,3318097),(1053,1040435979809554582),(1054,38386826159930250604445725),(1057,8486470663287281696936),(1060,3984965149811403989012),(1068,69218862391226613965422652),(1069,47833118335029),(1070,3984965149812410720297),(1071,3837377668281373466665),(1072,959377234770149510),(1073,1139534415078695046),(1105,9371909852130196578344),(1176,35738154885149),(1177,56631157776457),(1178,56631359103055),(1179,1107989974220185750),(1181,69827377741886),(1182,69827377741879),(1183,779213455983091866),(1184,140200686117036),(1185,9408852908468268966048),(1186,1148536116574019782),(1187,3837386676579804168214),(1188,463922444504735766),(1189,69827377766455),(1190,1134992872366907445),(1191,1071984270166614182),(1192,633902378359559148983006216366),(1193,1153061708313116883),(1194,8117549265122436989068),(1195,67624126308374),(1196,69825297047574),(1197,34088551882774),(1198,47832917008437),(1199,9445881522748330311893),(1200,1148539965200285846),(1201,572025879938170940),(1202,5839044663),(1203,1098995421161267333),(1204,495453140528439366),(1205,9408979022452780179644),(1206,201766424133708),(1207,9408979022453115945148),(1208,1148557007965921461),(1209,9408852909568585900192),(1211,999917328266281095),(1212,73753182891143743537709225),(1213,74357498236005668642955430),(1214,1040449725517078678),(1215,69827377872990),(1216,30240126828564),(1217,436895897662758932),(1218,1139527817807634633),(1219,69827377872958),(1220,9445881522748867313852),(1221,120960574963893),(1222,1031448024156020871),(1223,572024229194113079),(1224,837769048171552933),(1226,106115355779241),(1227,120960574922953),(1229,134153036538003),(1231,968384434159108228),(1233,9335178524913699397813),(1234,120960709206197),(1235,1148522370866495638),(1238,4280113054991763529764),(1240,77380587606836832189685934),(1241,139102986608850),(1242,139102516822173),(1243,1044947826982305928),(1244,74356870952089780981727264),(1245,105015844151461),(1246,117111747322013),(1247,100617327526020),(1248,139100503318685),(1249,855784546259771542),(1250,140200551833772),(1251,810736450055700532),(1252,4280113056093489889316),(1253,88521222914112),(1254,139103322153156),(1255,47832917008403),(1256,5704810516),(1257,123705595445384),(1259,116010759012502),(1260,1139534415481462938),(1262,8523422693281852891271),(1264,9076622334266440728708),(1265,9224371956933029240979),(1266,8560158544446727987336),(1267,12953297032),(1268,968374537145335958),(1269,100615448477828),(1270,12282159236),(1272,1153060605781213341),(1273,572025878662783005),(1274,563017030140600349),(1275,74357940935342691024781490),(1277,571992890495352870),(1278,4095636601008770613294),(1279,69823350833184),(1280,9445881522749001547998),(1282,2140029502323630850052),(1283,76171329691790631067287748),(1284,139100905971886),(1285,522450545815232548),(1286,30226466255621554296102916),(1287,4538421519069932724260),(1288,69825498636358),(1289,76473561146694288360972484),(1290,9335097462319832735908),(1291,34088551882790),(1292,139100905914525),(1293,3837377660034230853670),(1295,572025879938302044),(1296,571992890495377446),(1297,522468140014542877),(1298,53332018634781),(1300,140204578291884),(1301,562985691106377760),(1302,97311141625888),(1304,4612100396326712680468),(1305,31435502751195376564477957),(1307,4612235521359776161861),(1308,1026915284316102793),(1309,1098981675453816996),(1310,1040433780048076967),(1312,436899746289025041),(1314,54429986775078),(1315,4612172464368527114300),(1316,106115557138606),(1318,134152566751405),(1319,8117414157133615865989),(1320,9335097462319832473764),(1321,69825297104947),(1322,522470888793808964),(1323,122602056810528),(1324,108309680717909),(1325,35737819201558),(1326,9445881522749001547966),(1327,6715317457704702353462),(1328,38387896237737305700835372),(1329,30240126844950),(1330,134154714497117),(1331,8560320698775009263749),(1332,62870636653085369849487502),(1333,563013731270230067),(1334,1148536116573552735),(1335,75566940623001156706558099),(1336,8523260544995784310824),(1337,936835043887792261),(1338,35737819324454),(1339,53332622934045),(1341,1108007568553975958),(1342,53199193175658590463164552),(1343,9298023808193998979227),(1344,13490266272),(1345,292766963879641105),(1346,7084252354570109820981),(1347,76171329511625752231428252),(1348,14765695045),(1349,134154848739524),(1350,88515048620092),(1351,69827176357953),(1352,4280131071041755045924),(1354,68725181423645),(1356,572013783363952662),(1357,9445602264933125587089),(1358,9445881489759759761553),(1359,292763116058705949),(1360,139650863194285),(1361,1108003716974059561),(1362,1148549312122667180),(1363,9076811512392852299974),(1364,9445602264932655825053),(1365,1040455223679312073),(1366,118210789040275),(1367,9408852893623721042080),(1368,9408965501208202059959),(1369,106115557081245),(1370,55531042013204),(1374,1107994922022486151),(1375,139654017376430),(1376,38387490413869084560539692),(1377,8781695141208258961583),(1379,91819959566471),(1380,1098977826827403397),(1381,69827377684535),(1382,9445602261084499345565),(1383,9445746396615486808224),(1384,9445872500153832251552),(1385,74357424264358147099336872),(1386,13490192517),(1387,68723839262749),(1388,9076838540034976899143),(1389,14294949957),(1392,292763115857453076),(1393,1040435979809603759),(1394,47833118335014),(1395,1076417492459208774),(1396,69827377725500),(1397,121504558719036),(1398,4990022472863264745527480802885670),(1399,9445602263833748177041),(1400,1148524020133937318),(1401,103366240837765),(1402,9076843046387409870919),(1403,68725181227028),(1404,105014636109975),(1405,117661166788679),(1406,56630687899670),(1407,9076843046387410083975),(1408,619037123143232545580559597714),(1409,8523538454),(1411,124807187701924),(1413,15235195044),(1414,9445809432165856174240),(1415,118211795779765),(1416,77380661420849018577494191),(1418,9445872500153832145056),(1419,1013430327111630998),(1420,1148541614467629206),(1421,3837283095438514528273),(1422,1153027618216861757),(1423,15301681193),(1424,12214525975),(1425,9298023808193663434908),(1426,125906229543045),(1427,1108016912255041711),(1429,1107986125795221654),(1430,1040435979809628310),(1431,13355434071),(1432,76775866442597092170309782),(1433,8560329696077853819015),(1434,1148541614467727510),(1435,117659959222405),(1436,79169199677481),(1437,572025877857574941),(1439,9445602261084432236694),(1440,1148518522441531542),(1441,56631627399206),(1442,69827377684545),(1443,1148524020133961878),(1445,959377233696587923),(1446,6494006103054195196039),(1447,139103322153170),(1448,139101174472878),(1450,47833118335026),(1451,9445881518900173586611),(1453,1098995421160743045),(1455,9297978754048064987190),(1456,9298194926832661831741),(1457,13422633001),(1459,77380587570812985120686244),(1460,963869838073323654),(1461,125355601207437),(1462,69827377766429),(1463,8560329705973257527462),(1464,40878466961410820634091620507504132230),(1465,1148541615004664012),(1466,140202833862860),(1467,77380587633871627382128813),(1468,77380587633871626778149068),(1469,633901773675283912484691009733),(1470,1153060608130425045),(1471,69824827285557),(1472,32989040254996),(1473,1148518522240204950),(1474,69823350931488),(1476,69823350874141),(1477,19275915559573569869821912760382242852),(1479,633902378470275642222282490038),(1480,222657480679500),(1482,139650191073343),(1483,100615448576132),(1484,959366238378991749),(1485,1139511323186765957),(1486,1026930678417924150),(1487,15435898981),(1489,16913301621),(1490,117112149426308),(1491,990909028157669508),(1492,900819985864597567),(1493,15302295669),(1494,5192923331761572835450359744471250),(1495,454896551270432809),(1497,454914145604149268),(1498,1098999269653364805),(1499,7047444454062500708488),(1500,8412706195644597207197),(1501,4612172464368527310884),(1502,55531511914564),(1503,130307430383781),(1504,130307430523045),(1505,9076766473646993752159),(1506,9445881522749001416894),(1507,134153036587189),(1508,106115355779217),(1509,69825498677280),(1510,869298093987987519),(1511,69822679760918),(1512,69825498669118),(1513,1130538760830238870),(1514,463926292258414633),(1515,53332488708128),(1518,53332421550112),(1519,522470889196527684),(1520,572010485097168925),(1522,9445881522747390746814),(1523,130307430523052),(1524,1026918033095172228),(1525,35737819283488),(1526,9445881507352281579701),(1527,122604070322238),(1528,3837386691973973729321),(1529,69826371133495),(1530,77380587633871627382005948),(1531,1148536116775346377),(1532,69822679752751),(1533,247725470047715335),(1534,9408979023552426025150),(1535,121503820193812),(1536,8523595835),(1537,8523620411),(1538,1837521980657188940),(1539,76170591646364754343493792),(1540,53331616145440),(1541,125357748953229),(1543,4362461201),(1544,563013731270230075),(1545,563013731270221853),(1546,9408965508355497582782),(1547,959382182841196677),(1548,69827176046639),(1549,69825296998447),(1550,9408979022453853921468),(1551,4575283472122610548780),(1552,4575283472122811891761),(1553,76775202161615766641410133),(1555,167679415926828),(1556,2361444477154332344336),(1558,3542180230654153293840),(1559,3320778767723590647824),(1560,1040453574143418569),(1561,418870503634346005),(1562,25390246441303524251942918),(1563,134153036554421),(1564,38387232159441056772317225),(1565,30239858483222),(1566,247725470584791078),(1568,563013731270139949),(1570,563013731270271035),(1571,468430992672219143),(1574,4612154448320548937801),(1575,3837386691975785865248),(1576,68725986992196),(1577,139101174423733),(1578,105007051849766),(1579,4280131071041889673284),(1582,14610258205025279508553),(1584,4280113054993441464356),(1585,5192923322692562900741225894944836),(1586,200664764760108),(1587,37480722140567033904218156),(1588,69825297104955),(1589,69825297129531),(1590,141304359002176),(1591,141304223744064),(1592,141295700901952),(1593,4280113054993777074253),(1594,9076870067985376272585),(1595,14942326625993236824068),(1598,572025876515348512),(1599,108312969494662),(1600,68723839295520),(1602,468396903785209861),(1603,631425591586592153365460287678),(1604,1040449725718405270),(1605,69827377766462),(1606,968378385771700374),(1607,106115691372716),(1609,1108007568553697430),(1610,68725181653069),(1611,69826370846779),(1612,1837521980657090636),(1613,76171329655755785862004892),(1615,4021840617514677665836),(1616,1837529677708247086),(1617,121504558489632),(1618,563003286044188704),(1619,68725584339004),(1620,1819489987478298665),(1621,571992890025566240),(1622,968389382095954055),(1624,314465183056012789434441646124),(1626,76473561164703735578198173),(1627,69824827367479),(1628,1819515279198765102),(1630,67103315764160739926622246),(1631,8560329699926614810760),(1632,9003038045797384519812),(1633,1026937826452086931),(1634,563003286043754525),(1635,1098998170141737166),(1636,131400163115070),(1637,121502545199136),(1638,77078245480477032680317118),(1639,138005085331620),(1640,9445602263833278390417),(1641,609136625549340423124380074134),(1642,9297978721614351212598),(1643,981902929958609095),(1644,968391031363379333),(1645,562985690770808864),(1646,70126110207819738898301060),(1647,1044949476249747589),(1648,70126110207823587592184006),(1649,76473782561661418051313829),(1650,77380661420849021262217422),(1651,77380661434351023514378446),(1652,8191322751502737924134),(1653,1040453574142902404),(1654,8117490733720645378193),(1655,959366238379032733),(1656,1148543811343261846),(1657,139654017458350),(1658,3837386693622905561120),(1659,1067478469435760772),(1660,8486204904174585913399),(1661,32946918275626545650696196),(1662,2353029415178698056200855684161597),(1663,8412417927879613489207),(1664,68726255427661),(1665,463906499438460975),(1668,140202431144134),(1669,4612235521360849805365),(1670,1076486768202145926),(1671,1076488417469587590),(1672,122608969900183),(1673,119859250946199),(1674,53332488675360),(1675,436900846606229533),(1676,9445746397715132653728),(1677,110510717608068),(1678,1139534413736353952),(1679,55531511914569),(1680,14429905056),(1681,55531042119757),(1682,609136020496080757307890466966),(1683,135252212596871),(1684,1108007568553951415),(1685,10134208599),(1686,9408979023553499766974),(1687,10738606213),(1688,968374535937245319),(1690,1035950523265114246),(1691,609136020496080754009288392838),(1692,1004356048922083357),(1693,4058752127208975163439),(1694,6510272534),(1695,6308945975),(1696,572010484694515741),(1697,1310855),(1698,1157533419083047045),(1700,30225949719762040749342724),(1701,8412674664949647474820),(1702,9003038028203050729604),(1703,62870636653085369849487496),(1705,87970057797719),(1706,88517196365916),(1707,76473782561666368001245357),(1708,7121298999746791473297),(1709,53332488675408),(1710,117110606307506),(1712,572025878663045180),(1713,7527046278734169563268),(1714,53332153073729),(1715,87970997739653),(1716,1108003720128938134),(1718,74357424264358147099312296),(1720,9003042553245503996105),(1721,563003285842878496),(1722,4612208486566060204064),(1724,9445602263833613959323),(1725,11342708869),(1726,1098986623591686278),(1727,4685909891720541642781),(1728,53332488675357),(1729,68725987008541),(1730,120960574890117),(1731,35737819324438),(1732,83017490423861),(1733,9408884439714182586569),(1735,562985691240636445),(1736,66498963782546637051805829),(1737,8781695141208057897161),(1738,69823350775825),(1739,9445881514501254799550),(1741,382841706145816605),(1742,981895232638754971),(1743,1040449725517054102),(1744,1139540463197888669),(1745,13490266262),(1746,9076667379610442629270),(1747,73753219784628593227350181),(1748,125908377288905),(1749,9335178530960543547549),(1750,1148557008569901229),(1751,76473782561666368001384636),(1752,8117414157133615906949),(1753,9445746397715132317841),(1754,1108003719927685270),(1755,15101075606),(1757,134154714497229),(1758,1148544913002610895),(1759,53332622934081),(1760,292768063391268881),(1761,572025878461554743),(1762,123709353992388),(1763,1108007568553951367),(1764,130307430326444),(1765,53330676473904),(1766,1108003719927357575),(1767,4686035998007800373303),(1768,562982942461566996),(1769,1044931881915957383),(1770,1139528917520589001),(1771,139102651064477),(1772,138003609215111),(1773,1139534415682830529),(1774,8302034753246612496544),(1775,16913375373),(1776,125908847075529),(1777,118209647952019),(1778,134155184283795),(1779,125908377215123),(1781,571992890830938160),(1782,9408852908469007302810),(1783,1153061706366836926),(1784,83017289097266),(1785,1153060607123661005),(1786,936859236700815493),(1787,1153045214564843713),(1788,571992890495352854),(1789,571992890495377430),(1790,138554371571901),(1791,1108007568822427783),(1792,9335097462319832506541),(1793,4612208471721847963684),(1794,127008023060627),(1796,1062977070777794597),(1797,436884902144081949),(1798,110511657238663),(1799,13221757061),(1800,609136020754357694537387278470),(1801,1008923427472842921),(1802,990898033041580186),(1803,563013731605979204),(1804,53330676531260),(1805,1108007568822427798),(1806,8560329682331811217544),(1807,110513200824455),(1808,15100780694),(1809,864791190322208832),(1810,1648386740299874343),(1811,6752256010987735302238),(1812,1148524020133838998),(1813,1148557009039925461),(1815,117110136520868),(1816,13221675141),(1817,9445872506202152755387),(1818,1144037465621381325),(1819,122060220833975),(1820,9335178535360133562461),(1821,125906363785380),(1822,454893802491289620),(1823,110512261300374),(1825,468400752277233669),(1828,125906363785385),(1829,75564874335441879278264467),(1830,562985691710398496),(1831,139654017433777),(1832,1031427681311695017),(1833,1040435979809603750),(1834,9408911461862038323398),(1836,38386715538020300621275180),(1837,604186074354943536044875022504),(1838,1139514621720789020),(1839,1040457421293019305),(1840,1842018980395655174),(1841,123709689569481),(1842,15435898953),(1843,77380587633871626241040558),(1844,121510330744989),(1845,4612235521359775965229),(1846,53332622778385),(1847,122060220711095),(1848,16617114660564635238629881849370001412),(1849,4612208486565254938669),(1853,1765472083670319150),(1854,139102516387987),(1857,35738289143837),(1858,68723839320093),(1859,563003286044024861),(1860,1148541614467629239),(1861,77075773310486788989911072),(1862,77078245480485827631570966),(1863,6174711828),(1864,53332622876701),(1865,69825498677277),(1866,69825498619933),(1868,1139534415213011125),(1869,134154580041892),(1870,47832447205414),(1872,9335097462319832539309),(1873,125908511531209),(1874,4021858626415561875526),(1875,631423777755100336306609701014),(1876,1153045212618539184),(1877,572025879535558743),(1880,1013428127954018461),(1881,123708548587689),(1882,1031430430090764457),(1884,74357498236005667703169159),(1885,92919471194247),(1886,100616656650375),(1887,73753035317191154398240964),(1888,1107989974488637606),(1890,8744783632612264771741),(1892,1153027620231053457),(1893,1153045214430617760),(1894,172882717966555728109441203710819926450182),(1895,572010484829134927),(1896,1148557009173881015),(1897,130307430383793),(1898,1044945627622998087),(1899,1098996520874221701),(1900,139103322169557),(1901,1103499020117516429),(1902,66498779337645890406187165),(1903,4021858626415561875464),(1904,92919269867665),(1905,1031448024021876893),(1907,1031445275242807497),(1908,46733808017428),(1909,68725651447876),(1910,1837521980522930254),(1912,77380587606841781669765277),(1913,9445872501803636400285),(1914,463926291520200745),(1915,77380586962747860722294825),(1916,77380587534779238151618717),(1917,32988906012692),(1918,287233524986002377121798103078),(1922,314474552489432276285918879799),(1923,4280099517803394138117),(1924,9408979023553500029150),(1925,463901001544704022),(1926,9335047902374241239068),(1928,33539064520742),(1929,4058752127206357917734),(1930,3837386668333064380454),(1931,92918531563652),(1932,4058752127208774099017),(1933,77078356151936474907336882),(1934,9408979018054733668509),(1935,1044935730206638215),(1936,118207634522244),(1937,14429642884),(1938,121502545084448),(1939,9408839397120100843670),(1940,4612208491515607687241),(1942,47832447107091),(1943,563017031415930957),(1947,14429716627),(1948,15101075592),(1949,995390086119030925),(1951,563003284634443793),(1952,8818336396986193051784),(1953,463924093772177430),(1954,139652338819167),(1955,85771571437601),(1956,79171347423305),(1957,77077544414117043620905126),(1958,1144031959606591520),(1959,8523538487),(1960,109957673000977),(1961,959376683940782227),(1963,26296165952668867930267652),(1964,1148541615004565708),(1966,122060220457095),(1967,122060220211335),(1969,572017629976780822),(1970,30830486416546749686530052),(1971,123709689569425),(1973,53332622811168),(1974,1008928926910300366),(1975,240187571441019956135555612716),(1976,1044935730676441223),(1977,126452360929359),(1978,30829305680793252013326340),(1979,69825498456124),(1980,1144037465621504206),(1982,6308945927),(1983,9076870067985376010409),(1984,27203967239144242988359686),(1985,901257829137551587253078556713),(1988,572017631654699070),(1991,14905261978522136944672),(1992,4058752127205888016406),(1993,122060220588179),(1994,4280099517803394310164),(1995,1044931881915957381),(1996,1153045214430625985),(1997,8781690621112601616550),(1998,1067474069577007261),(1999,71939646596761015184359593),(2000,122060220399751),(2001,118211661512887),(2003,58337533764411983830040709),(2004,69824827482185),(2006,1918587497101152796676),(2007,1783478785128718412),(2008,1648378493358686257),(2009,77078245480485829779841196),(2010,222854899623056136557652131844),(2011,563003286044188737),(2012,1022421581635739802),(2013,414377899526103069),(2014,9076870068535266394151),(2015,1071983720276615337),(2016,563013731605979156),(2017,963883583378350217),(2018,9076870068535266394247),(2019,30830929165428868883472390),(2020,1108003718115508390),(2021,4095641109555126394930),(2022,463904850171043881),(2023,3837386668332997222408),(2024,38387490413871833339609132),(2025,436895898468089885),(2026,69822679662614),(2027,68916630976875698041798824),(2028,123708548587653),(2029,959377234502000809),(2030,122604070346807),(2031,51682885427219),(2032,9408979019154983493822),(2033,69823350833181),(2034,14429610120),(2035,118209782218888),(2037,51682885550135),(2038,86321730297992),(2039,572008833883758630),(2040,9076798001592157913238),(2041,222852783929048802568889098284),(2042,1148518522441482390),(2044,38387232159450402621153321),(2047,118210252169382),(2048,66498963746517840032841861),(2049,1842007985816510510),(2050,1108020211259728038),(2051,30830597097011191943839748),(2052,31435871794169839217975337),(2054,56630687752199),(2055,563013732344225877),(2056,1004372540053184550),(2058,35738154827793),(2059,4649079449018291306540),(2060,1035941177416278183),(2061,572025879938302012),(2062,90713736257556),(2063,572010485164728400),(2064,87970997739655),(2065,563005485268770889),(2066,572013784035156041),(2067,563013729055580196),(2068,572024229798355023),(2071,35062686146509021791985669),(2072,35062686146509020650971141),(2073,69826370871355),(2075,549502932790730771),(2077,143617668984422448746939432964),(2078,563013732344258651),(2079,563013732343963701),(2080,13221142548),(2082,436895898468458528),(2084,30829748429675369062522886),(2085,68727664713805),(2086,120960574365829),(2088,427877702889340951),(2089,52231164887063),(2091,554003234286264358),(2092,33551012273072582468943916),(2093,92919471194245),(2095,6510272567),(2096,468430992672546863),(2098,35061247124809994245414953),(2099,240187571441019951737509085201),(2100,905332389907071057),(2101,12953297046),(2102,436884902143926289),(2103,9335115478367811158180),(2104,14647097629632178044934),(2105,807168341448865030987638505513),(2106,122106193546838133239447581),(2111,292768063861006357),(2112,15089828495700107870212),(2113,9408979023552627589310),(2116,522471439086608434),(2117,9408695262138332397718),(2118,572025878461669447),(2119,69827377684559),(2120,37480242601799905253621788),(2121,12839492374438441771036),(2122,98531217857769513652125702),(2125,4612235521360380043309),(2128,727940178934492589958258294790),(2129,123709890871453),(2135,1139534413736353968),(2141,9334903781686459678748),(2145,1783494178157273166),(2151,6752310062980900307046),(2152,15053115172981817532478),(2154,37479061866046405634015260),(2155,4021858607171692167176),(2162,2576173057811192995662985037332508),(2164,69825297096763),(2167,70126220825214540153864254),(2168,1310743),(2169,10738188375),(2171,901257829137542566309928443924),(2172,76472859994735662764310556),(2176,69825297080375)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28c4e5836d110d 0x28e0b2829f00f2 0xdb63808c371c45 0x14cc46b811d070d) (w 0x3bc07a8da31186 0x397429a80eb01ee 0x28c472836d01eb 0x28e0b2829f03de)) (q (w 0x206c21782811971 0x15bc2998fa912fe 0x1c5c49d80b11e5e 0xa7c54088d70dda) (w 0x59405181ef00f2 0x11dc0308d528163 0x2c447280f50e02 0x7bc14f81650146))) (q (q (w 0x10047da40a3917a 0x32c0bd8b848163 0x1c44454842f1142 0x1c0417a8b310676) (w 0x22741668b45115a 0x3282065c3c30ebe 0x193413e81ed0fb6 0xe5c3b58fef0986)) (q (w 0x14d429980370006 0x3ac06580f580f2 0xc14f85350a66 0xf52065c0790146) (w 0xda417c41658496 0x39e00080e683db 0x1e20f7cda311dd 0x28cc872436d968a)))) (q (q (q (w 0x2c406d851b1f5a 0xdc547839d0e3a 0x14d4061836d0a66 0xa7c03c86ed1f52) (w 0xbb413a40db8146 0x5c2fc84ed151e 0x3eb428c811302f6 0x36c6bf8dbf0222)) (q (w 0x14d4299803701d6 0x1bb405180cb053e 0x15bc19340db80f2 0x439213ac6ed0e2e) (w 0x2d141ce80ef023a 0xd1c2fc42ed806e 0x147c24b845b05da 0x1bb429980db1d1e))) (q (q (w 0x28c14f853501d6 0x368c46240db80f2 0x40c20f7c1ef1c92 0x31cc242879d0032) (w 0x1c743b584c303de 0x32c547839d0d82 0x1bb4299803701d6 0xa7c29a80c301b6)) (q (w 0x4342176c0790146 0x101c1ce80ef0f3a 0x14cc01b80eb03de 0xbb4747851f092e) (w 0x28c14f85350dda 0x32e06d80cb00f2 0x32a06dce3f1189 0x28e051829f01ea))))) (q (q (q (q (w 0x1c4472f8abf1efd 0x28e05188bc8197 0xf3a07ac25305cd 0x9d20f7c7671f62) (w 0x9d61ff832d0586 0xb94129801b0791 0x430a176c34d0e7a 0x146c06e80e50f2a)) (q (w 0x48c06b43278a3e 0x1b5c71f800f1112 0xd744e18315048e 0x36e40e80db103a) (w 0x1e7415e801111c6 0x191c12480ef0d8e 0x5cc21d82ed0fca 0x121413a87cb102a))) (q (q (w 0x15bc86185771036 0x3cbc075838b0a32 0xc9c1408a950e2e 0x14cc01b897f0986) (w 0x39450241738dda 0x147473590e901ba 0xdc140817315d2 0x24ec29a853312fe)) (q (w 0x1e400186ed0e2e 0x17ca0b9c29f0146 0x1174249810d08ce 0xe740de90d100b6) (w 0x23c493405b9b46 0x23e0fc889311c2 0x23c21780db11ad 0x1f84124824705a6)))) (q (q (q (w 0xe2c1d583111386 0x43e446b40db8bd2 0x124c6398467027a 0x36c3b490d10d82) (w 0x1ca4086805100d6 0x1e7460087a300b6 0x368c3c9879b0f2a 0x37407180e5006e)) (q (w 0x14d4075851f0a66 0x28c03c80030dda 0x1d0a06dc173053e 0x21d2057c13d015e) (w 0x223c4e58193037a 0x1e6c3ca879d0ffa 0x38c07280370222 0x3ac28f853301ba))) (q (q (w 0x28c03c86ed0a6a 0x21a06dc0db053e 0x36840a984b51f3a 0x1ac03888c32176) (w 0x65c2b3810d00b6 0x1e543ce87a3110a 0x39401b87930f36 0x147c29980dd01c6)) (q (w 0xc376853501d6 0x234c14f80a300f2 0x230a02dc17301b6 0x3ac28f83c520d6) (w 0x232c2bc8535110a 0x28c37680db00b6 0xe74872405b853e 0x14cc2f484971712)))))) (q (q (q (q (q (w 0x23c38e8e2681b7 0x472047c5e90906 0xffc217808f01de 0x23e01b80eb0802) (w 0x4f405787850e85 0x4760d188e2815f 0x14cc06d808f015e 0x28c03c853501d6)) (q (w 0x23e02d8173053e 0xcb206dc5f91229 0x10bc098856901de 0x10a4047805b07fe) (w 0x4c614f85350a66 0x4f61c88ac10ed5 0x206c09e83491eed 0x2a3a09ec4972122))) (q (q (w 0x10d409e42758e3a 0xf1c0fc80da827b 0x1b0c1c582e90622 0x12ec26187650ed6) (w 0x2e2413a813d1f8e 0x125c28c86ed18d6 0x225206dc03701d6 0x245a09ec8e320d6)) (q (w 0x36c075813d144a 0x1e429a85330262 0x16c0b9829f0146 0x155202dc8d1011e) (w 0x2c486886c302ce 0x146c1fc8fa91d9a 0x14cc01b8e6101ba 0x17ca047c6ed0a3a)))) (q (q (q (w 0x65c057810d037a 0x1e543cd808f1112 0x3ac6d18533006e 0x5cc14f80790a6a) (w 0x147407280e301ba 0x2be051805b0dda 0x21d43ca879b0379 0x14cc0c989cb006e)) (q (w 0x38c0728111111e 0x3a3c1dc80eb01ba 0x2bc06dc0a30a6a 0x38fa057c05b053e) (w 0x23c46280db032e 0x3a3c07580e3110a 0x2bc14f80790a6a 0xc45580a300b6))) (q (q (w 0x16e24984608007 0xc0518b7f00f1 0x2b341568ab28007 0x197a03cc1950646) (w 0xeec733408f957e 0x8bc12d89c48147 0x2cc2057c70d0626 0x36e1668a4d1b4a)) (q (w 0x2942098c4972121 0x63c520413d8386 0x5ce2df8dbe82cf 0xbc20dec49508c1) (w 0x2944123427586fe 0xb260d182c8853f 0x28247288b07053d 0xa7e1198237050a))))) (q (q (q (q (w 0xbb60e380750d06 0x3c12193c19907d5 0x1ac78b432d8aee 0xe1e1b482f086db) (w 0xbc41b58373171d 0x181a1dcc2f70db2 0x121c24484a70bce 0x19721e2cb790ea6)) (q (w 0x71c14f43c79c9e 0xf2601c8f64853f 0xbd417882cf1321 0x220c1bc88b288b7) (w 0x1abc3848f0888bb 0x120e2ab85ae88ef 0x19821bec59106f9 0x5ac29844938d46))) (q (q (w 0x1536357845289e7 0xf2200dc01b1dd1 0x14dc29a83090982 0x162e55e800e8793) (w 0x8222f9c38d1fe5 0x136423a4209850a 0x16042b786be8c07 0x185e19d8bcc8c1b)) (q (w 0x1afa30fcc650d29 0x42542f846239826 0x1aa607d83168c97 0x1c860ca8ab307e9) (w 0x31a398c7d71f5d 0x7a450240c7832a 0x124e21484928e6b 0x1d0e1ae83df1ee1)))) (q (q (q (w 0x394c1698aa5129d 0x47e1c6811e8ef7 0x1e4e2d28a1912dd 0x18fa11fc251047d) (w 0xa1c4d8463f835e 0x1e8e2768b1a8f43 0x1ddc3d2cdad1281 0x1dd426d8bc48f4f)) (q (w 0xa4418847a98e4a 0xfbc12f89408f5f 0xde40ca89f11312 0x1ede7008c8e8f63) (w 0xfd23dcc19505f5 0x2b0a3dbc3ef0f6e 0xddc5a88c8f161a 0x4323dbc6190f6e))) (q (q (w 0x7fc33147bd80da 0x18ea3e1c2470892 0x198a3e2c41903a2 0xab41f647c78092) (w 0x20623e5c0cb191e 0x1bb428e864b1cc2 0x1b2436683c68f9f 0x1c540bd875707e2)) (q (w 0x3e243b285f90716 0x3f1c25c84c30976 0x1f3c2b385750ad2 0x284429a8429006e) (w 0x22aa1e3c75f0b7a 0x3d3c46847d3963e 0x1f8e5b188a08fb7 0x245c0d187b70fb5))))))) (q (q (q (q (q (q (w 0x1f4c33483c70fdb 0x407431d47ef8006 0x225407189d107ee 0x18643f7833b06f2) (w 0xc33487d30dfa 0x1fc61698e528fdf 0x1f6a1e3c669078d 0x1fbc1e380c50646)) (q (w 0x265411a40c58006 0x3d3c3db88c48647 0x222451288ed0346 0x28f419180750cea) (w 0x3141bb836706f2 0x249400186690fde 0x1ea42ab848c818b 0x262425887a5178a))) (q (q (w 0x1bf4496870912d6 0x1ac47f043c78fa6 0x24b43d28b510fdf 0x22521e3c3c70fa6) (w 0x68c48b87f5944a 0x24b406382df0fef 0x2f142ab83cc8ff3 0x1bf438487a512d6)) (q (w 0x24b418189168ff7 0xb7c0d187fa8607 0x1ff6358865e8ff7 0x31449287f9078d) (w 0x2c8429a40c58006 0x16f46aa87b70ff3 0x22543e986690af2 0x1f4c33487ed0f72)))) (q (q (q (w 0x1ede0628003117a 0x8c23f6c3731179 0x71c09e8995147a 0x2252401c6191d6a) (w 0x1ee448b85bd1d22 0x1edc06288bd0592 0xf1c49242c9924a 0x1ede82f88d4878f)) (q (w 0xf1c45e816d1259 0x31600180c50592 0x4f47a787cb11a1 0x1d7c33486750c32) (w 0x19d43fd892c8593 0x22ac732852f0592 0x20ea164c4590cf6 0xc0a1e3cc8f01f6))) (q (q (w 0xf1c4688f4f144a 0x26547cb8dd3001e 0xddc51e8895117a 0x39941b9837906ce) (w 0x31433d88ab0592 0x41aa062c0030cd2 0x289429a889501d6 0x24b43c289170b7a)) (q (w 0x1f0c00742c98f02 0x1d744cd86d9059e 0x38401b90068ebb 0x284429a85f10186) (w 0x15e42de86ed0a3a 0x1e1448b875d112a 0x1f147508781125a 0x1f4c37e86190fc6))))) (q (q (q (q (w 0xb2616488bd0cd2 0xddc1b9874d1cb5 0x1bf449286190592 0x31400186690fa6) (w 0x10640e4827a8593 0x44407d87da84f7 0x3c695905a8ebb 0x16f40ca875d0f73)) (q (w 0x1d7648b87f5122e 0x1d723e1c5bd21e5 0x3a3aec67513ba 0x1f0a1e3c743078e) (w 0xf1c46547c3832a 0x1f0c1e388848f8b 0x9ec7a787c5144a 0x186409e86fd0f0a))) (q (q (w 0x654879427b8cd2 0x23b42de8a251112 0x22f43c2875d04f6 0x14bc7a28d3e84f7) (w 0x1e0413d892c8ebb 0xb3c51e832284f7 0x19d403a89e505ea 0x31413d87011006)) (q (w 0x9ee00186690592 0x1ee43e2c0fb0221 0x28943e188928f73 0x1d448e842b1176) (w 0x23c45cf89151252 0x22d451288888857 0x28f411a807511da 0xf941b3837906e6)))) (q (q (q (w 0xb24215827b06ee 0x1e043c280030cd2 0xf1c3ed427b818a 0x1cbc63881951af6) (w 0x289444a8619027a 0x22ac48b8803117a 0x116433d8e650cea 0x19a4062878504f6)) (q (w 0xa2c35c40c58006 0xca403c87f684f7 0xbb445e8f4f11a2 0x2c8203cc8f3123e) (w 0x16bc29a855705c2 0x16fc4c4896b0962 0x1c9406386fd0bd2 0x1e4496891f0606))) (q (q (w 0x1ee203cc5171156 0x1d0c5128895032a 0x16f445e8f4f11a2 0x22ac48f891705da) (w 0x1e43c28c7111e6 0xc33486730cd6 0x1f6a03cc0c50e5e 0x22ac03a832303e2)) (q (w 0x19a41b38b5111e6 0xc33980790006 0x16fc3fc40c7818a 0xc0c19181f10593) (w 0x2d4447988ab00ea 0xc339866906ce 0x1e60628079018e 0x31403c86710005)))))) (q (q (q (q (q (w 0x3161458ac280f3 0x1982047c08f0cc5 0x25043f740c78882 0x238a176cb5106ee) (w 0x28f43fe407980f2 0x284a181c709048e 0x16643ad43298822 0x76424943c78e4e)) (q (w 0x1d0e35c8a5c8857 0x1d4a3dcc79b0991 0xb9a3e1c6990b5a 0xb0435f47cb8c7e) (w 0x1fbe2538b788fc7 0xe0a3a1c7a90e85 0x1fbc3a947f78662 0x91c34e87588fdf))) (q (q (w 0x1ac456147fb9432 0x200e0d582e68ffb 0x1452405c55f0259 0x1e7c19c80d50ac2) (w 0x177c79340d585a6 0x15861668b988a2b 0x2c92409c70f18e9 0x1c147784819859a)) (q (w 0x20963748a1e903b 0x319a3e1c6fd0f85 0x1bd47354827849e 0x20b637c8f069053) (w 0x3eca417c6731f9d 0x19e480448318e1a 0x20ce3878cd28cf3 0x40ba41ac7131fe1)))) (q (q (q (w 0x1bdc79448378dee 0x210637a8d0a907f 0x39ca213c6f5084d 0x1e0c5f648458dea) (w 0x1ec63c087b090a7 0x3c5242ac6e90e7d 0x19bc7c1486983ce 0x204636f88109107)) (q (w 0x62204ac37f0129 0x10c40524189800a 0x5d60be8174814b 0x226e380837f1335) (w 0x14ac31982651b91 0xbd436f875b0dca 0xdfc17887010b56 0x207640e8ef28a57))) (q (q (w 0x2ad244ec19f1f4d 0xdfc11c48a187fe 0x229e266865c914b 0xf1639385910789) (w 0x22a63aa8ed307e9 0x2622456c6db0eb5 0x2c428f48af97ea 0x22ee4f68114916b)) (q (w 0x1daa45fc5dd1a31 0x78c492493995ea 0x1c041b58bc6929f 0x199c688883086d7) (w 0x7f4358867d0636 0x186406a82470ffa 0x221206ac9c50e1a 0x38c448497581c6))))) (q (q (q (q (w 0x282422d48b99172 0x262616980d488b7 0x3524c8c6731155 0x24b439287fd1412) (w 0x186475082cd0e02 0x19a43e98991124a 0x264e5b188aa81ab 0x3f1a3efc7df1421)) (q (w 0xdc3e785750ad2 0x16f450887df0a6a 0x3fbc215876a8f9f 0x1f7e38a8a8e8857) (w 0x190c4ccc39d0ed5 0x267600185bd1422 0x12324c4c989048d 0x28644c4869b078e))) (q (q (w 0xf1e3fe87250dfa 0x12342eb8591027d 0x225451289170efe 0x145c2978d8b078e) (w 0x19a44c986190652 0x249417e87d30dfa 0x4fe00188bd1322 0x10a433181d915c9)) (q (w 0x3dc00186690a6e 0x249430c892d0e12 0x234403c87d31322 0x1b543718314878f) (w 0x4fc42d88d08dab 0x20ea09fc079117a 0x198c14a842902e2 0x19a438881fd1586)))) (q (q (q (w 0x14ca3fec6190006 0x24e61ce85d11272 0x24b433489898e22 0x26444928619027e) (w 0x1f6c00180790fa6 0x3a09fc13f125a 0x3541e349a18892 0xc2978517027e)) (q (w 0x249430c898881ab 0xc33487d31322 0x3543ed807901aa 0x3ac214853681ab) (w 0x248c3358928827f 0xc6c1c5876a878f 0x198c33086e30d46 0x284429a842901d6))) (q (q (w 0x5ca4c4c5bd0e22 0x190c29949a98ace 0x116e380845a8c87 0x11e24d5cb9f123d) (w 0xa409fcda3027e 0x387411a825903ae 0x7e433a80750cd2 0x26be06a80031356)) (q (w 0x26bc0598b9b13d9 0x2ce00189ab01aa 0x26be468885b1179 0x3b52059c0790166) (w 0x19a44e8853707ee 0xb4c18149c38006 0x7e44e28e530dc6 0x276e4b288d093ab)))))))) (q (q (q (q (q (q (q (w 0x3e7c7cd84291ca6 0x8cc11a89bb0516 0x116c120824503ea 0x19d44d580750166) (w 0x2ce06a80030cd2 0x24a24efc2950195 0x267449647cf8f9e 0x1f3e0018e650f9e)) (q (w 0x32a4cec0eb1a79 0xc33487fd13aa 0xc3348619027a 0x8da065c0d50166) (w 0x70c0bd86d50632 0x267421b8111027a 0x1e405988f300ea 0x35400186691cca))) (q (q (w 0x1e406588bd0f9e 0x1f3e1648319922e 0x22f43e7885b1195 0x368a18cc0790632) (w 0x23cc03a89c301d6 0xc0658e6501aa 0x1f3c07184f28f9f 0xc0658e65117a)) (q (w 0x26bc18c80d50416 0x3ac6fd407980f2 0xc6603a88f28197 0x19a4332836d053d) (w 0x1e405980d50006 0x2ce40b909480f3 0x3562ca85a70919 0x25aa14fc3b50f51)))) (q (q (q (w 0xac44d8436d85da 0x2ddc4af43f187e2 0x32a2279c6ff0e4a 0x212448f4665867a) (w 0x7f412347cf917a 0x267614d8caa8ffb 0x1e6a4d7c1af2141 0x102431649b1835e)) (q (w 0x1e841fa44098d8a 0xa1c12347a187de 0x7e43888b709387 0x209e413862a93cb) (w 0x27be30c81c914cd 0x1f924efc9df1f7d 0x1f924f8c33f069e 0x26b24fcc34306aa))) (q (q (w 0x6e60dc882d0806 0xba24d6c4a30849 0x5941724a038582 0x1be47ca41658692) (w 0xc2401c85388df3 0x3d9c2824a0581f2 0x14b2509c4a3099a 0x1bfc4da852516f6)) (q (w 0x2cbc72f452d8b56 0x287e20d848c943b 0x2622513c3f710bd 0x28be340898983f2) (w 0xafc0d881ab1ce1 0x28d626483d49467 0x178e24384890bc5 0x2da1c1c3330705))))) (q (q (q (q (w 0x109451ec0270046 0x1e3c3d980e8947f 0x1ece7be87948f1f 0x3dac2fc8be118b9) (w 0xe9c0ed8a169483 0x292e56c85329487 0xc6c528c38b1d05 0x3af40074a5d8402)) (q (w 0x1822533c1971af6 0x199c2718a1f09b6 0x2bfc02084670d16 0x3fc100810f00a2) (w 0x14941fb84590e22 0x4004007899314f3 0x116444a819714ce 0x142c28686e10a4a))) (q (q (w 0x299e37f859d0a4e 0x29460fc8a511ca5 0x68454f8b391155 0x383c0074a8f82f6) (w 0x14944c98a8f14f2 0x14341a58a510a16 0x299c22c86e50dc2 0x299e37f859d0a4e)) (q (w 0x245a27ac0fb09e9 0x2c0c47b4a6794ce 0x3ac07f800f1b0a 0x65c706886294f3) (w 0x167453c889511e6 0x2a4e5338b4f0a1a 0x1b943888a5d001d 0x43a52ec34b0a1a)))) (q (q (q (w 0x294452e8023151e 0x1b944e6859d14f2 0x2a4c1a58b4f0a1a 0x37842964a5194ce) (w 0x2e24447452d8b56 0x1e2c476852d14bb 0xf0c5338a511236 0x29463888d268a5b)) (q (w 0x1b945288e31001d 0x299e4e68b4f0a1a 0x16cc6ed85d111cd 0x299c0758a798a6a) (w 0x1daa296c52d0b3a 0x14b448b4a4b9496 0x2e24442452d917a 0x257446a4a679e9e))) (q (q (w 0x299e0cb8b9514ce 0x1e82547c52d0222 0x3d3c4734a938f0a 0x2a3c08881a31186) (w 0x3d3c4584a8f8a5a 0x2a3e2968a8f1182 0x2d3c286852f0211 0x128c268848c952f)) (q (w 0x16cc5338608954b 0x1243338aa50a6a 0x1b842858a970096 0x14b45a789cd0dae) (w 0x29e454780eb0b3a 0x299e54780eb0b3a 0x37cc246850b169d 0x271c3c286111d96)))))) (q (q (q (q (q (w 0x23044588cb71166 0x22c6296859d14ce 0x3f7c04f82790fcd 0x18fc0788f2d139e) (w 0x94415f86ef1c7a 0x2fea04fc9811702 0xafc04f80f981f2 0x246c5bf88ca813f)) (q (w 0x14b629688b1116e 0x2eba3efc7df0ead 0x217a458c1b11522 0x217a45bc6ff176a) (w 0x1f9c65049c79512 0x29e6647883a94cf 0x2a3e06c80df0f35 0x2a4603c852d1201))) (q (q (w 0x2eba547ca8f13f1 0x1c3414f4a97857e 0x1b5c36c8fd6853f 0x20b606f882c956b) (w 0x178c1e6859516f1 0x1bfc386854f076a 0xb0c61a4ab78e4a 0x142c2914ab985ca)) (q (w 0x149a55dc6ff0b2a 0xafc7854abf8a16 0x1b5c37283129587 0x16fc4994ac58a52) (w 0x2b7649288f315b3 0xf0256fcbb510b9 0x22121e0c2410486 0xef2572c8c30696)))) (q (q (q (w 0x149257ac2410486 0x1bfc4af8b79095a 0xfdc42e4b038e4a 0x260407c8a8e90bb) (w 0x318a582c2bf1486 0xa47174b07976a 0x2c261668d4b139a 0x27343728b990849)) (q (w 0x250a586c59d1316 0x1c943f78b138346 0x247a58dc59d0dfe 0x376a458c8ab1162) (w 0x38ac34c859d1eb2 0x262c4da83829653 0x16744b7850b1bda 0x37cc24643838dfe))) (q (q (w 0x1bfc0d18611078a 0x2afc24643c58b3a 0x2afe3088df30dfe 0x167459ec1a31d95) (w 0x254c4c587f69693 0x181c0cb84d11bde 0x199a3fbc5dd1d96 0x7fe35981ff089e)) (q (w 0x1232227ce6511e5 0xf121c1c3830fee 0x2d3a1e2c59d167a 0x167437f87ef0dba) (w 0x1c9c3188aba8d67 0x177423b46318dfe 0x1fde0f18efc88ef 0x64654849f0f35))))) (q (q (q (q (w 0x217c17282c10586 0x2d4e33b81b1175e 0x2d663c790d51c85 0x290c58290e91fbe) (w 0x2c1615f80f90b7a 0x2d7606c80df0f65 0x6341a58b53153d 0x100c02b801c96cb)) (q (w 0x27c47c7401d8366 0x13a42be85fa96e3 0xe4c14d83d28afb 0x206c83a4b7796e2) (w 0x24cc5304b7b97c2 0x308410f471d8e3a 0x6cc02b862f08ce 0x206c1fd87610f36))) (q (q (w 0x43c2868d1a87f7 0x352a530cd850a4e 0x5ec17d4b879b0a 0x2e4e0bf888e971b) (w 0x1f2a5cac1811131 0xafc07c8fdf0742 0x3e4634863e8f97 0xafc7ef87cb05ce)) (q (w 0x2ec133808a8f97 0x2e660c0888684cf 0x1a343e9833b1161 0x247a458cbab117a) (w 0x22f43e9833b116e 0x1bfc3a986dd1156 0xdcc47148b19162 0x16cc53b48b19162)))) (q (q (q (w 0x22de1db86b50ef2 0x219c5e480990115 0x17c40bd818b09c6 0x2d4445b88a30bea) (w 0x354440836706ee 0x16ac2b3852f113e 0x1ad43bc48678b4e 0x227e1bb8b511282)) (q (w 0x13747a38bc90115 0xddc1b3817b113e 0x14d21b3c48d172a 0x247c5d78a5302ba) (w 0x138c5cc8367117a 0xcec2df85f50be2 0xd9c6c08e5c86cf 0x16ac2ca85a710ce))) (q (q (w 0xfc21b3c8b10ace 0x1bfc56f43f1833e 0x219c17a88c090cf 0x248c34686dd0dbe) (w 0x1bfc4b587590eae 0x1bfc39288a8913f 0x16fc2fa8b9502f6 0x227c2d385ab0ace)) (q (w 0x17d244fc7d31156 0x360444348a3971a 0x1d5c2b385ab1153 0x1bfc44f88e70e4a) (w 0x247c43388bc913f 0x1f4c36e87590d1a 0x1b7c17a86ff0eae 0xd9c45586ff0eae))))))) (q (q (q (q (q (q (w 0x22de0bd83ee9163 0x247c31581b11179 0x1c5436087550d1a 0x22da4b5c5bd0ed2) (w 0x2eac2fa896b0716 0x22c42b388a30b7a 0x16f445587d30dfe 0x22ca451c367113e)) (q (w 0x1a3436e8867160e 0x1bac37f87590eae 0x2e642fa48b191be 0x228c45885670b56) (w 0xd9c455889f0b7a 0x2cbc23a43678fa6 0x22f2451c073113f 0x22ac458c91f16a6))) (q (q (w 0x13941fd48b387aa 0x23444798f8f1fbe 0x138c39788071146 0x12b41ea891f1672) (w 0x1c944af856d16f2 0x247c49688950dd6 0x1bfc2fa85f91156 0xcec459881d0fa6)) (q (w 0xd9c0c385bf06ce 0x22521fdc3671352 0x22c45bd8807903a 0x17e47b58ecf1156) (w 0x61c2de8c6b07aa 0xfee1b3833b07f6 0x24b439289a90ead 0x201c45e48a38dfe)))) (q (q (q (w 0x1f4c48f886716f6 0x1d643ab868d0dba 0x17e47b585671d9e 0x31ac45586ff0bea) (w 0xfec0c388a30b7a 0x105455d436786ce 0x1a6414f848d15ba 0x2c8418443fb92be)) (q (w 0x249446882bf03c6 0xa7c7b683fa900f 0xbb445e88070a9e 0x14bc471892d06e6) (w 0x397422e43fb86ce 0xfee1fd88aa88bb 0x3c2a22ec18108b9 0x2252403c92501d6))) (q (q (w 0x22ce68a88678302 0x1c943ab85ab0ace 0xfee49683fb0dfe 0x207c35f8b5d0f59) (w 0x22545a88be104de 0x30042de8f6b06f2 0x22f42de85f91d9e 0x3b223d6c3731156)) (q (w 0x3d1c85d8c8f0562 0x2d441bb83790302 0xcec2de86ef0f96 0xfec3d688ab08ba) (w 0x35c47a8445d91c6 0x1da41c583f110f6 0x159c3ab86dd0e2a 0x16f437f85f50bf2))))) (q (q (q (q (w 0xfc61b383fb08ba 0x1eb645e8c5311a1 0x43a404f863f1609 0x1f2c15f8a051fbe) (w 0x3d1a04fc6ef0b7a 0x1bfc3d08aef0b56 0x1f2e2de87f902f6 0x12323fcc1811109)) (q (w 0x1f2c1fd48b783fe 0xfc647183f108ba 0xafc50289b105cd 0xfee377811f1fbe) (w 0x1afc2728d7111e5 0xf342a4850b071e 0xe2c1fd88d10e1a 0xa841e885f91ed6))) (q (q (w 0x1bfc29783d50536 0x15b427282ca879b 0xa842fa85f91ed6 0x9bc47983d507a2) (w 0x20745048de1112a 0xfc41b383cd117a 0xb2e66588ab0676 0xd9e06c80df1465)) (q (w 0x61c49685bf0595 0x1c7427842cb87e2 0xe44767882b1036 0xa9c1e885f91ed6) (w 0xcec2de83d50542 0xfc416581871156 0x17d42b387de8597 0xb2c45185bd0dfe)))) (q (q (q (w 0x245c1f8818707e2 0xf360bf8a9e8597 0x3b146d586dd1369 0xfc61bc85ab032a) (w 0x43da02ec5ab00b9 0x212c40f867716ba 0x3dac2fc8ecf1036 0x1eca1fdcbe10b7a)) (q (w 0x44077c53501de 0x314c3ed445d9a96 0x31c41fd84f1917a 0x29821fdc72f123e) (w 0xfec165471d9a56 0xfee47188ab0bd2 0x6c45d78ab910bd 0xfee0c083fa8f67))) (q (q (w 0x36aa3e5c3f11129 0x1f2c47147db9d8a 0x16ac3ed43fb87f6 0x1f6e7ef90808f97) (w 0x3b3c2fc47df8a6a 0x5040a1801c903b 0x6342fa8f8f0fbe 0x7422e88d0803b)) (q (w 0x207c40d8b65117a 0x3dac2fa856d090a 0xe4c5b8401d831a 0x30bc5c3906d11a2) (w 0x3dac40d801d11e6 0x17d42b685670bf2 0x765b288bd031a 0x22ac00e84bb0a65)))))) (q (q (q (q (q (w 0x761fd818d0bf2 0x23cc0d8815b10bd 0x1c7419d88bd1162 0x1bfc44a87cb00ba) (w 0x220a02ec7250cee 0xd243f380b3109a 0x39b445e833d0992 0x21ec60789c107aa)) (q (w 0xdc0c98b211672 0x17bc299853500ba 0x22542d58d650e5e 0xb2c1e1878b02e6) (w 0x22ac1fd801d0bd2 0x3ba00ec91f0b7e 0x10c422f90a1035e 0x1e404f89330a66))) (q (q (w 0x238c278872f18e2 0x227a02ec72f18e2 0x379c059c00f00c6 0x17447984151b0a) (w 0x20743f9881f0faa 0x15b42b3872f18e2 0x1762fc84e30bea 0x14cc29a80371f8d)) (q (w 0x1762df805c8283 0x1fc7a7883b11a1 0x1d7c3c5819902a6 0x24941bc88950bd2) (w 0x13b4499889510f6 0xe2c3af878b0ace 0x163429a80eb17a2 0x17e42fa8c6f103a)))) (q (q (q (w 0xb2c00e88ab00ba 0x50e39780790bd2 0x2254479819514c1 0x14d40a180eb0dfe) (w 0x159c637875f0f16 0x74455805d0bea 0x1762df85e90596 0x17602e85bf1ed5)) (q (w 0x186431a874b1bc1 0x1bfc4c98925082a 0x17433981438cd2 0x742f482cb1156) (w 0x1a6c34c8d6280bb 0x29bc3ad801f001e 0x18643888811021a 0x24cc29a892501d6))) (q (q (w 0x54c45e809f11a2 0x22542d583790a56 0x1e43978c710302 0x1a2200fc17b0dfe) (w 0x27e31e86390c32 0x22ac02e801f0039 0x1e047a285e90596 0x238c2f482cb0a5e)) (q (w 0x22542d5871c803f 0x5ec37f88f30302 0xb2c3978c710b7a 0x7e00f805d0bd2) (w 0x50a02ec4f70919 0x50e2f482cb1322 0x22f200fc01d003e 0x42840d481af1c76))))) (q (q (q (q (w 0x3bc00080571266 0x22ac40d881f0fb2 0x15b427285bf11a2 0x15f482f81731aca) (w 0x17d20adc01f003a 0x23ca1fdc5b50ada 0x346c23a415b82b6 0x138c6c280b28863)) (q (w 0x10542fa85f90ace 0x56c059c5bf1bce 0x804027415b803a 0x3c246805f012e) (w 0x29bc4aa807b0102 0x1c2407581931642 0x14d421489250c32 0x21ec2a485331266))) (q (q (w 0x3dac27684e50b1a 0x1e439785f50bf2 0x16ac47987250dfe 0x56c00e85bf112a) (w 0xb2c00f83c30f16 0x61c00e80b30bd2 0x50c00e401f803e 0x4e45c0401d803e)) (q (w 0x37c0dc401f8276 0xb9c06f8408809f 0x20244fc81b705ca 0x2f8440f881b0d7e) (w 0x234455b892c8167 0x14bc3978c710bd2 0xeac3b5413b8786 0x300449280b30d4e)))) (q (q (q (w 0x247c46888f3145e 0x2902059c8951ed6 0x247c44a804f01de 0x2cc2f48e131756) (w 0x17a47098bab103a 0xfc400e807910ce 0x34fc3d68d3f0276 0x13c077881e8167)) (q (w 0x27fc60d89f0809f 0x2a0446b413b970a 0x56e22d88bc8287 0x13e37583fb009d) (w 0x6e644a81931aa5 0x7c449683bb1ca5 0x22f40ad813b059a 0x3dac1fd881b009e))) (q (q (w 0x24cc49285f909ca 0x234443d80710372 0x74276891f11c6 0x13e82f85f90166) (w 0x361409dc9ed0225 0x234418c88f302b7 0x21bc77088888373 0x17d42b381b88597)) (q (w 0x13e00e905f009e 0x2cc1d5c18711c5 0x2874492404f809e 0x13c00e88d11266) (w 0x1a0c23e40b39a7e 0xc64479841507e3 0x105403a83f08813 0x17e4271840887e3))))))))) (q (q (q (q (q (q (q (q (w 0x222427183f08813 0x11762b385ab0be2 0xfc427e8abb00b9 0x1764448865082a) (w 0x7402780b30811 0x21bc03d89ec8813 0x37841658153118a 0x11740c2805d06f2)) (q (w 0x61c0bd81430302 0x13c0598d3f0812 0x392445e404f803a 0x54206405d91a2) (w 0x3eba00ac46508c2 0x13a059c0151012 0x1b84194404f8b7e 0xb2e40b87d88287))) (q (q (w 0x11e2194cd3f119d 0x1d46f384151342 0xabc0d3440993de 0x14ac22d81f5046a) (w 0x237a22ec0751502 0x261222fc8e10cd6 0x11e4266848d0286 0x1bfc03a83f11576)) (q (w 0x26ac2278143882a 0xfc60278669003a 0x1d419183af0fe1 0x19d40fc866911c6) (w 0x13c1f882c9003a 0x27544c4892c8647 0x277470e800f0382 0x17a427a845d00ea)))) (q (q (q (w 0xfc41648669003a 0xc8c1e1804f0cea 0xd744e289de8647 0x135c09e840908a6) (w 0xc8c7df8e5f0c32 0x13c33482c907e2 0x24ca00ec52f003a 0x4f6476804f8ba2)) (q (w 0xf12164c01d122d 0x16cc49943239636 0x16740d1860b06bb 0xf165a48b28875f) (w 0xe0a1f8c3af11e5 0x38ac4b784f30d32 0x238a204c59d0dfe 0x69419443f187e2))) (q (q (w 0x18442d98df30a0a 0x16740d18b3d0c16 0xca616483f111c2 0xb24194878511c5) (w 0x1acc1ae86068653 0xd7616488f30b3a 0x10241f8c04f1259 0xca416488f30786)) (q (w 0x1dfc1f8432986ba 0x249447982c90652 0x16743bf8b028653 0x238c3c2832286bb) (w 0x2df416443238a5e 0x22f45448ef487e3 0x24b47fc88d11612 0xc8c2ce8991123e))))) (q (q (q (q (w 0xb2445583f10efe 0xf161e2840887e3 0xb242ce8de10651 0xb22194c92507e2) (w 0x2a6446243238646 0x10261a58e8287e3 0xc8c1ae8cb71259 0xd74496445d8592)) (q (w 0x13c0dc44f18592 0x1174278859d0373 0xfca22ec2c90652 0x239c0d18a930556) (w 0x1bfc164859d078a 0x246a155c01d0d26 0x1d4a279c8dd0f4a 0x18c455d828d0c66))) (q (q (w 0x2a4c2f38b510e4e 0x239c0d18b3d1bb6 0xaac279859d078a 0x7437f852f0d26) (w 0x50e3418142851b 0x1bfc4b7877f0705 0x38ac34d86990b3a 0xa341e1892d0557)) (q (w 0xa36164832908ba 0x23cc4718785075d 0xb24194845d0286 0x740a1813c8707) (w 0x4f6146845d0652 0xa342ce8b7f0371 0x3a6a0a1c329027a 0x1bfc4608b4f038e)))) (q (q (q (w 0x6e47a7805c8373 0x50c1c183c30556 0x2494194845d027a 0x4f649888ce80bb) (w 0x17400e835d0a59 0xe6c1e741438592 0x1b5c3408eb88373 0x3d3c349428d8dc2)) (q (w 0x2c24461801d16fa 0x16744c586dd1346 0x1822194c2c90286 0x284c26a833b151a) (w 0xa4101848d05f2 0x1b9436b8009083a 0x1a2c4c5850b0dc2 0x10ac299435d872e))) (q (q (w 0xf440bd86090b66 0x1d6c251833b072e 0x13c41ae8cf7084a 0x2734584805d0dfe) (w 0x50c2ce898b0dba 0xd7634583290592 0x1dfc1ae893911a9 0x2c2402e8b7d0d16)) (q (w 0x16744c586e10dae 0xca619482c90286 0xd763ad8bbf05f1 0xd7443188b71411) (w 0x1b842858329081e 0x273436b86dd0dca 0x167402e86ff1316 0x3322194c2c90286)))))) (q (q (q (q (q (w 0x12c333839d0ba2 0x3c0fa80610226 0x116c36b86e1083a 0x262c5868cc3139a) (w 0x50c164805d0b3a 0x50e27883230652 0x50c5a7828d10c5 0x50e164805d0652)) (q (w 0x1d6a191c0c30f1d 0xbc436f86e51b4e 0xca61b986ff05ea 0xd763ad863305f1) (w 0xf121c1c17f17d5 0x17400e852d0f56 0x18cc3ad43af8286 0x12340ff8a09064a))) (q (q (w 0x142c20d8421001e 0x1b5c36e86e50a1a 0x1cbc4c58329139a 0xb6c2ce86190dfe) (w 0x1740a182c9075e 0xca6210863c864b 0x17400e82ab0a59 0x7fc504401d8286)) (q (w 0x108450f835d001e 0x1b74372850d0a16 0x1bfc4c589cd0dae 0xca20ffc59d0c32) (w 0x7fc00e42ab83a2 0x50c02e83250786 0x309c154401d8592 0x50e26b86b880bb)))) (q (q (q (w 0xe1c1578a7d045d 0x1c40c9807b038a 0xabe081897c83ff 0xc42164c5db0a79) (w 0x1b40894325a032 0xd762bb88548653 0x2a0a1d7c5090a79 0x1b3c29e43c5831e)) (q (w 0x116e0ed903a8857 0x1e3a22ec68d1081 0x1e5440f90c30ae6 0x46e08d832e89e3) (w 0x339a279c4bd0a65 0x51c09344f58efe 0xaa093c0cf0666 0x11b4007826b04ca))) (q (q (w 0x14f46e3869f08d2 0x1d5c3ac86c90dfa 0x1412093c0cf024e 0x1fba0a3c4890916) (w 0x164439381471dce 0x44a0a3c6ff0a16 0x2764093853f08da 0x181c39384890a1e)) (q (w 0x1e448685910c16 0xcce6e38454824f 0x122424581a10a09 0x13f62c8860b0c0e) (w 0x7446d4127824e 0x51c480452d91b2 0x181c27e81270a02 0x13418d41278b22))))) (q (q (q (q (w 0x51e2ea8126809b 0xddc3ac44fd8f0a 0x1406364900486ef 0x2432170c5d705c1) (w 0x7448044fd89fa 0x13f627e856d80f2 0x315a2b9c43f0a79 0x17642b9458d87fe)) (q (w 0x18643fe86668ae7 0x18ce2ec8d188c63 0x2432349c1a3091a 0x1ace480869f80f2) (w 0x167427e8ad10d26 0x1232349c1a30f0a 0x1e1456886931d96 0x179a349c1a309fa))) (q (q (w 0x2c545a88b3f0206 0x182c76586110a0a 0x68c1eb84fd0f0a 0x1aca0d2c1a50d26) (w 0x68c69081a50b3a 0x14f43708666834b 0x1c2c78443d78e1e 0x179e266848c89fb)) (q (w 0xafc5618bcf1251 0x69445e88d11156 0x183c2f3853f01d6 0x16842c881a30f0a) (w 0xedc26886b88d27 0x1a4c3c28be509fa 0x1a4e0d187850c1e 0x1a4c38ec5d906f9)))) (q (q (q (w 0x298c7ea88c08d27 0x3ac1eb81d911a2 0x11dc307853f09a2 0x1a4c1be85d90896) (w 0x1a4e0d181a50f0a 0x129c2518b671171 0x6a4440848d175e 0x1bec5c082e701c6)) (q (w 0x128e19d8379057e 0x3b2c2518b150a09 0x182c2ea8f990f0a 0x234448087850346) (w 0x69634988bd034a 0x3b2c7cc848d09fe 0x1e140d1860b0baa 0x13fe27f848c8947))) (q (q (w 0xdf2251c5170945 0x128c28b81a509f2 0x1a4c38e860e8d27 0x128e0d187850946) (w 0xdf42ec8db30349 0x6960d187850b3a 0x13fc4808df30a09 0x3e643058ecb0baa)) (q (w 0x68c3c284a3034a 0x12342ec8db2834b 0x1e8414385910576 0xdcc40283ef162a) (w 0x68c0d28701215e 0x3c8c08841a58f0a 0x68c6bd81a3050f 0x38c5c041a5834a))))))) (q (q (q (q (q (q (w 0x128e4ad88d08577 0x256a215c6c90855 0x51c24644ff8752 0x1e140d28ad10c66) (w 0x1c2c16441a58346 0x1a4e3698bd28593 0x1af63a086bd0e89 0x1c76357844b1ca9)) (q (w 0x124e4bf84930a65 0x1c9e38585db2105 0x15023a0c3571005 0x1b4c36e871517de) (w 0x1d2e0c58cc48da7 0x12123acc68d0d79 0x1b9429e478b8ad6 0xe5470c47ab8db2))) (q (q (w 0x264c20887d28f5b 0x232403c88c68823 0x1f5600188da8f97 0xcec17a47d98a5a) (w 0x1fbe1a68f768fbf 0x24ca3f8c19d1551 0x117431c47fd8b8e 0xb9417481a90d86)) (q (w 0x7447d445d869a 0x1ba4701480380f2 0x20ae2ef848c903b 0x125c02d48638bc2) (w 0x219e24e858880b7 0x3d8a27ec5db09f9 0x34d42a14881872e 0x142438981031c6e)))) (q (q (q (w 0x13d62ed84f49107 0x377244fc34d1ac1 0x130435f48a38b46 0x136426f8ea69163) (w 0x37483848b78e16 0x17c40b185fa9173 0x24e626684549183 0x17c24aac59b159d)) (q (w 0x176c307496b8b86 0xe8464b496f8f06 0x1df468785468743 0x194421c864e930b) (w 0x26262cf85248873 0x3f324d0c5db14f5 0xa4435d49a38752 0xfd24d4c6630cba))) (q (q (w 0x2a024d8c3ef1376 0x1b0c42a49c1832a 0x7e434549cd9df6 0x14ca345c6670cba) (w 0x17646e349d5a07a 0x27762ea8dc693b3 0x49a4b9c1a312e5 0x3afc50341278efe)) (q (w 0x46439e447388e6 0x6ea08cc35b0546 0xb0417382e901ca 0x3fc11e435b867a) (w 0x277e2c28d1e847b 0x2eba4f7c05f001d 0xa9c80a49f994d6 0x6243988fde9427))))) (q (q (q (q (w 0x1cc62bb892e8313 0x1d1c17a4a1d80f2 0x17ea3a3c7010dbe 0x1492517c4e90af6) (w 0x134c05a4a418052 0xac45594a61817e 0x29ae15f881c8563 0x150c2ab84d5143d)) (q (w 0x29be387850919d6 0x29de26b84db0a7d 0x2a9a3e3c7c70405 0x123253dc70f0896) (w 0x29042cd8a838b1e 0x25a413e90169513 0xf52546c6150ca6 0x2dba549c255049e))) (q (q (w 0x33c0a54a998c32 0x4b62ad812c954f 0x29fc0a94aa982a6 0x12442064a7f829a) (w 0x2ae62ea8e1a956f 0x24ba55dc5970a4d 0xd341a58899136a 0x2b462cf8608959f)) (q (w 0x45c29380231749 0x65c2cf89891a86 0x2b7e0c18dc095bb 0x2c0e2bb8c950bf5) (w 0x16c2582c0fd0a85 0x3712583c4870916 0x168c6c84b098836 0x13645394b0d8912)))) (q (q (q (w 0x13dc3018a72962b 0x414007460380da 0x66c3084a73820e 0x2ca60af893a9637) (w 0x9ee3ba827b07d9 0x183a597c2c508b5 0x65410a4b3d9bde 0x2b341588aee842b)) (q (w 0x2bbe7a385f48563 0x1b9a06bc2d701ad 0x14a42ac8a6f01a2 0x1c3c38185090a4e) (w 0x11522acc00b0c32 0x1092537cd091bfe 0x1c4c69444258e06 0x2d4638783ae967f))) (q (q (w 0x134426689531289 0x2d4e1cb876692a7 0x149a5aec8090029 0x26625b2c525084a) (w 0x6450649998b8a 0x1c2c3d287a896cf 0x1e0438587a696e3 0x2dc63c08b708f4f)) (q (w 0xc36372830d0a8d 0x186433e82910cc5 0x1adc35d870f088a 0x2de60368d1a8d6f) (w 0x20ea5bdc4871c69 0xfe452a4b7d9ab2 0x130e261846087f3 0x29562e084e50eca)))))) (q (q (q (q (q (w 0x17062e084e50be1 0xc5a5c3c4511b3d 0x2e3638982d5020a 0x15025cdc5b90d7d) (w 0x166c2464b9f8e1e 0x2e9612683d29743 0x33925d5c6e92035 0xa545004bb18e56)) (q (w 0x2ed639287771cce 0x1aea0cdc19b0c11 0x2c58646bb852a 0x12bc2114b0d832e) (w 0x1b7c1894bbf804e 0x13ca5e2c70d0efa 0x96c4e144bb8976 0xeb425b44f38662))) (q (q (w 0x12de00e892a875b 0x114e22984d51999 0x270e1cc838f0f31 0x112638884490e45) (w 0x30da289c51313ed 0x34c59649f78662 0x30da4fbc70513ee 0x1c444fb86e7066a)) (q (w 0xcd638282cd0c32 0x73431b826905f1 0x18640fe824704d3 0xbe619a8705059a) (w 0x91a134c70504d1 0xbe432f8269164e 0xb3430c8711066a 0x80455e8b6e84d3)))) (q (q (q (w 0x3c16686190e22 0x1c8a100c81904d2 0x162a134c71108a2 0x196416688190d52) (w 0x18c2100c7110402 0x29341b18a49164e 0x1c141668711186e 0xb3452842018402)) (q (w 0xbe440c800e85f3 0x3ec6788b3085f3 0xbe410087050e22 0x29345c18b308403) (w 0x2ce447142f9859a 0x199c3b8831a866b 0x253454288e48c63 0x1aa60c188748cb3))) (q (q (w 0x3c7a391ca1f0c69 0x10de33f84370386 0x332391c7030e45 0x152c4fe40cd8ade) (w 0x1da43b38277098e 0x1c5c420849d079e 0x1dc6374834d12c6 0x1afa4fbc2d31375)) (q (w 0xf443a28273092a 0x1d166ba8c4507aa 0x4d621d82cb0269 0x27ea165c69d06ed) (w 0x12744b643778d86 0x1ba4574873d03de 0x1c5c39f854b0e2e 0x261c49d84c70dd2))))) (q (q (q (q (w 0x1b6c396830283df 0x2d0c71289688877 0x1b6e38589a08d3b 0x17d42fc856b1edd) (w 0x1dfc5da496d9ed6 0x1df24d0c5a50dfa 0x294638a86c115ce 0x6f2542c6fd1b5d)) (q (w 0x16c3cd882507fa 0x6f63538ac10fca 0xd441e7824f0e79 0xb147e5882287fb) (w 0x24ec4e785c7037a 0x6f6374900d085e 0x6f60de87631265 0x16c41284951d49))) (q (q (w 0x208e140897e8ec7 0x26444924abd9276 0xa7e3c0829e95cf 0x49a4cdc7071335) (w 0x90c44e41278bae 0x293e0c98a4e913b 0x25ba155c7050555 0x1cac170496f8346)) (q (w 0x2dbe37a903e85c3 0x277245bc4dd116d 0x144458249dd8a1e 0x254e2f08952960b) (w 0x1fea5e3c6f3201d 0x1bdc2c647fb8b5a 0x1bde37a87408b1b 0x34c23a0c101001d)))) (q (q (q (w 0xe409a4bcd81fe 0x55637a8154826b 0x1a2a1dcc7010771 0x1bc44fc468b8e22) (w 0x2f4e6da8d2493f3 0xd6a337c66f0fed 0xa2404d435b8df6 0x233a05bc0bf016e)) (q (w 0x24b2144c8c50ce2 0x80c38487f79e9e 0x186433480fb11a2 0x2f660018ae70fa6) (w 0x22525edca951129 0x24b454a89432146 0x2344220846d1596 0x3c08880fb17b2))) (q (q (w 0x68c79c806d00c6 0x3acc49588bd15ce 0x24b2220c00300f2 0x3410187091596) (w 0x5c408842038cd2 0x80c49541718852 0x804468861900f2 0x1f3400187d315ce)) (q (w 0x110456a8a8102e2 0x410422e41718346 0x1ed400280e68407 0x16142b790c31f8e) (w 0x11cc1fb851b0b02 0x14dc29a84290982 0x1164001866900f2 0x12646a440058dda)))))))) (q (q (q (q (q (q (q (w 0x264407b800481cf 0x186438280791256 0x1f4c45e820111a2 0x14ca002c00315ce) (w 0x65c45184290b66 0xfdc44a8a0708e6 0x1c1400289d115ee 0x1e44958669117a)) (q (w 0xc3e98ae70c32 0xc3348202800b 0x1a3470442038dda 0xfdc28c842702aa) (w 0x9840a94441869a 0x29fa130c30114fe 0x1f1a180cddf1f3a 0x11c4234810f13da))) (q (q (w 0x1e246c58f5888bb 0x1b2422e86110c12 0x18e431b84110832 0x146c2b382610602) (w 0x22540cb82030882 0x238c00282db152a 0x1f4c573892b0c32 0x1e40b880030cd2)) (q (w 0x5c654080058dda 0x161428d83f7027d 0x1d437680030cd2 0x5c40b5892b000a) (w 0x2d9c28e400580f2 0x33f428d413f8a36 0x12042b78ca7178e 0x2d14461416b8dda)))) (q (q (q (w 0x80e321897e82e3 0x234a130c9c51d81 0x189428d43019e9e 0xc2b78bc702d6) (w 0x2964343416b8dda 0x19d44c98a95117a 0x10da208c585089e 0x186472f89e50096)) (q (w 0x23442148964886f 0x264c33a844f086e 0xc002852f0cd2 0x1c140e381ec88bb) (w 0x264c15e82bf117a 0x7640fa8e9d0cea 0x10dc468845d0cc6 0x1c244958411112a))) (q (q (w 0x264c33a844f0c32 0x19a437680790a5e 0x23420f6c0050006 0x264c29789e51596) (w 0x113c33a86190cd2 0x104600180791256 0x10440fd85d10925 0x264c227892b125a)) (q (w 0x7b4001866900f2 0x94c50541ed800a 0x104637483571756 0x1cfa21bc2411645) (w 0x23f222ec7190a96 0x13a4822446980f2 0x91435c883088e3 0x7b446d44738486))))) (q (q (q (q (w 0x30f410b448191b2 0xa0425f8a668927 0x24ec4bf85f11582 0xc8418f83068a67) (w 0x186433e897a8643 0x6c4505454b8e1e 0x1c2c2ed8dc68c23 0xf2632283c88c87)) (q (w 0x1a1e03c801d11fd 0x1e2627c85d90c11 0x4232343c6871215 0x4e457444c18982) (w 0x12f44bf4137826e 0xa0432a4139897e 0x2adc23144bf84f2 0x2c74174446588ca))) (q (q (w 0x183a3dac2bf060e 0x129430747c792a6 0xccc215490b8c16 0x250e05884628667) (w 0x25ee33981e3128d 0x282a4c9c8a319ad 0xfe40c449d18dde 0x273c29b8645026a)) (q (w 0x4d600180f11e5a 0x6265ad86e51591 0x1bbc5058a8f1301 0x142c2c7898a8c8b) (w 0x30e42148ce8939f 0x2d6c0108e9a93cb 0x1b2c6674a598e0e 0x2bde0808e0c956f)))) (q (q (q (w 0x3a4f4c2cd13d1 0x3cdc0074b1d8042 0x2d9e56a8af71647 0x2f6607e85111669) (w 0x1dda5f1c39515bd 0x1b7417a83d907ce 0x2fae385853d0f56 0x2fb6375866b18ad)) (q (w 0x336a5facbdd1809 0x16f455e4bfb8542 0x30362d98fb6980b 0xcca610c41d0a49) (w 0x1cc7f643338d9e 0x309e2bd881a984b 0x17e2615c6f12135 0x1a545e34c3589ca))) (q (q (w 0x39ba5e3c84d090a 0x355a61bc44b0bb2 0x1e0c1704c3d8dfa 0x91c514879e85c3) (w 0x151c32d877c8f3f 0x9dc82b873a8cb7 0x33d41e9869504e2 0x32046ba86bf0732)) (q (w 0x121261fc81b1096 0x1d142fd4c438976 0x31262bf83530e8b 0x195261fc6e9187d) (w 0x12fc1e9827104ee 0x17c424a873a8cab 0x3e8c59f4c4b8af6 0x17147364c57876a)))))) (q (q (q (q (q (w 0x316e1c9879898b3 0x312262ec57b1ab5 0x19cc4f24c49831a 0x66a4f2c39703c6) (w 0x122c5d8419b8b3e 0x11e26c80469763 0x416262fce911119 0x30047b585f9049a)) (q (w 0x2e144cc8c1b17a2 0x9361ce818707a6 0x25e423c84a70bcd 0x76c24945e78d06) (w 0x22fe45f848c8927 0x38c4bcc3591701 0x306e2eb89729333 0x22f2631ca491179))) (q (q (w 0x125c51b4c659d6a 0x78c1bb8766892f 0x27642464377872e 0x11447a549d993ba) (w 0x28de0f18f9093bb 0x1c24633c72b0eed 0x31be2bc890298d3 0x31ce36786d705f1)) (q (w 0x3a234c01d08d1 0x166c6104c75970e 0x2e1e0808b8698f3 0x626383810b0311) (w 0x38ba597c2c7165d 0x423c0a04c7b859a 0x177c5d841418b7a 0x79c5fc82829907)))) (q (q (q (w 0x79e1d3827f0d4e 0x1cac2ef89e3133d 0xd1438d885484ff 0x278e7a7890c8507) (w 0xc1c1908279047d 0x184448f4c918612 0x1bbc71f8ea31156 0x325e4a5892a8c23)) (q (w 0x22ac64ec56713f1 0x3a8c6bd8d85123e 0x328607e8101001e 0x247c455857f13f1) (w 0x26f47518e3f112a 0x25842a185df19ae 0x1424385892b1942 0x32be6d188aa9957))) (q (q (w 0x32ce751891f13f2 0xac117825d1e75 0x55418481a903b2 0x27e4455425d857e) (w 0x247c20b8d8504ba 0x3f40808ea3001e 0x15fc65980eb0216 0x32ac0cf8195112a)) (q (w 0x126467d425d9256 0x55435e86271957 0x1e5c0728eeb108a 0x22ca3cbc2bf0aee) (w 0x27e44558a81032a 0x270444a48b39256 0x22cc5d7857f1156 0x282c0d48859123e))))) (q (q (q (q (w 0x1e5c480825d121a 0x1bbc4798c97125a 0x149212ec92b057e 0x1e5e2b3873910ba) (w 0x192e40b8b910c95 0x243242ec2bf01f2 0x1f94479885d17ee 0x2434016864a90bb)) (q (w 0x157c0928c31001e 0x39a42468d85029e 0x1a3c4a5892d10ba 0x19bc49287971776) (w 0x1f4c0d884930fca 0xcec15f86ef0c3a 0x22ac4de8357068a 0xd6444a81951502))) (q (q (w 0x496479892b04ba 0x281c087867d100d 0x36a46f386e116f2 0x247a2afc703082a) (w 0x2a04455855f024a 0x65415f88f3137a 0x24ac12e8359112a 0x1e6c2a98308824b)) (q (w 0x37407287e508b6 0x19dc0d88e3d0926 0xb8c7e04553857e 0x381449281e30436) (w 0x43c0288063001e 0x243437788f30f7a 0x152c492455f8006 0x3ac18481d903c6)))) (q (q (q (w 0x23cc001890d0abe 0xd5c2a9891f057e 0x22e44c04553868a 0x9e40f082110fc2) (w 0x84615f895b0612 0x3c7028b211219 0x3ac3de810f00c6 0x23cc2a98ae70422)) (q (w 0xd6444a819505fa 0xd5c09289010416 0x14c4495825d068a 0x9741ac8895032a) (w 0x111421841259256 0x22b41d642119c0a 0x2494337891f0dfa 0x20c6ce88ab0422))) (q (q (w 0x53c25784b50952 0x6541bc85ad02a6 0x122416d80e3112a 0x8fc2e290e884bb) (w 0x1a343e741e783ce 0x3c743e188ab1322 0x24b463882df0e4a 0x4bc39783c303ce)) (q (w 0x1f3a0f3c5ad032a 0x22ac34686990cd2 0xa341b6875b1352 0x3c34986cf0dc2) (w 0x3814387844512fa 0x3ac3de81e7124a 0x4bc0ca85ad1922 0x15b4486872f0786))))))) (q (q (q (q (q (w 0x1cd20f3c33b090e 0xafc4ad830904f2 0x2e040f387f484f3 0x1bbc16d825d1302) (w 0x79e2b6890d057e 0x9763858c6d1905 0xa363de8d1b021d 0x249216fc0eb09fd)) (q (w 0xa344558e051346 0x15b448682df1c7e 0x2c1412e8cd6875b 0xa3212ec70b1c0a) (w 0x15b4486825d032a 0x1ea4415425d8786 0x3ac4ad838b17fa 0x24b4638870b04ba))) (q (q (w 0x289444a8195075a 0x243439783c303ce 0x3b5c00741e78ada 0x32ba12ec10101fa) (w 0x2a2c48f83f71dea 0x97464489251d46 0x24340f389010dfe 0x177c70d41e78ada)) (q (w 0x79c092428d8e16 0x320c246412591e6 0x25bc385800709f6 0x266444a41e7922e) (w 0xeb62c785931202 0xeb4304846d022d 0x69449581a30baa 0x24046508610875b)))) (q (q (q (w 0x228a218c3591332 0x335c21888951fba 0x24ac0f3892d075a 0x68c0d28445087e) (w 0x163c4b941e7922e 0x1c4aa8b75117e 0x243400289010fee 0x79e48b81a303ce)) (q (w 0x2c5c1d6c42b04b9 0x376c4958acb121a 0x10c62c78c1b125a 0x278a236cacb1255) (w 0x306c49684310baa 0x2f3c49644318b1e 0x243458b8d0901d6 0xafc2188901000a))) (q (q (w 0xb7c7ee853e8863 0x22fa244c92b125a 0x1224003896f09f6 0x68c002890d034a) (w 0x122648b81e70862 0x245c0038955117d 0x24342ce846c800f 0x1512254c6331d96)) (q (w 0x2b2c48685d9075a 0x68c25487851256 0x12a62cd8996875b 0x1c49683ad091a) (w 0x79c21884891202 0x23cc09289170346 0x3f6c5a587cc800f 0x2d9c48680051202))))) (w 0x1c45e81a315aa 0x591e6 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,6980034645),(2,123708010725431),(3,106107704369205),(10,802216581217963559589350285382),(13,382835107867820037),(14,16980287575),(15,418865005472260125),(25,1031430429688086685),(34,13825794191),(35,126457260597391),(38,74356280566225577106915463),(39,69825901289545),(45,468425493705203782),(46,2140043014223769698320),(52,923348437818286213),(60,16979255381),(68,1031427681043259561),(69,515044718053547161499015979150),(71,76775866388575340004229286),(73,47832447229959),(74,9335043392732199649437),(79,73753182891129449550774436),(80,292758717542432797),(81,633902378470293668717298966711),(82,222855504012178968679329153063),(83,68725986992148),(84,9371846778645937619029),(86,9371648620262064889941),(87,631406548532830796058300022920),(88,27203967239142594794635270),(89,17281992426353354334483322461829537862),(91,62871743399174749788635270),(98,8560329707621518287023),(99,8781695141206782714022),(101,680113367083835445),(102,563001636575420442),(106,139103053717710),(107,945858736420995219),(109,9372054009105486356630),(115,32946918257610494450909188),(119,218259367059460),(122,4280135550448905371693),(124,391843407506776071),(140,2535603292888730330056584616615944),(141,4501284810151336230941),(142,15100813376),(143,1819489987813892140),(147,140204712927451),(150,121508518387858),(152,37480242601799905253564444),(153,382836208453361669),(154,287231408775450196212516716563),(155,572025874367619093),(156,69827377635407),(157,12282036356),(158,8486321985118030757917),(159,287232315654304869769464610888),(160,314474552673922236670552932424),(161,131407076188334),(163,1153060607929049303),(168,66498963705999737574629509),(170,563000534983155748),(173,990909029500248200),(176,1153061707239112815),(178,292763115857379348),(179,436899746289295377),(181,562999987039543368),(182,1148557006153883817),(184,7084369449264026935350),(185,53332488675393),(186,28412560945290357556559889),(196,959366236566790277),(200,1148524020670898357),(205,8302034749398522765457),(210,139103322169537),(214,9445881489759290073248),(220,571992890830880815),(222,2576175538225112369901912153579564),(238,9445881489759759859872),(242,77380661420849020725223623),(245,17531416839961858464342022),(246,15100207189),(247,4686036000755103023164),(255,815244451823886469),(256,127008962437301),(257,4686036002406920863831),(260,1035927981732978822),(264,8523364150336397279364),(266,1153061705292841117),(284,16577429685),(286,1148518522441506951),(287,37479061866046405432614940),(294,69825498693697),(299,7121168344774156394517),(302,1098996520874221719),(304,9408947465916823994534),(307,515044718533180521813973803150),(308,8560329705974398378119),(314,139100368961693),(316,255033179546553311831286497284),(317,5192928283521803732410460347547836),(319,631415919036265033522105000068),(321,68725651234869),(323,14429716612),(324,1035937877672665142),(326,140202431144086),(331,16040902799),(335,1148557007093506231),(341,8707894651364685815941),(343,1040449725517078711),(344,9445602261083425579153),(349,382838957366747165),(356,1148541614467727558),(357,9445872497405053116589),(366,4058752127206894788649),(367,83021651173429),(368,1148541614736023735),(370,32988905898004),(374,1148557008704118973),(376,12617949348),(380,9076897068139576467606),(381,1153060605781254304),(383,85768417288277),(384,1135007170179334231),(385,77077581330138582339649705),(390,74357129229051205103542439),(392,104465886920854),(396,11342520392),(400,33539064520726),(401,3099179117818564100100),(402,69520835587228885514117270),(403,7121298999746992775313),(404,13490110597),(405,106115020210340),(406,38388006895679902000422967),(409,74357977846845786440712392),(410,105562780344361),(419,1228833),(429,722987209224391705216009207848),(430,563017030140862524),(435,1764713253186938012756388855652373),(436,103915996954781),(437,16980074677),(438,9408979022453518598337),(443,4685968447310448222249),(446,139103322218702),(449,35737819283485),(450,1135012671898681519),(451,99517480599709),(456,1819524072808636460),(464,69826370822199),(469,12885696545),(471,1108007568553976006),(476,77380661434346622783234212),(479,1144019871287713966),(480,139650796011693),(482,436884902009708561),(483,1144040764491153513),(484,17447882192597364646949319861738815492),(485,1148524020133937302),(486,35737685065757),(491,8781690632659889864870),(496,9482495749231247278216),(504,60453006167588072375894038),(508,522470888793808969),(509,436899197472735261),(510,4612235521357964099629),(516,35738289086493),(520,572025875844210733),(530,9039863975001919627396),(531,563009333223759925),(533,134705074331846),(534,3837386691975651647561),(539,1135012671898640540),(540,807170154911494033511581073480),(541,9408970008657193697449),(544,574473393843658247406673633301),(548,8560329705973458854023),(550,123709488226439),(551,15436677225),(553,631424986976031819071848169606),(557,17531453724441157293981700),(558,563013731471810620),(559,1035953271506542656),(562,802216581217963555740656402436),(564,139103522553943),(566,138546988638263),(568,436895898267099168),(569,77078245408419438575182007),(571,1148557008704381135),(576,1013427578131185728),(577,8265145769249046364316),(578,224306412503116),(585,3837170492802037260324),(587,563017031415865413),(589,554006529867948068),(591,468422192754098183),(593,100059719311382),(596,123709353992393),(603,14295203927),(605,5839134799),(607,468430990793498671),(608,69827377619015),(609,4095645602710534299716),(610,9371594577066536214561),(612,1819489987679658030),(613,38387453479846891496267846),(629,563003284902903825),(631,609124836751513567388759228548),(632,309513120224685469469543284740),(633,12819341489),(634,9408979014756534509774),(638,1148557009174143191),(639,69822679785494),(640,134702926586022),(641,554659404659050867546205044872),(643,70125962606845551457730696),(649,74357940935342691024519315),(650,1148538315932745878),(656,50583239688212),(658,14765695172),(661,139102516584605),(662,1139528366354497600),(665,2576175533993503016831289418793004),(671,122060220711062),(674,1013428127551529110),(677,1040457422434017446),(678,77077839584549018143350918),(679,1148557008100139191),(680,14315123785353289572356),(684,8523427206779434082451),(688,959367338091946117),(694,2072663),(697,9076811512392852299977),(702,436891499951816733),(708,29017651170518961356374044),(709,9076694401208206639236),(710,3984965150914137202761),(731,1824027674583752780),(736,572010485164662857),(753,123160269340877),(755,4949474988141352817614555041833096),(761,27203708975713965157310508),(766,76473782561664169179316385),(769,7637857377803532640389),(774,37782363340203724858834988),(779,869291495843684413),(783,4021840609816753848364),(784,4612176966318350024741),(785,2535588430354187627609477209227293),(788,562985691710447648),(792,42374132410403302446526724839958691990),(796,1062977070777794724),(799,314454301432251563378183651334),(801,1148541614467727495),(802,2029380564179484909574),(810,3837386676580475330592),(812,1135012669683114037),(813,42374213577181429352227435052864430230),(816,1071984270166769830),(818,14905261979071758606377),(826,15302459497),(828,3800484189480675614761),(835,139103657705574),(837,71939609689777462985670839),(846,110621361542676137166618694),(847,16980295765),(852,1008885487811174433),(857,16980295892),(859,9372022475663905243337),(861,139654017433791),(862,68726725247036),(863,3320765255823988736044),(873,1130521714037350462),(874,124807321936022),(877,1148541614467752086),(891,562979093835259945),(892,454892702778335252),(910,9408884439714182652111),(912,1153027619291512989),(913,71335183677961896652873934),(915,1148557008301646014),(916,123705863176220),(920,9372080965826292457557),(923,9408852893623049855136),(928,118207634620548),(929,77380661434359820144066734),(930,2535588431865418743148354831089696),(931,141304224768181),(933,563003286043729937),(940,130300517253180),(942,139644487000119),(944,3837314620635906121735),(945,4686036001855420047430),(952,4686036000755103023157),(956,1153061708313116862),(957,77077581330118790929023142),(964,8302025743298712567953),(965,15053106167432971141196),(967,3099179116718851145732),(968,436900846605959197),(969,9408979022453115568285),(970,218254266122244),(971,527400239504812636294072410153),(972,213858904293420),(974,224851335888900),(975,631423173033954123608812273836),(976,77380587606836832525320352),(977,3837359656632179826705),(978,1148557008569901247),(979,77078356178959722744570049),(981,122060220711091),(982,53330676514871),(983,1076464776828543126),(984,1148557009576534173),(985,2109620688057955812204622354128902),(986,633883636688391657989989384212),(987,1144014369366745175),(988,19647295310230786880356356),(989,3350805),(990,110511657238661),(991,3318043),(992,3350811),(993,9445872513899338244253),(994,12282232979),(995,77380661308245835431665824),(996,3219749),(997,1139528367697477686),(998,10738614404),(1000,3350821),(1001,15302197353),(1002,963875880353570880),(1003,3252519),(1004,1139528366354661440),(1005,15089860038491833032708),(1006,216057927548972),(1007,134152566751293),(1008,217707194990636),(1009,27203708975707367282163756),(1010,222105241501740),(1011,224854020571180),(1014,139101174472756),(1015,572025878662881333),(1016,9445746381771072979101),(1017,216060075294796),(1018,85768417222709),(1019,17046364215),(1020,819740900598399009),(1021,9445872489157440684189),(1022,572013783632502857),(1024,3350845),(1025,139103254085719),(1026,1153060604975915181),(1028,3252549),(1029,122608030015634),(1030,3318085),(1032,1130504121851306078),(1033,1071983720276877513),(1034,3252551),(1035,3318087),(1036,125906363785349),(1037,222657145061452),(1038,562985691106394148),(1039,217709342736460),(1040,224307217989731),(1041,572025878461538351),(1042,69827377856604),(1043,20605386951702276787986697789051879460),(1044,563017029805056045),(1045,1148540514956067020),(1046,454892702778236933),(1047,463901001410486280),(1048,9408965508355497320620),(1049,70126220933327874010955926),(1050,999917327058518166),(1051,3837377684775725506565),(1053,1040435979809554582),(1054,38386826159930250604445725),(1055,563005484866117705),(1056,563017030878896181),(1057,8486470663287281696936),(1058,563000534513369133),(1060,3984965149811403989012),(1065,1148541612991152309),(1066,68727664771132),(1068,69218862391226613965422652),(1069,47833118335029),(1071,3837377668281373466665),(1072,959377234770149510),(1073,140202699579596),(1075,32946770778245046251143196),(1076,468430989786751023),(1088,572017630178107414),(1089,8486470664937690030214),(1101,139100368904339),(1102,869289845570257029),(1103,4686035998007666155573),(1104,55531042054164),(1105,8302034745000006516893),(1106,139104798285981),(1107,74357719601440902302277839),(1108,7084252339178826293312),(1111,77380661434362020106969276),(1112,28715308972093318854197292),(1114,287229293081447366368103120902),(1115,9408807865323961368719),(1116,1787975784867209222),(1117,100616052473988),(1120,53332488618047),(1157,1153045214564819104),(1176,35738154885149),(1177,56631157776457),(1178,56631359103055),(1179,1107989974220185750),(1180,1035942826683719814),(1181,69827377741886),(1182,69827377741879),(1183,779213455983091866),(1184,140200686117036),(1185,2109593453679396780227621541707782),(1186,1148536116574019782),(1187,3837386676579804168214),(1188,463922444504735766),(1189,69827377766455),(1190,1134992872366907445),(1191,126447528517671),(1192,633902378359559148983006216366),(1193,1153061706769506511),(1194,9445746392767196111008),(1195,67624126308374),(1196,69825297047574),(1197,34088551882774),(1198,47832917008437),(1199,9445881522748330311893),(1200,1148539965200285846),(1201,572025879938170940),(1202,5839044663),(1203,1098995421161267333),(1204,495453140528439366),(1205,53332488618063),(1206,309514329740787404001386004512),(1207,1148541614467711169),(1208,1148557007965921461),(1209,1148541614937571521),(1210,6715317451105015078933),(1211,999917328266281095),(1212,562980193548083220),(1213,463909248217456662),(1215,69827377872990),(1216,30240126828564),(1217,436895897662758932),(1218,347129557624275221013604289479664110583942),(1219,69827377872958),(1220,123709353918621),(1221,120960574963893),(1222,1031448024156020871),(1223,572024229194113079),(1225,557140121105158536195325821085),(1226,106115355779241),(1229,117110606307475),(1230,571992889958408224),(1231,968384434159108228),(1232,77078356160945324436471965),(1233,572013781216305193),(1234,120960709206197),(1235,1148522370866495638),(1237,15436906601),(1238,1026935627428962436),(1239,5963285945831363350983996258435077),(1240,9445602263833949544608),(1241,139102986608850),(1242,139102516822173),(1243,1044947826982305928),(1244,74356870952089780981727264),(1245,105015844151461),(1246,117111747322013),(1247,100617327526020),(1249,213859374194732),(1250,140200551833772),(1251,66498778860209895488528425),(1252,4280113056093489889316),(1253,88521222914112),(1254,563000534983155732),(1255,123709756711093),(1256,32989040255012),(1257,123705595445384),(1258,4612208495363898400838),(1259,116010759012502),(1260,9076811512392852275335),(1261,12214526022),(1262,631419243840523382536120090759),(1263,563005484463366173),(1264,9076622334266440728708),(1265,14362337335),(1266,67103315660577396190797865),(1267,12953297032),(1268,968374537346662550),(1269,100615448477828),(1270,12282159236),(1271,80274080735364),(1272,1819489987679600669),(1273,572025878662783005),(1274,563017030140600349),(1275,860288146155643045),(1276,4612140932571314167849),(1277,571992890495352870),(1278,4095636601008770613294),(1279,69823350833184),(1280,9445881522749001547998),(1281,522450546083667988),(1282,423386197420032007),(1283,76171329691790631067287748),(1284,139100905971886),(1285,522450545815232548),(1286,30226466255621554296102916),(1287,4538421519069932724260),(1288,69825498636358),(1289,35738154770449),(1290,9335097462319832735908),(1291,34088551882790),(1292,139100905914525),(1293,3837377660034230853670),(1294,9371513496330056687701),(1295,1031444175731146949),(1296,571992890495377446),(1297,522468140014542877),(1298,53332018634781),(1299,7268485594932174037033),(1300,140204578291884),(1301,562985691106377760),(1302,97311141625888),(1303,563003284903239712),(1304,4612100396326712680468),(1305,1764713253186938012756388855562244),(1306,14905261974673376526368),(1307,4058752127205888040982),(1308,1026915284316102793),(1309,1098981675453816996),(1310,7674732831760427630725),(1311,564563529583925776382690467982),(1312,120960574595205),(1313,571987392802971689),(1314,54429986775078),(1315,4612172464368527114300),(1316,106115557138606),(1317,609136323133165828765366542398),(1318,134152566751405),(1319,990895282651799685),(1320,631423777164660360175984369734),(1321,69825297104947),(1322,38387896246746154290192452),(1323,122602056810528),(1324,117110136184965),(1325,35737819201558),(1326,8264843976389180268597),(1327,6715317457704702353462),(1328,7637744768020833730696),(1329,30240126844950),(1330,134154714497117),(1331,4095636594410358423596),(1332,62870636653085369849487502),(1333,562985691240636452),(1334,1148536116573552735),(1335,631423777459952433327421112520),(1336,8523260544995784310824),(1337,118209782145156),(1338,35737819324454),(1339,131406069620886),(1340,1040437629076996246),(1341,1040455223410835663),(1342,53199193175658590463164552),(1343,623988277804270929959900651660),(1345,1013431426489106636),(1346,9335178527112722751676),(1347,76171329511625752231428252),(1348,1013427027972497541),(1349,134154848739524),(1350,311992325771709995265305296940),(1351,2250741493063529701382),(1352,9372085527155850346583),(1353,59927746158624),(1354,68725181423645),(1355,454896551404675113),(1356,8560329707622524969126),(1357,9445602264933125587089),(1358,9445881489759759761553),(1359,292763116058705949),(1360,139650863194285),(1361,1108003716974059561),(1362,131406270963909),(1363,6936696433976968110220),(1364,56826376431345253609521292),(1365,1040455223679312073),(1366,118210789040275),(1367,9408852893623721042080),(1368,9408965501208202059959),(1369,106115557081245),(1370,9113718510239037694120),(1371,16845807780),(1372,1108009218089869462),(1373,1098998719897551005),(1374,69827377741871),(1375,77380587521268440947605664),(1376,38387490413869084560539692),(1377,463901001746030614),(1378,9002970482455782809766),(1379,91819959566471),(1380,1098977826827403397),(1381,69827377684535),(1382,9445602261084499345565),(1383,76774648804329548205760565),(1384,8302034749398522790045),(1385,74357424264358147099336872),(1386,13490192517),(1387,68723839262749),(1388,56631359103049),(1389,14294949957),(1390,134155519828125),(1391,35738288988177),(1392,292763115857453076),(1393,1040435979809603759),(1394,7084369465202650300469),(1395,15436415081),(1396,69827377725500),(1397,121504558719036),(1398,4990022472863264745527480802885670),(1399,702640713217327196),(1400,1148524020133937318),(1401,103366240837765),(1402,105565935550637),(1403,118210990178439),(1404,105014636109975),(1405,117661166788679),(1406,56630687899670),(1407,9076843046387410083975),(1408,619037123143232545580559597714),(1409,563003285440143392),(1410,135254360244371),(1411,1135030266232430748),(1412,125909182619853),(1413,15235195044),(1414,123708816728197),(1415,118211795779765),(1416,77380661420849018577494191),(1417,1148541614803255489),(1418,7674777889197983408261),(1420,1148541614467629206),(1421,9445746396615687774353),(1422,90719508308102),(1423,15301681193),(1424,12214525975),(1425,118208238502020),(1426,125906229543045),(1427,1108016912255041711),(1428,572025876313808919),(1429,1107986125795221654),(1430,1040435979809628310),(1431,2029371555881054167044),(1432,76775866442597092170309782),(1433,8560329696077853819015),(1434,1148541614467727510),(1435,117659959222405),(1436,79169199677481),(1437,572025877857574941),(1438,77380661308245834894655648),(1439,122060220809399),(1440,1148518522441531542),(1441,56631627399206),(1442,69827377684545),(1443,1148524020133961878),(1444,9445872500154369171649),(1445,959377233696587923),(1446,6494006103054195196039),(1447,139103322153170),(1448,1040453574143418566),(1449,572024230267854903),(1450,47833118335026),(1451,9445881518900173586611),(1452,1382787773731729926178481583623920207272230918),(1453,1098995421160743045),(1454,982955826953629079724622422086),(1455,9297978754048064987190),(1456,9298194926832661831741),(1457,13422633001),(1458,8117526774615245389956),(1459,14430052512),(1460,963869838073323654),(1461,125355601207437),(1462,69827377766429),(1463,68726724976693),(1464,9408979014206107541697),(1465,1148541615004664012),(1466,140202833862860),(1467,14905261975772418277405),(1468,13490077833),(1469,139653010940109),(1470,571986635831251618216702820497),(1471,69824827285557),(1472,32989040254996),(1473,1148518522240204950),(1474,69823350931488),(1475,127008023134343),(1476,69823350874141),(1477,19275915559573569869821912760382242852),(1478,118209782268051),(1479,633902378470275642222282490038),(1480,222657480679500),(1481,1008892084880941089),(1482,1144000075715584033),(1483,100615448576132),(1484,864776896872185889),(1485,29319956358351318570876972),(1486,1026930678417924150),(1487,1040453574143393942),(1488,1013431426824708302),(1489,16913301621),(1490,292768064733552672),(1491,990909028157669508),(1492,900819985864597567),(1493,69827377856572),(1494,5192923331761572835450359744471250),(1495,454896551270432809),(1496,9445881518899636977883),(1497,454914145604149268),(1498,77380661434359821083853020),(1499,7047444454062500708488),(1500,8412706195644597207197),(1501,4612172464368527310884),(1502,55531511914564),(1503,116561655931021),(1504,130307430523045),(1505,9076766473646993752159),(1506,9408911456361728368806),(1507,123315045737117300424278060),(1508,106115355779217),(1509,69825498677280),(1510,118209782218887),(1512,69825498669118),(1513,74357424376962982666829974),(1514,463926292258414633),(1515,53332488708128),(1516,140202833797267),(1517,85770296270901),(1518,53332421550112),(1519,522470889196527684),(1520,572010485097168925),(1521,35737819226129),(1522,9445881522747390746814),(1523,130307430523052),(1524,1026918033095172228),(1525,631423172701863184089740648609),(1526,59380540940356),(1527,122604070322238),(1528,3837386691973973729321),(1529,69826371133495),(1530,15052980065543356252192),(1531,1148536116775346377),(1532,69822679752751),(1533,562985690569449504),(1534,9408979023552426025150),(1535,121503820193812),(1536,8523595835),(1537,8523620411),(1538,572025878663061551),(1539,76170591646364754343493792),(1540,53331616145440),(1541,125357748953229),(1542,1004371442890612801),(1543,4362461201),(1544,563013731270230075),(1545,563013731270221853),(1546,9408965508355497582782),(1547,959382182841196677),(1548,69827176046639),(1549,1148541614803345601),(1550,9408979022453853921468),(1551,4575283472122610548780),(1552,120960574922885),(1553,76775202161615766641410133),(1554,110511455912081),(1555,14942425702990713929806),(1556,2361444477154332344336),(1557,563017030409134125),(1558,3542180230654153293840),(1559,3320778767723590647824),(1560,1040453574143418569),(1561,418870503634346005),(1562,436900846203641888),(1563,1040455223410811063),(1564,38387232159441056772317225),(1565,30239858483222),(1566,9335178527112722612397),(1567,2535558723117864623443701752406048),(1568,563013731270139949),(1569,1837518131829547084),(1570,563013731270271035),(1571,468430992672219143),(1572,37783211944480909438754845),(1573,4612235521360111845453),(1574,4612154448320548937801),(1575,3837386691975785865248),(1576,68725986992196),(1577,139101174423733),(1578,105007051849766),(1579,1148539965200146615),(1580,69825498521617),(1581,14351859657960319279148),(1582,563003285574385741),(1583,7895909078422180773973),(1584,4280113054993441464356),(1585,106115557081140),(1586,1031430430090666036),(1587,9445881518899100082366),(1588,9445881510652762874046),(1589,69825297129531),(1591,9298113844446847803421),(1592,141295700901952),(1593,950365086773846166),(1594,8523364151432485945476),(1595,14942326625993236824068),(1596,123709353992325),(1597,117110270763172),(1598,572025876515348512),(1599,108312969494662),(1600,68723839295520),(1601,9445881518899636953303),(1602,468396903785209861),(1603,631425591586592153365460287678),(1604,1040449725718405270),(1605,69827377766462),(1606,968378385771700374),(1607,106115691372716),(1609,1108007568553697430),(1610,68725181653069),(1612,1837521980657090636),(1613,76171329655755785862004892),(1614,8154023886062407295017),(1615,4021840617514677665836),(1617,121504558489632),(1618,563003286044188704),(1619,68725584339004),(1620,1819489987478298665),(1621,4021840607618468773892),(1622,968389382095954055),(1623,13490110504),(1624,314465183056012789434441646124),(1626,76473561164703735578198173),(1630,67103315764160739926622246),(1631,8560329699926614810760),(1632,9003038045797384519812),(1633,1026937826452086931),(1634,563003286043754525),(1635,1098998170141737166),(1637,121502545199136),(1640,9445602263833278390417),(1642,9297978721614351212598),(1643,981902929958609095),(1644,968391031363379333),(1646,70126110207819738898301060),(1647,1044949476249747589),(1648,70126110207823587592184006),(1649,76473782561661418051313829),(1652,8191322751502737924134),(1653,1040453574142902404),(1654,8117490733720645378193),(1655,959366238379032733),(1657,139654017458350),(1658,3837386693622905561120),(1660,8486204904174585913399),(1663,8412417927879613489207),(1664,68726255427661),(1665,463906499438460975),(1668,140202431144134),(1670,1076486768202145926),(1673,119859250946199),(1675,436900846606229533),(1678,1139534413736353952),(1679,55531511914569),(1680,14429905056),(1681,55531042119757),(1683,135252212596871),(1685,10134208599),(1686,9408979023553499766974),(1687,10738606213),(1691,609136020496080754009288392838),(1692,1004356048922083357),(1693,4058752127208975163439),(1695,6308945975),(1696,572010484694515741),(1697,1310855),(1698,1157533419083047045),(1702,9003038028203050729604),(1703,62870636653085369849487496),(1709,53332488675408),(1710,117110606307506),(1714,53332153073729),(1715,87970997739653),(1716,1108003720128938134),(1718,74357424264358147099312296),(1721,563003285842878496),(1724,9445602263833613959323),(1725,11342708869),(1726,1098986623591686278),(1728,53332488675357),(1729,68725987008541),(1730,120960574890117),(1731,35737819324438),(1732,83017490423861),(1733,9408884439714182586569),(1735,562985691240636445),(1737,8781695141208057897161),(1738,69823350775825),(1739,9445881514501254799550),(1741,382841706145816605),(1745,13490266262),(1746,9076667379610442629270),(1748,125908377288905),(1751,76473782561666368001384636),(1752,8117414157133615906949),(1754,1108003719927685270),(1755,15101075606),(1757,134154714497229),(1758,1148544913002610895),(1759,53332622934081),(1761,572025878461554743),(1763,1108007568553951367),(1765,53330676473904),(1766,1108003719927357575),(1767,4686035998007800373303),(1768,562982942461566996),(1770,1139528917520589001),(1771,139102651064477),(1772,138003609215111),(1775,16913375373),(1776,125908847075529),(1777,118209647952019),(1778,134155184283795),(1779,125908377215123),(1781,571992890830938160),(1784,83017289097266),(1786,936859236700815493),(1787,1153045214564843713),(1788,571992890495352854),(1789,571992890495377430),(1790,138554371571901),(1791,1108007568822427783),(1794,127008023060627),(1797,436884902144081949),(1800,609136020754357694537387278470),(1801,1008923427472842921),(1802,990898033041580186),(1803,563013731605979204),(1804,53330676531260),(1805,1108007568822427798),(1807,110513200824455),(1808,15100780694),(1812,1148524020133838998),(1815,117110136520868),(1817,9445872506202152755387),(1819,122060220833975),(1820,9335178535360133562461),(1822,454893802491289620),(1825,468400752277233669),(1829,75564874335441879278264467),(1830,562985691710398496),(1831,139654017433777),(1833,1040435979809603750),(1836,38386715538020300621275180),(1840,1842018980395655174),(1841,123709689569481),(1843,77380587633871626241040558),(1844,121510330744989),(1846,53332622778385),(1853,1765472083670319150),(1854,139102516387987),(1858,68723839320093),(1859,563003286044024861),(1860,1148541614467629239),(1861,77075773310486788989911072),(1862,77078245480485827631570966),(1863,6174711828),(1864,53332622876701),(1865,69825498677277),(1866,69825498619933),(1868,1139534415213011125),(1869,134154580041892),(1873,125908511531209),(1876,1153045212618539184),(1877,572025879535558743),(1880,1013428127954018461),(1884,74357498236005667703169159),(1885,92919471194247),(1893,1153045214430617760),(1896,1148557009173881015),(1900,139103322169557),(1901,1103499020117516429),(1902,66498779337645890406187165),(1903,4021858626415561875464),(1905,1031448024021876893),(1909,68725651447876),(1910,1837521980522930254),(1915,77380586962747860722294825),(1916,77380587534779238151618717),(1924,9408979023553500029150),(1926,9335047902374241239068),(1928,33539064520742),(1929,4058752127206357917734),(1932,4058752127208774099017),(1933,77078356151936474907336882),(1936,118207634522244),(1937,14429642884),(1938,121502545084448),(1947,14429716627),(1948,15101075592),(1951,563003284634443793),(1952,8818336396986193051784),(1953,463924093772177430),(1954,139652338819167),(1955,85771571437601),(1956,79171347423305),(1957,77077544414117043620905126),(1958,1144031959606591520),(1959,8523538487),(1960,109957673000977),(1961,959376683940782227),(1963,26296165952668867930267652),(1966,122060220457095),(1967,122060220211335),(1971,123709689569425),(1973,53332622811168),(1977,126452360929359),(1978,30829305680793252013326340),(1980,1144037465621504206),(1984,27203967239144242988359686),(1993,122060220588179),(2000,122060220399751),(2001,118211661512887),(2004,69824827482185),(2011,563003286044188737),(2012,1022421581635739802),(2013,414377899526103069),(2014,9076870068535266394151),(2017,963883583378350217),(2018,9076870068535266394247),(2020,1108003718115508390),(2022,463904850171043881),(2024,38387490413871833339609132),(2025,436895898468089885),(2026,69822679662614),(2028,123708548587653),(2029,959377234502000809),(2030,122604070346807),(2031,51682885427219),(2033,69823350833181),(2034,14429610120),(2035,118209782218888),(2037,51682885550135),(2039,572008833883758630),(2042,1148518522441482390),(2047,118210252169382),(2048,66498963746517840032841861),(2049,1842007985816510510),(2054,56630687752199),(2056,1004372540053184550),(2060,1035941177416278183),(2063,572010485164728400),(2064,87970997739655),(2065,563005485268770889),(2066,572013784035156041),(2067,563013729055580196),(2068,572024229798355023),(2073,69826370871355),(2075,549502932790730771),(2084,30829748429675369062522886),(2085,68727664713805),(2086,120960574365829),(2088,427877702889340951),(2089,52231164887063),(2091,554003234286264358),(2095,6510272567),(2096,468430992672546863),(2098,35061247124809994245414953),(2099,240187571441019951737509085201),(2100,905332389907071057),(2101,12953297046),(2102,436884902143926289),(2103,9335115478367811158180),(2105,807168341448865030987638505513),(2111,292768063861006357),(2116,522471439086608434),(2117,9408695262138332397718),(2119,69827377684559),(2121,12839492374438441771036),(2129,123709890871453),(2145,1783494178157273166),(2151,6752310062980900307046),(2155,4021858607171692167176),(2164,69825297096763),(2167,70126220825214540153864254),(2168,1310743),(2176,69825297080375)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749055 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x49648b905f1219 0x35f454541e7800a 0x15fc44a43ad8e0e 0x79c5b388f28863) (w 0x12be07e8da28913 0x111c0808d390a7d 0x24b4385877489f7 0x29241ec82911796)) (q (w 0xbc455b822f07ce 0x12bc27d800f038a 0x3f6c44a89010af2 0x22f40bd8917032a) (w 0x1400388f30632 0x3a18cc48903ce 0x12bc44a890109f6 0x5ec48b81951fb6))) (q (q (w 0xc641f182f1038a 0x1400388bd11e6 0x240218cc48903ce 0x171475184fb8f22) (w 0x5bc5224531925a 0x2b9c0f1897b17e2 0x2fac2148445124a 0x3a8c48087910b66)) (q (w 0x14c438288ab02f6 0x245c0ca889502f6 0x2f041784531917a 0xdce1b98c1d12e2) (w 0x326a2a9cbf50f21 0x154c480825d051a 0x2eec348868f0fce 0xaf437281a90926)))) (q (q (q (w 0x1bac60982f505e2 0x225448b892b0afe 0x1ac45ea892484bb 0x1c643f38775090a) (w 0x9bc348868f0e2a 0x29241ec86bd0e7e 0x304c12e833b07ce 0x245c1b9892b0afe)) (q (w 0x2c7c0ca889502f6 0x976385891f0dd6 0x10a4222869d1249 0x170c3f9842b109e) (w 0x1e445ee8b030b66 0x1c04383892b1202 0x245c45e875f04ba 0x2c7c0ca889502f6))) (q (q (w 0x3224492425d923e 0x1e440f180eb1202 0x17145298305060e 0x14c412e892d0752) (w 0xc644558195112a 0x245c0f3848902f6 0x164798007000a 0xf642e28d5d09f5)) (q (w 0x1c4c1e58937125a 0x22f4166817b0206 0x24aa003c195112a 0x24342b685bf198a) (w 0x65444a817b000e 0x79e2e2892c800f 0x245c002800711a1 0x6a442c891e800f))))) (q (q (q (q (w 0x976377815513f2 0x15fc12e8a951201 0x24b212ec92b06b2 0xc662d985c518ae) (w 0xca44218cad137d 0x13ec08185091912 0x9742b6890d0632 0x23cc4558195112a)) (q (w 0x5ec48b800511a2 0x34e459f4007800e 0x65444a891702f6 0xf2c5e5892c84bb) (w 0x5ec081825d0dca 0x65444a89170af2 0x16fc652892a84bb 0x245c12e890d0ada))) (q (q (w 0x1d2c495425d82f6 0x245c486856d0b7e 0xca4656800e8633 0xc6408185091fca) (w 0x21ec44a825d1202 0x1c0cf819500ea 0x1e00288d111e6 0x41ac12ecad513d9)) (q (w 0x24ac48b8b6d112a 0xc66690890d0ada 0xb541948e1f001d 0xc64496825d0796) (w 0x1c00288d111e6 0x9762b6892a800f 0x387c0888fd913d5 0x1446880070346)))) (q (q (q (w 0x1764270400591e6 0x7b44824319887e 0x7b444544899222 0xf418844e1911a) (w 0x350447b44fb807e 0x14cc0ab80cc8a63 0x24ec87485f51896 0x209412a87170b8a)) (q (w 0x52a066c5770dda 0x154e1ba85339552 0xd5c5d5825305c9 0x164e70282048abf) (w 0x2ba20e5c1cb05e1 0x222a304c93b0c2e 0x3a308c5770afe 0x348c61745938b26))) (q (q (w 0x18ce40189068c2f 0x1232234c4691211 0x175c634441f883e 0x3c16a89a68baf) (w 0x1e5c5dd464b93da 0xd443f3466f8362 0x222c03c888c8d27 0x1cd664e89c68d3b)) (q (w 0x25b23cbc3bb15c5 0x32041ea82a10536 0x31d23cdc5bf030e 0x4b40a547a994e6) (w 0x16642d6848c8f9f 0x1fce73485268b33 0x29e03c80a71255 0x27ba401c5a51635)))))) (q (q (q (q (q (w 0x14d2403c10f1ace 0x351445e45b58b6a 0x12347348c209087 0x1984552847a909f) (w 0x764419447b88f2 0x19866fd8a2101d6 0x20ce1838b2f0615 0x33aa42cc6af1b2d)) (q (w 0xeb445e485d8e82 0x217407e8cea875b 0x3cdc57987cc90bb 0x1f360ca89e706e2) (w 0x64654e81911535 0x2cca456c50b1575 0x283c42048b395fe 0x16ac44646f18de2))) (q (q (w 0x25f67318cde917f 0x12601e804908f5 0x11ee66086e51a99 0x26464c58a411d35) (w 0x265e46c807911b5 0x266635785e11401 0x41224d4cf5110f5 0x9bc04749c1867a)) (q (w 0x271e32081d92092 0x37424f5c2b919a1 0x3d439e49ef869a 0xcca07ac6f506ae) (w 0x796365842b03ca 0x167c6f243338bb6 0x29161c68c5a941f 0x2ec2524c5ab1b09)))) (q (q (q (w 0x16544d94a818e16 0xdc61b888bc8b2b 0x280254eca1f0a45 0x1c2c2f0894509ae) (w 0x2a962d98e90928b 0x17ec460815f12b5 0x1cec312813e9183 0xf24184413fa096)) (q (w 0x14dc00c813f0d86 0xc70b80a7026a 0xf2a09ac6e90aee 0x64445e413f85aa) (w 0x15dc0668ae88323 0xf26555897c819b 0x29a405a80411271 0x932023c04700fe))) (q (q (w 0xa64023424d8b8a 0x189675888bc808f 0x29ba39dc5bb1869 0x22f2537c48b0bbe) (w 0x1f8c17442d185a2 0xf441ea827302ca 0x1f8e2b585f482cb 0x231a554c1811115)) (q (w 0x92c24d4abb9e9e 0x1bbc54983d51082 0x1e0c4a9449b8692 0x4046444ae792de) (w 0xdee1bd88bc962f 0xb620dfc1bf1179 0xbcc45e42d985b6 0xbde17b88bc85e7))))) (q (q (q (q (w 0x22f249bc9371179 0xd8c45e42f585ea 0xdbe1b788bc86c7 0x22f2178c2f11179) (w 0x1c1c45e47018e02 0x1c1638288bc8e0f 0x22f20e2c1c51179 0xb6c1c442cd859a)) (q (w 0xb3e16788bc8713 0x22f20e3c1c71179 0x74445e41cd839a 0x74e16d81d283a3) (w 0x22f20ebc2db03ad 0xdfc45e42ef85de 0x262e4c588bc86ff 0x22f251dca3b1179))) (q (q (w 0x2d1c45e436986d2 0x2bce57988bc9637 0x22f2587cb0f1179 0x293445e4805900a) (w 0x2a1e54388bc949b 0x22f2504ca091179 0x2d0445e4b2f9662 0x2b2656488bc9663)) (q (w 0x22f2592cb251179 0x2c2c45e4a9b9536 0xbee17d88bc9617 0x22f2599cba71179) (w 0x323445e4b4196d2 0x2da662988bc968f 0x22f25b6ccc31179 0x305c45e4b4b9696)))) (q (q (q (w 0x25c64b888bc974f 0x22f25d8ccef1179 0x35f445e4aaf955e 0x2f066bc88bc9777) (w 0x22f25e5cde31179 0x38bc45e4bcf9d32 0xe1616d838497ab 0x22f25f5ce151179)) (q (w 0x269445e4bf599b2 0x305e70988bc934b 0x22f2610cf531179 0x158445e4c539fb6) (w 0x2cae59588bc8ac3 0x22f240cc8191179 0x2ee445e485390a6 0x315e7fa88bc9773))) (q (q (w 0x22f206dc0db1179 0xcc45e4b2d965a 0xcae19588bc8067 0x22f2044c0891179) (w 0x6b445e47378e6e 0x316e68e88bc835b 0x22f204ac0951179 0x5b445e42398472)) (q (w 0xe1e1c388bc82db 0x22f21dcc3b91179 0x14ac45e427584ea 0x229645288bc8a57) (w 0x22f244dc89b1179 0x357445e436b86d6 0x2a4616d8a9098db 0x22f255acab51179))))))) (q (q (q (q (q (q (w 0x7fc45e42ab8556 0x1f7e3ef88bc83ff 0x22f216dc2db14fd 0x1d1c45e423d847a) (w 0x266e4cd88bc8e8f 0x22f217cc2f91179 0x273c45e42018402 0x27a64f488bc939f)) (q (w 0x22f253fcab71179 0x31ec45e4a5994b2 0x31ce63988bc956f 0x22f20e5c1cb1179) (w 0xdcc45e41898312 0x1f363e688bc86e7 0x22f223dc47b1179 0x101c28f48bd9322))) (q (q (w 0x39400d82e4880f 0x26460ae8b288037 0x17741da87831679 0x156e2ad812a9653) (w 0x183c7318aab1501 0x1c0c54e4a818bb6 0xd043494a9d8a12 0x11146fa82108d27)) (q (w 0xf5c57c877c8423 0x14fc6c586af0d02 0x1c3c29e86e10dba 0x2841c843d7888a) (w 0x2be60c6881b1c16 0x149259ec4590009 0x149c36489d910c2 0x1592430c4a90a12)))) (q (q (q (w 0x12342ea8e1b019e 0x1b24365857310c2 0x159628484a90a4e 0x163c24680fd0a89) (w 0x238a430c5650b36 0x24b444089d9800a 0x1a8c5fb845911a2 0x105c00780430632)) (q (w 0x3ac21587130a52 0x335c2a285d90ae6 0x163c284848d1cc6 0x10e43085650b36) (w 0xc662c885a119ad 0x159618286c517e1 0x5522c8cabb1209 0x39644c345a186b2))) (q (q (w 0x85c1278baa90c3 0x261a127c1ab06ae 0x24aa55dc93b1fa2 0x1adc4094c7580f2) (w 0x10ac3d582f698f7 0x2cfc0818c728f57 0x10a43268ce8991b 0x32460d08d2e8c9b)) (q (w 0x325e36486d905ed 0x13aa3e3c5db0f8d 0x78c2b2418b8316 0xe2c0b082dc8acb) (w 0x90c2a941618aca 0x78407983088aa7 0x6ae0d590d6993b 0x176c4b784a512e5))))) (q (q (q (q (w 0x3286080810e92e7 0x243a656c025010d 0x22fe1a6834b117e 0x2882659c49d0d29) (w 0x16e440d4cb783c6 0x32e62fd85f509d2 0x31422a8ca450aa1 0x11062bb8a310882)) (q (w 0x285a522c37f05e9 0x1a82140c27d0502 0xb4417a47518ea2 0x2dbc0d88cb29977) (w 0x44a659c23b204e 0x9ac0154cc3966e 0x330a0e7c1cf0c7a 0x554495426b9062))) (q (q (w 0x74350863d0352 0x236a661c90d0e06 0x167c48c48bf917e 0x221a664c34d129a) (w 0x237447289890b42 0x1a8431e81a91992 0x330c45f801d1422 0x10a449685670e06)) (q (w 0x73c1358de1090e 0x135400787030dc2 0x105423a84d70886 0x1b742848de716f2) (w 0x65400e8b0684d7 0x9ac48681171fb2 0x110c0078de10a12 0x10546f38b7908ea)))) (q (q (q (w 0xaac3a882f284d7 0x37840e7826b03a2 0x1c0c2438443001e 0x2de423a86e10dca) (w 0x44a135c4151bce 0x142413584570096 0x105423a847d0cfa 0x16c2135cde716f2)) (q (w 0x129c35042ab894a 0x22ac1a683c48887 0x356c439447d93b2 0x13dc495891708fa) (w 0x11642b384a5091a 0x9ac73184e30a12 0x179a23ecde10a16 0x142c37084150e06))) (q (q (w 0x10561358de716f2 0x14242f3c01d1219 0x239a20ac41508fa 0x245c2fd901f098a) (w 0x138c00e82ab0066 0x1e3223ec90d0ace 0x243400e82ab0066 0x13dc267847d0ee6)) (q (w 0x3784252848d09a2 0x14241358e63082a 0x1b5c36e86e50a16 0x1674319426b9b52) (w 0x11f6285848c882b 0x18e2026c04b0099 0x1dbc05144a58eb2 0xc43ce40a38e4a)))))) (q (q (q (q (q (w 0x1afc27382a88063 0x13164e182730fd2 0x1e642db882317a1 0x1704423884b193e) (w 0x1d9a27bc7390d2a 0x12f4743450b8502 0x1cfc38c85fb1892 0x159c749459d8afe)) (q (w 0x1a8673186068d2b 0x13da01cc03903d5 0x2094625831f04aa 0x1c5c49d835d0aee) (w 0x1c6442a41eb8dda 0x256a18fc6bf0c1a 0x92c50544f78716 0xea44fe89868497))) (q (q (w 0x17c65047198ba6 0x1d665d283d08ea3 0x327c30f84c72065 0x172c2e984848f33) (w 0x306413890569047 0x22fe0c38c3e908f 0xd650b803512b5 0x22fa5d2c6c31089)) (q (w 0x37d22dcc5b90b86 0x5522e1c00f0832 0xd342138c510c4e 0x1ab421c46278aee) (w 0x101e07284068873 0x18b460f86c114a9 0x16ec09a462d8c5e 0x31d40538f570a6a)))) (q (q (q (w 0x1dfc09386a0826b 0x1e145a441278bb6 0x1ace0d286b28d43 0x2afc35946a18d42) (w 0x1e1435081a306fa 0x1ace26888a68d43 0x91a3c2c1c505e1 0x22e243808b0132)) (q (w 0x31ca453c6990919 0x2adc4c58a4113da 0x2afe1cf895c917f 0x90426784d112a1) (w 0x2f9c3ab44cf8486 0xe9c28547558eaa 0xcb61968c748a17 0x1d5e40f8c2d16b9))) (q (q (w 0x4e435285cd0995 0x132e532873e8273 0x32e2044c0891155 0x30245cd49519812) (w 0x19b42c64b4992da 0x118400980308b1b 0xb5c725401388ce 0xc64a083030876)) (q (w 0x231a16bc3970ee1 0x31bc44b430399aa 0x297c463443b8c22 0x241403c891088cf) (w 0x197c2a686628cdb 0x297e7dd88948a9b 0x232c46381ed1191 0xb2622282c896bb))))) (q (q (q (q (w 0x35ea5cdc6b10779 0x122c2d74be78346 0x2440bb4c2d890e 0x111c6b44c498ba6) (w 0x2d2c5d3800f1e46 0x1424629826b156a 0x2d6c79c8916956b 0x2ad428487071982)) (q (w 0x156c5e54ab5921a 0x2eec007837106c6 0x156e58789a50e0e 0x155c11c87ed0b61) (w 0x68c0208f5f1ad2 0x4046a1811320d6 0x16c64d28b0f0956 0x16c42ad84211569))) (q (q (w 0xdca55ac90d161e 0x8dc4554b4b8e02 0x1e0c5578776974f 0x1bcc6114aaf8bb6) (w 0x2eec382863c9777 0x2c2c57486bd0d1a 0x24f40f187189777 0x161444288991faa)) (q (w 0x1c665dd85810ade 0xdc419d80231156 0x2abc5798c6304de 0x2eee0108a7f192e) (w 0x19ec37481191065 0x231c44587170752 0x2eec482887111d2 0x29fc64b8371155e)))) (q (q (q (w 0x3ac028802115e6 0x348408881171256 0x316c7ec8c911156 0x4448b8be70346) (w 0x2c8a08ccab5121a 0x1fb417a4aaf8346 0x2abc48b4ab58e02 0x319a08cc90d0232)) (q (w 0x12c460e4aaf8e16 0x11d2591c7ed12e2 0x2c8a5ddc4ad094e 0x1b8c17a4b238e02) (w 0x71c45546cd8d9a 0x245c0d18d42838f 0x19c43f41198232 0x17c430480ab001e))) (q (q (w 0x2412055c2990bea 0x2ae05585771296 0x2ac304ca590ab5 0x2412055cf371a86) (w 0x18441378ae90e32 0xcec1b88c6301d6 0x8457980230222 0x16cc7af8609001e)) (q (w 0x2ae17e8f370156 0x23dc43f8f3f1131 0x304c1378c288e33 0xcc17a889918c6) (w 0x408c62089230e0a 0x241447b82d10aee 0x9be37483c3001e 0x2f9e36786e505e9)))))))) (q (q (q (q (q (q (q (w 0x1c62055c0ab1155 0x2ac0ca819f1296 0x17ec284843a8157 0x1c2c3978f491372) (w 0x17d42738c989373 0x1f9c2bf818b0bf6 0xa8c14e857f1826 0x42c4dc886f1112)) (q (w 0x1ba40bd8195033e 0x1dbc36789608317 0xcec1f583f505e6 0x6a415e86c30e7e) (w 0x30ec10d830501d6 0xa64028827104e6 0x304c79f8c2892c3 0x1ba462083c3112a))) (q (q (w 0x1ba40c588f312c2 0x159c4d2843a8317 0x2ac3e6872f0316 0x295c2a040ab9156) (w 0x5ec085800f0a22 0x1c2c3e6861116ce 0x2ac031860900da 0x62e4a5887e8217)) (q (w 0x65427386231131 0x15dc5818bdd0bf6 0x61400789051e6e 0xa8c14e86e91296) (w 0x1cc304810b0316 0x2434055806d00c6 0x23f2055c1191156 0x116c72181b31d1e)))) (q (q (q (w 0x1cfc35e871b04a6 0xcec1b887050c22 0xb442ad82f105ee 0x6a4374800b0182) (w 0x125418f89008217 0x17ec38d8253097a 0x3d1c39f86bd0bea 0xcec1b88b0f0c22)) (q (w 0x1ba4579802300ce 0x62c085800e8317 0x14410f821d03b6 0x16cc7af410b9156) (w 0xdc4178418b8bea 0x18447a3818a8367 0x6cc08585b100be 0x144455821f0352))) (q (q (w 0x2ae08c890d0156 0x2762085c2d105ed 0x22ac1e180ab0cf6 0x62e33d80048157) (w 0x6a410c8c8b04dd 0x1dc04e818b0656 0xe2c1b78af318da 0x323c1d983b503b2)) (q (w 0xb3408189e9168e 0x62e02888ab11a2 0x8664628d1f1199 0x17c411c86e51785) (w 0x13b479f88850066 0x3cfc1b8888484df 0x231c435821904de 0x1044f488c50606))))) (q (q (q (q (w 0x4042d8805f007e 0x23520c5c72f0316 0x2214066879114da 0x144479b817b032a) (w 0x156c00788c701fa 0x164a10cc06300da 0x40c4f48b470766 0x62c03680630432)) (q (w 0x2ae08c890d0156 0x1a0c5c36f0395 0x72e08c84590bd2 0x155c55789630e31) (w 0xcec1ec8c9b033e 0x299442189e7022e 0x14242d883ad0ab6 0x17a438389a5161e))) (q (q (w 0x3a10cc6e90e5e 0x2402137c101019e 0x1a3404f42198432 0xcec77586bd07ee) (w 0x247c38281d105e2 0x1c00790230aee 0x17a408680fd0202 0x26a42fd409f8432)) (q (w 0xa8e0bd819f053b 0x27e10c8577013e 0x866086810311a1 0x23da181c9a9033e) (w 0x72c04f431f819a 0x27e08c890d0156 0x2ef43d1857910c9 0x3a5444840ab87fe)))) (q (q (q (w 0x14c444441cb9246 0x22ac7a381cb0156 0x2dac3e740ab8232 0x65444d82751772) (w 0x24ac3f6836b0156 0x1a6404340ab813e 0x17c42b3875b02a6 0x43402085470b66)) (q (w 0x7344d4800f0202 0xbec3a386e503a2 0x226c5228275114a 0x72e3f68701032a) (w 0x151c2d982ff0be1 0x3c080810d0082 0x8e437282d103a2 0x72c3f68ab505e2))) (q (q (w 0x3f4c44a41d19352 0x72c4d481d102f6 0x46404f892b0156 0x3a4c49640ab921a) (w 0x1e842b381cb912a 0x7460cf87ed0e02 0xf0c6388e931129 0x27c49580ab03a2)) (q (w 0xb4455a41d18232 0x46417f81d085f7 0xfac5db824683a3 0x2f24579818b004a) (w 0x9d43a882cf001e 0x2ac0cf81d1148a 0xbec3f68701121a 0xeb2055c09f1256)))))) (q (q (q (q (q (w 0x1fb448081d18b62 0xcae04f892b121a 0x2aa1b5c45913b1 0x22ac1958b3d16c6) (w 0x25040c5885c8157 0x12342418c8317ca 0x25c459187b1185a 0x744055870b0f02)) (q (w 0x27c49587010fda 0x27e08c85e9121a 0x1cb419c826f0219 0xfac4ca8229059e) (w 0x6cc3c281bf1282 0x3a055c371032a 0x62e07e81011af6 0x151c35886b508a9))) (q (q (w 0x2bba0e8c70b0efa 0x158c095426f8b66 0x318c1ed826f03a2 0x3c5e5851106c6) (w 0x25041f541d196ce 0x74417881bf0452 0x434030806b00e2 0x24ac05586110316)) (q (w 0x17a460b81ad02da 0x6b60bd829c8317 0x25041ec81bf05e1 0x3d043ba41d18316) (w 0x29fc63183e707c6 0x40400781c50f0a 0x12bc03a81d11b46 0x18440c5819f035a)))) (q (q (q (w 0x305c0b6892b0156 0x27c486870b0bd2 0x2a448240ab8232 0x23a2054cae91246) (w 0x2f045f5416d863e 0x1e1c21d8371032a 0x3aea0c5c5670bd2 0x1fb43c2800f0202)) (q (w 0xbfc48041ad85f6 0x23a42bc888883a3 0x159c04a81d08453 0x2562f48c170316) (w 0x6542f48c1703a1 0x1e143a08da28317 0x2560c5809483a3 0x62e17d87ed03a1))) (q (q (w 0x6b40c580950545 0x347c06689228317 0x2654632816d1202 0x305c0c5892b012a) (w 0xa8c1fa416d8bd2 0x746574892c835b 0x2540b681ad0676 0x62c49585e90f0e)) (q (w 0xf0c04f80ab06d6 0x26ea04ac119121a 0xcc1fa83ef059e 0x2caa019c1950366) (w 0x34343be409f8206 0x4660cf90208157 0x44c0208be70a85 0x385c63a416d8202))))) (q (q (q (q (w 0x1b2c36f82f48317 0x225421d8d80835b 0x3ae400741b3922e 0x1f4c0df87850062) (w 0xc33489ab0cea 0x408c003403191fa 0x8e401889171202 0x31b417888530d9a)) (q (w 0xbd43828ab51256 0x214c04a81b3012a 0xfb2018cab518da 0x6ce4a082471622) (w 0x9be48b8d831129 0x32b214ec853012a 0xfac0a5893f1792 0x26c43b785e31016))) (q (q (w 0x250413185528547 0x14bc0ca82a30efa 0x214c0d68239012a 0xc416882cf05e2) (w 0xdcc3d28d2c8547 0x24ac151829c85f7 0x8e401886d105f6 0x24ac0ca826e853b)) (q (w 0xa2c3c082a387d6 0x6b411c82470366 0xc4167809510a6 0x2d2c15141ad853a) (w 0x2540d681cd04b2 0x24aa0d6c2f110a6 0x7343908b4b04de 0x25041db89bb0eda)))) (q (q (q (w 0xc4167829d035a 0xc6178809510a6 0x6b6495856d0129 0x245c44a857f0395) (w 0x21a0d6c031035a 0x945b584b313d6 0x2f041218beb0296 0x65417880331362)) (q (w 0xcc01887868067 0x14ac2c84033835a 0x6b4019807916d2 0x2d72019c031012a) (w 0x14bc24480879596 0x6ce04a81ad8bd2 0xfaa0e5c2cd09dd 0x1c145f481d50782))) (q (q (w 0x2d0400782f501f6 0x350c08b81110042 0xc417880950a5e 0x6ca010c0330346) (w 0x316c495803118da 0x18479c40318346 0x72c01882d1001e 0x68c01081bf0f0a)) (q (w 0x8617882390066 0xc66a18b1d022d 0x248c477832d1199 0x13e413340339226) (w 0x7542948dbb143e 0x32444e78bd505de 0x7b42c880948367 0x2f2454d82930366))))))) (q (q (q (q (q (q (w 0x2d040698c630322 0xdc404a852f0212 0x350c010836306de 0x1da069c1a30222) (w 0x68c79c8a591a86 0x2540f689008323 0x2cf406981918322 0x64659e819081a7)) (q (w 0x2c24300808b0919 0x19c02f847b1666 0x16443838f39139e 0x1e0c1f2819103da) (w 0xdbc1b8809501a6 0x2cf40d1802106c6 0x42461081ac8117 0x1fb449580950a5e))) (q (q (w 0x22c0d18d430222 0x22c39b8021167a 0xdc4137408b8346 0x22c01087ed1256) (w 0x5f443a408b812a 0x14d2069cf47111e 0x2c9c746417d8b9e 0x1c5458d870d01d6)) (q (w 0xb34574873f125a 0xdc419d84310dd2 0x24ac04a836f191e 0x22c0108c630fda) (w 0x62479c4021922e 0x22c07d80ff001e 0x840d181110042 0x25401081ed1202)))) (q (q (q (w 0x22e33980028043 0x26a030c0611155 0xadc44e80bf09a6 0x256033819f0482) (w 0x132a0c8cbad0ea5 0x9ac46241ad8dea 0x15fc35e41b3919a 0x38a446841cb86b2)) (q (w 0x3c080870b1b9a 0x99e49d892a8473 0xc441c583b31cce 0x3de42ae88d107c2) (w 0x37346da85b30bca 0x68c11c892d1b8e 0x3f940078101022a 0xa2e73688c484df))) (q (q (w 0x17141458459000d 0x68c465811910d6 0x3f940078101022a 0x8e4496826f0e26) (w 0xa2c43540079fca 0x162c2d9899f1196 0x1b243688dc71ad2 0x45408c80070346)) (q (w 0x1e7f2800f0202 0x17da08cc2331155 0x40408942339352 0x9be7f2800f0473) (w 0x1bc2145ce05001d 0x40c598429d8362 0x37542ca8cd68547 0x131c53342ef8a12))))) (q (q (q (q (w 0x294c17dcb5305eb 0x5c19142ff8d86 0xc8e4ad8035063f 0xb3418981f106d1) (w 0x1fc55385328657 0x223219cc24306f6 0x5fc44580031fce 0x8dc5ea83870cd2)) (q (w 0xb3412082b5037e 0x223a11bc07102f6 0x3c2b081ff09c2 0xa8c59880fb02fe) (w 0x7fe11e8187046e 0xc3c19584e101a5 0xbc408680af0206 0xb340e2856100d6))) (q (q (w 0x3a057c70d02f6 0x8f40bd80af0f8a 0x21c2057c1ff02fe 0x45c4f68d2f0312) (w 0x21cc697800e81a7 0x3fc08180d303da 0x40c48640d381f6 0x5ec0c180d283ff)) (q (w 0xc4c53e8d6c81a7 0xce403389c515a6 0x223c43a800f00f6 0xb3407f80fb01a6) (w 0x2bc0bf81830e1a 0x81211bc17b030e 0x8dc5958c57158e 0x2be386817b015e)))) (q (q (q (w 0xb343cb8031070d 0x2be07d80af02f6 0x2bc06981871725 0x34e0c386a8815f) (w 0x2be0bd80af0221 0x8de43981ed10e1 0xe1c55082211471 0x2cac49b83170e0a)) (q (w 0x8da110c2cd165e 0x27b403381890306 0x243211bc3470206 0x8dc08b423d968a) (w 0xe74133423782f6 0x241c31982678ba2 0x40c05781871236 0x13c483432b846e))) (q (q (w 0x1c4438988ed122a 0x246c086822100e6 0x5fc0c380d3111e 0x5ec1e182370656) (w 0x125c5f640af815e 0x22ba110c6e90d1e 0x743e542378e4a 0x1f441ad432b9192)) (q (w 0x15a42ba8eed0d7e 0xd1e12688c28673 0x821adc45d0fc5 0x1b64186425784ae) (w 0xd8e0c98d66861b 0x409a1b5c70b1905 0x1c244cc436f8dea 0xdce3858a6e86e3)))))) (q (q (q (q (q (w 0xf5a1bdc7071179 0x1c0452243c18bc2 0xf666528c7487af 0xac21edd04b18e9) (w 0x1c943d342b18332 0xf960108c8c87c3 0x1f7a004c0090129 0x1a9c69d4095869a)) (q (w 0xfb63838a6487cf 0x101a0b5c16b18e9 0x1b240f243f58df6 0xcce385833283cb) (w 0x22fa203c277108d 0x1c242a6443b8042 0x120e4a08aae88f7 0x196a005c00b2001))) (q (q (w 0x64c40344af8e12 0x4e621a81388997 0x28ca0c8c6ff0321 0x19c40de44d3835e) (w 0x13b63378734837b 0x22aa159c2b31155 0x70445542b5856a 0x6fe0df88aa8383)) (q (w 0x22aa156c2ad1155 0x19fc45542b98572 0x14a634188aa89df 0x22aa295c6811155) (w 0x8ac4554225844a 0x1c603888aa8457 0x22aa03ac0751155 0x194455406b80d6)))) (q (q (q (w 0x7160e288aa80cb 0x22aa113c2271155 0x7cc45541f183e2 0x7d60fa88aa83e7) (w 0x22aa0fdc1fb1155 0x70c45541f983f2 0x7260e488aa8387 0x22aa037c06f1155)) (q (w 0x88c455422d845a 0x7de0fb88aa8447 0x22aa118c2311155 0x8d4455422f845e) (w 0x81e1058206846b 0x752102c20b0409 0x82c0e941d58416 0x14c6105868883a7))) (q (q (w 0x25b203bc20b00ed 0x5741cf816f074a 0xafc7e68a630dee 0x6ac5d5415d83c6) (w 0x15ac5eb416f86ae 0x18d413281d28357 0x7e4331420b8c76 0x153603a84788a67)) (q (w 0x237c46b826b11b1 0x156e386892c8aa7 0xc4a2aec1f7001d 0x31b22b0c70d16ae) (w 0x1c442994563859a 0x162e381863c8a67 0x1722c8c49f0f65 0x9f417f405d9832))))) (q (q (q (q (w 0x9f6183830b058a 0x17ec25e845d0e89 0x9f222ec5f505ff 0x1c5c1cb8b531856) (w 0x1ac5c6800e84fb 0x165603a82348b27 0x323a2d8c0750231 0x178e08c8e530382)) (q (w 0x12ba2f2c7131f91 0x3e8c71483cb0dbe 0x17de2bb8426895f 0x1ac030822713c1) (w 0x18060fc8af0844f 0xee05f803b0175 0x23443c187f71219 0x18260358f388177))) (q (q (w 0x188e45d84fb001d 0x41ac08b802313d9 0x292a011c1a31312 0xc4418b838b0dc6) (w 0x1c440fc853501d6 0x22ec030800e8cb7 0x402b89ae8cdf 0x6ea02bc7d701de)) (q (w 0xb041b782e9002e 0x3be3e487dd068a 0x8ba0ddc1c90461 0x43c44ad467f8382) (w 0x1a0e1ce87708d03 0xc4211cc0610471 0xc92344c1f7020e 0x1c4c2848d691b6a)))) (q (q (q (w 0x1a660388114864b 0x3a354c0e51ee9 0x1adc26888b319be 0x1c3c409867d0c32) (w 0x13fc46544d1888a 0x361233ec0eb0206 0x165c13f46b79cd2 0x9fe5fb86b71a12)) (q (w 0xcec1a689cb029d 0x19dc1a687348b2f 0x269c1dd82048d87 0x3c70282d5171a) (w 0x44c036807500c6 0x18c429f46d98206 0xabc22286e50dc2 0x298a318c1030e16))) (q (q (w 0x48c06b46f181d6 0x48e0fc85e481af 0x149237dcf5d0409 0xc9220dc5a90836) (w 0x81418943258206 0x158c6938a87086e 0x1c1c010870d059a 0x16a61c58c86886f)) (q (w 0x1a8c3628c551829 0xb760f182dd17e2 0x38a239bc06b0225 0x35a23a0c0ff03ee) (w 0xaac23a47479a6e 0x1d4e2108a8a8ea3 0x149c292904d0849 0x178a212cb7b1ef2))))))))) (q (q (q (q (q (q (q (q (w 0xab40eb824705a6 0x7e411a81190566 0x7e44eb45e38a56 0x2c3a3b6c103055e) (w 0x3b43dc47718842 0x78c80889e48eeb 0x135626a90188f0b 0x1d1a3d0c1c505e1)) (q (w 0x1046b447478a12 0x7e42c9403d807a 0x36e38380da8f4f 0x2db416881c705ed) (w 0x82408c47b18e0e 0x27dc11a4209974e 0x91a3d9c311062e 0x2714169831103e2))) (q (q (w 0x1f400447c99706 0xacc035867e8013 0x1b9416a879f001e 0x1d040fc86d10dc6) (w 0xd14501407d8c02 0x197c29584528cff 0x1ac436f86e31e96 0x1d040fc8241048a)) (q (w 0xed4384807d0c02 0x4fe07d813e80fb 0x1ac116810b001d 0x1c34130422d80c2) (w 0x2bf4829893284c3 0x7e42778a988c03 0x1f363d981188f3f 0x1f3e18984f30461)))) (q (q (q (w 0xe6e1cd86a7130d 0x25a44bf90611161 0x1c5c30a8ac10ece 0x1a440db862a8ecf) (w 0x166477c462b8dea 0x22840718257111e 0x14c61442579226 0x36422d8a1b0436)) (q (w 0x124c1aa83430c8a 0x20b454b81b10df2 0x3f428a4053857e 0x38c4c1435588aa) (w 0x1be60d4822e8deb 0x2c02344c3b50d11 0x143c2ef872b06aa 0x13547c943558916))) (q (q (w 0x1ac2c9800f155a 0x1bc439b44d580c2 0x3f94117800f03b2 0x14e33b80528b27) (w 0x23444ad80eb1c35 0x177c5f2854f0716 0x297a2a7c0210e16 0xb2c15987210ace)) (q (w 0x2252165c0210482 0x25041f781950dea 0xffc0108ef70596 0x15e40718bb28597) (w 0x12341658379112a 0xb2e010891f0a9e 0x3542ef88a712bd 0x1d522a7cb7107c2))))) (q (q (q (q (w 0xcc61de8af50662 0x170a1dec1e31e25 0x20ba2e1c51112ee 0x1a8446c46f1854e) (w 0x2e3c2538e328deb 0x2cfc0a38607091a 0x2ed43678727034a 0x176c385837106fa)) (q (w 0x3a242e18330828f 0x254c14a872515ce 0x13f41be84df128a 0x49c18c85db0856) (w 0x19341de41278e4e 0x384218cc3a90aca 0xef638585db0c86 0x123428280090905))) (q (q (w 0x2b9c4b7897310ba 0x135c1de442b8bb6 0x176c28483af0ef2 0x182409f86228907) (w 0x1232253c3b50346 0x4fc594862318f2 0xb8617083b50346 0x137e2938dbb1505)) (q (w 0x141642c85d70919 0x25cc57383730919 0x1f14304866e8acb 0x163c73145c38346) (w 0x25545ba860f0c16 0x40c113810c8baf 0x2bb2113c70b11a2 0x1b542f2876f03b2)))) (q (q (q (w 0x1c2c37186e10c26 0x70c31b46078206 0x3c6a305c6fd0d36 0x3a307c2d50a22) (w 0x188e030861380d6 0x97e12f8265174d 0x183c132c6230219 0xce447e464d8206)) (q (w 0x7645a186550972 0x151c2f284292032 0x16cc32686cf0da2 0x1c2c06985fb0bf2) (w 0x40c3e4860b0492 0x34e47189a9089e 0x98c53080450169 0x1c415a8ba7046a))) (q (q (w 0x1140698916808b 0x181c11381030f92 0x2494468878d089e 0x17ec1c08e38808b) (w 0x1bf40bd89a9034e 0x24e405c40d38d36 0x269c2f088b7061a 0xf441aa838b083e)) (q (w 0x7dc19d874f001e 0xad40c9822f04da 0x5ec121872501a6 0x70c3c6869b09aa) (w 0x238c5df81030f92 0x70c307863d122e 0x1e3434286fd0d36 0x113c30381030f92)))))) (q (q (q (q (q (w 0x1ecc0e0855c8173 0x1d6c4d48f24844f 0x89c5d3825b056a 0x97c38587250c1e) (w 0x2d0c48f42278f92 0x7643b785470852 0x1b3c36885e5062a 0x1f24305870b044e)) (q (w 0x1e3422786070206 0x13540bd80b9122e 0x1164688045124a 0x44407d8623022d) (w 0x26a46b2890c8173 0x23a47a188f8844f 0x89c0c9869d144a 0x1c4113425f81d6))) (q (q (w 0x97c31987d90226 0xcac05c86330fb2 0x113c02282278d0e 0x6fc51d40458f1a) (w 0x40c5958b311412 0xbe212fc7010e16 0x1c3417c426381f6 0xce60e282f6856b)) (q (w 0x98c15a80ff001e 0x1c0446882cd0e1a 0x27a2022c78d008a 0x353a083c1f7020e) (w 0x123443d84cf00e2 0x225435f87fb181e 0x9043928bdd1812 0xd5623882490486)))) (q (q (q (w 0x163460780d310ed 0x249460f86bf0326 0x2f746048355112a 0xdac392872f08e2) (w 0xf4419e8a250492 0x1d0c1c583d30532 0x2404479870b0482 0x40c3e488e3030e)) (q (w 0x89c48b804511a2 0x30243a240d3889e 0x24ac1a68ca70aee 0x24040c388f30dde) (w 0x34e48b80d311c6 0x2e9a113c7d511b1 0x3c03587a104b6 0xe1c342812b1796))) (q (q (w 0xad412181bf0e0a 0x40c151809f020e 0xdac468812b8e16 0x2322022c0d3008a) (w 0x2432069c8c70006 0x11448082a38006 0x400c2424045889e 0x340c3d68bdd1812)) (q (w 0x23cc4928471057e 0x4a15ac901030e 0x238a009c0dd0a32 0x1eb215ac045056a) (w 0xad448b4355869a 0x8d40e38684856b 0x15e428d4381845e 0x3b41b080b1099f))))) (q (q (q (q (w 0xe040ec830b1e22 0x1ffc007802d00c2 0xcec40d87a11976 0x2f7460487590532) (w 0x372c3d6839508e2 0x24ac38086ed030e 0x11c42dc8924805b 0x2c62bb81871f6e)) (q (w 0xb21b0ca7f0ee5 0x1afa016c44f0162 0xb4479455d989e 0x238c02282b51202) (w 0x343429e402d922e 0x1ddc3bc86dd1bb2 0x15dc22e40458e16 0x314215ac6ed069a))) (q (q (w 0x13944b5445d87ee 0x181e46085f08b1b 0x47c2a88c7704f1 0xd3424d83d1071a) (w 0x40c572455194d6 0xe2c53b817b07a2 0x1c9c27e89a10f8e 0x1c2c2ed877f09ea)) (q (w 0xe2c4a683d08c17 0x4544d3817b032e 0x234c59f81030dca 0x183e5ec86230bb6) (w 0x1ad453b81030661 0x1c9c27e860b03ca 0x183c3bf872509ea 0x1f0c5ba460b8bb6)))) (q (q (q (w 0x18f6392877f1342 0xb40f6860b1219 0x1c2c31e88948c17 0xcc231ecd9b1256) (w 0x1c9c27e81e50d6a 0x176c3bf872509ea 0xbf431e892b0663 0xb40f6860b121a)) (q (w 0x159c5118f0c8c17 0x1c2c3bf81e5176a 0x182c24088e50bb6 0x796376802d0bd2) (w 0x2a5444a81970431 0x43a10ccbd90c46 0x3742a8817b1b12 0x188c10c892513de))) (q (q (w 0x24341a6801b17b2 0x238c0f2802d03da 0x135c0e387aa8037 0x4ac27a84fd0662) (w 0x24342ed83731256 0x79600d802d03da 0x65c7d08613022d 0xcc656b88948433)) (q (w 0x4ac10c84fd91a2 0x79400d8bd906e6 0x123200dc02d0bb6 0xec05e8081012e) (w 0x7b400d890c812f 0x6e48088e3005a 0x772016c37d1769 0x8541bc81950566))))))) (q (q (q (q (q (q (w 0xa447ff412b8f02 0xa7c76883b50d72 0x26120f2c8d103bb 0x2443e8e6d0b66) (w 0x70415986df174e 0x3c31187c9134e 0x1a2409f81031f46 0x79448c88d3076a)) (q (w 0x2312004c01b0e16 0x6c00488f503ba 0x7760ec82308013 0x25043428a170566) (w 0x1c2c5fe83e10716 0x1e9412b41e58042 0x16cc2f08e9104f6 0x260419d81a903ca))) (q (q (w 0x1c2c44a80e30576 0x4ac39287810042 0x6c00483c313b2 0x40c13240099256) (w 0x22540ca813f01c7 0x7960108a9511a2 0x10cc07981e9128d 0x39841fc8bc683d3)) (q (w 0x408c2c688450a3a 0x7a415f89170aee 0x79422780210dda 0x6c0048005124a) (w 0x3052004c01b0aca 0x24480401b8d46 0x79636e853c8013 0x2404004844f0545)))) (q (q (q (w 0xab44a087f08013 0x8563c182150566 0x95e46886d90011 0x44a132cb05001d) (w 0x2403a88e31b12 0x1dfc093425784ae 0x24342208c74824f 0x19a44d5827b922e)) (q (w 0x215c21c429f8546 0x313c2649003102e 0xbfa15dc61519ea 0xbfe63a83d90aee) (w 0x22ea14fc257053d 0xf660cb807515aa 0xa7c1fcc1ed1219 0x32546ad429f84ae))) (q (q (w 0x29c49a8019141a 0x1bbc22c816b0316 0x2374335892b0aee 0x1204113899711b6) (w 0x95c004829f11c2 0x1fa415442579202 0x4641428a08853f 0x14a40e38ba705e2)) (q (w 0x5b4007428580ea 0x10ce1bf889b0f42 0x97e495825f11a1 0xa164958285123d) (w 0x2745ee86170bf5 0x22540d38c4f0af2 0x11645b3843302f6 0xa1449286150e16))))) (q (q (q (q (w 0xcec516409d9256 0x2d9c1788ba702f6 0x14a40e381a780ea 0x2f7461f4285923e) (w 0x18545b3817b189e 0xa146808577124a 0x95c0048917013a 0x276001890d11c6)) (q (w 0xf92142c1270011 0x10e646884338bb6 0x176c5ec82190661 0x95c14284391256) (w 0x45a04ec09d11c6 0x7c41b44285832e 0x14a40e380890f9e 0x27415141f1859a))) (q (q (w 0x19a40d38008813b 0x2744d581c711c6 0x7cc10441a784ae 0x19a403a83870232) (w 0x7c21c3c9ab038e 0x26ac1c381f18e1a 0x3bac1fb84a4870f 0xe1c44a858506a6)) (q (w 0x26ac0e3869f1256 0x27433482570012 0x6409a4387834e 0x1bb40b5818b014e) (w 0x4bc0f888c3026b 0x117c2bb88a908b2 0x265c46d88dd11ca 0x27412b8009070e)))) (q (q (q (w 0x24040d383f9034e 0x69e03a8284813b 0x8ba0f8c18d07f5 0x2212bc30f09e6) (w 0x1232004c09d167a 0x1c945b8836b0f86 0x20ac60a409d8f02 0x2f405f82970102)) (q (w 0xc3c2f08c14861f 0xc9a14bc0bd052e 0xab43f8430f8572 0x27020cec19d07e6) (w 0x1eb413880350eb2 0x29d40c383951b96 0x234432088e3064f 0xfce48b8009070f))) (q (q (w 0x1f32151c6750545 0x9a40fc81030f4e 0x1c241fdc4ef0c32 0xa6437c862e8873) (w 0x302423883d3183e 0x189c1ff818717be 0xe2c12488f3123e 0x2e3418887c90c46)) (q (w 0x10e433a86ed0206 0x238c48b800903f2 0x12c3e6443987e6 0x13bc54c847b15fe) (w 0x117e0fc87090c32 0x241f984390546 0x1b3c20f863a87e7 0x51a20fcb35051a)))))) (q (q (q (q (q (w 0xa1444241478efe 0x2f64311860f152a 0x3ac6c38009028e 0x176c42e81c9083e) (w 0x2430c84ef0e3a 0x1884775441f87e6 0x24ac535834d148e 0x247c15f814707fe)) (q (w 0x107c33a88f311a2 0x243447183f30012 0x20d220fc3f303da 0x7e41f985db0206) (w 0x7b44868009083e 0x106414543f387e6 0x7ec222852b0a9a 0x26dc246441f8a96))) (q (q (w 0x14ac03a8d090782 0x241f98439888a 0x24295827a894b 0x39a13dc4a507e6) (w 0x17dc04980dd01ca 0x242463a80a70316 0x97448640938dda 0x2344049862701cf)) (q (w 0xfcc22c891704f6 0x27143bd4093894a 0x1d42d8823504b2 0x24c13dc1f90a56) (w 0x230a049c00907e6 0x237446d827b20be 0x241f984a50126 0x1444024800e8127)))) (q (q (q (w 0x11141648b1912fa 0xfcc295890d1556 0x12604981ed0012 0x23441da81f91ffd) (w 0x452049c0490012 0x894514877d0a76 0x7d455983eb0566 0x654384865f0cba)) (q (w 0x24ac1b882ca844b 0xb261e1875f18e2 0xb2e1f08aa51129 0x2449582c90256) (w 0x16642d7412b8092 0xf841b682370bbe 0x1e041b882ed0dfa 0x4ae09588f2846f))) (q (q (w 0x2acc18789a90c0d 0x772112c2250d62 0x250450b82b30386 0x13bc30c82250716) (w 0x22542bb9023123e 0x24c0248009152a 0x10e448b88f30256 0x31d448640938012)) (q (w 0x70e03e88d08257 0x49404980490012 0x10e421540938126 0x12404983f90f06) (w 0x277400740498012 0x1b3416781bf0446 0xf5c44d82750f42 0x1d34178409386fe))))) (q (q (q (q (w 0x1c0430c81c70c6e 0x91c3588fc4824b 0x1b3416781bf001e 0xf5c44d82750f42) (w 0x97a0eec70906fe 0x408c46642238092 0x48a112c8cb118a 0x37f41784123859a)) (q (w 0x1c1431b863b095a 0x97e30c84ef038e 0x243978123044a 0x3baa111c2230092) (w 0x71c382863b07ee 0x10e411142258c32 0x20ac1dc42238012 0x71c092871d142a))) (q (q (w 0xbca092c61909de 0xffc26742ed859e 0x247c37688f3112a 0x49617e8439024a) (w 0x12449580930446 0x492049c9170012 0x245c004804903ba 0x24e111892b0126)) (q (w 0x247a092c4ef0449 0x10e42bb88f31a3e 0x15dc0248009024a 0x4ac049c9170126) (w 0x15dc09282a28257 0x6341a982fe824b 0x1164376890d026a 0x49413d88d111c6)))) (q (q (q (w 0x24c02480090256 0x2e740694093922e 0x1240108092824b 0x1c0423b802c8127) (w 0xb62ed87090efe 0x2402480931256 0x176c5ec82188257 0x12409188d0826b)) (q (w 0xcc447141238012 0x24c0958123026a 0x8404981ed121a 0x1f2024c9010092) (w 0x24e1da81f91ffe 0x27bc53583950645 0x4ae2568dfc8247 0x9041dd87af1061))) (q (q (w 0xf4c33283d0826b 0xe646548a3483bb 0x302440d81dd071e 0x61c4798bdd08e2) (w 0x30540a1830c83bb 0x245a0a1c311134e 0xaa10cc04903ba 0x104c041833b02a2)) (q (w 0x2de41ea85ad08e6 0x2ce466b843f133e 0x1246128f930a7e 0x20e081828d0e4a) (w 0xcec15d8a85123d 0x1cc0c9829682a3 0xf4443d82990716 0x138c0a883c507aa)))))))) (q (q (q (q (q (q (q (w 0x17842fc848d0b32 0x40c14680830b66 0x19cc22c87250ebe 0x289444a8049124a) (w 0x20e03c818711a2 0x86209ac1350285 0x1e448689170106 0x61c15a892a8107)) (q (w 0x29d2041c9170106 0x20e0418049129e 0x19e448f809d0595 0x243449288e313b2) (w 0x276041804900f2 0x14fc36e842905b9 0x3a3a0a1c70b0a82 0x12c40a640dd81ba))) (q (q (w 0x4d4503880b1bbe 0x1b44169845d0c6a 0xf2c0ca86d50dbe 0x23441da8103027e) (w 0x225422c853111c6 0x247c001890d152a 0x19cc04e892b2046 0x20c4ec8049124a)) (q (w 0x24944ec892b02ba 0x245c0418049013a 0x3a244ba8bfe8107 0xa5426b8793176a) (w 0x13d439381270666 0x176c385877f1e12 0x422c1488204813b 0x21ea026c04d0efa)))) (q (q (q (w 0x2b7c4c983cf008e 0xe2c4e28197069a 0x2ac4026889511c6 0x1b74372850f152a) (w 0x3a2459f81031256 0x176c38588d1013a 0x1360758142808f 0x176c023809d9586)) (q (w 0x20c02486ed0ce6 0x20c0f6890d124a 0x20e0c98cec808f 0x49e08183b5095d) (w 0x4d61a2871b06b9 0x3743ca82830fc1 0x28642cc875a829b 0x7f45128bbb112a))) (q (q (w 0x18c43678b79091a 0x381415785150782 0x5460818725088a 0x238c0aec2370591) (w 0x1240a888f303ba 0x5464958917008e 0x76c4ad877520c9 0xafc64e8a75072a)) (q (w 0x238c0ae89d88433 0x4cc10c892b122e 0x124376815111a2 0x61c15a4151808e) (w 0x52a0aec151122e 0xdd4246880b010a 0x29e42f085df05a6 0x49c09f83cb032a))))) (q (q (q (q (w 0x11c081815d11c6 0x49e0a88a95112a 0x53422d83a5142d 0x4d44228c9d01ba) (w 0x49c46882bf0266 0x245c0a885770092 0x68c540842a824f 0x34bc43541358f06)) (q (w 0x12345868bda82a3 0x24ac61b8103051a 0x8620aec5db10ba 0x217447188d10022) (w 0x176c376813502ba 0x11c0938049028e 0x2c7c22089d8808f 0x31d448b86690cf6))) (q (q (w 0x11c48681ed0006 0x40c74540478092 0x6a093c2cd015e 0x78c1858a370716) (w 0x2bdc034828a8037 0x321c5cd877280d3 0x30520a3c6df059e 0x4b4357872d066e)) (q (w 0x176c0a9814b2146 0x29ec246412d80f6 0x30520a5c6dd0e56 0x4b41b486b1176e) (w 0x2f642ed806700f6 0x2252033cb0d0296 0x24ac40d83d713e2 0xb340588c0908e2)))) (q (q (q (w 0x23ca058c0af17ba 0xe2c1e880b10db2 0x40c09389370536 0x234405789170e16) (w 0x1244928673008e 0x64c69040b191c6 0x12f44a88616824f 0x15e468b89f10bf6)) (q (w 0x2ce414d8127112a 0xf4c83683d117ba 0x247c0818b2d0716 0x234405780b10402) (w 0x1244718917008e 0x19cc026801a8163 0x1365f1887a8037 0x178443185990106))) (q (q (w 0x4b6392837f0036 0x58400d842903c9 0x1e3460686730e16 0x238c48b812d1256) (w 0x2f7440d412d924a 0x17ec25e851b0922 0x15e40c68d1716ee 0x1bb448b812d112a)) (q (w 0x10f44a1412d91c6 0xc8464e821301da 0x1afc40a82c51e22 0xa6c1508471103e) (w 0x61c5ee87ad1812 0x14bc0aec8f31b96 0x4b432088e3122e 0x58602380490162)))))) (q (q (q (q (q (w 0x372c59c819300d1 0x11141e08d09091a 0x1a45b1816080d3 0x2c409688e3122e) (w 0x1232034c049008e 0x84442e8d090826 0x5720b0c4450782 0x16cc271816116c6)) (q (w 0x15e40c68d170bf6 0x4b43208069112a 0x2c448b852f008e 0x11c010804911c6) (w 0x2c6023843300d3 0x176c0a180eb14b5 0x4b6492867303c6 0x21740cb80670099))) (q (q (w 0x2c4468812d0bb6 0xcc4024804700d2 0x11c096802d1256 0x12403480b111a2) (w 0xb6023802111c6 0x16ec0be87db101d 0x642478a0d0816 0x3bac1fb80a7140e)) (q (w 0x186410088d102d6 0x2c7c2bb89250e0a 0x19a4339867b0cee 0xc63a8079122e) (w 0x11c016890d03da 0x28bc5a440198092 0xafc2498644805b 0x6600c8900808f)))) (q (q (q (w 0x1264228cab0bed 0x24da026c0211185 0xafc37b40678206 0x2c61a28c1080d3) (w 0x1b141608405104d 0x4b60d88baf10be 0x50e09986ed0431 0xf5424d82730059)) (q (w 0x5760c38e19071e 0xa6c0164161869a 0x7961c78b4882fb 0x5f2108c1b10b21) (w 0x61c6e58c8117f6 0x84e1a6906482fb 0x26943a7816d0759 0xebc6e380aa82db))) (q (q (w 0x36ea055c5090e16 0x3ac27b42238dfe 0x218c2a080ab044b 0x64284870b0446) (w 0x23440b682378e4a 0x5b600c870b0f1a 0x1c2c02282250a81 0x24aa022c0190a12)) (q (w 0x8dc1ca81871c9a 0x29ac18f895a844b 0xe5420481e913de 0x145c11289151232) (w 0x7a611b844f0032 0x27bc6c7832314d5 0x145c0f488f51752 0x234447182370032))))) (q (q (q (q (w 0x135c63f836083d3 0x218c24683af1b8e 0x2c3c4d284ab0f62 0x1c2c1b9816d03d2) (w 0xeba0b6c0190a12 0x1c2c6ea886305de 0x8967f2899e83d3 0x12cc155802b08ea)) (q (w 0x1d44e881a90a4a 0x19644de840f161e 0x103c58788d1137a 0x7a43c6836b091a) (w 0xae00c816d17ee 0x220c081803d0225 0x5b6015870b0032 0x1d419482250a85))) (q (q (w 0xac0b685090206 0x234a015c70b0032 0xd4c2ce416d9b0e 0x9066c7888e844b) (w 0x305436587150359 0xd34468895b0716 0x135c36d80eb0a12 0x5b400c870b075e)) (q (w 0x135c78486db01d6 0x38dc3858019075e 0x14241de88e30032 0x2f6400741ad8032) (w 0x94c546427b8842 0x94e3748bed1392 0x1d7c129827b19fd 0x311454583f70c4a)))) (q (q (q (w 0x1c1c29385670dd2 0x33e400c85090c86 0x14241de84b9089e 0x24ac46880190c4a) (w 0x29cc166833884a7 0x9ec12988e284f7 0x10a478481ad0e0e 0x1b6c1de83af09ae)) (q (w 0x64284870b0056 0xebc11c845484a7 0x2512146c70b0507 0xa4628488d30f02) (w 0xa3414882371255 0x62146c2530032 0x326a141c70b0506 0xe2c4f380ab0d96))) (q (q (w 0x3ac07e895b0c46 0x64284870b0a82 0x1cbc14188d10916 0x94c2b28253051a) (w 0xe02141c0191c6e 0xa3622a90190082 0x94e12982830041 0xb620ccc1990a05)) (q (w 0x135c373854701a2 0x2ff4500861b0762 0x1c945b886ff0f02 0xaa068c5090e16) (w 0x116400c8043000a 0x7245d3425384a6 0x149a037c06f0a52 0x1bfc2848dbd01aa))))))) (q (q (q (q (w 0x94c1c389168393 0x8960c682248507 0xe2c1f48c690919 0x14944ad8593083a) (w 0x23442fd85671482 0x36f45c38c311352 0x1c2c284854101d6 0x1ac08b819f02f6)) (q (w 0x245c00c825310ba 0x195c08c42838506 0x298c1c581d90efa 0x2a240a588d112b6) (w 0x2f6442e862318f2 0x142453d870b075e 0xa0c36d80eb04a6 0x52e00c8e370032))) (q (q (w 0x21740a381c517a9 0x94c0e4878d0e16 0x52c01080190296 0x7e413d89e8828f) (w 0x29ec26f427b8e0e 0x51c38382838a12 0x64129814b04f6 0x52e0b688e4828f)) (q (w 0x5b613f89bd19ad 0x24c2129c6ef0449 0x234c4728897129a 0x221c1aa888484f7) (w 0x1cfc528813c84ff 0x1bbc0c383d10716 0x9e209ec57f06b2 0x37c06c88451826)))) (w 0x230c47082bf1702 0x9fc1ac857f027a 0x90446e413d8dde 0x4f613d813d1196)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,6980034645),(2,1581128),(3,64987622063123752157216822),(4,140203169316904),(5,8117549285463603519621),(9,1012666387638228292889693560853),(10,802216581217963559589350285382),(12,2089172),(13,77078245372386786352226345),(14,16980287575),(15,418865005472260125),(16,1581108),(17,1013427027100229789),(21,9408875428665898827816),(22,37782510860102123085201440),(24,11074273426),(25,628942456993733378521336307797),(26,34088551882759),(28,21460573363691889757585447),(29,7674638256168252833927),(30,1108003720128438407),(33,123709488275657),(34,633902377621617324592831324213),(35,31434100690541789248200710),(36,170157800778038081393869451139198535221252),(38,100059853537332),(39,69825901289545),(41,3726530563505608007709),(43,8052374135008961297316442509058089),(45,468425493705203782),(46,38387896039554180803002384),(48,9195020328),(50,110510113611816),(51,1108003718585311284),(52,562980193548214313),(53,9195003944),(55,1031434827398684712),(56,9731907624),(58,13490004008),(59,7379346223155702169641),(60,16979255381),(62,9408879926766491590696),(65,990904630581108881),(67,64685353588594873255854167),(68,1031427681042202664),(69,56630687997993),(71,76775866388575340004229286),(73,1148544911525994536),(74,1098976174002413629),(75,539804727765020336780639010951),(78,631416523351100934802643525673),(79,1108003718115483700),(80,292758717542432797),(81,77078356151934826311049399),(82,222855504012178968679329153063),(83,53332153114644),(84,76775202215699644704063548),(85,631424986385772045757438296254),(86,9371648620262064889941),(87,100609676443681),(88,563013731270221877),(89,17281992426353354334483322461829537862),(91,62871743399174749788635270),(92,12282232872),(93,1157548813655220406),(98,8560329707621518287023),(99,8781695141206782714022),(101,680113367083835445),(102,69827377766485),(104,42374274384793438708748979301948768309),(105,963886880704495670),(106,139103053717710),(107,945858736622321811),(109,9372053992063055872052),(110,50583239565331),(113,968374535937212456),(115,1753212),(119,973058654090266867435919736872),(122,563017027187785773),(124,391843407506776071),(131,968374534258720808),(133,134151425646644),(140,1044926384022028328),(141,4501284810151336230941),(142,15100813376),(143,1819489987813892140),(145,4612064356533906350108),(146,8412679184493468631094),(147,118209782194321),(149,138554371514557),(150,20605386951702276308299291529786540073),(152,37480242601799905253564444),(153,382836208453361669),(154,1148544913673740481),(155,572025874367619093),(156,572025879065714767),(157,12282036356),(158,23295492573732349016278779531796255255150492819478),(159,140200686051475),(160,314474552673922236670552932424),(161,382841706145816617),(163,140202632470568),(165,9298023804341949210646),(166,309512818251381413798393987076),(168,819743102037573648),(170,563000534983155748),(173,990909029500248200),(174,4612122907727779823669),(176,563003284634738741),(178,2352982366807522817978800435101716),(179,436899746289295377),(181,50033618231368),(182,9408807868623234850973),(183,38388006927186405009727496),(184,7084369449264026935350),(185,53332488675393),(186,28412560945290357556559889),(190,4612122907727779782697),(196,959349742952816692),(197,522470888928092228),(200,77380587633862830148198610),(204,4543769842967571968301209161416840),(205,8302034749398522765457),(206,9445746381771072839720),(210,139103322169537),(211,123708548292648),(213,68725987041312),(214,631418941572206531873596768309),(217,959366782899519542),(220,571992890830880815),(221,8560320671284064198696),(222,314474553005990649944881946668),(223,95118829191208),(224,95118829854760),(225,9408879926766490533928),(226,90718635196456),(227,125905154768936),(228,1148557008704299221),(229,563009333559205917),(230,125905692565556),(231,73752924623199418167918725),(232,139646366089276),(233,774709854475821097),(234,1026915284114505769),(235,1026915284114505781),(238,7379134525381282275369),(242,2535541383796364256848066237530144),(243,17046446175),(244,1148557007630541001),(245,38388006909196199044751433),(246,15100207189),(247,4686036000755103023164),(248,436899197473005597),(249,96218475716648),(250,127005338427432),(251,100616522227752),(252,127005875298344),(253,127004801294376),(255,12282159190),(256,127008962437172),(257,4686036002406920863831),(258,1035923583015108649),(259,1035927981061619753),(260,70126183859667699789512744),(261,604184865318429929678664278057),(264,2109620688964945342841769637093417),(265,37783211800350326656507945),(266,1148541612990898216),(268,4279937389316521926660),(272,563017030543646797),(273,139102516822221),(274,563013731605815325),(275,963886881375584320),(276,7822320292946741272648),(277,128104984256552),(278,1099006411377377320),(279,792724804889280552),(280,1044931881714614312),(281,7379346201162784931872),(282,1044931881714384936),(283,77078356088880032138059829),(284,14429511720),(286,117656268021825),(287,37479061866046405432614940),(293,4279914871318385139757),(294,8523620417),(295,38388006927186405009727526),(297,563003284097769501),(299,57733181580107307199561768),(302,1015895),(303,1135034115058729000),(304,1148520721599004838),(305,9076897068139576188980),(306,1108003719121780868),(307,138546988638273),(308,8560329705974398378119),(309,15369674953),(311,14429520004),(314,139099228053556),(316,255033179546553311831286497284),(317,9298023804344097275957),(318,38388006918205595376345110),(320,61026586763311),(321,1099005317772665045),(322,15100780680),(323,14429716612),(324,1035937877672665142),(325,1040449724912550020),(326,69520835587228884573519912),(328,631414407657593553154915401782),(334,37782916828106973918961705),(335,14314894102872073764880),(342,106114751782952),(343,1040449725517078711),(344,1153027619761135761),(345,106114751766568),(348,106114751537192),(358,12282388532),(360,12013690932),(363,4686036000755102965813),(365,623988277804234894565610455093),(367,83021651173429),(368,1148541614333370551),(370,32988905898004),(374,1098981675722113076),(376,12617809972),(377,1098981675118133300),(378,4095636603756207259692),(379,134152365310004),(380,9076897068139576213556),(381,2576168107864461350941290377101356),(384,1135007170179334231),(385,64987142371185303344521270),(391,7121298999745717608488),(392,104465886920854),(396,67103315660577948496748585),(399,3099219652964123844614),(402,8486470664937690087607),(403,3763572675938422792232),(404,13490110597),(405,139102583701558),(406,4685909891720541708343),(408,85770296107063),(410,105562780344361),(419,864791192536883254),(429,4612208489316584226848),(433,86321730297989),(435,1764713253186938012756388855652373),(439,68723436593188),(441,1148544363515273416),(443,4685968447310448222249),(445,120960574332980),(446,139103322218702),(447,139100905775156),(449,35737819283485),(450,1135012671898640437),(452,9298010295745312423989),(456,1819524072808636460),(461,572025879065534511),(464,69826370822199),(469,12885696545),(471,1108007568553976006),(479,1144019871287713966),(482,436884902009708561),(483,1144040764491153513),(484,70126220946838673094656133),(485,1148524020133937302),(486,35737685065757),(492,1013420429359161384),(493,67076048461901),(498,122060220588084),(499,4685941425715099918383),(502,117112081981492),(504,60453006167588072375894038),(506,55531041890309),(509,9076838541687533264936),(510,4612235521357964099629),(515,572014334193311791),(516,35738289086493),(520,572025875844210733),(522,1139532216122646624),(525,125908377247901),(527,1040457422434017320),(530,628941248031078837940175569033),(531,563009333223759925),(534,3837386691975651647561),(536,85770296369245),(539,631425590848641303079366852649),(540,1148544913002537000),(541,120960574742580),(544,70126146709437536547643445),(545,138554371612844),(548,8560329705973458854023),(550,123709488226439),(551,15436677225),(553,631424986976031819071848169606),(557,17531453724441157293981700),(559,77077544427636639535652904),(562,802216581217963555740656402436),(563,7822239228153448603702),(564,139103523487844),(566,138546988638263),(568,436895898267099168),(573,631419546256495281921452195974),(574,117112150016204),(576,1013427578131185728),(577,5192928282312287594472423474921662),(578,224306412503116),(580,1144038014773264510),(587,563017031415865413),(589,562985691106353184),(591,468422192754098183),(593,100059719311382),(595,1148541612991111208),(596,123709353992393),(603,14295203927),(605,5839134799),(607,468430990793498671),(608,69827377619015),(609,4095645602710534299716),(610,16118715066325691962461586594384412712),(613,86321730306193),(616,9371986446866886238354),(617,215419098289421144135301373970),(618,8486470657789723222056),(624,1013427578130890780),(629,563003284902903825),(630,64379912066943372080095273),(631,128108608659496),(632,309513120224685469469543284740),(633,12819341489),(637,104465886683271),(638,100066028134465),(639,69822679785494),(640,134702926586022),(641,554659404659050867546205044872),(642,9445881510652964077758),(643,70125962606845551457730696),(645,572024226576769071),(649,74357940935342691024519315),(656,50583239688212),(658,14765695172),(660,128108474212392),(661,128108608430120),(662,1139528366354497600),(664,128108541313065),(665,8560329705973257527336),(671,122060220711062),(674,1013428127551529110),(677,1040457422434017446),(678,1044945627757707304),(679,77380661434350473288786113),(681,864746109674258496),(684,8523427206779434082451),(685,16577388670),(686,17282053276058649941619585716565934112),(687,572025875709927444),(688,9445881514498905792678),(689,117110606323764),(694,2072663),(697,9076811512392852299977),(702,436891499951816733),(708,29017651170518961356374044),(709,8707894651364685938852),(710,53332488609865),(714,1044945626281066536),(715,66496713050066817942790197),(716,139103053660317),(720,563000534513254429),(724,631425591586592153365460287551),(730,53332421566486),(731,1824027674583752780),(732,309516445693121229664322945089),(736,572010485164662857),(737,123708011634728),(747,9445881507353623863456),(753,571997214338024133840117080104),(754,118209782366374),(755,16980295893),(761,27203708975713965157310508),(766,76473782561664169179316385),(768,463918595274448956),(769,7637857377803532640389),(771,436899746758975541),(772,123708011225128),(774,37782363340203724858834988),(776,954848891298914397),(777,80273543839784),(783,4021840609816753848364),(785,9799016488),(786,1013428127953821748),(787,4612140935321771057205),(788,562985691710447648),(789,4612154448320548741165),(790,1416266119436602914538663582476467264108724260),(793,139103255052384),(796,1062977070777794724),(799,314454301432251563378183651334),(801,1148541614467727495),(805,1148522370866135172),(813,8523219990610918957096),(816,4706091023448653364388929567383605),(822,1144053407936053374),(826,15302459497),(828,3800484189480675614761),(830,8265109701963415289909),(831,563013729055580180),(832,87965091422261),(833,572025878998425653),(835,139103657705574),(837,71939609689777462985670839),(841,1842040971433844782),(842,121504558489629),(844,87970997739560),(848,16980385985),(852,2069016245399113288403397306892294),(857,9076843046387410673871),(859,959379983817744517),(861,139654017433791),(862,68726725247036),(863,3320765255823988736044),(865,7858875980883390013481),(873,1130521714037350462),(874,124807321936022),(877,1148541614467752086),(888,3800322043399268081672),(890,1139534415010627648),(892,792724803009445925),(893,8486502191232848289833),(896,16980549684),(898,16443547700),(899,16443416628),(908,76774168945799151578226785),(913,71335183677961896652873934),(915,1148557008301646014),(916,123705863176220),(920,9372080965826292457557),(922,64379912048927321551708201),(923,10067419176),(925,436896997912944672),(928,1148524020133584936),(930,2535588431865418743148354831089696),(931,74357424376964631934189702),(933,563003286043729937),(936,5111721884059016016654651305984136),(937,1099004217589932165),(939,17281992423875962987930555386316767248),(940,35738289020960),(942,139644487000119),(944,3837314620635906121735),(945,4686036001855420047430),(947,2576175536109455283082613892792364),(950,1040449724912951336),(952,1031442526463107124),(962,64984448741187540274831401),(964,8302025743298712567953),(965,15053106167432971141196),(967,3099179116718851145732),(968,436900846605959197),(970,218254266122244),(971,1148544910854865071),(972,2576135920818977133846715372519468),(973,37782510923160765480796201),(974,224851335888900),(975,1040457421293019176),(976,103363018915880),(977,3837359656632179826705),(979,8523364136588206456872),(980,8523364151434700537988),(982,53330676514871),(984,959376681658122280),(986,633883636688391657989989384212),(987,1144014369366745175),(988,19647295310230786880356356),(989,3350805),(990,110511657238661),(991,3318043),(992,3350811),(996,1148518521837371432),(997,1139528367697477686),(998,74357498019799896817729576),(1006,216057927548972),(1008,217707194990636),(1010,222105241501740),(1011,224854020571180),(1015,572025878662881333),(1017,1098995421161308317),(1018,85768417222709),(1020,819740900598399009),(1022,572013783632502857),(1024,3350845),(1025,9445872500154033217681),(1026,1153060604707446836),(1028,3252549),(1029,122608030015634),(1030,3318085),(1032,1130504121851306078),(1035,3318087),(1036,125906363392052),(1037,222657145061452),(1038,562985691106394148),(1039,217709342736460),(1040,224307217989731),(1041,224308895670348),(1042,69827377856604),(1043,20605386951702276787986697789051879460),(1044,563017029805056045),(1049,2287643987311497232388),(1051,3837377684775725506565),(1053,1040435979809554582),(1054,38386826159930250604445725),(1055,563005484866117705),(1056,563017030878896181),(1058,563000534513369133),(1060,3984965149811403989012),(1063,981901830580838533),(1066,68727664771132),(1068,9445881510652964102334),(1069,47833118335029),(1070,127008492937348),(1071,3837377668281373466665),(1072,314474552969038610054706028588),(1075,32946770778245046251143196),(1076,468430989786751023),(1088,572017630178107414),(1101,139098758209588),(1103,4686035998007666155573),(1105,8302034745000006516893),(1110,134155117174941),(1113,74357498236005668173193351),(1114,287229293081447366368103120902),(1116,1787975784867209222),(1157,1153045214564819104),(1176,35738154885149),(1177,56631157776457),(1181,69827377741886),(1182,69827377741879),(1188,463922444504735766),(1189,69827377766455),(1190,1134992872366907445),(1195,67624126308374),(1196,69825297047574),(1197,34088551882774),(1198,47832917008437),(1201,572025879938170940),(1202,5839044663),(1203,1098995421161267333),(1206,309514329740787404001386004512),(1210,6715317451105015078933),(1212,562980193548083220),(1213,463909248217456662),(1215,69827377872990),(1216,30240126828564),(1219,69827377872958),(1220,123709353918621),(1221,120960574963764),(1222,1031448024156020871),(1223,572024229194113079),(1224,69827377242135),(1227,1139528367697559616),(1229,117110606028852),(1230,571992889958408224),(1231,968384434159108228),(1233,572013781216305193),(1234,120960709206068),(1236,109960827248721),(1237,15436906601),(1238,1026935627428962436),(1241,139102986608850),(1242,139102516822173),(1243,1044947826982305928),(1246,117111747322013),(1247,100617327526020),(1249,213859374194732),(1250,140200551833772),(1251,42207978913407579308308911862795526150),(1254,563000534983155732),(1255,123709756710964),(1256,32989040255012),(1257,123705595445384),(1258,4612208495363898400838),(1259,116010759012502),(1260,589888),(1261,12214526022),(1263,563005484463366173),(1265,14362337335),(1266,67103315660577396190797865),(1267,12953297032),(1270,12282159236),(1271,562985691240636436),(1272,1819489987679600669),(1273,572025878662783005),(1274,563017030140600349),(1276,4612140932571314167849),(1277,571992890495352870),(1278,4095636601008770613294),(1279,69823350833184),(1282,423386197420032007),(1284,139100905914420),(1285,522450545815232548),(1287,1099002018432000147),(1288,69825498636358),(1289,35738154770449),(1291,34088551882790),(1294,9371513496330056687701),(1295,1031444175731146949),(1296,571992890495377446),(1298,53332018634781),(1299,7268485594932174037033),(1301,562985691106377760),(1303,563003284903239712),(1304,4612100396326712680468),(1310,7674732831760427630725),(1311,564563529583925776382690467982),(1313,571987392802971689),(1316,1139527817203261573),(1318,134152365383732),(1319,990895282651799685),(1321,69825297104947),(1322,38387896246746154290192452),(1323,122602056810528),(1326,8264843976389180268597),(1328,7637744768020833730696),(1329,30240126844950),(1331,4095636594410358423596),(1332,62870636653085369849487502),(1336,8523260544995784310824),(1340,1040437629076996246),(1341,1040455223410835663),(1348,1013427027972497541),(1349,134154848739524),(1351,2250741493063529701382),(1352,9372085527150213128245),(1353,59927746158624),(1355,454896551404675113),(1358,8449599697538193727694),(1359,292763116058705949),(1361,1108003716974059561),(1364,954848889419759649),(1365,1040455223679312073),(1366,118210789040275),(1369,106115557081245),(1371,117110270623796),(1372,1108009218089869462),(1373,38388006922695450907066412),(1374,69827377741871),(1375,47832715681845),(1376,38387490413869084560539692),(1377,463901001746030614),(1378,9002970482455782809766),(1380,1098976176351780916),(1381,69827377684535),(1382,9445602261084499345565),(1383,76774648804329548205760565),(1384,8302034749398522790045),(1386,13490192517),(1387,68723839262749),(1388,56631359103049),(1389,14294949957),(1390,134155519828125),(1391,35738288988177),(1392,292763115857453076),(1393,1040435979809603759),(1396,69827377725500),(1397,121504558719036),(1404,2576106207235092483328596299292701),(1405,117661166788679),(1406,56630687899670),(1411,1135030266232430748),(1412,125909182619853),(1413,15235055668),(1414,123708816728197),(1415,118211795779636),(1417,1148541614803255489),(1418,7674777889197983408261),(1419,1040449725718405255),(1423,15301681193),(1424,12214525975),(1426,125906027847732),(1435,117659959222405),(1436,79169199677481),(1437,572025877857574941),(1438,1646785),(1442,69827377684545),(1446,6494006103054195196039),(1447,139103322153170),(1448,1040453574143418566),(1450,47833118335026),(1452,1382787773731729926178481583623920207272230918),(1453,1098995421160743045),(1454,963886880704430134),(1455,9297978754048064987190),(1456,9298194926832661831741),(1457,13422633001),(1458,8117526774615245389956),(1463,68726724976693),(1465,1148541615004664012),(1469,139653010940109),(1470,571986635831251618216702820497),(1471,69824827285557),(1472,32989040254996),(1473,1148518522240204950),(1474,69823350931488),(1475,127008023134343),(1476,69823350874141),(1477,19275915559573569869821912760382242852),(1478,118209782268051),(1480,222657480679500),(1482,1144000075715584033),(1483,100615448576132),(1484,864776896872185889),(1487,1040453574143393942),(1488,1013431426824708302),(1489,16913301621),(1490,563017579560869933),(1491,1044931881580167208),(1493,69827377856572),(1495,454896551270432809),(1496,959364588843016244),(1502,55531511914564),(1506,9408911456361728368806),(1507,123315045737117300424278060),(1508,106115355779217),(1509,118207835955252),(1510,118209782218887),(1511,1139534415213010996),(1512,69825498669118),(1513,74357424376962982666829974),(1516,140202833797267),(1519,522470889196527684),(1520,572010485097168925),(1521,35737819226129),(1527,122604070322238),(1529,69826371133495),(1530,968391031362986036),(1532,69822679752751),(1533,562985690569449504),(1536,8523595835),(1537,8523620411),(1538,572025878663061551),(1539,76170591646364754343493792),(1540,53331616145440),(1541,125357748953229),(1543,4362461201),(1548,69827176046639),(1549,1148541614803345601),(1554,110511455912081),(1555,14942425702990713929806),(1557,563017030409134125),(1559,3320778767723590647824),(1560,1040453574143418569),(1561,418870503634346005),(1562,436900846203641888),(1563,1040455223410811063),(1564,38387232159441056772317225),(1566,9335178527112722612397),(1569,1837518131829547084),(1571,468430992672219143),(1572,4685828813179796537361),(1573,4612235521360111845453),(1574,4612154448320548937801),(1580,69825498521617),(1582,563003285574385741),(1583,7895909078422180773973),(1584,4280113054993441464356),(1588,9445881510652762874046),(1589,69825297129531),(1590,117110606282804),(1594,8322211925),(1596,123709353992325),(1597,9371986446866886279369),(1598,572025876515348512),(1599,108312969494662),(1600,68723839295520),(1602,468396903785209861),(1603,631425591586592153365460287678),(1604,1040449725718405270),(1607,106115691372716),(1609,1108007568553697430),(1611,16577232948),(1613,76171329655755785862004892),(1614,30239925542919),(1615,4021840617514677665836),(1617,121504558489632),(1619,68725584339004),(1620,1819489987478298665),(1621,4021840607618468773892),(1623,13490110504),(1624,314465183056012789434441646124),(1625,110016861793418370311692329),(1626,76473561164703735578198173),(1627,4685936901221664596009),(1629,134153036259380),(1630,67103315764160739926622246),(1631,8560329699926614810760),(1632,9003038045797384519812),(1634,563003286043754525),(1635,1098998170141737166),(1637,121502545199136),(1646,70126110207819738898301060),(1648,70126110207823587592184006),(1649,76473782561661418051313829),(1657,139654017458350),(1663,8412417927879613489207),(1664,68726255427661),(1673,119859250946199),(1679,55531511914569),(1685,10134208599),(1695,6308945975),(1697,1310855),(1714,53332153073729),(1716,1108003720128938134),(1721,563003285842878496),(1729,68725987008541),(1730,120960574890117),(1737,8781695141208057897161),(1738,69823350775825),(1746,9076667379610442629270),(1751,76473782561666368001384636),(1752,8117414157133615906949),(1754,1108003719927685270),(1755,15101075606),(1757,134154714497229),(1758,1148544913002610895),(1759,53332622934081),(1761,572025878461554743),(1763,1108007568553951367),(1765,53330676473904),(1767,4686035998007800373303),(1770,1139528917520589001),(1771,139102651064477),(1781,571992890830938160),(1784,83017289097266),(1787,1153045214564843713),(1788,571992890495352854),(1789,571992890495377430),(1791,1108007568822427783),(1794,127008023060627),(1808,15100780694),(1819,122060220833975),(1822,454893802491289620),(1831,139654017433777),(1833,1040435979809603750),(1841,123709689569481),(1844,121510330744989),(1846,53332622778385),(1853,1765472083670319150),(1854,139102516387987),(1858,68723839320093),(1863,6174711828),(1865,69825498677277),(1866,69825498619933),(1873,125908511531209),(1876,1153045212618539184),(1877,572025879535558743),(1893,1153045214430617760),(1900,139103322169557),(1901,1103499020117516429),(1902,66498779337645890406187165),(1903,4021858626415561875464),(1905,1031448024021876893),(1909,68725651447876),(1910,1837521980522930254),(1932,4058752127208774099017),(1936,118207634522244),(1937,14429642884),(1947,14429716627),(1948,15101075592),(1951,563003284634443793),(1954,139652338819167),(1955,85771571437601),(1957,77077544414117043620905126),(1958,1144031959606591520),(1959,8523538487),(1971,123709689569425),(1973,53332622811168),(1977,126452360929359),(1978,30829305680793252013326340),(1980,1144037465621504206),(1984,27203967239144242988359686),(2000,122060220399751),(2004,69824827482185),(2012,1022421581635739802),(2014,9076870068535266394151),(2017,963883583378350217),(2030,122604070346807),(2031,51682885427219),(2033,69823350833181),(2034,14429610120),(2035,118209782218888),(2037,51682885550135),(2039,572008833883758630),(2047,118210252169382),(2049,1842007985816510510),(2054,56630687752199),(2064,87970997739655),(2065,563005485268770889),(2066,572013784035156041),(2068,572024229798355023),(2075,549502932790730771),(2085,68727664713805),(2086,120960574365829),(2088,427877702889340951),(2091,554003234286264358),(2095,6510272567),(2098,35061247124809994245414953),(2099,240187571441019951737509085201),(2100,905332389907071057),(2101,12953297046),(2103,9335115478367811158180),(2105,807168341448865030987638505513),(2111,292768063861006357),(2116,522471439086608434),(2119,69827377684559),(2121,12839492374438441771036),(2129,123709890871453),(2145,1783494178157273166),(2151,6752310062980900307046),(2167,70126220825214540153864254),(2176,69825297080375)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2749055 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x58646281611185 0x262c16885131935 0x14f430d899f02da 0x2dba120c26b17ea) (w 0x234213fc23b193e 0x1504075814b046e 0x8de38580190a12 0x3441488ac3124d)) (q (w 0x51c2a080eb046e 0x1c2c6e383af08aa 0x112068c0190a12 0x34439781610f1a) (w 0x2d6c4f38c9a808b 0x3f400780ab0d96 0x14246e383730a82 0xe2c25140ab8e16))) (q (q (w 0x150407580450156 0x1cbc38580190a12 0x4f2022c91701a2 0x11640f4816d000a) (w 0x3ac1038aa3008a 0xebc2a08dc70852 0x51c00c85090e16 0x31a43658cc6808b)) (q (w 0x5844ad838b190e 0x1d4a055c0190f1a 0x39a476e40d18e06 0xb419d889502f6) (w 0x247c1cf8a9700a6 0x298c03481db11e6 0x2ac1e188d112b6 0x3ac6de81c91256)))) (q (q (q (w 0x34438585090a82 0x114618814710ba 0x6471b89170032 0x234c04e8926808b) (w 0x2244361888680a7 0x2ae1ca8212813b 0x51c468801b1249 0x24aa00dc92b0e4a)) (q (w 0x38dc00d80190392 0x138c58a401b8032 0x3c230886b0fe6 0xfdc0b3888501fa) (w 0x8942a08dc70852 0x1341d78b0f07da 0x16a209ec7070a12 0xb1c24683070e56))) (q (q (w 0x1214470879d0896 0x36ec39781ab02fa 0x6c075897b0e0e 0x3f46e3800f0022) (w 0x13a427285090a82 0xfdc231805508c2 0xebc2148045161e 0x51c33d870b0032)) (q (w 0x5ec22580b680ab 0x5f402a88e110da 0x1e8c0c4802709c6 0x3f4007846112f6) (w 0x371c21483f701d6 0x1c2c1d78b0f0a82 0x6c02280190a12 0x1c2c09e81470cf6))))) (q (q (q (q (w 0x6c37480450032 0x11401081470cf6 0x1563dd880e804f 0x3c0088bfb1065) (w 0xe540c380eb01fa 0x8446b85411b8e 0x51c00c85090e16 0x6c0228027118a)) (q (w 0x1c2c6188240804f 0x1a4a05bc7070a12 0x32a41ea83d30732 0x320460484851036) (w 0x9a09eca2f0356 0x6c39780b71c6e 0x6e48b80450032 0x52a013ced911a5))) (q (q (w 0xe2c3938053026a 0x3ac0a3802712b6 0x9e00c801b0db6 0x68439483351455) (w 0x163c826811702f6 0x31e40d68a7b091a 0x10c0a38bd9001e 0x6400d85090c86)) (q (w 0xe7c008845a808b 0x114007897901b2 0x1a4284864317b2 0x9c468895b14c6) (w 0x6436d80eb0cf6 0x120a013c1470036 0xe2c0138783026a 0x10c38588d112b6)))) (q (q (q (w 0x6400d86db01d6 0x68451e800e804f 0x23444bd887917b2 0x1b6c075846300b2) (w 0x2a2c1fb84cd09b2 0x36ec2468a7b0852 0x9c38385270b1e 0x142438583af0c86)) (q (w 0x51c00d867b0032 0x6c00c804311e6 0x64200dc0191c6e 0x88c00c40278a9e) (w 0x21f42b38082808b 0x39b42fa833b129a 0x23941ca818707a2 0x142446880451232))) (q (q (w 0x12342ed85b30032 0x11600d85e10bbe 0x1c942d38781004d 0x67c08b40278a12) (w 0x2464736887d00e2 0x16cc00c8045004e 0x17842ef848d0bb6 0x7e418840458036)) (q (w 0x28c029c103064a 0x123400c86ff0b4e 0x116400d85e10bbe 0x2692022c0451256) (w 0x17842ef848d0b4e 0x11449580190036 0x28e0b088ca808b 0x1ba428b82250245)))))) (q (q (q (q (q (w 0x116402280a3122e 0x238c00c801b0bb6 0x41ac4278f208147 0x48e0388116816f) (w 0x17d209ac17b1e8e 0x6c2d981350862 0x8e405b8917008a 0x17842ef85db0032)) (q (w 0x1ea2022c0a30036 0x40c0fc8737171a 0x176c00c85090056 0xed402940a38036) (w 0x11422c80190146 0x1c1c2848dba808b 0x177c246804500a7 0x11600c801b0bc2))) (q (q (w 0x17d449585671365 0x6400d85b30a12 0x23946eb88868147 0x6405181870302) (w 0xeac09e88e28147 0x24aa051c0450146 0x177c2468019004e 0x28e051801b0bc2)) (q (w 0x149419d8a271241 0x247a0a3c083153a 0x2a74292833b144e 0x159c44a80830297) (w 0x17e42fa8cc51352 0x177c24685b30032 0x19ec22c801b0bc2 0x3b72051c0a3008a)))) (q (q (q (w 0x17842848e690296 0x19ec22c801b0bbe 0x64051817b008a 0x14c0518181112a) (w 0x6c2f085df091a 0x51c24640458032 0x24646eb888e8147 0x245a0a3c34d0696)) (q (w 0x11600d85db008a 0x10e40a5c22311e9 0x270c14f41618a12 0xf541e8839902cf) (w 0xd34640849b20ce 0x26f446b416d8356 0x584662816d110e 0x16cc00c802b0bf2))) (q (q (w 0x177c246848f0bb6 0xae022801b0bc2 0x5866eb89bd11e9 0xca46c2853b0ea1) (w 0x103c03a826f02db 0x640b0802711ea 0x17842ef848d0bb6 0x3312013c0450036)) (q (w 0x8e405b88890b66 0x6400d85e10bbe 0x5b4007417d808a 0x5f420780751fca) (w 0x176c00c8239016e 0x6c2f085df091a 0x9e01580270e5e 0xf541cc838f104d))))) (q (q (q (q (w 0xabc493861507a2 0x253433b81b104f6 0x375413588e51242 0x123c28481610296) (w 0x6c2f085df091a 0xae00c86ef008a 0x2de20d86c311dd 0x16cc05b8cc51111)) (q (w 0x6c2f085df091a 0x11446b8019008a 0x331404e40b78056 0x26f4135802b0b66) (w 0x17842ef848d016e 0x9e01380190036 0x9c015c0450009 0x2760c38b98804f))) (q (q (w 0x2744de818711ad 0x123400c80270056 0x11400d85e10bbe 0x177c246801900a6) (w 0x176c48b801b0bc2 0x934496401b8036 0xae00d88e3004f 0x1b443118ce3045d)) (q (w 0x2760648120808b 0xe2c046817902ee 0x1c415c830f0a06 0x17e424289a90f82) (w 0x17146018c0908e2 0x2404495892d06f2 0x152424585e90036 0xae0158195025e)))) (q (q (q (w 0xac48080cd1259 0x2b4482402b8036 0x24b474a8894811b 0x2de00d8901015b) (w 0x136c333402b8056 0x17944eb86e30a8e 0x112c387810303f2 0x48600d81e68193)) (q (w 0x3c28880fd01ad 0x26403f824700f6 0xae404b80bd017e 0x1c40c9824d11c6) (w 0x4842fc84e31352 0x24b203dc01b125a 0x1ec05b40978036 0x3a4a015c02b091a))) (q (q (w 0x23ca03dc8890452 0x934471402b8056 0x64c05f82b90133 0x138c4d480710102) (w 0x6c49681210bf2 0x2e02015c0b70056 0x3f9a05bc981047e 0xb5407140bd80e2)) (q (w 0x21e205fc713062a 0xaa06bc1f9017a 0x2e3402240e3830e 0x2b0460380d70bca) (w 0x323c12482b306ea 0x159c2f4818511c6 0x1dac40885750ad2 0x2fc1c587690e3e))))))) (q (q (q (q (q (q (w 0x23442f6817b0206 0x11604b80e30056 0x2e044c0825106bd 0x1a62009c8010026) (w 0x6144ac887b01d6 0x1daa05fc5ed02f6 0x11206bc3a70502 0x1160158097017e)) (q (w 0xd407686a9016d 0x256414086a51fde 0x3bb48808bf30752 0xc0a009d1010026) (w 0x17c44d488e300e2 0x3e0205fc0970b8a 0xea405b8bd1006a 0x52e2748121819a))) (q (q (w 0x17142f8910101ae 0x2fc04b85c1025e 0x235a022c0e3008a 0xac0c380bf800a) (w 0x2e52022c901008a 0x1142e281618036 0x2f47a3416d8056 0xac02287f902f6)) (q (w 0x17b43088012817b 0x38c114801f0bde 0xac02280bd02c2 0x2224272814a8027) (w 0x289488080d70be2 0x38c0b0801302da 0x2aa40158045017a 0x3fba009c02b008a)))) (q (q (q (w 0x2fcc1d486a31f7a 0x19d438786190b8a 0x4c04b8669089e 0x2d341024013817a) (w 0xc5c1d983df00fe 0xae37186d51b4a 0x20a022c24d012d 0x1bf410584230b5a)) (q (w 0x64c15883630056 0xae38983790206 0x23440158c5910f5 0x25c009853111c6) (w 0x33449588f3008a 0x19e448f402b812e 0x4c01588f3124a 0x9c410d402b8fea))) (q (q (w 0x6a40288a67043e 0x9b4530876b0b82 0x1fc1c585670b32 0x92434d8c3d056e) (w 0x65453c8b7d1022 0x39b4471887b06f2 0x19042e281dd1806 0x24aa022c0130206)) (q (w 0x234402280bd819a 0xae47980970056 0x2f7c42f82550c59 0xffc68f8c610c5e) (w 0x1bbc48f90230362 0x23cc01580970026 0xac00d80ac8057 0x11603d88f68057))))) (q (q (q (q (w 0x1ee00981430055 0x48428c84e50985 0x15dc5f98c03016e 0x25c056ca430aea) (w 0x1ec097802b0026 0x300c0a5860680f7 0x25c52180e38b82 0x4c03d8143025e)) (q (w 0xd43dc407b8056 0x290c377839720ca 0x1ee03d88f28243 0x2342bc81430159) (w 0x1ec009802b0036 0x290c74980e2811b 0x24b409980dd0242 0x4c015801b011a))) (q (q (w 0xae00d807b008a 0x327c406840d14a9 0xdbc5d7884b035e 0xb045b783451966) (w 0x15ac2bd87170476 0x1ee04e8178808b 0x18da046c27714cd 0x1cc4482409d89de)) (q (w 0x17542ec8a9c815b 0x3c72781ba81bb 0x9a45c6865f0896 0x1c4c30c81f90a66) (w 0xacc64740e389de 0x2ae42464121959a 0x11141e4412f8a8a 0x2f4c28884ca8287)))) (q (q (q (w 0x3cc07687948297 0x77c203821c81e7 0x17645d080dc82c3 0x3c0808db481bb) (w 0x2b8c03789be82db 0x112404783b3055a 0x1c440fc852b0c32 0x1864381809c80df)) (q (w 0x7e4277865e813b 0x219c39e41778c32 0x75a0bcc71712c6 0x7d4117823509de) (w 0xae41878ab306ea 0xa4c245819882fb 0x43419b82471a26 0x1c415c830f00fe))) (q (q (w 0x4841f74185832a 0x189c02441218f0e 0x15dc51880e51dd6 0x162c11587228093) (w 0x64638185230dc2 0x6420ccc7830bad 0x306c7658443143e 0x64615981a31626)) (q (w 0x26a063c6af018d 0x96c03f8a690076 0xee0a982db070a 0x1c0c4f68a0f0995) (w 0x122c26e8a3f0016 0x26240cd8197090e 0xb9c54782ea8017 0x26e135892080ff)))))) (q (q (q (q (q (w 0x48a0d6c6a111c5 0x9ac49141238342 0x17ac05941a191ee 0xc1c2da85f28167) (w 0x26e04d88f4835f 0x24120bbc71102ed 0xac48041bb8056 0x75e34389268393)) (q (w 0x77644b801d1119 0xcba0f3c6a111b5 0xb0460083a302b2 0x240a0acc717068a) (w 0xe432841e98dea 0x79c48740398c9e 0x1afc25f898683cf 0x1ff43b1855f1582))) (q (q (w 0x19fc21786710272 0xac48842058dde 0x81e00c89051236 0x82e464801b11a9) (w 0x243a10dc5d50919 0x236a10ec92f0036 0x246a111c8e70036 0xea114c9070036)) (q (w 0x149a040c48d0102 0x8ae28485251db6 0x239211bc32b11a5 0x30d440d423b8a5a) (w 0x8fe2be8be10b6e 0x9065c082511301 0x263a11fc18d047d 0x9261cb8dfb20a2)))) (q (q (q (w 0xd24377824b1bd5 0xd3438b82488497 0x1afc2f68c7c8493 0x1c5c814856b1962) (w 0x95630a862a84a3 0x1d8c09c81bd10c1 0x96e33887fd085e 0x13c478c84c71265)) (q (w 0x3d40da805b0d82 0x9044e880f1108a 0x19c421782bf201a 0x30cc0bc405b86ae) (w 0x81440d82510722 0x1d8c3fe8ae90736 0x1bbc001842f0272 0x24ca078c34d0ce2))) (q (q (w 0x10bc4e680b38166 0x55207ac6710006 0xc217831f0166 0x2ce57e80f50ce2) (w 0x15ec23084990d79 0x4dc0bc415589d2 0xc09c87fd040a 0x4de1a686710dde)) (q (w 0x16e217805b0a6d 0x19ec37780450161 0x13044c88538808b 0x3aac022896d14ce) (w 0x19ec0018c050b7a 0x301402287e4836b 0x1afa022c67b0006 0x1d5c13f805902c2))))) (q (q (q (q (w 0x1d9a0b0c67b0ec6 0x1140b081b106de 0x1ff409c87631036 0x116217867b0006) (w 0x187c00a89d51885 0x203c21786ef0006 0x13a462e40158fce 0x1d5a00ac67b002a)) (q (w 0x9540b78a1100b2 0x1ff409c8763008a 0x116217867b0006 0x23ea02cc1e7120d) (w 0x1a8448d416183d2 0x5be10e80590036 0x75c48e8ea311fd 0x398c65f41e791e2))) (q (q (w 0x248c00d8908840b 0x13bc30c906e8483 0x95604b890c84a3 0x9a647e879f118d) (w 0x19840ec85b321dd 0x7a2136c3971442 0x18cc02c81ed003a 0x5be0b7822280b3)) (q (w 0x1a9c0ef90570ec9 0x23ac00d88f683d3 0x226400d888c84df 0x9de00c890484e3) (w 0x17e213dc57b0f15 0x20a213fc5bb0976 0x12741084281974a 0xd3433b829d13f2)))) (q (q (q (w 0x134428885728523 0x2432149c70f18f6 0x39ea14ac71107f6 0x24f44c380ef0ba6) (w 0x197c35183a081df 0x288401a81d9138e 0x69447183970496 0x186412a88d11256)) (q (w 0x279a14bc70f0036 0xa7608880fd0c46 0x12342048b0d1129 0x2e3455c838b0f52) (w 0x7e408189d70622 0x81214fc70f186e 0x27fa102c0750a56 0x3dd45fc80d702be))) (q (q (w 0x375c48080ed07ea 0x2e246fd8035112a 0xa7c46883971442 0xd612a86831256) (w 0x35e5e687a71fcd 0x35c46883a90d01 0x247c01a88e30346 0x245c492890d04aa)) (q (w 0x35e5558204806b 0x8160d18609050d 0x8bc22881c1001d 0x1aec31182b30d16) (w 0x3ffc5c68a790dc6 0x40c3b680c90bca 0x3ba064c01b03f2 0x104438b86ef0a16)))))))) (q (q (q (q (q (q (q (w 0xa5414b88d10752 0x243401a861d09de 0xd648b892504aa 0x240401a801d04cd) (w 0x3be01a891703da 0x245c46885c311c5 0x7423640ef81de 0x24aa133c0ef006a)) (q (w 0x1d7c01a82d71522 0xa1c5658160850f 0x7b40778267050f 0x2b12077c035122e) (w 0x188c37c42678a02 0xc4c15e82d505ce 0xf541e882990716 0x7e4091887b0306))) (q (q (w 0x24ac4688709069a 0x7442d86ef125a 0x245c0f680ef04ee 0x129c4964295806a) (w 0x245c07788e311a2 0x68c0cc4297852a 0x14d42478b90853f 0xe940db85050fca)) (q (w 0x2afc4ae8a0b0716 0x1e0c44a8b2106b2 0x238c48f892b042a 0x54a10ac2fd0dde) (w 0x85449642a39816 0x9dc00e8295052e 0xd448b81ed01de 0x3f0c062823481df)))) (q (q (q (w 0x5dc3cf808f09ae 0x1864277871103f2 0x23442368034811f 0x74297875f011e) (w 0x31601a80ef04d6 0x2344047c45f011d 0xd429780ef04d6 0xa5601a885b042b)) (q (w 0x12e0fd804b0cc5 0x12c53181d908f5 0x239c384811101d6 0x12e135861909de) (w 0x1c242ee86b31bed 0x149c2c7848d125a 0x2c2479c86230a1a 0x85408e804b0176))) (q (q (w 0x1c0c0628295011e 0xd448b852f04d6 0x12e077861909de 0x135c0478e4f0b29) (w 0x2d7413481f902ee 0xa1c00c84ef0c3a 0x3bc0258019120a 0xd448b81ed0a5e)) (q (w 0x2b2c0eb404b924a 0xa2a047c8cf0a5e 0x111458b854d082e 0x1e9c08940c58a56) (w 0x93412a40ef8206 0x23ca08ec6410096 0x126c1e8827303ca 0x24ac0c3834d1456))))) (q (q (q (q (w 0x12c0c385bf1ed6 0x5de08e801d0c82 0xd6c24d84c507a1 0x35946408f6b1456) (w 0x8dc1a681870b7e 0x190402586ef0a5e 0x39a44a641e5823a 0xa646c280c707aa)) (q (w 0x8d40bd89ed125a 0x7e438881170f9a 0x1d408e801d03ca 0x12c12681770a56) (w 0x417c02540c78c82 0x5de193804a823b 0xba2063c0c70c82 0x79637782e7063e))) (q (q (w 0x22ca0fdc509173d 0x1b8423e800f0d66 0x26d473e8a490dae 0x77648781dd137a) (w 0x5c5028fdf0f1d 0x1bbc15f82e905ce 0x190408e8254842b 0xa1e06388e284d3)) (q (w 0x23520e1c52f0385 0x17a40ca81c30242 0x74320804b04d2 0x1f444c4121850e) (w 0x2cdc08641c3910a 0x39b4435807102fa 0x1f41db88c50b7e 0x654320804b0a5e)))) (q (q (q (w 0x23543c38acc821b 0x48455982ad021a 0x190402585e9032a 0x436143801d04d2) (w 0x234403e8b951e99 0xa1c08681c30afe 0x1904025852f04d2 0x271463f8266821b)) (q (w 0x1f3412c80fb01fe 0x230c38482350232 0x14ac03a88e714e2 0x4842f188d08243) (w 0x9a4086826b00ea 0x1f4472410d818e 0x74086892f11a6 0x1f613480c70a5e))) (q (q (w 0x24c48880e30191 0x9a403e820b0446 0x24e7a7807d818e 0x1f42de865b11a1) (w 0x24e04986410096 0x326320894b0095 0x65414e40e380fa 0x48634a8526821b)) (q (w 0x1bfc6eb8509110e 0x190402588e511b6 0x38c049807d018e 0x39b40c28872818f) (w 0xde40a9814f0b8a 0x17a4475890f0b56 0x24c03e86410096 0xa74063819501c6)))))) (q (q (q (q (q (w 0x31e44a80c7032a 0x31c062852b03b9 0x2432062c0e30126 0x1bfc09040938126) (w 0x12c04985091256 0x314071807d0c82 0x8e407788d080fb 0x235a03ec07d0126)) (q (w 0x24e6e788d9065a 0x23dc2208d1f0065 0x24c48280ad11ce 0x1cbc17e80190bd2) (w 0x24e34188da8067 0x12c00c80331222 0x19b2019c07d0c82 0x2b405440c5849a))) (q (q (w 0xcc16b834d09de 0x190402580190e5e 0x24aa019c07d11c6 0x644718033018a) (w 0xce03e86410096 0x64482804911cd 0xf6c0a04049857e 0xb5c46c88db02d6)) (q (w 0x265a024c0490e2e 0x1164024892b02ee 0x1f4320804b0066 0x640bb88e68067) (w 0x238a024c64100fa 0x14ac024844504da 0x190402580330026 0x417c488403380fa)))) (q (q (q (w 0x190402580190093 0x2a607380c900fa 0x364c24581291f71 0xf8c6798507048e) (w 0x2e9c0fa83dd0566 0xa44f3819f0232 0x33842a68cdd022e 0x14ac7028445136e)) (q (w 0x2a4009841f00ea 0x190402585e90066 0x231a014c07d0032 0xa432d88c3113e) (w 0x190402585bd00fa 0x2a612689968067 0x239c4888a1d02e5 0x19040258019120a))) (q (q (w 0xcc49540ad80fa 0x19044958093015a 0x12c05680a9015a 0x178a019c07d0c82) (w 0x64496406f80de 0x18740f5409380fa 0x196c4638125118a 0x12c04985bd0052)) (q (w 0x2a603e892b0c82 0x2a2056c07d1201 0x1ba03cc0ad00f2 0x1be03a807d0032) (w 0x2a63e580bd118d 0x1904025807900de 0x24c019802900fa 0x317c0ca80b880df))))) (q (q (q (q (w 0x1bc47c88c91e8a 0x64320804b0066 0x1482019c02900fa 0xd1c4f3846712ea) (w 0x231c105854d07ee 0x1d4295876d088a 0xa4019852f0026 0xa6320804b00fa)) (q (w 0x16fc07b894911ad 0xce15f811d16aa 0x216c46b842f12c9 0x2492019c0330096) (w 0x16fc7f5406f8052 0x1e6479806f085e 0x159c47b819111dd 0x9e4422805b036e))) (q (q (w 0x282c18e80c1002e 0xacc19d83890c46 0x67475483ef1e72 0x1bbc4ad87b50716) (w 0x444075801d057e 0x2bf447a40178346 0x44407580bb002e 0x1e402589170346)) (q (w 0x95417e801d0066 0xce42d88e2802f 0x245c0d181991259 0x95482f8033002e) (w 0x12c0ae88f0802f 0x3a2019c34d0052 0x4017846500aa 0x55407a80b30186)))) (q (q (q (w 0x1802000c42f15fa 0xcc479802f869a 0x2534300405591c6 0x2b6448b80b9032e) (w 0x75c11b88e511ea 0x7400b802900aa 0x1e600b88d080ab 0x1bbc3a2856702b5)) (q (w 0x139c0b3407d869a 0x9cc03e85bb0bf2 0x35cc51583d10936 0x2e40bd834d00ea) (w 0x15842ff8bc480fb 0x1ab421a865303b2 0xe43f386a310ae 0x24b464082a50c2a))) (q (q (w 0x9cc0bd887b123e 0x5c1e883d50716 0x2e40bd834d04d6 0x1f448b81230096) (w 0x26ac03c805511c6 0x24ac02a826b0052 0x2bf44794039803a 0x73a02ac06f01d6)) (q (w 0x7045d386850842 0x1f2436a86d10566 0x188c00780550796 0xa43a0813f076a) (w 0x15601c8079125a 0x221414f8d83122d 0x115c834407991aa 0x36142b38b070bf6))))))) (q (q (q (q (q (q (w 0x1d0409f800f082e 0x245c03a89e70052 0x1f605c817b0b86 0x3d1444c874b10fd) (w 0x2e40cf801d00fa 0x279c03c85c3122e 0xe400b805500ea 0x5e12a801d1256)) (q (w 0x230c46b84110379 0x1afa01cceab11c2 0x409c86910ffa 0x21046358289118a) (w 0xe46e7834d0066 0x16f44fa8c051896 0x1c5c28b80290dde 0x16c12d4001802e))) (q (q (w 0x1622019c8c311ae 0x12742e685c7003e 0x2eac574893b07a2 0xcc28b8397069a) (w 0x4dc549401f8096 0x7c4628bab01e2 0x40258033069a 0x7400b8301002e)) (q (w 0x233c49988c48003 0x7e01485bd1e9e 0x4440758acb07e1 0x7c02589170346) (w 0x5c1808001002e 0x2b2c00b4001803a 0x1164002801702e2 0x2dfc11b40018002)))) (q (q (q (w 0x238a000c0170002 0x1200fc017168a 0x245c0378033a04a 0x400b801f0b86) (w 0x245a000c90d096e 0x2424488d50eba 0x23a00bc0290002 0x34a00fc0170052)) (q (w 0x16f400f8f4f0406 0x404380170002 0x3d3c11b401f802e 0x24b200bc017003e) (w 0x2601480010012 0x89a00fc0cd11fd 0x7c3f785bd0406 0xe600480010052))) (q (q (w 0xe448b8b450901 0x2201cc0090002 0xe44958997049a 0x13c47440558002) (w 0x31d401481d70012 0x138202dc0010072 0x18cc02d83d91712 0xe4495899700aa)) (q (w 0x5e00480170002 0x4014801f0095 0x13c004401f8012 0x7e00b8005003e) (w 0x75c63a803302c1 0x2400b83c3003e 0x245a000c0290002 0x44864009819a))))) (q (q (q (q (w 0x5641fe87e68003 0x1bbc1ce8b851046 0x244200bc34d0e2e 0x5c49d401f819a) (w 0x2104574849d073a 0x44200bc717069a 0x245c44a81970196 0x238c4688b89049a)) (q (w 0xe62848ee28067 0x4297803304a9 0x149c2b382328067 0x1d1c038817b0d92) (w 0xc1c07581130222 0xafc01483a90b8a 0x400982390a12 0x2025c033167a))) (q (q (w 0x12c04b404f821a 0x69444b404b8002 0x69448b4055911e 0x1be000892b00b7) (w 0x261c50b86490d8d 0x1c5c37782bf0752 0x4297803500de 0xd41028228806b)) (q (w 0xcc000852f0096 0x1bfc4b38006806b 0x17143c888c70a12 0x1d402788850302) (w 0x6c01a88d50066 0x328c29340078002 0x142437f8dd7026a 0xd446a80070026)))) (q (q (q (w 0x2212003c0010036 0x2354019804f13e6 0x1c46980010036 0x8140194007806a) (w 0x401a80071196 0x1c0818cae800f 0x135409d40138002 0x1c08180290e6e)) (q (w 0x2372000c0130002 0x2e2444a400794ba 0x93427f88c28027 0x82c10c82228053) (w 0x40400780110052 0x14bc08980eb01fa 0x230a014c0010dde 0x412688e11346))) (q (q (w 0x18c0078e050067 0x21fa01ac02900da 0x24a410582230de2 0x18c0078e05006a) (w 0xa4028807300da 0xa6000801b0a5e 0x23ec3f088b91c79 0x152c644833d1226)) (q (w 0x7640f0891520ca 0x290c65b83970cfa 0x8a446e824b1442 0x1bbc29780291196) (w 0x2b6c23140298002 0x10a4028817b0bea 0x35a408981110b66 0x235c16f870f03f6)))))) (q (q (q (q (q (w 0xa4019824d1186 0xac12688d88067 0x1eb2019c0290066 0x88c1038509159e) (w 0x6c29780330416 0x422409840298052 0x3a3c410851f2126 0x23ec41c88b91c7a)) (q (w 0xcf40a390030fc2 0x9245c481e120ca 0x28845218cb7072e 0x8a446e82bf0496) (w 0x4377852f1196 0x49c43a40298052 0xa41ce800715be 0x1e04c88dd0002))) (q (q (w 0xa6000829b0371 0x542003c007012d 0xce0008dfb1b2a 0x4401982190415) (w 0x350c07580fd001e 0x14bc00086ef0222 0x1da019c007032e 0x8ac82689ad0076)) (q (w 0x26245a7803d1b6a 0x142402180390b3e 0xd60cb810f0002 0x1a5c4248d9510ed) (w 0x74c31c9003109a 0x249404284b503d2 0x65c19d834d02a6 0x168c247800115c2)))) (q (q (q (w 0xe7452940398b66 0x11ac237803905d2 0x3c2d98aad1c0a 0x309403187bd1146) (w 0x40c0878713025e 0x1bbc00381970066 0x1e24041848c8073 0x1b3c65a403b832e)) (q (w 0x150c1218245096a 0x3e84020880b091a 0xec03b800d089a 0x16946d88153029e) (w 0xb8c59c821e801b 0x60c43d403d8002 0x309401e8b3907aa 0x40cb810f00a2))) (q (q (w 0xe400380330206 0xec61b90a28073 0xe7456f887d0296 0x40c3898ab90002) (w 0x341a6833b032e 0x1c4c55c80010676 0x360cb8103021e 0x52c61b90a30101)) (q (w 0x284c00b887d1ece 0x65c08187131572 0xcc01c800d0052 0x200bc001000e) (w 0x186448f403d9672 0xb5428886e7025a 0x200c00787491202 0xd8c0a5805f0076))))) (q (q (q (q (w 0x1b4c1e7803d1ece 0x65c0878ab9073a 0xa43898103006a 0x1bbc0198039001a) (w 0x5c2d2872f0002 0x9540098097000e 0x46a003c8e30a5e 0x3b431f871f0686)) (q (w 0xea464e8307008e 0x2d8a006c001057e 0x24a2009c00100c6 0x44a00bc915049a) (w 0x244a009c1010026 0x11e420c8241049a 0x6c2978017088a 0x433986770cd2))) (q (q (w 0x9341374029800e 0x14bc014803391da 0xa600080070cf6 0x1b40078e05002d) (w 0xcc00086730036 0xd6000867b0a5e 0x5c014828b0065 0x19ec00d852f006a)) (q (w 0x1c00080130ce6 0xa60a1828a802f 0xce00086731249 0x5c019802916c5) (w 0x1c00080130cd2 0x1164002800791c6 0x24944d180008027 0x5e468801b125a)))) (q (q (q (w 0x36d40fd8425021d 0x225a014c5090e1e 0x65429386ff001a 0x36d40fd80291ef2) (w 0x1c3c00d8013000e 0xb7c019c0170a12 0x2e5452b40358bd2 0x159c06a844b16a2)) (q (w 0x8746eb86ff0a4e 0x142400d852f006a 0x67c38c4035802e 0x4c003801b032a) (w 0x15542c686be8073 0x55c39987390d1e 0xb454b84ed02c6 0x3441d2839f0482))) (q (q (w 0xa40758f2312b6 0x14bc4a588f70072 0x1a42f480170026 0xa6000801b006a) (w 0x3403b80a300a9 0x12340878c790b36 0xcc2ea81a3034a 0x40098db503f6)) (q (w 0x5c2848b870e1e 0x14bc00383c302de 0x14bc0b782df0052 0xa601480070786) (w 0xa400b8fdd03f5 0x79200bc09705be 0x2dc4ad80ed16b2 0xea464e894b1806))))))))) (q (q (q (q (q (q (q (q (w 0x452182bf001a 0x1c1e181bb0056 0x3600b801b0026 0x24ac006805b000d) (w 0x174c07990c2801b 0xea449e895b029a 0xafc4968c9d1486 0x2404000813300d2)) (q (w 0x234400d8017001a 0x2d948268112801b 0x38dc6da8b7b1ef2 0x72408187130a12) (w 0x34009801b0bd2 0x40c0038db7122e 0x40098b63001a 0x2432006c23b000f))) (q (q (w 0xafc5aa8013800e 0x1c11b8517001a 0x260403f8b58801b 0xe947ef84d313a2) (w 0x1bbc4ae8abf0b7e 0x327448682bf0002 0xafc28b8001000e 0x1c11b800d0786)) (q (w 0x5c02c892a802f 0x36003800d0786 0x1c37780ab11b5 0x3b7c83940178002) (w 0x83c29b8427092a 0x298c13d81af041a 0x1f9c40b85bb1586 0xe3408f8215063e)))) (q (q (q (w 0x27bc40e82530726 0x3e40348213069a 0x238c00086ef057e 0xa628b800d002e) (w 0x145c00082910365 0x1e3a015c0071192 0xb941618403093e 0x40d88baf10be)) (q (w 0xd343cd802a805b 0x1c01488c91186 0x2a5a014c00d0002 0x42446f80cf0b2e) (w 0x2b740888d430e06 0x444387290b3e 0x11a015c007122e 0xe94015897906ce))) (q (q (w 0xafc07c895d157e 0x4014801710b6 0x4a006c8d1001a 0x2dfc0094017a0be) (w 0x24b428289248053 0x2ec69f85b31216 0xa400b89170346 0x3dc561895d0716)) (q (w 0x1c000800d0026 0x20a42b580a4801b 0x1140da8a11049e 0x5e60287170002) (w 0x15c4288fa90d55 0x44bf8abd008a 0x3600688d08057 0x24ac33689e301a5))))) (q (q (q (q (w 0xce0068019000e 0x64003894b0091 0x3406989170066 0xa42444033800e) (w 0x3406980190066 0x180c35b400d800e 0x7c47c4029882e 0x4a019c019003f)) (q (w 0x13e40054035896e 0xa4443b400b8b3e 0xf14001845904d6 0xe60008013069a) (w 0xf1401c879b10dd 0x4c48b8035069a 0x9ac47940398002 0xd41a6879b0077))) (q (q (w 0xf60008013122e 0x3ec07f8029001d 0xa444778073021e 0x4c001800d0002) (w 0xd3401e879b0326 0x40098917006a 0xb414840298072 0xd3400980030002)) (q (w 0xa401e88908073 0xf3a014c0350072 0xfc18d838b1672 0x2c36b86e513a6) (w 0x287c29389ed001e 0x167c50788ad0842 0xd34000800d1312 0x1c0c1358029006a)))) (q (q (q (w 0x4361891f112a 0x9ac05f400b806a 0x16fc736887a8053 0x312c00b40398026) (w 0x3417e87170b7a 0xa200bc0130dde 0xf648b800b0072 0x2df201fc9330025)) (q (w 0x341da80131a56 0x1b7c2298f4a8083 0x20ec3cb81fd01fe 0x1041ba8ab306ca) (w 0x249438683b50c32 0x5c01f892d11c6 0x16fc0c9800d000e 0x4c01a803d0052))) (q (q (w 0xa613589170016 0xe6005803913b1 0x98201ec00b11c5 0x2f2415b821703b2) (w 0xb419d8c070532 0x5c48f892d0362 0x64c4ec803d006a 0x74001800d0072)) (q (w 0x4c01489170016 0x276200bc8950002 0xcec15140298016 0x116400188df005a) (w 0x1c0c56e402d8026 0x167c0118029005a 0x5c394800d1312 0x2e2a005c8950016)))))) (q (q (q (q (q (w 0x2ebc23f86c50582 0x26c14d81b10422 0xd2c0c68225153e 0x4377800303e2) (w 0x2764009800b003a 0x10343b04017922e 0x364160879d175e 0x59435f880901be)) (q (w 0x1cec14d8485103e 0x63454f857d0142 0x1bbc00181f10696 0x4c48b800b0002) (w 0x77c3294023802e 0x238a00ac42f002a 0x5400940238046 0x408432540158002))) (q (q (w 0xed42c5842113da 0x21ec4968619033e 0x8c00a8925123e 0x5c79f89f3001a) (w 0x2c4140835913f2 0x1b0437781cb0d1a 0x15fc2d081a913ea 0x2c0008035122e)) (q (w 0x1cd401d891e802b 0x2c000803506b2 0xbf42e8802a802f 0x109a011c013001a) (w 0x5a42c381450942 0x32a43f080571722 0x5fc1c783990542 0xbf40178e85079a)))) (q (q (q (w 0x2c1ac8017001a 0x2e01a80130002 0x238c17080231259 0x5400680350016) (w 0x4c0018901002e 0x2c1358b628017 0x40058b1f0002 0x24ac2b68012801b)) (q (w 0x1c00680328027 0x3456580a8802b 0x1edc0098015000e 0x4c0068019002a) (w 0x1224565890c802b 0x4c00a891716ba 0x560068019000e 0x3400c801f0025))) (q (q (w 0x10a45084017800e 0x186438886a30cba 0x19a448288ff1d56 0x4c00a800b0ce6) (w 0x5c00680190002 0x32ac412892c802b 0x29c0c5828101ca 0x1bbc00b80150aee)) (q (w 0x400586770cf6 0x56009800d0032 0x120400c86830911 0x245c009867b000a) (w 0x19cc003800d002a 0x22002c00b0002 0x2424491892b03da 0x6400288fd08d2))))) (q (q (q (q (w 0x1c0058677001a 0x16cc4f240018002 0x1e1cb8784800b 0x3fba004c8851126) (w 0x79c1cb81e30b8a 0x2be2005c5170366 0x26745f0823f13e2 0x63400585fb09d2)) (q (w 0x12e42b38dd70012 0x449589a501aa 0x1ec464b816c8013 0x1dc4284826b038e) (w 0x112c132400b8002 0x24b2006c70f170e 0x84471801b0012 0x2f3c30e89170002))) (q (q (w 0x269406a800d0016 0x428487711256 0x1c4c08180da8013 0x400d80090027) (w 0x242f3892a8013 0x3c2ab8dfe8013 0x1dc464b810b091a 0x71c382800b134a)) (q (w 0x2e00080530002 0x2200acf4f121a 0x18945b040179296 0x2ba42d989e5122a) (w 0x41cb872f1276 0x15640068a1e803f 0x2c3c2848b87001e 0x7c006c0010ee2)))) (q (q (q (w 0x400489a50ace 0x7e00b8015121a 0x273c06e831911c1 0x236c46e867b001a) (w 0x187400b801f0aa6 0x3d3c00080150a2e 0x560008020801b 0x3200bd08f13f9)) (q (w 0x4ac31d400d802a 0x1cbc38284ef013a 0x7e00081c70012 0x7c4928afb13b5) (w 0x9ac0e38b0b05e2 0xbf4000800b121a 0x3482f82548017 0x16cc7b3819a803f))) (q (q (w 0x2f8c29a887b112a 0x273c011c0f715ae 0x95400f89170012 0x238c000800d0016) (w 0x370a005c0010042 0x1c5c4ce8c7d05f6 0x71c55b88d0801b 0x2d7c575401f8002)) (q (w 0x1cbc026820b1316 0x93446540298002 0xae000804d0416 0xac009c0010025) (w 0xa2015c90d0036 0x2401586250026 0x4486801b0a12 0x61c09e40138016))))))) (q (q (q (q (q (q (w 0xb600588d08057 0x6841c88c270e89 0x2fec13f835b07a2 0x7340578b830676) (w 0x154c40c89ed0ac6 0x145c30e8021156e 0x400486e9059a 0x15ac00b402f803e)) (q (w 0x16f48128ae91896 0x1ba438b8eab180a 0x5e00085630676 0x1c345c18263172d) (w 0x20640e68017125a 0x243828021156e 0x245c0178001059a 0x4e009800b005a))) (q (q (w 0x10ec21b856703a1 0x1cbc2b1833b15ba 0x80400980178002 0x7c0048705005a) (w 0x13ea004c0010016 0x7dc118811909e6 0x1ba411288888017 0x3c03582088027)) (q (w 0x28241768246803f 0x2e9c08c880503e6 0x2822016c00100c2 0x1ac3d0811903ea) (w 0x42c016800f003e 0x1449d402d8002 0x640134005872e 0x8447140278012)))) (q (q (q (w 0x9e00080270043 0x2402017c1f30231 0x82019c00918ea 0x417840218002) (w 0x3c15e8b24806b 0x407581010612 0x401882748073 0xf600489008077)) (q (w 0xbca01fc00105ed 0x438040418002 0x11600087068087 0xb32023c0010e09) (w 0x41bf40498002 0x13e0008a4c8097 0x2b22028c0011411 0x45d840538002))) (q (q (w 0x15e0008bca80ab 0x9d202cc0011031 0x444d405b8002 0x18e000862480bf) (w 0x266a034c00118d9 0x417c406d8002 0x1c6000820080df 0x622039c001156d)) (q (w 0x44e740758002 0x1e6000837a80ef 0x71a03ec00107c9 0x465d407f8002) (w 0x21600081c48103 0x10ea043c001015d 0x40df408f8002 0x25e000809e8127))))) (q (q (q (q (w 0x8b204dc0010215 0x4044409d8002 0x27e00085628113 0x98a050c0010f41) (w 0x421b40a38002 0x29e0008106814b 0xa32054c00104bd 0x402640ab8002)) (q (w 0x60008066809b 0x26c294898d003d 0xba033c07f008e 0xd400f805100c2) (w 0x7e03f80470136 0x22d2017c3971079 0x1b14163842d188e 0x76418583051fde))) (q (q (w 0x30cc0178299045e 0xbe1cb86ed0ae2 0x8bc14c907f1d1d 0x32f2028c39703b2) (w 0x3fbc01c86c50b66 0xe5c0178051060a 0x6b403f80470136 0x23cc227801f013a)) (q (w 0x245c02d889500ce 0x9c023807f121a 0xf463a892b0c82 0x1a8400388e2803f) (w 0x9c00f8917121a 0x95401e8c751256 0x312200fc03d18ea 0x208c3df809100f6)))) (q (q (q (w 0x60c34987e50c1a 0x16041a88341181e 0x3214290402f8ade 0x1f8455d8795092e) (w 0x40dc16280370c1a 0x191c4fd830b07fa 0xddc61c86a70d4a 0x12242408717072e)) (q (w 0x78c37980190ce6 0x2eac6538798806f 0xff48258bc70d26 0x24ec4c386a71ee6) (w 0x14bc12a8717072e 0x238c37986410c3a 0xf40f6890d002a 0x7e0138917003e))) (q (q (w 0xbd2013c027122d 0x24ec4c3834106a2 0x6a4020403983de 0xa6c0ed833b042e) (w 0x1061cb803903de 0x13bc016874d0069 0xb6023807f04a2 0x293c041821b10b9)) (q (w 0x12c56f887b0f12 0x5447185a5032e 0x123438a8dae8097 0x11c2d985d50ed2) (w 0x3cc419405186fa 0x14442e801100b7 0xd3c19f829b0fc2 0xe5c4988fe30676)))))) (q (q (q (q (q (w 0x238c1cb804b112a 0x2344404051802a 0x3f8c075834f067e 0x112c2ec853f1262) (w 0x12c44a80510972 0x243412a8397005a 0x54471802703da 0xb600f8925007a)) (q (w 0x20cc02080eb1925 0x217400880a916c6 0x1c5c6e183fd0b66 0x1c3c149802d1256) (w 0x7b412a8397121a 0x5447180190dda 0xf400f8027124a 0x2b0200fc009008e))) (q (q (w 0x1c5c1cb888107fa 0x7e00f88d0804f 0xb607084010a3d 0x3a020c0191221) (w 0x1fc02380590136 0x7c0538051803e 0x19a4005805080cf 0x7c044807f0006)) (q (w 0x2e01e8067121a 0x11c02c89ed00dd 0xf600f87130786 0x2463a824d04ed) (w 0x11e01e8917121a 0x24a2028c03d0479 0x2c00f80710116 0x14400c800904ee)))) (q (q (q (w 0xf44868009008e 0xf4019890c8017 0x245a28276803f 0x7c0f6803d121a) (w 0x84005803d121a 0x2e04c89168013 0x7e0228085007d 0x7c007810500dd)) (q (w 0x1c4c0228049014e 0x3204017805c8067 0xbe38b89ff07a2 0x37e413e82c5004d) (w 0x340468f802f02be 0x2b5c49e883f1856 0x9e37683970e2e 0x36006815f04f9))) (q (q (w 0xd419b8093048d 0xbe050800f00ae 0xd6021871300dd 0xf603680a1001d) (w 0x3612005c0150015 0x52403c40479996 0x13c0ea405195aa 0x1663728cc080af)) (q (w 0x17600484691241 0xa0a033c009123d 0x3b64486406d808a 0x208c349817880e3) (w 0x2c2f48e850b96 0x261c35282211276 0x145c375866b07ce 0x2b7203cc717072e))))) (q (q (q (q (w 0x1b4446407b808a 0x1ec03c8ad71126 0x19c038892b0016 0x1c4495406d8016) (w 0x2324284802880e3 0x2baa014c8c900c6 0xa4024808f012a 0x2c022806d00e2)) (q (w 0x17c0cb803a8053 0x14fc22380aa8077 0x18436981150bfa 0x204007844d0202) (w 0x24c414c833b0142 0xe5c02188950706 0xaa2007c00b0076 0x160c07985b302ea))) (q (q (w 0x2ef4016885d0fd6 0xffc05087e10fba 0x2fe419d834f067e 0x35c1c1893111e6) (w 0xe5c480800f112a 0x2c01d80670dd6 0x2fba007c92b0052 0x4441b885d0d82)) (q (w 0x16c3f040118cee 0x3f8c1a7833f0536 0x240400883971262 0x1c492804b112a) (w 0x3c03383970016 0x1e486892b0052 0xf0c46881030069 0x1e495890d000e)))) (q (q (q (w 0xa147d08f370c25 0x46445800f832e 0x3a1400880271111 0x24ec2d9800f00ce) (w 0x2212008c00b072e 0x24ec2d9800f00fa 0x3e005839d1d0a 0x172c01c82210d7d)) (q (w 0x261c49d8c19098e 0x30ac63e839d13fe 0x42013c0670e2e 0x240459d8895034e) (w 0xa4486800f0016 0x346e1400f800e 0x1c5c6158005001b 0x1bea002c067000e))) (q (q (w 0x24ec01c85b30c82 0x404b83170716 0x21c3898103133a 0x1c00288d10092) (w 0xdc0064005801e 0x1c5c61583c30016 0x23e4033800f000e 0x9a006c029000a)) (q (w 0x140068b5d010e 0x1c014800b0bd2 0xefc01740058042 0x29c3898001012e) (w 0x15c01f4001802a 0x2d1412e40078012 0x95a002c021000a 0x2b7467f400b810a)))))))) (q (q (q (q (q (w 0x64022905f1226 0x1400482411246 0x24491801b00ba 0x3600488cd000a) (w 0x74007c00504a9 0x37c408940119256 0x82c0328069057a 0x162013c005007a)) (q (w 0xa600480690142 0x4413b8c7504a9 0xcec013402d800a 0x82c1ca818707a2) (w 0x16e46df4027800a 0x9c13b85771a02 0x14006866b005a 0x1d64434855c804f))) (q (q (w 0x372c0c381ab0c52 0x9c1378c4d072a 0x19ac105802d0c2a 0x9c2013c005001a) (w 0x140d3802f95ae 0x11456e802e806b 0x1ac791402f800a 0x277c13882851c42)) (q (w 0x9bc01782770082 0x82c0138229006a 0x9e002800d005a 0xbe82f81a7122d) (w 0x9dc03d905f122d 0x9c006866b0006 0x23440168331000a 0x24444f687c8801b)))) (q (q (q (w 0x114019801f009e 0x102013c0050092 0xf0c01380190002 0x156c0374001800a) (w 0x124022801f13da 0xf1c001401f800a 0x400f82770032 0x2400686410786)) (q (w 0x144964001800a 0x24ac01783308007 0x3c4688019003a 0x417c007400d8006) (w 0x1cf43478588804f 0x255c2e785c910aa 0xcec07b83950a6a 0x245c03d80291122))) (q (q (w 0x2e8c0228517004e 0x64007801d1256 0x2344004800d0006 0x3c00e892b15ae) (w 0x3646880030032 0x14494801f0031 0x1ac00580a0803f 0x7e48678e5313da)) (q (w 0x40028049003e 0x54471800d0786 0x2e00282768003 0x245a006c01311ad) (w 0x6ac8334013804e 0xd040c784eb1aca 0x63c5fd8001078a 0x7e00080050416))))) (q (q (q (q (w 0x35940d58f6b185d 0x12e400f81870b7e 0x221445689bd091a 0x82c46286eb044a) (w 0x245c00988cd009a 0x140058011008a 0x7fc03740098012 0x463868045002a)) (q (w 0x14443781930169 0x1140038055051e 0x16fc02340138002 0xa641538013001a) (w 0xcec00a808707aa 0x1140038025013e 0x276400080730092 0x4448b801d1256))) (q (q (w 0x54037800700ea 0x11402789c50626 0x124001870d0016 0x2b42004c0010012) (w 0x1dc2548e6316e6 0x2432006c8f3032e 0x13f447140118036 0x54008801d1256)) (q (w 0x460018009001a 0x294009c60510b1 0x10545448053138a 0x1cc0478007009e) (w 0x11400d80110092 0x2400185e9001a 0x972004c00b0002 0x3c00a88e30056)))) (q (q (w 0x2600489170002 0x3c03b802304b9 0x4a005c8d10002 0x23c0188a89138a) (w 0x28c00b804f000e 0x1c34024804500e6 0x9741e1800b0002 0x24496890104aa)) (w 0x628b8021000a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,213),(1,254),(12,2089172)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2749055 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (w 0x80190005 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h28 h41 h44 h56 h59 h60 h64 h74 h76 h92 h108 h120 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u53 := (R (R Z4154 u56 56) u120 120)
  have u117 := (R (R Z4155 u56 56) u120 120)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3604,(R u1 Z3 1),(R u1 Z3 1)⟩,Z982,Z1727,Z2475⟩,⟨⟨Z288,Z3943,Z288,Z288⟩,(R u21 Z1144 21),(R u37 Z1875 37),Z2683⟩,⟨⟨(R u76 Z547 76),(R (R Z4120 u56 56) u120 120),(R u76 Z547 76),(R u76 Z547 76)⟩,Z1355,Z2055,(R u121 Z2979 121)⟩,⟨(R u15 Z781 15),Z1546,Z2346,Z3294⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3666,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1018,Z1758,Z2548⟩,⟨⟨Z359,Z4022,Z359,Z359⟩,Z1193,(R u37 Z1915 37),(R (R Z2803 u117 117) u120 120)⟩,⟨⟨(R Z643 u5 5),Z4146,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u21 Z1452 21),(R (R Z2143 u44 44) u170 170),(R u57 Z3124 57)⟩,⟨(R u76 Z821 76),Z1566,Z2369,Z3351⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3769,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1060 85),Z1797,Z2594⟩,⟨⟨Z406,Z4049,Z406,Z406⟩,(R u57 Z1242 57),(R u37 Z1969 37),(R u57 Z2923 57)⟩,⟨Z690,Z1504,(R Z2219 u108 108),(R (R Z3182 u64 64) u190 190)⟩,⟨Z921,(R Z1605 u79 79),Z2390,Z3449⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3871,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u85 Z1107 85),(R (R Z1839 u44 44) u164 164),Z2643⟩,⟨⟨Z477,Z4072,Z477,Z477⟩,Z1296,Z2009,(R u121 Z2942 121)⟩,⟨(R u15 Z733 15),Z1525,(R u101 Z2320 101),Z3227⟩,⟨Z944,Z1642,Z2425,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3635,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z988 u81 81),(R Z1734 u33 33),(R Z2483 u108 108)⟩,⟨⟨(R Z297 u69 69),Z3949,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u85 Z1158 85),(R u101 Z1891 101),(R (R Z2698 u120 120) u124 124)⟩,⟨⟨(R Z564 u79 79),Z4125,(R Z564 u79 79),(R Z564 u79 79)⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u121 Z2093 121),(R u121 Z3036 121)⟩,⟨Z791,Z1551,Z2351,(R (R Z3312 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3690,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1027,Z1765,(R Z2562 u178 178)⟩,⟨⟨Z372,Z4027,Z372,Z372⟩,(R Z1205 u56 56),(R u101 Z1935 101),(R (R Z2827 u53 53) u56 56)⟩,⟨⟨(R (R Z666 u69 69) u79 79),Z4153,(R (R Z666 u69 69) u79 79),(R (R Z666 u69 69) u79 79)⟩,(R u21 Z1461 21),(R (R Z2167 u74 74) u108 108),(R u121 Z3138 121)⟩,⟨Z883,(R u15 Z1572 15),Z2373,Z3359⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3811,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1076,Z1801,Z2607⟩,⟨⟨(R u1 Z417 1),Z4055,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u57 Z1254 57),(R u37 Z1973 37),(R u121 Z2930 121)⟩,⟨Z713,Z1511,Z2276,Z3197⟩,⟨Z925,Z1614,(R u15 Z2395 15),Z3489⟩⟩,⟨⟨⟨Z180,Z3901,Z180,Z180⟩,(R u85 Z1111 85),Z1845,Z2647⟩,⟨⟨(R Z481 u12 12),Z4103,(R Z481 u12 12),(R Z481 u12 12)⟩,(R (R Z1311 u28 28) u154 154),Z2022,(R u60 (R u57 Z2947 57) 60)⟩,⟨(R u15 Z740 15),Z1532,Z2330,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z956,Z1652,Z2435,Z3545⟩⟩⟩,⟨⟨⟨⟨Z35,Z3642,Z35,Z35⟩,Z993,Z1750,(R Z2487 u108 108)⟩,⟨⟨(R u15 Z309 15),Z3953,(R u15 Z309 15),(R u15 Z309 15)⟩,(R u85 Z1168 85),(R u37 Z1906 37),Z2771⟩,⟨⟨(R (R (R u76 (R Z614 u74 74) 76) u92 92) u108 108),Z4132,(R (R (R u76 (R Z614 u74 74) 76) u92 92) u108 108),(R (R (R u76 (R Z614 u74 74) 76) u92 92) u108 108)⟩,(R Z1388 u92 92),(R u121 Z2106 121),(R u121 Z3040 121)⟩,⟨(R Z803 u12 12),Z1557,Z2358,Z3318⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3743,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1037 u92 92),Z1774,Z2579⟩,⟨⟨(R Z377 u136 136),Z4034,(R Z377 u136 136),(R Z377 u136 136)⟩,Z1216,(R u101 Z1939 101),Z2850⟩,⟨Z677,(R u85 Z1475 85),Z2188,Z3166⟩,⟨Z898,Z1583,Z2379,Z3390⟩⟩,⟨⟨⟨Z141,Z3821,Z141,Z141⟩,(R u21 Z1081 21),Z1811,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R u65 Z446 65),(R (R Z4061 u56 56) u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u121 Z1271 121),(R u101 Z1987 101),(R u121 Z2934 121)⟩,⟨(R Z722 u74 74),Z1515,(R u37 Z2290 37),Z3204⟩,⟨Z929,(R (R (R Z1629 u28 28) u64 64) u160 160),(R u15 Z2401 15),Z3496⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3907,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u21 Z1130 21),Z1857,(R u60 Z2655 60)⟩,⟨⟨Z528,Z4107,Z528,Z528⟩,(R (R Z1335 u74 74) u92 92),(R Z2034 u56 56),(R u57 Z2951 57)⟩,⟨(R u15 Z744 15),Z1538,Z2336,Z3257⟩,⟨Z967,Z1656,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3557⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3651,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1012 u148 148),Z1754,(R u121 Z2516 121)⟩,⟨⟨Z336,Z3960,Z336,Z336⟩,Z1182,(R u37 Z1911 37),Z2796⟩,⟨⟨(R u15 Z619 15),Z4139,(R u15 Z619 15),(R u15 Z619 15)⟩,(R Z1392 u92 92),Z2135,(R u57 Z3111 57)⟩,⟨Z817,(R u15 Z1561 15),Z2365,Z3323⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3749,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1044 21),(R Z1787 u33 33),Z2590⟩,⟨⟨Z402,Z4042,Z402,Z402⟩,Z1225,Z1958,(R (R Z2855 u117 117) u120 120)⟩,⟨Z684,Z1496,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3178⟩,⟨Z903,Z1592,(R u15 Z2386 15),Z3418⟩⟩,⟨⟨⟨Z160,Z3854,Z160,Z160⟩,(R u85 Z1103 85),Z1818,Z2630⟩,⟨⟨Z465,Z4068,Z465,Z465⟩,(R Z1282 u81 81),(R u101 Z1997 101),(R u121 Z2938 121)⟩,⟨(R u15 Z728 15),Z1519,(R u101 Z2310 101),Z3208⟩,⟨Z936,Z1635,Z2413,Z3505⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3911,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u21 Z1140 21),(R Z1868 u108 108),Z2663⟩,⟨⟨Z532,Z4114,Z532,Z532⟩,(R Z1339 u74 74),Z2046,(R u57 Z2955 57)⟩,⟨(R (R u15 Z749 15) u143 143),Z1542,Z2342,Z3261⟩,⟨Z971,Z1723,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3599⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3609,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z983 u81 81),Z1728,Z2476⟩,⟨⟨Z291,Z3944,Z291,Z291⟩,(R Z1154 u151 151),(R u37 Z1879 37),Z2689⟩,⟨⟨(R u76 Z548 76),Z4122,(R u76 Z548 76),(R u76 Z548 76)⟩,Z1358,(R Z2058 u120 120),(R u121 Z2980 121)⟩,⟨(R u15 Z785 15),Z1547,Z2347,Z3300⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3668,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1019,(R Z1760 u97 97),Z2551⟩,⟨⟨Z363,Z4024,Z363,Z363⟩,Z1194,(R u101 Z1932 101),Z2806⟩,⟨⟨Z650,Z4147,Z650,Z650⟩,(R u21 Z1455 21),(R Z2164 u108 108),(R Z3129 u53 53)⟩,⟨(R u76 Z822 76),(R u15 Z1569 15),Z2370,Z3352⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3773,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1062 85),Z1798,Z2600⟩,⟨⟨(R u1 Z408 1),Z4050,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u57 Z1245 57),(R u37 Z1970 37),(R u57 Z2925 57)⟩,⟨Z691,Z1506,(R Z2220 u108 108),(R Z3183 u190 190)⟩,⟨Z922,Z1606,(R u15 Z2391 15),Z3471⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3872,(R u76 Z176 76),(R u76 Z176 76)⟩,(R u85 Z1108 85),(R (R Z1842 u44 44) u164 164),Z2644⟩,⟨⟨Z478,(R (R Z4075 u56 56) u120 120),Z478,Z478⟩,Z1305,Z2011,(R u121 Z2943 121)⟩,⟨(R u15 Z734 15),Z1527,(R u101 Z2322 101),Z3231⟩,⟨Z945,Z1646,(R Z2430 u79 79),Z3522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3637,(R u65 Z21 65),(R u65 Z21 65)⟩,Z989,(R Z1735 u33 33),(R Z2484 u108 108)⟩,⟨⟨(R Z298 u69 69),Z3950,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1159 85),(R u101 Z1895 101),(R (R Z2699 u120 120) u124 124)⟩,⟨⟨(R u76 Z596 76),Z4126,(R u76 Z596 76),(R u76 Z596 76)⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u121 Z2096 121),(R u121 Z3037 121)⟩,⟨Z792,Z1553,Z2353,(R (R Z3315 u120 120) u124 124)⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3694,(R Z87 u74 74),(R Z87 u74 74)⟩,Z1028,Z1770,(R Z2563 u178 178)⟩,⟨⟨Z373,(R (R Z4030 u56 56) u120 120),Z373,Z373⟩,(R Z1206 u56 56),(R u101 Z1936 101),(R (R Z2829 u53 53) u56 56)⟩,⟨⟨(R (R Z668 u69 69) u79 79),(R (R Z4163 u56 56) u120 120),(R (R Z668 u69 69) u79 79),(R (R Z668 u69 69) u79 79)⟩,(R u21 Z1462 21),(R Z2168 u74 74),(R u121 Z3143 121)⟩,⟨Z894,(R u15 Z1573 15),Z2374,Z3375⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3816,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1077 21),Z1808,Z2610⟩,⟨⟨(R u1 Z420 1),Z4056,(R u1 Z420 1),(R u1 Z420 1)⟩,(R Z1256 u17 17),(R Z1983 u167 167),(R u121 Z2931 121)⟩,⟨(R Z718 u74 74),Z1512,(R u37 Z2278 37),Z3198⟩,⟨Z926,Z1620,(R u15 Z2398 15),Z3491⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3902,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u85 Z1112 85),Z1848,(R u60 Z2649 60)⟩,⟨⟨Z512,Z4104,Z512,Z512⟩,(R (R Z1312 u28 28) u154 154),Z2026,(R u60 (R u57 Z2948 57) 60)⟩,⟨(R u15 Z741 15),Z1533,Z2332,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R Z957 u17 17),(R Z1653 u92 92),Z2437,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3644,(R u1 Z37 1),(R u1 Z37 1)⟩,Z995,Z1751,Z2488⟩,⟨⟨(R u15 Z317 15),Z3954,(R u15 Z317 15),(R u15 Z317 15)⟩,(R u85 Z1169 85),(R u37 Z1907 37),(R (R Z2774 u53 53) u56 56)⟩,⟨⟨(R (R (R u76 (R Z615 u74 74) 76) u92 92) u108 108),Z4133,(R (R (R u76 (R Z615 u74 74) 76) u92 92) u108 108),(R (R (R u76 (R Z615 u74 74) 76) u92 92) u108 108)⟩,(R Z1389 u92 92),(R u121 Z2109 121),(R u121 Z3041 121)⟩,⟨(R u76 Z814 76),Z1558,Z2359,Z3319⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3745,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1039 u92 92),Z1775,Z2586⟩,⟨⟨(R Z379 u136 136),Z4035,(R Z379 u136 136),(R Z379 u136 136)⟩,Z1219,(R u101 Z1940 101),Z2851⟩,⟨Z678,(R u85 Z1481 85),(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),Z3167⟩,⟨Z899,Z1584,Z2382,Z3412⟩⟩,⟨⟨⟨Z147,Z3823,Z147,Z147⟩,(R u21 Z1083 21),(R Z1813 u97 97),(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R u65 Z447 65),Z4063,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u121 Z1274 121),(R u101 Z1988 101),(R u121 Z2935 121)⟩,⟨(R Z723 u74 74),Z1516,(R u37 Z2296 37),Z3205⟩,⟨(R Z930 u81 81),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u15 Z2402 15),Z3498⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3908,(R u76 Z185 76),(R u76 Z185 76)⟩,(R u21 Z1131 21),(R Z1865 u108 108),(R u60 Z2656 60)⟩,⟨⟨(R u15 Z529 15),(R (R Z4110 u56 56) u120 120),(R u15 Z529 15),(R u15 Z529 15)⟩,(R Z1336 u92 92),(R Z2035 u56 56),(R u57 Z2952 57)⟩,⟨(R (R u15 Z745 15) u143 143),Z1539,Z2339,Z3258⟩,⟨Z968,(R Z1657 u92 92),(R (R Z2457 u44 44) u176 176),Z3560⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3661,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z1013 u28 28) u148 148),Z1755,(R (R (R Z2537 u81 81) u97 97) u117 117)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4017,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1187,(R u37 Z1912 37),Z2797⟩,⟨⟨(R u15 Z621 15),Z4140,(R u15 Z621 15),(R u15 Z621 15)⟩,Z1393,(R (R (R Z2138 u41 41) u44 44) u170 170),(R u57 Z3112 57)⟩,⟨Z818,Z1562,Z2366,Z3325⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3756,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1046 21),(R Z1788 u33 33),Z2591⟩,⟨⟨Z403,Z4043,Z403,Z403⟩,(R Z1231 u120 120),(R u37 Z1959 37),(R (R Z2856 u117 117) u120 120)⟩,⟨Z687,Z1500,Z2214,(R (R Z3179 u64 64) u190 190)⟩,⟨(R Z906 u17 17),Z1597,Z2387,Z3420⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3866,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u85 Z1104 85),Z1819,Z2639⟩,⟨⟨Z466,Z4069,Z466,Z466⟩,Z1288,(R u101 Z1998 101),(R u121 Z2939 121)⟩,⟨(R u15 Z729 15),Z1520,(R u101 Z2311 101),Z3209⟩,⟨Z941,Z1636,Z2414,Z3506⟩⟩,⟨⟨⟨Z284,(R (R Z3914 u56 56) u120 120),Z284,Z284⟩,(R u21 Z1141 21),(R Z1869 u108 108),(R u60 Z2667 60)⟩,⟨⟨(R u76 Z541 76),Z4115,(R u76 Z541 76),(R u76 Z541 76)⟩,(R (R Z1340 u74 74) u92 92),Z2048,(R u57 Z2956 57)⟩,⟨Z777,Z1543,Z2343,Z3262⟩,⟨Z972,Z1724,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3601⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3613,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z985 u81 81),Z1729,Z2477⟩,⟨⟨Z293,Z3945,Z293,Z293⟩,(R u85 Z1156 85),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R Z2694 u120 120) u124 124)⟩,⟨⟨Z554,Z4123,Z554,Z554⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),(R Z2060 u120 120),(R u121 Z2981 121)⟩,⟨(R u15 Z786 15),Z1548,Z2348,Z3306⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3670,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1021,(R Z1761 u97 97),Z2553⟩,⟨⟨Z364,Z4025,Z364,Z364⟩,Z1196,(R u101 Z1933 101),Z2823⟩,⟨⟨Z651,(R (R Z4150 u56 56) u120 120),Z651,Z651⟩,(R u21 Z1456 21),(R (R Z2165 u74 74) u108 108),(R u121 Z3132 121)⟩,⟨Z823,(R u15 Z1570 15),Z2371,Z3353⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3774,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1066 85),Z1799,Z2604⟩,⟨⟨(R u1 Z411 1),Z4053,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u57 Z1248 57),(R u37 Z1971 37),(R u57 Z2927 57)⟩,⟨(R Z695 u142 142),Z1507,(R Z2221 u108 108),(R (R Z3184 u64 64) u190 190)⟩,⟨Z923,Z1608,(R u15 Z2392 15),Z3475⟩⟩,⟨⟨⟨Z177,Z3896,Z177,Z177⟩,(R u85 Z1109 85),(R (R Z1843 u44 44) u164 164),Z2645⟩,⟨⟨Z479,Z4077,Z479,Z479⟩,(R (R Z1309 u28 28) u154 154),Z2016,(R u121 Z2944 121)⟩,⟨(R u15 Z735 15),Z1529,Z2325,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z946,Z1647,(R Z2432 u79 79),Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3639,(R u65 Z25 65),(R u65 Z25 65)⟩,Z990,(R Z1737 u33 33),Z2485⟩,⟨⟨Z300,Z3951,Z300,Z300⟩,(R u85 Z1166 85),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2753⟩,⟨⟨(R (R u76 (R Z612 u74 74) 76) u92 92),(R (R Z4129 u56 56) u120 120),(R (R u76 (R Z612 u74 74) 76) u92 92),(R (R u76 (R Z612 u74 74) 76) u92 92)⟩,Z1381,(R u121 Z2100 121),(R u121 Z3038 121)⟩,⟨Z793,Z1554,Z2354,(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨⟨Z88,Z3696,Z88,Z88⟩,Z1031,Z1771,(R Z2565 u178 178)⟩,⟨⟨(R Z375 u136 136),Z4032,(R Z375 u136 136),(R Z375 u136 136)⟩,Z1213,(R u101 Z1937 101),(R (R Z2830 u53 53) u56 56)⟩,⟨⟨(R (R Z670 u69 69) u79 79),(R (R Z4164 u56 56) u120 120),(R (R Z670 u69 69) u79 79),(R (R Z670 u69 69) u79 79)⟩,(R u21 Z1467 21),(R (R Z2169 u74 74) u108 108),(R u121 Z3144 121)⟩,⟨Z896,Z1575,Z2375,Z3385⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3817,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1078 21),Z1809,Z2613⟩,⟨⟨(R (R Z429 u41 41) u137 137),Z4057,(R (R Z429 u41 41) u137 137),(R (R Z429 u41 41) u137 137)⟩,(R u121 Z1265 121),(R u101 Z1985 101),(R u121 Z2932 121)⟩,⟨(R Z719 u74 74),Z1513,(R u37 Z2284 37),Z3199⟩,⟨Z927,(R (R Z1627 u28 28) u160 160),Z2399,Z3493⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3903,(R u76 Z182 76),(R u76 Z182 76)⟩,Z1128,Z1851,Z2650⟩,⟨⟨(R u15 Z524 15),Z4105,(R u15 Z524 15),(R u15 Z524 15)⟩,(R (R Z1314 u28 28) u154 154),Z2029,(R u60 (R u57 Z2949 57) 60)⟩,⟨(R u15 Z742 15),Z1536,Z2333,Z3246⟩,⟨(R Z959 u17 17),(R Z1654 u92 92),Z2439,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3645,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1001,Z1752,(R u57 Z2490 57)⟩,⟨⟨(R Z323 u5 5),(R (R Z3957 u56 56) u120 120),(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1170 85),(R u37 Z1908 37),(R (R Z2776 u53 53) u56 56)⟩,⟨⟨(R (R (R u76 Z616 76) u92 92) u108 108),Z4134,(R (R (R u76 Z616 76) u92 92) u108 108),(R (R (R u76 Z616 76) u92 92) u108 108)⟩,(R Z1390 u92 92),(R Z2112 u97 97),Z3105⟩,⟨(R u76 Z815 76),(R u15 Z1559 15),Z2361,Z3321⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3746,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1040 u92 92),Z1782,Z2588⟩,⟨⟨Z400,Z4038,Z400,Z400⟩,Z1220,(R u101 Z1941 101),Z2852⟩,⟨Z681,(R u85 Z1482 85),(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),Z3168⟩,⟨Z900,Z1586,Z2383,Z3415⟩⟩,⟨⟨⟨Z151,Z3824,Z151,Z151⟩,(R u21 Z1085 21),(R Z1814 u97 97),(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R u65 Z450 65),Z4064,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u121 Z1277 121),(R u101 Z1995 101),(R u121 Z2936 121)⟩,⟨(R u15 Z725 15),Z1517,(R (R Z2299 u41 41) u173 173),Z3206⟩,⟨(R Z932 u81 81),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2409,Z3500⟩⟩,⟨⟨⟨(R u76 Z187 76),Z3909,(R u76 Z187 76),(R u76 Z187 76)⟩,(R u21 Z1132 21),(R Z1866 u108 108),(R u60 Z2661 60)⟩,⟨⟨(R u15 Z530 15),Z4112,(R u15 Z530 15),(R u15 Z530 15)⟩,(R (R Z1337 u74 74) u92 92),Z2042,(R u57 Z2953 57)⟩,⟨(R (R u15 Z747 15) u143 143),Z1540,Z2340,Z3259⟩,⟨Z969,(R Z1658 u92 92),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3561⟩⟩⟩,⟨⟨⟨⟨(R Z61 u130 130),Z3663,(R Z61 u130 130),(R Z61 u130 130)⟩,(R (R Z1014 u28 28) u148 148),Z1756,Z2541⟩,⟨⟨Z353,Z4018,Z353,Z353⟩,Z1188,(R u37 Z1913 37),Z2799⟩,⟨⟨(R u15 Z622 15),Z4141,(R u15 Z622 15),(R u15 Z622 15)⟩,Z1447,(R (R (R Z2140 u41 41) u44 44) u170 170),(R u57 Z3117 57)⟩,⟨Z819,(R u15 Z1563 15),Z2367,Z3327⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3765,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1050 21),(R Z1791 u33 33),Z2592⟩,⟨⟨Z404,(R (R Z4046 u56 56) u120 120),Z404,Z404⟩,Z1235,(R u37 Z1960 37),(R u57 Z2915 57)⟩,⟨Z688,Z1501,(R Z2217 u108 108),(R (R Z3180 u64 64) u190 190)⟩,⟨(R Z908 u17 17),(R Z1600 u79 79),Z2388,Z3445⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3868,(R Z163 u12 12),(R Z163 u12 12)⟩,(R u85 Z1105 85),Z1822,Z2641⟩,⟨⟨Z469,Z4070,Z469,Z469⟩,Z1293,(R u101 Z1999 101),(R u121 Z2940 121)⟩,⟨(R u15 Z730 15),Z1521,(R u101 Z2316 101),Z3210⟩,⟨Z942,Z1640,Z2416,Z3517⟩⟩,⟨⟨⟨Z285,Z3916,Z285,Z285⟩,(R u21 Z1142 21),(R Z1870 u108 108),Z2676⟩,⟨⟨(R u76 Z542 76),Z4116,(R u76 Z542 76),(R u76 Z542 76)⟩,Z1341,Z2050,(R u121 Z2977 121)⟩,⟨(R u15 Z779 15),Z1544,Z2344,Z3263⟩,⟨Z980,Z1725,Z2465,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3632,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R Z986 u81 81),Z1732,(R Z2482 u108 108)⟩,⟨⟨(R Z296 u69 69),Z3946,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1157 85),(R u101 Z1889 101),(R (R Z2695 u120 120) u124 124)⟩,⟨⟨Z558,Z4124,Z558,Z558⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),(R Z2061 u120 120),(R u121 Z2982 121)⟩,⟨(R u15 Z787 15),Z1550,Z2349,(R (R Z3311 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3689,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1025,(R Z1763 u97 97),Z2560⟩,⟨⟨Z370,Z4026,Z370,Z370⟩,Z1199,(R u101 Z1934 101),Z2824⟩,⟨⟨(R (R Z665 u69 69) u79 79),Z4152,(R (R Z665 u69 69) u79 79),(R (R Z665 u69 69) u79 79)⟩,(R u21 Z1458 21),(R (R Z2166 u74 74) u108 108),(R u121 Z3137 121)⟩,⟨(R Z827 u79 79),Z1571,Z2372,Z3357⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3810,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z1800,Z2606⟩,⟨⟨(R u1 Z414 1),Z4054,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u57 Z1251 57),(R u37 Z1972 37),(R (R (R u57 (R Z2929 u41 41) 57) u59 59) u185 185)⟩,⟨Z700,Z1510,Z2222,Z3188⟩,⟨Z924,Z1609,Z2394,Z3488⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3900,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u85 Z1110 85),(R (R Z1844 u44 44) u164 164),Z2646⟩,⟨⟨(R Z480 u12 12),Z4078,(R Z480 u12 12),(R Z480 u12 12)⟩,(R (R Z1310 u28 28) u154 154),Z2020,(R u121 Z2945 121)⟩,⟨(R u15 Z736 15),Z1530,Z2329,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z954,Z1648,(R Z2434 u79 79),Z3525⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3641,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z992,Z1749,(R Z2486 u108 108)⟩,⟨⟨(R u15 Z308 15),Z3952,(R u15 Z308 15),(R u15 Z308 15)⟩,(R u85 Z1167 85),Z1905,Z2770⟩,⟨⟨(R (R u76 (R Z613 u74 74) 76) u108 108),Z4131,(R (R u76 (R Z613 u74 74) 76) u108 108),(R (R u76 (R Z613 u74 74) 76) u108 108)⟩,Z1384,(R u121 Z2102 121),(R u121 Z3039 121)⟩,⟨Z797,(R u15 Z1556 15),Z2356,Z3317⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3742,(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z1036 u92 92),Z1773,(R Z2567 u178 178)⟩,⟨⟨(R Z376 u136 136),Z4033,(R Z376 u136 136),(R Z376 u136 136)⟩,Z1214,(R u101 Z1938 101),Z2849⟩,⟨⟨Z671,Z4167,Z671,Z671⟩,(R Z1470 u157 157),Z2170,Z3158⟩,⟨Z897,Z1580,Z2377,Z3388⟩⟩,⟨⟨⟨Z139,Z3820,Z139,Z139⟩,(R u21 Z1080 21),Z1810,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R u65 Z443 65),Z4058,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u121 Z1268 121),(R u101 Z1986 101),(R u121 Z2933 121)⟩,⟨(R Z720 u74 74),Z1514,(R u37 Z2285 37),Z3200⟩,⟨Z928,(R (R (R Z1628 u28 28) u64 64) u160 160),(R u15 Z2400 15),Z3495⟩⟩,⟨⟨⟨Z183,Z3906,Z183,Z183⟩,Z1129,Z1854,Z2651⟩,⟨⟨(R u15 Z525 15),Z4106,(R u15 Z525 15),(R u15 Z525 15)⟩,Z1332,(R Z2032 u56 56),(R u60 (R u57 Z2950 57) 60)⟩,⟨(R u15 Z743 15),Z1537,Z2335,Z3247⟩,⟨(R Z962 u17 17),(R Z1655 u92 92),Z2450,Z3551⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3649,(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R Z1011 u28 28) u148 148),Z1753,(R (R (R Z2511 u17 17) u33 33) u53 53)⟩,⟨⟨Z333,Z3959,Z333,Z333⟩,(R u85 Z1171 85),(R u37 Z1910 37),(R (R Z2777 u53 53) u56 56)⟩,⟨⟨(R (R (R u76 (R Z617 u74 74) 76) u92 92) u108 108),(R (R Z4137 u56 56) u120 120),(R (R (R u76 (R Z617 u74 74) 76) u92 92) u108 108),(R (R (R u76 (R Z617 u74 74) 76) u92 92) u108 108)⟩,(R Z1391 u92 92),Z2117,(R u57 Z3106 57)⟩,⟨(R u76 Z816 76),Z1560,Z2362,Z3322⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3747,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1041 u92 92),Z1785,Z2589⟩,⟨⟨Z401,Z4041,Z401,Z401⟩,Z1222,Z1957,(R (R Z2853 u117 117) u120 120)⟩,⟨Z683,(R u85 Z1487 85),(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171),Z3175⟩,⟨Z901,Z1588,Z2385,Z3417⟩⟩,⟨⟨⟨Z157,Z3825,Z157,Z157⟩,(R Z1102 u150 150),(R Z1817 u97 97),Z2626⟩,⟨⟨(R Z455 u74 74),Z4067,(R Z455 u74 74),(R Z455 u74 74)⟩,(R u121 Z1280 121),(R u101 Z1996 101),(R u121 Z2937 121)⟩,⟨(R u15 Z727 15),Z1518,(R u101 Z2304 101),Z3207⟩,⟨(R Z934 u81 81),Z1634,Z2411,Z3501⟩⟩,⟨⟨⟨Z190,Z3910,Z190,Z190⟩,(R u21 Z1133 21),Z1867,(R u60 Z2662 60)⟩,⟨⟨(R u15 Z531 15),Z4113,(R u15 Z531 15),(R u15 Z531 15)⟩,(R (R Z1338 u74 74) u92 92),Z2044,(R u57 Z2954 57)⟩,⟨(R (R u15 Z748 15) u143 143),Z1541,Z2341,Z3260⟩,⟨Z970,Z1712,(R (R Z2459 u64 64) u176 176),Z3598⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3665,(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R Z1015 u28 28) u148 148),Z1757,Z2547⟩,⟨⟨Z354,Z4019,Z354,Z354⟩,Z1190,(R u37 Z1914 37),(R (R Z2802 u117 117) u120 120)⟩,⟨⟨(R u15 Z634 15),(R (R Z4144 u56 56) u120 120),(R u15 Z634 15),(R u15 Z634 15)⟩,(R u21 Z1449 21),(R (R (R Z2141 u41 41) u44 44) u170 170),(R u57 Z3118 57)⟩,⟨(R u76 Z820 76),(R u15 Z1565 15),Z2368,Z3328⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3767,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z1796,Z2593⟩,⟨⟨Z405,Z4048,Z405,Z405⟩,(R u57 Z1239 57),(R u37 Z1961 37),(R u57 Z2918 57)⟩,⟨Z689,Z1503,(R Z2218 u108 108),(R (R Z3181 u64 64) u190 190)⟩,⟨Z920,(R Z1603 u79 79),(R u15 Z2389 15),Z3447⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3870,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u85 Z1106 85),Z1825,Z2642⟩,⟨⟨Z476,Z4071,Z476,Z476⟩,Z1294,(R u101 Z2000 101),(R u121 Z2941 121)⟩,⟨(R u15 Z731 15),Z1524,(R u101 Z2317 101),Z3211⟩,⟨Z943,Z1641,Z2420,Z3519⟩⟩,⟨⟨⟨Z287,Z3917,Z287,Z287⟩,(R u21 Z1143 21),(R u37 Z1873 37),Z2677⟩,⟨⟨(R u76 Z546 76),Z4117,(R u76 Z546 76),(R u76 Z546 76)⟩,Z1353,Z2052,(R u121 Z2978 121)⟩,⟨(R u15 Z780 15),Z1545,Z2345,Z3293⟩,⟨Z981,Z1726,Z2471,Z3603⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
