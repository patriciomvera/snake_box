import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1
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
private def s2746011 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1597603) (lf 57349) (lf 57349)) (lf 99517413499013) (lf 12175328519692063703106) (lf 13503516619794991923246)) (node (node (lf 1155085) (lf 1597542) (lf 1155085) (lf 1155085)) (lf 4228243495) (lf 1728595) (lf 139104127525053)) (node (lf 46732801122309) (lf 100617327796375) (lf 16846151899) (lf 3326245)) (node (lf 6936696433977169445004) (lf 12819292335) (lf 14967070935) (lf 3162463))) (node (node (node (lf 1335443) (lf 16912769148) (lf 1335443) (lf 1335443)) (lf 95668720124038) (lf 6241755205) (lf 811059)) (node (node (lf 13892722831) (lf 139652204838996) (lf 13892722831) (lf 13892722831)) (lf 3288719377) (lf 51132995510293) (lf 9445881521099734106334)) (node (lf 5838659591) (lf 8254906427) (lf 68725987057693) (lf 3326257)) (node (lf 14966841499) (lf 565315) (lf 8302034753247350751392) (lf 3244399))) (node (node (node (lf 11074117765) (lf 100067638165556) (lf 11074117765) (lf 11074117765)) (lf 876603) (lf 5302181903) (lf 16980549845)) (node (node (lf 7674638247921714299016) (lf 1925220) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12282405043) (lf 52232641372183) (lf 3260675)) (node (lf 17593662603272) (lf 4094074925) (lf 123709890928797) (lf 3195205)) (node (lf 53328528777233) (lf 117111747289221) (lf 59380406452260) (lf 117657408552976))) (node (node (node (lf 10134610055) (lf 123157516910646) (lf 10134610055) (lf 10134610055)) (lf 7315234853) (lf 15101206735) (lf 17114816699)) (node (lf 14161191059) (lf 101716973625493) (lf 14564384981) (lf 3178773)) (node (lf 14698373275) (lf 139100905971869) (lf 69825364451415) (lf 3178833)) (node (lf 1368227) (lf 1777863) (lf 1941739) (lf 123155772080156)))) (node (node (node (node (lf 155655) (lf 14362632278) (lf 155655) (lf 155655)) (lf 30239724216359) (lf 1925325) (lf 140203773255855)) (node (node (lf 112709673787525) (lf 1925315) (lf 112709673787525) (lf 112709673787525)) (lf 11879702695) (lf 6107619411) (lf 9445872513899808129212)) (node (lf 117110136283283) (lf 9076653869361651925142) (lf 1810525) (lf 3260711)) (node (lf 8117414155484147122316) (lf 1144019321196298414) (lf 17114587351) (lf 3293535))) (node (node (node (lf 872488965) (lf 12214255656) (lf 872488965) (lf 872488965)) (lf 26940786647049) (lf 14832771277) (lf 2056437)) (node (node (lf 44533509398537) (lf 14362173526) (lf 44533509398537) (lf 44533509398537)) (lf 11215841098488869093392) (lf 50583239688212) (lf 9445881518900173848766)) (node (lf 10256777044238822162438) (lf 12685107355) (lf 68725718491165) (lf 3277107)) (node (lf 14966841487) (lf 1614019) (lf 9445746396616225063072) (lf 3252619))) (node (node (node (lf 13221798021) (lf 117659824472116) (lf 13221798021) (lf 13221798021)) (lf 1532077) (lf 14027448519) (lf 17114783927)) (node (node (lf 1204243) (lf 1925222) (lf 1204243) (lf 1204243)) (lf 12282388627) (lf 51682885550102) (lf 3350935)) (node (lf 2147647496) (lf 8389107757) (lf 139103053717709) (lf 3342661)) (node (lf 794657) (lf 56630151012359) (lf 61029808136231) (lf 15771762704))) (node (node (node (lf 13356032135) (lf 15772074038) (lf 13356032135) (lf 13356032135)) (lf 12685025453) (lf 123709085573265) (lf 68727732019293)) (node (lf 1220629) (lf 9002839869819446395028) (lf 1794139) (lf 3227927)) (node (lf 51131384569877) (lf 1564735) (lf 12913288357932668993614) (lf 3293521)) (node (lf 29140078370853) (lf 1777873) (lf 1941613) (lf 15771861020)))) (node (node (node (node (lf 548883) (lf 1335396) (lf 548883) (lf 548883)) (lf 56627600613383) (lf 1794243) (lf 1941681)) (node (node (lf 112710479093893) (lf 17047249022) (lf 112710479093893) (lf 112710479093893)) (lf 12819226791) (lf 14698586323) (lf 69827243663455)) (node (lf 117110136283269) (lf 1515702) (lf 68725718605909) (lf 3195179)) (node (lf 12819112087) (lf 4094042145) (lf 53332690051153) (lf 3342691))) (node (node (node (lf 1409392645) (lf 14362001448) (lf 1409392645) (lf 1409392645)) (lf 26391030824968) (lf 14832738445) (lf 2056439)) (node (node (lf 2951695242168969052168) (lf 15033204832) (lf 2951695242168969052168) (lf 2951695242168969052168)) (lf 1466419) (lf 9003002018649834406084) (lf 17249067233)) (node (lf 12282159239) (lf 16845889723) (lf 123709890978005) (lf 3277117)) (node (lf 999903581619568782) (lf 1613893) (lf 59930162520133) (lf 9663963152))) (node (node (node (lf 4764803079) (lf 12080472116) (lf 4764803079) (lf 4764803079)) (lf 1532067) (lf 16040845519) (lf 8389615707)) (node (node (lf 5570207763) (lf 16913358972) (lf 5570207763) (lf 5570207763)) (lf 33538661834773) (lf 118211661586583) (lf 3326217)) (node (lf 1270064576834265106) (lf 68723570810909) (lf 8265136760400524181660) (lf 3293511)) (node (lf 15100813457) (lf 12027736550504384708614) (lf 56631426072614) (lf 10940022812))) (node (node (node (lf 2751537159) (lf 14228676692) (lf 2751537159) (lf 2751537159)) (lf 15906218149) (lf 14027432081) (lf 68727664902236)) (node (lf 46732801122323) (lf 34638307581975) (lf 6241869851) (lf 3244315)) (node (lf 3394471143134332092428) (lf 8523341879) (lf 15101321435) (lf 3277139)) (node (lf 55528088969221) (lf 630851) (lf 13429720636300764741676) (lf 1335336)))) (node (node (node (node (lf 1597573) (lf 1925155) (lf 1597573) (lf 1597573)) (lf 88859811084653856798556166) (lf 5436448837) (lf 1007715)) (node (node (lf 1215997189231337478) (lf 14227914836) (lf 1215997189231337478) (lf 1215997189231337478)) (lf 16040583343) (lf 14698569875) (lf 69827176546398)) (node (lf 1237015) (lf 4094124083) (lf 68725987057749) (lf 3326251)) (node (lf 12819062935) (lf 34088887386144) (lf 53332622835744) (lf 3309933))) (node (node (node (lf 9463472261) (lf 876584) (lf 9463472261) (lf 9463472261)) (lf 876589) (lf 6376005711) (lf 2056371)) (node (node (lf 114908697043081) (lf 138553498501216) (lf 114908697043081) (lf 114908697043081)) (lf 3959873587) (lf 9003002017000365523092) (lf 3187075)) (node (lf 2214780949) (lf 4094124061) (lf 121510733455517) (lf 3277119)) (node (lf 2214830097) (lf 11953940561512599404548) (lf 59380406698052) (lf 100065222246416))) (node (node (node (lf 4765048839) (lf 12214362166) (lf 4765048839) (lf 4765048839)) (lf 3288703013) (lf 53331750395921) (lf 17114833147)) (node (lf 3025491222364862709779) (lf 32988906012692) (lf 9076770979996205891734) (lf 3293453)) (node (lf 120407060603027) (lf 139100906021045) (lf 69825498701915) (lf 3244363)) (node (lf 319523) (lf 963883583311200390) (lf 893035) (lf 10469531676))) (node (node (node (lf 9740061023700435124228) (lf 15033983072) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1433647) (lf 1843409) (lf 68726725247036)) (node (lf 3556941829) (lf 34088551759894) (lf 4501428942933745877018) (lf 3178789)) (node (lf 121508719730843) (lf 11732696719070832541742) (lf 140202833862863) (lf 3244381)) (node (lf 55528894275589) (lf 745551) (lf 15906480301) (lf 12215148598))))) (node (node (node (node (node (lf 155653) (lf 14227767331) (lf 155653) (lf 155653)) (lf 94569074278532) (lf 1695949) (lf 13503584176538449985582)) (node (node (lf 9887797121270329483268) (lf 876611) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 7449468967) (lf 5839167571) (lf 9445872513900345131228)) (node (lf 83418980840616371454885892) (lf 135802505322663) (lf 14967070875) (lf 3162407)) (node (lf 8117288054694580748428) (lf 140200551833775) (lf 17114587355) (lf 3211615))) (node (node (node (lf 1597587) (lf 17046683683) (lf 1597587) (lf 1597587)) (lf 26940786663461) (lf 7315497029) (lf 679987)) (node (node (lf 13892968591) (lf 123159664394326) (lf 13892968591) (lf 13892968591)) (lf 3288703017) (lf 50583239802948) (lf 9445881521099734106302)) (node (lf 5838921751) (lf 4501284810151336230938) (lf 68725718556749) (lf 3162419)) (node (lf 12819030159) (lf 581699) (lf 9445746397716005191840) (lf 3285391))) (node (node (node (lf 13221601413) (lf 12080144436) (lf 13221601413) (lf 13221601413)) (lf 10994736881380318609442) (lf 7449862223) (lf 16980549813)) (node (node (lf 7674638256168252850316) (lf 16912449636) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12550840499) (lf 51682885648454) (lf 3293443)) (node (lf 2147663892) (lf 4094074909) (lf 139103322218701) (lf 3227973)) (node (lf 6509830173) (lf 954875284410613892) (lf 61029808365639) (lf 123154966773776))) (node (node (node (lf 11208351879) (lf 12214632502) (lf 11208351879) (lf 11208351879)) (lf 4094009357) (lf 1712335) (lf 16846119099)) (node (lf 10403111059) (lf 6936804533563976614036) (lf 15101272279) (lf 3195157)) (node (lf 981886983818403986) (lf 139100905906333) (lf 69825364418639) (lf 3211601)) (node (lf 1466531) (lf 1630345) (lf 1958123) (lf 10469802012)))) (node (node (node (node (lf 286727) (lf 15033172003) (lf 286727) (lf 286727)) (lf 56628003282983) (lf 1695939) (lf 2105583)) (node (node (lf 95118293082253) (lf 16912449603) (lf 95118293082253) (lf 95118293082253)) (lf 12819243183) (lf 5839151123) (lf 9335178535360133824700)) (node (lf 99516339626117) (lf 9076626847213796245654) (lf 53332555817045) (lf 3309863)) (node (lf 8117414157133615890572) (lf 4228358193) (lf 17114587343) (lf 3318163))) (node (node (node (lf 1409359877) (lf 548904) (lf 1409359877) (lf 1409359877)) (lf 26391030841380) (lf 14832738501) (lf 2007267)) (node (node (lf 1771031555610981269512) (lf 15772336214) (lf 1771031555610981269512) (lf 1771031555610981269512)) (lf 11879702673) (lf 121510330785989) (lf 9408965512754617893054)) (node (lf 12282159251) (lf 16845873339) (lf 105180088500219139439820828) (lf 3309875)) (node (lf 855771900466610318) (lf 1630403) (lf 6913040483) (lf 3187075))) (node (node (node (lf 1105927) (lf 123157382692916) (lf 1105927) (lf 1105927)) (lf 1925293) (lf 14966989007) (lf 16577650871)) (node (node (lf 1543675923) (lf 16912449638) (lf 1543675923) (lf 1543675923)) (lf 12550824083) (lf 119311441748167) (lf 3178761)) (node (lf 1270046982634954770) (lf 8389107741) (lf 121510330736797) (lf 3162439)) (node (lf 6509830161) (lf 56630687883271) (lf 60480052543558) (lf 138548129792016))) (node (node (node (lf 7305658333200028598407) (lf 138550679928886) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11879686285) (lf 14027448465) (lf 68727732019261)) (node (lf 1946329107) (lf 9002857884217955877012) (lf 6376104027) (lf 3277079)) (node (lf 51131384569869) (lf 4228341815) (lf 12913288357382577635406) (lf 3342673)) (node (lf 55528357437477) (lf 1777801) (lf 68726792429645) (lf 138548935098396)))) (node (node (node (node (lf 9518817198302440767492) (lf 835619) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 56628540203047) (lf 1925339) (lf 2105521)) (node (node (lf 112711552966797) (lf 117661971955796) (lf 112711552966797) (lf 112711552966797)) (lf 11745419407) (lf 14295916691) (lf 69827243663423)) (node (lf 810733704834072708) (lf 1515700) (lf 51133398294557) (lf 3244331)) (node (lf 14966595735) (lf 34088887386144) (lf 53332690051105) (lf 3178861))) (node (node (node (lf 2483200005) (lf 15033172008) (lf 2483200005) (lf 2483200005)) (lf 385069) (lf 8707854109071898083468) (lf 2023635)) (node (node (lf 2951695242168969035784) (lf 15033221216) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 3691421747) (lf 8117540287063797563540) (lf 17249050849)) (node (lf 14429642887) (lf 9224227824150620029082) (lf 139103322218715) (lf 3309885)) (node (lf 999903581619536014) (lf 55531042086981) (lf 59930162520101) (lf 10939924496))) (node (node (node (lf 2617368583) (lf 15772057652) (lf 2617368583) (lf 2617368583)) (lf 1925307) (lf 8781650092566125265038) (lf 8389615675)) (node (node (lf 1812127763) (lf 17046683755) (lf 1812127763) (lf 1812127763)) (lf 29140480991253) (lf 9076798002144061571270) (lf 3178765)) (node (lf 10537361555) (lf 68723570745373) (lf 9298167940976811278492) (lf 3342663)) (node (lf 123705863938193) (lf 14430101703) (lf 60480052314150) (lf 10469310492))) (node (node (node (lf 1140924421) (lf 14362001475) (lf 1140924421) (lf 1140924421)) (lf 12684992653) (lf 15101206733) (lf 68727664902204)) (node (lf 1946329093) (lf 34088551858214) (lf 6376087635) (lf 3277083)) (node (lf 86322065875085) (lf 8523341871) (lf 123710025162959) (lf 3342675)) (node (lf 29140078338053) (lf 745549) (lf 13429788191944845393964) (lf 12080021539)))) (node (node (node (node (lf 1204359) (lf 1335403) (lf 1204359) (lf 1204359)) (lf 88859811120685952352403462) (lf 6241787981) (lf 1007699)) (node (node (lf 1216014783430647814) (lf 14227955796) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 8781505959783715618958) (lf 1744981) (lf 69827176546366)) (node (lf 3691175955) (lf 8254890043) (lf 53332555767837) (lf 3178801)) (node (lf 14966546583) (lf 4161142816) (lf 53332488618016) (lf 3342701))) (node (node (node (lf 10000343173) (lf 1925160) (lf 10000343173) (lf 10000343173)) (lf 385059) (lf 7449747535) (lf 1859795)) (node (node (lf 114910844559501) (lf 139653010145376) (lf 114910844559501) (lf 114910844559501)) (lf 3691405331) (lf 9003002018649834291348) (lf 3195139)) (node (lf 1543675913) (lf 8389107771) (lf 139103053766813) (lf 3309887)) (node (lf 270365) (lf 14295867589) (lf 59380406698020) (lf 9664225296))) (node (node (node (lf 10134560903) (lf 13087719478) (lf 10134560903) (lf 10134560903)) (lf 4094042157) (lf 1513262256791076940) (lf 16980599003)) (node (lf 10134659219) (lf 29140413874196) (lf 9076798002144061472918) (lf 3326221)) (node (lf 120409073885339) (lf 139100906021021) (lf 53332690001999) (lf 3260747)) (node (lf 417827) (lf 14564253893) (lf 909419) (lf 13087506460))) (node (node (node (lf 9731907719) (lf 819267) (lf 9731907719) (lf 9731907719)) (lf 3288719399) (lf 15101206673) (lf 141304224768237)) (node (lf 5704425477) (lf 105015777091735) (lf 14967087323) (lf 3227941)) (node (lf 103914386137229) (lf 12819325111) (lf 15101321423) (lf 3277149)) (node (lf 88253503491431971867082756) (lf 876623) (lf 1957999) (lf 548899))))) (node (node (node (node (node (lf 286725) (lf 14228414548) (lf 286725) (lf 286725)) (lf 98967120789636) (lf 1679555) (lf 17114718415)) (node (node (lf 9887797121271134789636) (lf 1925187) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 4228243471) (lf 6107603027) (lf 9445872513900345131196)) (node (lf 99516339626131) (lf 7010591510958326464662) (lf 14698569883) (lf 3211559)) (node (lf 8117414157133615939732) (lf 17114325175) (lf 140202699579599) (lf 3244383))) (node (node (node (lf 873787397950718084) (lf 17046986878) (lf 873787397950718084) (lf 873787397950718084)) (lf 22542605918217) (lf 7315628109) (lf 67076786634802)) (node (node (lf 927837190414786694) (lf 14362116182) (lf 927837190414786694) (lf 927837190414786694)) (lf 3288702993) (lf 50583239802900) (lf 9445881521099733975230)) (node (lf 47832446984211) (lf 12819341499) (lf 51132995575837) (lf 3195187)) (node (lf 14966513807) (lf 680003) (lf 9445746397716005126304) (lf 3309935))) (node (node (node (lf 11074183301) (lf 13087703092) (lf 11074183301) (lf 11074183301)) (lf 1433773) (lf 7449731087) (lf 16443416757)) (node (node (lf 7674638256168252850312) (lf 17046683748) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12148170899) (lf 51682885648406) (lf 3318163)) (node (lf 1476558856) (lf 8389107765) (lf 123709890863261) (lf 3260741)) (node (lf 270353) (lf 1630279) (lf 61029808365607) (lf 9664495632))) (node (node (node (lf 11208417415) (lf 12214648886) (lf 11208417415) (lf 11208417415)) (lf 7315365933) (lf 14027448465) (lf 9372081034554964132026)) (node (lf 14161240211) (lf 9002857885867424759972) (lf 15101272277) (lf 3277077)) (node (lf 1286173) (lf 851282596235411612) (lf 12913153249393756520526) (lf 3244369)) (node (lf 1859747) (lf 1777861) (lf 1925347) (lf 10469818396)))) (node (node (node (node (lf 548871) (lf 15033720928) (lf 548871) (lf 548871)) (lf 30239321546759) (lf 1794255) (lf 17248936113)) (node (node (lf 112710479126669) (lf 16913031292) (lf 112710479126669) (lf 112710479126669)) (lf 11879702671) (lf 102157552558725185994768402) (lf 9445872510601273245884)) (node (lf 117108525670533) (lf 9076653869361651826838) (lf 68725987057755) (lf 3326247)) (node (lf 10805797015) (lf 4228358177) (lf 9371954918371161194702) (lf 3342687))) (node (node (node (lf 2483101701) (lf 1597480) (lf 2483101701) (lf 2483101701)) (lf 22542538801160) (lf 13758931085) (lf 2007251)) (node (node (lf 2951623176328392572936) (lf 138552827412566) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 11879686289) (lf 121510330671253) (lf 17249067261)) (node (lf 14429642899) (lf 12819325107) (lf 105181121531399715726917660) (lf 3178813)) (node (lf 999887088542466190) (lf 1728707) (lf 106993846205060452603936802) (lf 3219847))) (node (node (node (lf 1543577607) (lf 12080414772) (lf 1543577607) (lf 1543577607)) (lf 1532079) (lf 14027448463) (lf 2056315)) (node (node (lf 1812111379) (lf 17046683750) (lf 1812111379) (lf 1812111379)) (lf 1482805) (lf 122610110881991) (lf 3227913)) (node (lf 1270064574820999186) (lf 33538661785629) (lf 139103053717661) (lf 3211591)) (node (lf 10805813393) (lf 12027664488512300269574) (lf 60480052543526) (lf 139647641436176))) (node (node (node (lf 1122313) (lf 139650191573046) (lf 1122313) (lf 1122313)) (lf 12684992677) (lf 15101206733) (lf 68727731888189)) (node (lf 3556941843) (lf 9002857885867424645268) (lf 6241869907) (lf 3293463)) (node (lf 2213753419977885646860) (lf 8523341883) (lf 123710025195735) (lf 3162451)) (node (lf 29139809902597) (lf 972891882010476680) (lf 68726792429613) (lf 139648446742556)))) (node (node (node (node (lf 1106053) (lf 1335398) (lf 1106053) (lf 1106053)) (lf 56628540137479) (lf 1053962173398220994) (lf 1712305)) (node (node (lf 918828892453707908) (lf 123159530176596) (lf 918828892453707908) (lf 918828892453707908)) (lf 16040452263) (lf 14698602707) (lf 69827243532351)) (node (lf 954848892909928580) (lf 1531963) (lf 68725718605853) (lf 3260715)) (node (lf 14966595727) (lf 4161241136) (lf 53332622934096) (lf 3195245))) (node (node (node (lf 4630683653) (lf 819240) (lf 4630683653) (lf 4630683653)) (lf 368675) (lf 1695823) (lf 2023603)) (node (node (lf 97316511015053) (lf 15033262176) (lf 97316511015053) (lf 97316511015053)) (lf 3959857203) (lf 9003002018649834406036) (lf 141304291885280)) (node (lf 14429905047) (lf 1548349) (lf 123709890977949) (lf 3326269)) (node (lf 999903581216882830) (lf 55531042021381) (lf 55531981545509) (lf 9664004112))) (node (node (node (lf 2617434119) (lf 138550545711156) (lf 2617434119) (lf 2617434119)) (lf 1053944579064430754) (lf 1712209) (lf 8523833435)) (node (node (lf 3422740499) (lf 17047576702) (lf 3422740499) (lf 3422740499)) (lf 33538661720085) (lf 8191327264458147414166) (lf 3195149)) (node (lf 12550643867) (lf 95509714816837451367415836) (lf 1826911) (lf 3162443)) (node (lf 1335331) (lf 14430036103) (lf 495452590436827174) (lf 98966515908636))) (node (node (node (lf 2751537157) (lf 14362894422) (lf 2751537157) (lf 2751537157)) (lf 15906349229) (lf 123709085556881) (lf 68727664771132)) (node (lf 3557007381) (lf 34088551858198) (lf 8255168603) (lf 3293467)) (node (lf 103914386186381) (lf 69823216705591) (lf 140202833862871) (lf 3178845)) (node (lf 55528894341157) (lf 876621) (lf 16980484301) (lf 12080930868)))) (node (node (node (node (lf 1335431) (lf 1925283) (lf 1335431) (lf 1335431)) (lf 100617059360903) (lf 7315529805) (lf 1007667)) (node (node (lf 9731956871) (lf 15772319828) (lf 9731956871) (lf 9731956871)) (lf 1450033) (lf 51132995625029) (lf 69827176415294)) (node (lf 5838659603) (lf 4228341811) (lf 68725987057741) (lf 3211569)) (node (lf 12819062927) (lf 4026925088) (lf 141302345490653) (lf 3162479))) (node (node (node (lf 11074084997) (lf 16912449576) (lf 11074084997) (lf 11074084997)) (lf 483375) (lf 6375989319) (lf 1728691)) (node (node (lf 6493974569610265067656) (lf 835684) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3959840787) (lf 1761367) (lf 3227907)) (node (lf 2214780937) (lf 68723570860085) (lf 123709890928845) (lf 3350935)) (node (lf 6509830173) (lf 13758931077) (lf 55531914428452) (lf 13087408144))) (node (node (node (lf 11208302727) (lf 116560447045686) (lf 11208302727) (lf 11208302727)) (lf 7315267629) (lf 1513254010252525584) (lf 16980598971)) (node (lf 10403094675) (lf 32988905898004) (lf 9076798001593970114710) (lf 3293455)) (node (lf 12550627475) (lf 103915996946589) (lf 69825498701911) (lf 3293515)) (node (lf 811043) (lf 1630405) (lf 876643) (lf 116558702215196))) (node (node (node (lf 9731907717) (lf 1597540) (lf 9731907717) (lf 9731907717)) (lf 4228259887) (lf 1712273) (lf 141304224768189)) (node (lf 5704687637) (lf 135802505339063) (lf 16846135515) (lf 3260709)) (node (lf 121506572181645) (lf 140200551866551) (lf 17114603743) (lf 3293533)) (node (lf 88255274378863047984037892) (lf 745539) (lf 69826438291535) (lf 1597475))))) (node (node (node (node (node (lf 548869) (lf 14362001443) (lf 548869) (lf 548869)) (lf 1368103) (lf 1794253) (lf 17114718383)) (node (node (lf 86321394720901) (lf 1597547) (lf 86321394720901) (lf 86321394720901)) (lf 7449600047) (lf 5704933395) (lf 9445872513900345000124)) (node (lf 117108525670547) (lf 9076653869361651925158) (lf 9224371956933029675162) (lf 3227943)) (node (lf 8117414157133615939724) (lf 17114325167) (lf 14967038159) (lf 3277151))) (node (node (node (lf 1089541) (lf 12080021544) (lf 1089541) (lf 1089541)) (lf 26940786663433) (lf 6241755149) (lf 2023669)) (node (node (lf 1187857) (lf 14362132566) (lf 1187857) (lf 1187857)) (lf 3288670225) (lf 46734747664404) (lf 9445881521099197104318)) (node (lf 47832446984199) (lf 12685107379) (lf 68725718556701) (lf 3227955)) (node (lf 14966841495) (lf 811075) (lf 9445746397715736690848) (lf 3342703))) (node (node (node (lf 13221666949) (lf 116560312827956) (lf 13221666949) (lf 13221666949)) (lf 1417379) (lf 4058707078566841466894) (lf 17114783959)) (node (node (lf 7674638256168252833928) (lf 876646) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12550856883) (lf 47834259308566) (lf 3326211)) (node (lf 2147663880) (lf 4094009373) (lf 139103322218653) (lf 3293509)) (node (lf 6509830161) (lf 56630687948871) (lf 56631493189671) (lf 9664512016))) (node (node (node (lf 13355901063) (lf 12214689846) (lf 13355901063) (lf 13355901063)) (lf 11879686309) (lf 15101206735) (lf 2072701)) (node (lf 7748434236364146507923) (lf 9002857885867424759956) (lf 123159866687700) (lf 3162391)) (node (lf 51131384569883) (lf 1135011022429847708) (lf 12913288357932669026382) (lf 3260753)) (node (lf 1351717) (lf 14564237449) (lf 2056427) (lf 10469859356)))) (node (node (node (node (lf 286739) (lf 819235) (lf 286739) (lf 286739)) (lf 56628540153895) (lf 1925327) (lf 2105581)) (node (node (lf 112711552868493) (lf 17046683715) (lf 112711552868493) (lf 112711552868493)) (lf 16040468655) (lf 14430150867) (lf 2089087)) (node (lf 117110136348821) (lf 9076653868811560468630) (lf 53332555816989) (lf 3162411)) (node (lf 14966595739) (lf 4228259873) (lf 1843297) (lf 3309923))) (node (node (node (lf 4630585349) (lf 14227767336) (lf 4630585349) (lf 4630585349)) (lf 26391030841352) (lf 15906611405) (lf 2007219)) (node (node (lf 2951695242168969052172) (lf 139652339056726) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 97318457409680) (lf 134704470204565) (lf 141304359002337)) (node (lf 118209782145171) (lf 12819325083) (lf 105181121517887267174711324) (lf 3195197)) (node (lf 999903581619568790) (lf 1859779) (lf 128658095751330) (lf 85771570872336))) (node (node (node (lf 2617319431) (lf 12080431156) (lf 2617319431) (lf 2617319431)) (lf 1925295) (lf 14966972615) (lf 8523849851)) (node (node (lf 3422724115) (lf 16912449643) (lf 3422724115) (lf 3422724115)) (lf 33538661834789) (lf 135804250415303) (lf 3293449)) (node (lf 1270064576834273307) (lf 68723570810925) (lf 139103053652125) (lf 3227975)) (node (lf 15100813469) (lf 12027736546106338197510) (lf 495452590436827174) (lf 10469269532))) (node (node (node (lf 1140924423) (lf 14227767363) (lf 1140924423) (lf 1140924423)) (lf 11611185293) (lf 1712333) (lf 68726792364093)) (node (lf 5704425491) (lf 1499191) (lf 8255152219) (lf 3162395)) (node (lf 3394345040695296950284) (lf 4228309039) (lf 140202833862875) (lf 3195219)) (node (lf 55528894308389) (lf 647245) (lf 59930162339885) (lf 327715)))) (node (node (node (node (lf 1335429) (lf 876579) (lf 1335429) (lf 1335429)) (lf 88858040197222780681601030) (lf 1679437) (lf 1153052362329948336)) (node (node (lf 25839664226311) (lf 14227898452) (lf 25839664226311) (lf 25839664226311)) (lf 12819226767) (lf 14430134419) (lf 69826438225983)) (node (lf 954862087049461892) (lf 4228358203) (lf 53332555767885) (lf 3309867)) (node (lf 10403111055) (lf 4161241120) (lf 53332622934048) (lf 3244397))) (node (node (node (lf 4630814725) (lf 835624) (lf 4630814725) (lf 4630814725)) (lf 483373) (lf 5436465223) (lf 2056403)) (node (node (lf 97316510998665) (lf 15772418144) (lf 97316510998665) (lf 97316510998665)) (lf 3557187603) (lf 9002984002601856041108) (lf 3162371)) (node (lf 118209782145159) (lf 4094124085) (lf 139103053766869) (lf 3211583)) (node (lf 1318945) (lf 11953868503918561476612) (lf 59930162274341) (lf 98965710602256))) (node (node (node (lf 4764917767) (lf 139650057355316) (lf 4764917767) (lf 4764917767)) (lf 1417261) (lf 53331750412305) (lf 8523833403)) (node (node (lf 5570224147) (lf 139654889193596) (lf 5570224147) (lf 5570224147)) (lf 32988906012708) (lf 9076798002144061571222) (lf 3244301)) (node (lf 14698127515) (lf 103916399665309) (lf 53332690034775) (lf 3195211)) (node (lf 303139) (lf 118211393151111) (lf 1925227) (lf 100066027552796))) (node (node (node (lf 2751602697) (lf 15033172035) (lf 2751602697) (lf 2751602697)) (lf 8707709976289488437388) (lf 14027432081) (lf 563017030879117372)) (node (lf 5704491029) (lf 30239925518358) (lf 6376087579) (lf 3326235)) (node (lf 121506572230797) (lf 69823216672815) (lf 15101321431) (lf 3195229)) (node (lf 55528357404677) (lf 647235) (lf 16980484269) (lf 12214255651)))) (node (node (node (node (lf 1597575) (lf 16912449571) (lf 1597575) (lf 1597575)) (lf 100067236438178) (lf 5436448781) (lf 811091)) (node (node (lf 11745239183) (lf 138552693194836) (lf 11745239183) (lf 11745239183)) (lf 3288719401) (lf 51132995624981) (lf 69826371108926)) (node (lf 3691175943) (lf 4228341787) (lf 53332555702301) (lf 3309873)) (node (lf 14966546575) (lf 1597507) (lf 9445746397716005191888) (lf 3211631))) (node (node (node (lf 10000375941) (lf 17046683688) (lf 10000375941) (lf 10000375941)) (lf 876591) (lf 7449731143) (lf 9224480056518695862450)) (node (node (lf 7674566190327676371080) (lf 876644) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 92484965266054652776169490) (lf 52232641470535) (lf 3252619)) (node (lf 2214764553) (lf 68723570860061) (lf 139103322218709) (lf 3178821)) (node (lf 2214830097) (lf 14295801989) (lf 486444291670442020) (lf 116557896908816))) (node (node (node (lf 13355786375) (lf 117659958689846) (lf 13355786375) (lf 13355786375)) (lf 4094009381) (lf 1513262256791060496) (lf 17114816731)) (node (lf 12013707411) (lf 134702859493557) (lf 123709622509781) (lf 3326223)) (node (lf 14698111123) (lf 139100905971885) (lf 69825498701903) (lf 3342667)) (node (lf 1351843) (lf 1712327) (lf 1007723) (lf 117658213859356))) (node (node (node (lf 79174032212100) (lf 835651) (lf 79174032212100) (lf 79174032212100)) (lf 7449485359) (lf 15101206673) (lf 141304224653533)) (node (lf 46732801187861) (lf 135802102669463) (lf 14832853147) (lf 3309861)) (node (lf 121508719730829) (lf 17114325179) (lf 140202699612375) (lf 3342685)) (node (lf 88255274414894044026257412) (lf 876635) (lf 69826438291503) (lf 1335363))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23661e3855b0985 0xc1618286350619 0xb8e171862f05d9 0xbb6085820106ba) (w 0x1a72186c2c10611 0x120c26248db8c9e 0x9b4137818091bb 0x19c430d84a291bf)) (q (w 0x238e30d869c91c3 0x15ec0d9806708a5 0x1a22147c28b051e 0xb62344c68d0c52) (w 0x2396159868d81fa 0x239e323858509a5 0x23a62e8862105ed 0x4a475c0fd0285))) (q (q (w 0xbca476c07100ea 0x7f412183770412 0x1ae435f86f90e26 0x23be00986b70d7a) (w 0x1a82478c1230285 0xbd2479c6330c6e 0x15c420a48f58c3a 0x188c26248f78af6)) (q (w 0x12ec31684b291f3 0x12ee31b84b48967 0xbd247dc6410d06 0x196434148fd8566) (w 0x120c25248ff8c82 0x240e32384d69203 0x24160a981050301 0x135626a863309b5)))) (q (q (q (w 0xb9a26dc57307a6 0x12da483c62705fe 0x242e0888909877e 0xd0c486c0f505b1) (w 0x1c263d18708921f 0x1d5a488c5ab0b95 0xe1418249138f5a 0x19241c28308922b)) (q (w 0x24662bb84d6922f 0x130c48dc61b0d31 0x247e1dd84b0923b 0x1352490c6590d09) (w 0xdc434e492387aa 0x249e2ba8922924b 0x12ca494c63505cd 0xacc16d492b8776))) (q (q (w 0x1b1636286ec925b 0x1bb63218641108d 0x100438b878b0eb9 0x181c12a492f8486) (w 0x111448e49318bc6 0xf5401244418882 0x142419a8686888b 0x1c6248ec16f02da)) (q (w 0x12d238cc2430d92 0x19241844933891e 0x24de31085bc926b 0x24e61b086430d0d) (w 0x1ba249dc3690735 0x190425a46e98f52 0x99c12a493d8a9a 0x25062fa8688927f))))) (q (q (q (q (w 0x41c25949438a9e 0xb9a4a2c3bb0a96 0xdf412a494786c2 0xbac31e84b886fb) (w 0x11161d584449293 0x129a4a5c5e90d11 0x15dc26a494d8906 0x254632a869c929f)) (q (w 0x254e319863d0615 0x167a4aac65b0a0d 0x188c25349578a86 0x1c5e38b824292b3) (w 0x24e24adc57d0b4d 0x564283495d8a8e 0x238c26241598932 0x2586325830a92bf))) (q (q (w 0x258e0f081e30ff2 0x251e1608643128d 0x18fa4b2c2b305b1 0x152c49544fd89fa) (w 0x25a6327867492cf 0x1efa4b5c37105e5 0x140c2c6496d854e 0x6cc0d5844f12df)) (q (w 0x25ce30e867492e3 0x1e7a4bac36905e5 0x18044bbc4011226 0x25ee0f3822a92f3) (w 0x1af24bec6590d41 0x4c389897f8f52 0xd641af82549303 0x4c4bf875886b3)))) (q (q (q (w 0xacc16b497f8802 0x26163d487589307 0x130a4c3c6190b75 0x72c2cd49898aba) (w 0x26361b8839a9317 0x263e0ab853b0a0d 0xbca4c8c62105e5 0xd8c12a49938566)) (q (w 0x7bc2de435b86b6 0x6b41978388932b 0x1b2436349978366 0x128c30f85b88d8f) (w 0x26660f7822a8d93 0x33625280cd0295 0x62a4cdc64f0ce1 0x187c253499d8216))) (q (q (w 0x268632d863e933f 0x268e28d80ff0949 0x23924d2c1c90b2d 0xd1416c48e5868a) (w 0x26a63308254934f 0x1f624d5c3450739 0x135a4d6c7bb039a 0x3dc3ea49af8b02)) (q (w 0x26ce2f486709363 0x4a4dac3450ce9 0x12924dbc6bf0d7a 0x5224dcc2db0c46) (w 0x5540d749bb8392 0x26fe03b8146937b 0x50a4e0c7190f4d 0x108c33849c38232)))))) (q (q (q (q (q (w 0x271e16082e4938b 0x24b24e4c3690d35 0x260412149cb81fa 0x3f430e82d89303) (w 0x14644dac9b5068a 0x1c4e3898242939b 0x16e24e7c61d0ce1 0x1d6420049d18c32)) (q (w 0xd741ab82548eb3 0x275630d867493a7 0x55c28349d78946 0x276e32f858313b3) (w 0x31a4eec51b0951 0x9b417349df839a 0x278e07e82da93c3 0x16624d8c0fd1361))) (q (q (w 0x55419949e58392 0x1afc35e88ec93cf 0x1afe30e869c8d7b 0x145c25148ed92d6) (w 0x1ae435b801293d3 0x1ae60e481468d6f 0x12924f5c123098d 0x146c2cb49ed8a36)) (q (w 0x27c60de859693df 0x15544f9c3850d55 0x26a62f389a893eb 0x27de0eb81db13c5) (w 0x51a4fcc5550b2d 0x3a40a149fb823e 0x27fe32c86a293fb 0xd92500c483098d)))) (q (q (q (w 0x2702501c32904ea 0x1a74143860106da 0xacc17b49c18d32 0x281e3d586f8940b) (w 0x2826263862305ed 0x522505c3450ce5 0x54c0c24a0d81f2 0x284604580c2941f)) (q (w 0x269a509c97305b1 0x1eac3774a1581ea 0x285e0918a088ddf 0x20fa50cc2ad0185) (w 0x39a50dc8310aba 0xb2450ec10702a6 0xdfc3554a1f8926 0x288e15882e89443))) (q (q (w 0x6b2512c1570309 0x123c26b4a2781ba 0x100448987829453 0x2882515c56b1227) (w 0xa4c0524a218cc2 0x28be153839c945b 0x2492518c26d06cd 0x28d62ae8a338c9e)) (q (w 0x28de28481b70b49 0x28e60f780fd05b9 0x15dc2d04a3b868a 0x28fe1d884b2947b) (w 0xe72520c48f096d 0x19d2521c34b0376 0x18842dd4a458a4e 0x2402524c2db148f))))) (q (q (q (q (w 0x3dc3eb49018a4e 0x293605181b09497 0xb044e38045120d 0x27c06249078c4e) (w 0x294629384a4949f 0x294e271847907d9 0x90c0ff8a070e1d 0x4bc24b84d8940f)) (q (w 0x15f43524a558c96 0x1d063d6874094af 0x193c5224a598ec6 0x19c034830a948b) (w 0x29760f382e294b7 0x297e2fe85ff125d 0x882530c61f0ba1 0x18f44a983090522))) (q (q (w 0x299627f816294c7 0x150c533c46d0b51 0x211442988f694d3 0x29ae23385a691ef) (w 0x169a536c5770b4d 0x16a2537c4670ae6 0x14242594a718a8a 0xb9c1928a3094e7)) (q (w 0x27c14d4a3185d2 0x298653084c694eb 0x16f2514c4df1451 0xf41714a778762) (w 0x3a452e4a798076 0x29ee34288d094bb 0x4a49fc28b127d 0x15d426a46c78d8e)))) (q (q (q (w 0x29fe02e830a94fb 0x312540c09f0365 0xe0c1be4a83813a 0x2a16126836686fb) (w 0xc2a543c295060d 0x2a26160830d0522 0xba2545c5ab0b99 0x15d448149e193c2)) (q (w 0xc1414981b29207 0x16ac2e84a8d8702 0x2a460508452951f 0x2a4e02e80630179) (w 0x1a6a54ac53f0969 0xd2c3eb4a978c9e 0x181c4d44a9990d6 0x105254dc6a90d4a))) (q (q (w 0xd2c3f24a9d9102 0x26143a14a9f9196 0x2a861dc89858802 0x26a412a837f0d49) (w 0x1a9c31886a89547 0x10413782028d4f 0x28b60318a2c8d53 0x87a354c1df0d51)) (q (w 0x179c332421f83c2 0xf661d583d88ccb 0xf0a2d7c3af0b5d 0x138c26d43c38752) (w 0x8860f0822089b7 0x812101c1df0405 0x77c49f420583be 0x17ce2ec85f2927f))))))) (q (q (q (q (q (q (w 0x85a2f8c5d90be1 0x76410d421783b2 0x8660ec82188437 0x123215fc1db057d) (w 0xe841dc448d874a 0xf361d183cc8773 0xf3a1e8c3a307a1 0x75c0fd43cf8746)) (q (w 0x180e2ed860283f7 0x18021dbc3a1076d 0x17742d646018bb6 0x7f60eb81fc8b5b) (w 0x249a0ffc1d703fd 0xbfc483492789c6 0x298e3198a62920f 0x297a220c5630881))) (q (q (w 0xa341474a5f8bb6 0xa3e0eb88ee851b 0x4a361c6c30025 0x1b0400946bb8d76) (w 0x1b0638782428027 0x90a387c7110485 0x1c9c15f42438e2a 0x1c5639482be8e23)) (q (w 0xafa392c725057d 0x1c8c15f47278e56 0x1c8e3aa8400857f 0x1002394c7570801) (w 0x1d74200472b8eb6 0x10063af84008eab 0x12323abc7710919 0x1dbc246475b8ee6)))) (q (q (q (w 0x12363b6848c8ebb 0x16b23afc7910b59 0x1eac37345ad8f1e 0x1c0e3d587028dcf) (w 0x1e023a5c7ab0e95 0x1eac3ce476d8f56 0x1b063d586c08edf 0x1c8a15fc7ab057d)) (q (w 0x1eac24647238f56 0x1b563d686d4891b 0x1cba371c7ad0dc5 0x1eb43bb472f8f5a) (w 0x1dce3d687948ee3 0x1c3a35dc7ad0d75 0x1eb4392470f8f5a 0x1ca63d687288e4b))) (q (q (w 0x1b323aec7ad0eb9 0x1ea437d46cd8f52 0x1c1e3d487068df7 0x1d3a3a1c7a90e85) (w 0x1ea4388474f8f52 0x1bf63d186fc8e23 0x1d9a3a2c7a30e89 0x1e8c00947678f46)) (q (w 0x90e3d182428027 0x1b3a395c7a30e55 0x1e2c36c46cf8f16 0x1b763c586dc8db3) (w 0x1d1a37ac78b0de9 0x1e2c3a847478f16 0x1da63c587688ea3 0x1e223bbc78b0ef9))))) (q (q (q (q (w 0x1e2c361477d8f16 0x1d563c587548d87 0x1c0236fc73d0dbd 0x1cf437b47018e7a) (w 0x1c3639e870c8def 0x1cd2368c73d0da1 0x1cf436d47358e7a 0x1c8639e87208db7)) (q (w 0x9239ec8890049 0xeb4012440b8816 0xea61d48024875b 0x923c0c7fd0049) (w 0xe7c0124789910e 0xeae1d58024873f 0x921d7c3af0049 0x10440124405880a))) (q (q (w 0x1e2e41680248823 0x923c7c87d0049 0x2234012479190e2 0x1e7644880248f2b) (w 0x923d1c8750049 0x220401247a990b6 0x1eb643c80248f57 0x923fec8450049)) (q (w 0x1f6c01247bd8f7a 0x8e0118414804b 0x10523edc8010829 0x7c20a40198032) (w 0x105640e87da803f 0x16ba39ec81d0e79 0x7543c045af83ca 0x1e2640d87888f03)))) (q (q (q (w 0xeba1cfc7ff073d 0x7743af43af83ca 0x16b60ee85ac8ebf 0x1e3a3c5c7f10f15) (w 0x20143c8478f9022 0x1e5641087948f23 0x1e8a3cec8250f39 0x1fe43d447a39012)) (q (w 0x1eae40a87aa8f53 0x1ff23d6c80d0f59 0x1ecc3de47db8fea 0x963e880248f67) (w 0xeb23dec1ef1491 0x18143fec01f0032 0x1702400c49311e6 0x24dc16b481d83de))) (q (q (w 0x15e43fe482d83de 0x12442f085f51002 0x14fc25a88fb0926 0xad44c047fd8c82) (w 0xb640f68801856e 0xf4101484585ba 0xe7242dc2e913c2 0x108c49748718686)) (q (w 0x16ec2de85d904ba 0xd141a587d490eb 0x21f6233859e90f3 0x14242cb48818af2) (w 0x22261d884b8910f 0x192c09b8a930615 0x224632b8924911b 0xeda477c04505c9)))))) (q (q (q (q (q (w 0x1aa40c548fb8e7e 0x121c242897e926f 0xb62549c0711493 0x8444c04aa592b2) (w 0x19643524aa78416 0x11413882029553 0x1a1c31c82e505ce 0x81c1154aab8d12)) (q (w 0x2abe08d89b6955b 0x1732558c54f030d 0x15644a84ab3841e 0x2ad6082879092a3) (w 0x52255bc0d30299 0x83c5454ab981e6 0x4c37581289577 0x2afe16189e6957b))) (q (q (w 0x2b060a382f1045d 0x8aa561c2b91301 0x263a562c1d903ae 0x263e32d8581092a) (w 0x2b1e24b812d01cd 0x2b260828153058a 0x2a4a565c0870f1e 0x3dc0a484a500ea)) (q (w 0x4e417a4a938a36 0x3bc08f86c6959b 0x2b3e0a4814701f6 0x46c568c0ef0285) (w 0x1d403886c695a7 0xbd2567cad3159e 0x2b5e08d8ad58576 0x128a4e1c1b71385)))) (q (q (q (w 0x15642cb4ad98a16 0x2aa256ec50b15b7 0x2b863238adf8b12 0x1892571c6471551) (w 0x188c17a45b58b6a 0x129c52e85bc95cb 0xe941d083a710f6 0x2b9e2c486aa94bb)) (q (w 0x2ba607481e705d5 0x216425385bd0582 0xe941d083a710f6 0x2bb632e868695d7) (w 0x2bbe1aa82430e61 0x2b6a578c0130dc9 0x7c41db4adb8a1e 0x1864579c5b90b76))) (q (q (w 0x2bde27084b495eb 0x190c2a68af9821e 0x3ac0a14afb891e 0x1af43894afd8236) (w 0xe6c1b5836f1582 0x2bf4562839d068e 0x2bf61328aee8d7b 0x12d257fc20f0ba1)) (q (w 0x10bc3434b01821e 0x2c161e988e69607 0x1b0a583c549123d 0x18741794b0981d6) (w 0x2c3608c84d69617 0x1e72587c20d05ed 0x2c4646a8019003e 0x2c4e043807d018d))))) (q (q (q (q (w 0x1292541c07b1505 0xa4c1104b158a12 0x2c5e0d9809d0527 0x4d42c48385061e) (w 0x16ec4074b198c8e 0x2aba58dc1d703ba 0x13845864aaf823e 0x123c0ec81db05ee)) (q (w 0x2c760998922961b 0x233a58fc5190b35 0x2c862ec85df0ce6 0x62c100842f04ed) (w 0x2b2c12a80190216 0x27c0ab81550f1e 0x6cc0d7809d0142 0x2b2e56488c11022))) (q (q (w 0x28aa591c5df0ce1 0x2c964b486750ca2 0x1704593c075076d 0xa1c1cd4b298462) (w 0x2cb615c86249657 0xcfc597c6530ce9 0x2cce32386aa9663 0x242a59ac0e9096d)) (q (w 0x123c57c490b8c8a 0x1a6a59bc64515f3 0x128a59cc27d04fe 0x1a7a59dc3a50742) (w 0x1ada59ec27d04fe 0x51c11681d900aa 0x1dc07d80ef0b6e 0x121422e84a50946)))) (q (q (q (w 0x1e4c3cc87230ed2 0x165c20e84390be6 0x2cfe2ec8b3b0b36 0x11f45898a830f29) (w 0x72459f4b419592 0x176c34d4b3f84ba 0x3a40a44b438bbe 0xb040f3822905d6)) (q (w 0x8fc2ee886710ea 0x1dac3948acf0482 0xa9c22e4b458ec6 0xc425a2cb45168f) (w 0x2d2617182eb0582 0x1c40a380550459 0x1b1c3b58b469697 0x3bc5a481e71696))) (q (q (w 0x2d1424284a501d2 0xecc58d8b3b06c2 0x190c59f86c9076a 0x7242cd85970872) (w 0x20c07b8170968f 0x1b5439482390fce 0x2d1419a845d0ec6 0x2b8a0b8c2a71676)) (q (w 0x1fb43eb86ad070a 0x5c41ff8add1526 0xa9c22e876b159e 0x165c2aa8439168e) (w 0x2cec32181c90b36 0x1b241da83b31636 0x2d043e546d5967e 0x6dc0de81c70fd6)))))))) (q (q (q (q (q (q (q (w 0xb040e68b189683 0x2b3c56e886b11ae 0x11743b1876b0e52 0x2a4c3f582a70f96) (w 0x2d042cd85970872 0x1b241d986d5119e 0x2cec14e8b3f1636 0x1c8c3c985f28dab)) (q (w 0x176412e841d1633 0x2d0603a822c967f 0x97458cc5d91631 0x9ec5858b38968f) (w 0x180434c4b0b84fa 0x17025a6c6190b56 0x1c8c3b04b4f806a 0xdd41794b5188ba))) (q (q (w 0x1ca41d38af296a7 0x2d5622e87630e82 0x1704310822305e5 0x9742f94b578b72) (w 0xf4c01183a896b3 0x12dc26a853707aa 0x13844858b07096a 0x217443487f9091e)) (q (w 0xae45a94b5b8c86 0x1e4c2de86c10446 0x17cc3fd83a1074e 0x1d225a9c5d91632) (w 0xd45aec3b70d8e 0x17745794b5f8742 0x1d043b98b5916aa 0x135a5b0c45d0ec6)))) (q (q (q (w 0x29d25b1c48f09c2 0x2d8c44c4a758702 0x25ac5ad4b658c96 0x51c074811916ca) (w 0x16ac11482230292 0x10742dc85c10c42 0x15641538b610832 0x25f25adc4390aaa)) (q (w 0xe145544b678d5a 0x2d8c45086ad16d3 0x21945b5c64b026a 0x2d645798b6d8b56) (w 0x11743b187410ee6 0x16e25b7c4390aaa 0x2dbc20c841d16da 0x89c17b4b6d8aaa))) (q (q (w 0xd40a44b6f828e 0x7c403a85c116e3 0x2dbc08d811f0d76 0x2d6458d8af30c42) (w 0x1d8c1fe87410ee6 0x15aa5b9c45d16c2 0x46c08f86bb0f06 0x2c6c31081f116de)) (q (w 0x106420e85b90b82 0x2db45b983f107e6 0x1b545ad82a70872 0x2d6e0e485970b36) (w 0xe5c200836d0e31 0x16ea5b6c867053e 0x1ab45714b758bba 0x2de6388871296ef))))) (q (q (q (q (w 0xa541ac4b7b863a 0x1a6a5bec1e10bc6 0x4d45b14b7f8c02 0x2dca5c0c86b0c96) (w 0x2e041b88b570832 0x15542ac8b3f054e 0x2d5e44f888b0872 0x89c5c0c6210ba1)) (q (w 0xf140a38b6f1196 0x13845b184d30232 0x4bc3ca4b83891e 0x13845b1890b026e) (w 0x191c4358b85891e 0x191c5c1855511ae 0x2d6c44f8b5711ae 0x7242cd85970aaa))) (q (q (w 0x1c8420046d58daa 0x9f413d82f88e43 0x2d6e0f8822c96af 0x185a591c5d91645) (w 0x1ad45c1c69b0bf6 0x1a3c333829d0716 0x16ac3124b878c9e 0x19c42f48b869713)) (q (w 0x11542c7864f12d2 0x96c33c4b878b36 0x1b225c6c5ed1717 0x11725c7c5eb0766) (w 0x2e4e38b8b918ed2 0x10e45918b250676 0xcec5974b959676 0x2e565ca859a965f)))) (q (q (q (w 0xf3430185cf1025 0x11743b0874b0ede 0x2e540ec800b03ba 0x166c21c8b8d053e) (w 0x21722e7c2a7171e 0x27443384b9596c6 0x2e4a5cbc5eb0832 0x166c5cb84391646)) (q (w 0x296422e4b93965e 0x7742de83b714b3 0xa7c5c9800503ae 0x166c5cb8439171a) (w 0x2bc40814b998392 0x173c1538b9895e3 0x1b5636a81c9170e 0x26925ccc1e71691))) (q (q (w 0x15c2e846d58daa 0x9fc13d8a8a9737 0x1d407d8148973b 0x2e862d585ba973f) (w 0x129425483b31491 0x110c2e54ba39676 0xeda5d3c43d174b 0x1d45b84ba98e92)) (q (w 0x51c06586c696e3 0x2eae11481f10292 0x16f25cdc0551735 0xeda5d6c1f1006a) (w 0x162446b4baf8832 0x2ece2d585b89763 0x2d025a7c1f1169d 0x1e4c3cd86b71756)))))) (q (q (q (q (q (w 0xfe41f9845c9683 0x8dc2128b189757 0x17025dac8750b76 0x14ba5dbc421084a) (w 0x1dec5dcc0ef01d6 0x2eee3ac872b136e 0x16e25dec48f15ed 0x1a1a579caf30942)) (q (w 0x2d1a5dfc2eb0c72 0x2d945b64bc1884a 0x40a5b6c4210942 0x90c28b851f0dca) (w 0x2db42dc85dd125e 0xe5c34b836d1516 0x3a40658b49066a 0x7c40a381490232))) (q (q (w 0xb340f382290446 0x190c151829f0392 0x2db62af84eb0aaa 0x1ca41b6879f16fd) (w 0x2e8430c85dd125e 0x288a5bfcbb70b76 0xbbc4b580e90622 0x8a41118b6d0292)) (q (w 0x2f0458d8b7f03ce 0x72436a84eb0abe 0x288e32182a3053e 0x2d645b6c7190f35) (w 0x176c34c4bc38bb2 0x143c0814bc58bbe 0x186434c4bc78a16 0x24bc21d8af31793)))) (q (q (q (w 0x1c643728749178e 0xe5c1b68bc30486 0x3a40658b49066a 0x8a40f881470292) (w 0xa7c16681e703ae 0x7242cc841b0546 0xdb44a84bcb978a 0x27025e6cbc31782)) (q (w 0x2f342dd8ba10c32 0x2f0c2dd4bcd978a 0x1a7c34c836d0c32 0x2f3620d8bcd0876) (w 0x12840a1896b0251 0x1e643738747076e 0x2c6c2de8b590f26 0x76c002800f03ba))) (q (q (w 0x2f2c5a58bcd03b2 0x190c51185990836 0xa8c14f81c90daa 0x18042d58af2801f) (w 0x1d0c1b686570d36 0x1ca43ac892f0f3e 0x2ef63228bbc9447 0x288c28b8bcf913e)) (q (w 0x2dfc114814901d2 0x1424275855f1782 0x233c151829f0392 0x195c34e4bc1903e) (w 0x10ec5e44bd186da 0x2f445e1892f0b72 0x191444f8add0942 0x2f341148bcb0292))))) (q (q (q (q (w 0x207c5e085990836 0x72436a800f119e 0x4a2007c2a3053e 0x2d4c0a387930dce) (w 0x16f42dc822916b2 0xe841d383f107fa 0x3c1fb800d0022 0x3e0e4829f0546)) (q (w 0x2d7a1fec4eb1455 0xf4422346e78942 0x2d4e21285b887a3 0x227a5dfc643177d) (w 0x1de42974bc18c8a 0x1b9c1db80eb0e86 0x1b9c2de47438942 0x2dbc0a186210576))) (q (q (w 0x1fb2373cbb71696 0x190c17583610d5a 0x1de6074851b1196 0xb043bc8b6b179d) (w 0x1de6074850910ca 0x2bca5b5c5ab1735 0x2f1c5ac87290bba 0x1d8c37187410ee6)) (q (w 0x1ab443646e388ba 0x23345be8ae695e7 0x2bcc32582c1061e 0xcd433e839706d2) (w 0x27fa33ec6431692 0xda418788cd16fa 0xb045df8335072e 0x2dac432864b1196)))) (q (q (q (w 0x1de2579c119157a 0x2af45b5867d1762 0x2bcc06580e90232 0x79c00786d50a12) (w 0x52406580e903e2 0x19f60e48229028e 0x13ac1fe85dd1769 0x2d642e043fd976e)) (q (w 0x1d8c3a08773076e 0x1664371845d01de 0x1d40a18bb707fa 0x1ddc5dc46e3828e) (w 0x17045ac87991682 0x89c37183f90e86 0x2d2c0a3814300ea 0x142c39446e3976e))) (q (q (w 0x17042dd8baf0bba 0x1d8c3a0877316b2 0x86a3bccbb708ba 0x1c145ac8af39742) (w 0x32c36386bb0f36 0x16625a0c22d0292 0x23321fec3fd0ef2 0xe5a3bcc8cb0d5a)) (q (w 0x1a1c1b48bb5866a 0x190c466865915c6 0x10f454787791196 0x23325dcc5090aaa) (w 0x2df41874bc78b12 0xcd41cb836913fe 0x190c46686590d0e 0x192c16087791196))))))) (q (q (q (q (q (q (w 0x166421b8a8f10ca 0x2d0411383fd1772 0x4645db8b4b0a12 0x724153829f0dc6) (w 0x1c0c10d43fd859a 0x16f45ac85ab0f26 0x1d45b8822d0b82 0x19f45a58bb707fa)) (q (w 0xa7c0e4800f0daa 0x191c3568ade87fb 0x1c4c46788d30cfb 0xcd41cb836906d6) (w 0x47c07489b705c6 0x7c40a381490236 0xa8c14f81e70452 0x2d7425081488e07))) (q (q (w 0x1c5c1b582f3044e 0x17042dd86210bba 0x1b1c361879b16b2 0x1de65db82a3053e) (w 0xfe42758b730b31 0x2d643cc87770a5e 0x2dc40a485c101e6 0x46c3bc8075173e)) (q (w 0x1c0c5a58bb70dc6 0xb341fe82ef0622 0xa9c0e4800f0daa 0x17a434143fd853e) (w 0x1b8e32186ad0cb2 0x1c0e40f88231636 0x222c44786e30b71 0x1c0c1fe83a1074e)))) (q (q (q (w 0x3e36a8509001e 0x157c2cc843b0d31 0x1b8e2ec8b7487fb 0x1c0e2f6825b0ce5) (w 0x9042ee82bf0c49 0x47c370848d0e46 0x5240658af10206 0x1de611481f1028e)) (q (w 0x19bc56fc36d072d 0x1de43718b7f125e 0x146416681c907fa 0x2ce4290850d0a3a) (w 0x1f623bcc64f0e06 0x22225a0c86f166e 0x2dce322848f021e 0x77440187cf0b7a))) (q (q (w 0x16cc3124b7583ae 0x27443394b7d8cd2 0x15ac22e859893a3 0x2d965b28b949773) (w 0xe5c4e8831d16f9 0x2ee41fd86c10676 0x2dd4286851d076e 0x1db428485190a42)) (q (w 0x1b9424687450ece 0x52406581030dc2 0x724153829f028e 0xb3412c822903e2) (w 0x2d045ba87790a1a 0x1b9628485190a42 0x2d923a2c0cb15e1 0x22625b2c8cd0c8e))))) (q (q (q (q (w 0x2df603484d509c2 0x17025e4c0490751 0xde41db83970cde 0x1c3c36087370e7e) (w 0x123c5804bcf8dc6 0x2d965e38b6497a7 0x3545e786531712 0x2d0428e8abd01ae)) (q (w 0x142428c852116ea 0x2f1e08c81c91696 0x86c38586c50251 0x2dc411685bd0b56) (w 0x2d2c5e3800300ea 0x2ef442e4bc78392 0x146409a8b64977b 0x2d943298b8896cb))) (q (q (w 0x3440678bbd179e 0x50c03a80e915e2 0x14741668bc7028e 0x14642908b751682) (w 0x3460e48b4b0a12 0x89c310836b05e5 0x1b0c0a485bd0e2e 0xa7c371874516ba)) (q (w 0xe5a5aec11b0546 0x8b42e082f10cde 0x1b9c5ae807516e2 0xa7c1518b4b01a2) (w 0x1de428e82cd0392 0x14642908b4116ea 0x1b5400786e50a12 0x17b44c38702801f)))) (q (q (q (w 0x225c59b87e281a3 0x142400785190a42 0xf54084878e8dab 0x138426c890b096a) (w 0x1b9e08c86e5891e 0x2bda381c8630c96 0x1de6247814301d2 0x1c0e32185090e06)) (q (w 0x1c5a5aec5f70405 0x1d41cb86c30672 0x3a4462814906e2 0x138437284b50c8e) (w 0x123c43d880f117e 0x1de408f811b0232 0xa7c1518afb0fc6 0x1b9638186430a12))) (q (q (w 0x2c4c062809d0f1d 0x3bc0a4806d039a 0x2ba40a447038192 0x1c0a574c0711696) (w 0x21ec4078abd08fa 0x1aa44ef4703973e 0x3a4175847d13bf 0x1c0c0a3814300da)) (q (w 0xa7415387c515d2 0x146c3f183610c86 0x1c0e43182c11186 0x5242d6849f0c49) (w 0xbcc18d8227041e 0x1c5c1b582b9072e 0x27ea24fc2a3053e 0x1b0c24f45ad80e2)))))) (q (q (q (q (q (w 0x1c0c5cf8ad30b5a 0x203c45f86e5112e 0x1b540e488c310f6 0x1384485449f801e) (w 0x123c09b812f0f1e 0x1b5644b864b16c6 0x83c372c0330459 0x1b0c03a88bd0292)) (q (w 0x16b443d880f0236 0xaec03a86c28e07 0x1c5c3818b6f028e 0x16b443d880f117e) (w 0x230c57d87e28e07 0xdac1cb833b0672 0x225c36a88630e06 0x1b56151829f0392))) (q (q (w 0x1c0e07780d70949 0x1b0c37d81ff1695 0x1f8a4fdc7170e26 0x2ba40a4836101ee) (w 0x230c3218abd00e2 0xb3438189fb165e 0x2e7c43d880f117e 0x2bee43182c10392)) (q (w 0x128c30f85d11179 0x1d4c22e83cd0832 0x3bc4db86c70eca 0x51c0a18071044e) (w 0xa9c43d880f15f6 0x2e7c21c82a3053e 0x12142b54afb8392 0x1d7c30086250d36)))) (q (q (q (w 0xe5c179831b041e 0x1e343d3836b0572 0x2bec5698acf13f6 0x155421c86d5173e) (w 0xa7c15185970b36 0x203c45f82cd0392 0x7c3c746d590f6 0x2e2a3afc0190046)) (q (w 0x127c36a49fb84ba 0xff41bc400f801e 0x24bc3878737093f 0xe6c18b8ac50dab) (w 0x2df41104acf873a 0x2bee5ca82c1061e 0x10f454788cd0c8e 0x2bea5b2c5551456))) (q (q (w 0x2d2257dc6470b12 0x22843228b6f821e 0x2a3c57d8b718fda 0x2d942cc8b55086e) (w 0x8bc0f3807716ab 0x9e41b982810456 0xe7419a8119159e 0x2d52567c39b06d2)) (q (w 0xa04115813503ce 0x2ef436a827906e6 0x51c0a1807701d2 0xda419a8ac5159e) (w 0xe741a4839b062e 0x1f9c5b985b88dab 0x19b436a85dd1136 0x147428685210cde))))) (q (q (q (q (w 0x2bca336c39d0a12 0x7ac132822b1696 0x1cdc39c870f0e12 0x2bd41fe46d5958a) (w 0x143c28f87550be6 0x1cb439f879306aa 0xde456286c10e2e 0xe6c1ce83170daa)) (q (w 0x86c3868748959f 0x2edc5a58ba11652 0x2b3c0f582650456 0x1d41184acf873a) (w 0x2d043364af383e2 0x12c2336c5090a42 0x190c24783b109c2 0x1774467889b0b72))) (q (q (w 0x2eac2cc4af58bb2 0x15ac2cc4b5589d6 0x2d5429783ef0836 0x1ccc3b687670eee) (w 0x2d961aa872d0e62 0x2ec43258b85113d 0x1964356891c96e7 0x21945b98643119a)) (q (w 0x5ac545816902ce 0xa04117807716ca 0xb34119828706e6 0x59e1ce839b062e) (w 0x16e41a38b6d0be5 0xe841d383f11682 0x19b457a8167159e 0xc5c5628509059a)))) (q (q (q (w 0xbda0b3c39d0736 0x2ca415d811b044a 0x1b0438b873f0d86 0x2dba0b4caf3158a) (w 0x1b8c3f3864503ce 0xd245a081691136 0x142428e85210cde 0x2d543a14169866a)) (q (w 0xbc43a081430ec6 0x8ac2e08bb71652 0x2bcc56281eb04ca 0xfdc5dc416b8b5a) (w 0x1af428f87610f1a 0x2d9436087190a1e 0x1dc0b48af502d6 0x16b4560836f06e2))) (q (q (w 0x2b1428482cd02ce 0x59e1ce839b062e 0x86c382849f0e51 0x2e842dd86191696) (w 0x2bbc0f582650456 0x146418b8ac50daa 0x5a6285851b0a2e 0x1adc0a180d50c49)) (q (w 0x1cb4250849d15d2 0xd542dc86430582 0x8e42ee88cf10ce 0xb340b485d90bbe) (w 0x2bcc18b8335158a 0x2baa0b4c51b0a32 0x1a1a0b5c88b0c86 0x127632c83f78d5a))))))))) (q (q (q (q (q (q (q (q (w 0x2334465849f8c86 0xa1c1b982811516 0xcd4284816b02d2 0x59c28c839d0736) (w 0x12840a1416b801e 0x99411585c105e2 0x4c398835503d6 0x2b4c2d6831114ba)) (q (w 0x146428d816b05de 0xcd418b8af302ce 0xb341ce839b158a 0x190c5e04167801e) (w 0xbc6088879482d7 0x52411880e91731 0x123c08784b88cdb 0x59e0e481668dab))) (q (q (w 0x1a723a0c9371691 0x77c5e4474386d2 0x2b4e19a839c94bb 0x1d92574c135061d) (w 0x2e8c22e80ef136e 0x2bae59d807100ee 0x2bac33683351649 0x2cec5cf8b8f1646)) (q (w 0x10743644af58872 0x1cbc1aa46c98832 0x90411c8763073a 0x1cbe03b8aeb08ba) (w 0xb343978ad30cd9 0x1d9422e472f973e 0x121c0388077136e 0x1cbc07b84a50292)))) (q (q (q (w 0x165c21c8af50d92 0x2b145cf8b3b0b36 0x13d42db86708e5f 0x26dc52487590946) (w 0x8c4117870300aa 0x2e7c5918aeb028e 0x2bba57ac4391676 0x8bc18b828103d6)) (q (w 0x2a4c1ce839b0462 0x10e457a88cf15d6 0x2cec2cd85970d92 0x1a72549cac5173e) (w 0x4d41884aeb8abe 0x4640a180e905c6 0x8ac0f38b7115f6 0xdcc1b782811516))) (q (q (w 0xda43878279050e 0xe6c59783350692 0x3c5918ac5073a 0x10e45cb845d0ec6) (w 0x2bd60b3859b0b2e 0x2bd457dc34b0739 0x4a257ac077001e 0x2b0414087130dd2)) (q (w 0x2c8c562839b165e 0x524065822f00aa 0x8c40f586e9828e 0x59c0078af5164b) (w 0x2ebc20c8a5895eb 0x17041408afc94b3 0xc5c562822b0dc6 0xfd41b98aee95fb))))) (q (q (q (q (w 0x1d9c5d5845d0ad6 0xd5439687310eda 0x10e45628afd03d6 0x1af410d456b862e) (w 0x1c4c1d385ab0e0e 0x8ac37185bd0502 0x1daa35ec39b158a 0x107c041845d0db6)) (q (w 0x4c1f8845c883f 0x13dc0a886f30ece 0x50c20f816f01a6 0x1af40f38b4901d2) (w 0x1dc52c856b068e 0xcd418b866d00e2 0x2b14166839d0736 0x166c2cb843915e6))) (q (q (w 0x59c007816f82d6 0x17742dc43f195ea 0x195c34d441f8bb2 0x12dc215855289ef) (w 0x15ae302897c8aa7 0xb3439786431525 0xd7c2fb89208d7b 0x3c35e46db8c86)) (q (w 0x30a0b3c3f102ce 0x59a1f8c0a108d6 0x1b9c3bc41678392 0x4cc3c746e78c8a) (w 0x2b245658b130e5f 0x18343554731839a 0xab415589a91536 0x1ba403b87c50e62)))) (q (q (q (w 0x165c3f184550aaa 0x146457d83490b36 0xe6c1b483351022 0x183632381c9073a) (w 0x230c32386e7112e 0x7241ce8335093e 0x1ba6103830e8dcf 0x8bc431862f0232)) (q (w 0xda4560866d028e 0x1cc601183aa8cdb 0x242c58284d3003e 0x123c27085390a96) (w 0x2bec30687e3112e 0x155432388c11022 0x72437385090b2e 0x18345bb88c28c1b))) (q (q (w 0x1b9c28485970aaa 0x3c0e4839b06d2 0x97c503460d82ce 0xc3c03a82070456) (w 0x192c16081350cda 0x23141b8837310c6 0xe6c1b483170c1a 0xb340e4839d066a)) (q (w 0x59c40788bf001e 0x106420e88e0801f 0x1d543cc85f082cf 0x19b63d386008c1b) (w 0x1e3a373c74f0eb1 0x1d9e23e8b131506 0x1d9a3bcc3491301 0x7c42de4767839a)))))) (q (q (q (q (q (w 0x32c3a28b5f11c3 0x16ac0a381491736 0xedc21f8984940f 0x89c2de8a8f1516) (w 0x16ac50380750452 0x21cc40382cd114e 0x229a4c2c49b1152 0x19bc5a481e71742)) (q (w 0x43c4c2839d066a 0x148428e850d0fbe 0xda44ff49858c8a 0xd6419a8607072e) (w 0x2614456849f0d5a 0x2caa4c2c8091156 0x1d3c3d08603053e 0x2aec547843f079a))) (q (q (w 0x229c42f85ad041e 0xd62503c68f0c92 0x127c356897d0c0e 0xa7c1518b9294b3) (w 0x2d22549c597054e 0x2e4c087828112f6 0xcd41a480770fbe 0xe741cd8b2515f6)) (q (w 0x29644568a939526 0x281c4c285970aaa 0x191440388091156 0x2b0619d8ade930b) (w 0x2b2e14f82a30e2d 0xe6c1a48373125d 0x2b04565839d15bf 0x147428683fd0eaa)))) (q (q (q (w 0x2f2c5e64af58c9e 0x2bee151829f0b32 0x2dfc1148a230291 0x288e151829f168e) (w 0x2bf608783611691 0x147c5db87df03ce 0x157c5114b258c8a 0x288e57a8afb09d6)) (q (w 0xe6c1b88373159d 0x2bd44568b251446 0x22a44398807059a 0xe6a567c6450936) (w 0x2e1c56f4af586e6 0x201c4b48b2f172e 0x166c21c88a910e6 0x3c45285970ab2))) (q (q (w 0x16e42d588a695bf 0xa9c59f8b610832 0x156456f816f15f7 0x2b3c2cb859b0872) (w 0x21cc24d8985115e 0x127a4c2c00f114a 0x146c45687df06c2 0x29644564acf8a32)) (q (w 0x1af42cb85550b9e 0x22ac3478a07159e 0x261444988a51012 0xdcc0b44a59801e) (w 0x288c1ce839b06e2 0x146428b88ad0c86 0x5a64548873100e 0x1b24153843916a1))))) (q (q (q (q (w 0x5a435e85970b36 0x224c52c88af15ba 0x22944548873130a 0x201c5494169801e) (w 0x229a4c2c6450b2e 0xdf42fd885f1576 0x20244558aa912fa 0x1ab436d8a070d5a)) (q (w 0x15544c28a07915a 0x22940b485090b2e 0x1ab436d4985801e 0x1af42e78a069447) (w 0x155434789851126 0x22940b485090b2e 0x21cc57d45cf801e 0x165c2ac859b0872))) (q (q (w 0x126c0b7849b0a12 0xd845a2416f8a12 0x2e7c35e86c902e2 0x22b4321816f1126) (w 0x173c4578adf0ab2 0x14242cb859b0872 0x2294439880702d2 0x7c3d1400f801e)) (q (w 0x5a645580230032 0x19d2007c1c9001d 0x1ce41bc416f8ca2 0xcec1b5839682e3) (w 0xf5409b84d88b9f 0xdf435246bd8c96 0x1ce632c86ad0db6 0x24ba4c2c339072d)))) (q (q (q (w 0x12142514a0797a2 0x2a4e5a8859894b3 0x1802567c5ab0b79 0x10fc2e84adf8f4a) (w 0x2bee10785ab1576 0x2c9608c83c509a9 0x2a8a594c4390b2d 0x1b6c571897d0532)) (q (w 0x143c28f8b509657 0xd642fb8684967f 0x7c52e4b4184aa 0x157c2ac8754968b) (w 0x157c2ac87589697 0x2b662428ad896ab 0x2c425b0c361177d 0x16f2588c8d50046))) (q (q (w 0x16244504b658446 0x2dbe28c859696db 0xb045b8c135122d 0x2dd622c859a96e7) (w 0x23525bec5210b2d 0xb925bfc5e70d42 0x2dfa5c2c1e303be 0xf1426e4b7f8bc6)) (q (w 0x925c4c119170f 0x1cc25c5c10f0222 0x30a398c3d307aa 0xd2c1cb4b938556) (w 0x2ec608483aa972b 0x134a485c48f1215 0x2e2a5dcc3d30b0e 0x268420a4b8b8212))))))) (q (q (q (q (q (q (w 0x2ef61d783ab03c6 0x12da2d7c5e50b5d 0x258c5314bc18212 0xb9a268c2ef09a2) (w 0x2f041d548ef91de 0x242c24783d507ba 0xf5409b84d492c7 0x2f261e183ec978f)) (q (w 0x62a5e5c64f0d31 0x152447f4bcd811a 0x27c0614bcf8bea 0xe1c3514bd58556) (w 0x274c1734bd78c0e 0x27405e4bd9821e 0x23bc5ae82e497b7 0x2d7631886350d0a))) (q (q (w 0x1f4a390c7210551 0x134a5e9c82f17a6 0x2f7624784e112c6 0x2aa5efc4391455) (w 0x1174150806f012e 0x1d841218013010a 0x3bc15f87150da6 0x128c2528625076a)) (q (w 0x2cbc5ef84850ca2 0xd241ce40858872 0x2942055cb8d012f 0x2f7c042848501ee) (w 0x15545ee882f0156 0x16ac2cd8597172e 0x20e43f7882b106e 0x191c34782cd0fe2)))) (q (q (q (w 0x3c41a858f0d6a 0x2f4c270882e810b 0x21428485190a42 0x2e741cd4085801e) (w 0x21ba369c36f057f 0x2e9c2cc4b8d9676 0x1e9c30185ca974f 0x2c342698719078a)) (q (w 0xf32586c48f09c2 0x172c5458bd380b2 0x1c643a987a70c06 0x1944279862503b6) (w 0x1b4c5868b8d1456 0x15545978b230b56 0x166a055cb970156 0x84c17946d39652))) (q (q (w 0x85417b4b0d86de 0x1c4c3618aaf1653 0x10dc2e54b8d8e2e 0x2e9e5d38bdd8876) (w 0x72404282ef0621 0x146457c882e810b 0x2dcc4144af98a12 0x165c055883696e7)) (q (w 0x191c34786d30b36 0x2dcc57c800f106a 0x3c042858f0d6a 0x19442f58bde810b) (w 0x165c33a86790b36 0x2143e9834b0a42 0x3c41c882b106a 0x2162c786b50d1e))))) (q (q (q (q (w 0x180a055c6031515 0xe40614af98f3e 0xa941ce4039818a 0xf2410a85d096e7) (w 0x2f7e2bf84d28793 0x2125f0c12d0f1d 0x3ec25440858392 0x17ec2e64be3876a)) (q (w 0x2f9e0e189ee97cb 0x292535c57b14d5 0x2960d781ad052e 0xfc218817d0129) (w 0xa5e05f80c504d6 0x1a0a218c64913fd 0x17ac33b4be98d66 0x2fae00c878a8cef))) (q (q (w 0x2fb62d585e90b71 0x8825f7c21d0609 0x2faa5f8c069052a 0x80a5f5c023003e) (w 0x1cfc1dc4bf3877e 0x22c0634bf58d6e 0x2fe624884b897ef 0x1e2a543c299150d)) (q (w 0x13625fdc12b0262 0x4143c54bfd891e 0x2fce5f984b297ff 0x300608881090f15) (w 0xc12601c0650441 0x11042234c05840e 0x111e2728bf28883 0xba2499c4df1265)))) (q (q (q (w 0x14fc3444bf3888e 0x302609b8bfc980f 0x60a5ffc10b17fd 0x165a0c9c1930336) (w 0xe72605c50d0aae 0x2b0a4fdc34913f6 0xbe417a8ad70426 0x303623c85a69587)) (q (w 0x13cc2524c0f89c6 0x76c1794c1189d6 0xe8c4f54c1383b2 0x4ec2634c15874a) (w 0xe841d283a3129a 0xe9407e84a6929b 0x6ec0a14c178742 0x306e32786249833))) (q (q (w 0x307625880470969 0x166a60fc20f05ed 0x146459d4c21837a 0xb9c1628a5c9847) (w 0x3d40a142e385c6 0x50a613c1bd184b 0xb8c25c4c298392 0x277607b89dc85c7)) (q (w 0x167a615c6070d4d 0x12ca616c47909c6 0x16e2617c10d077e 0x1682618c3a70742) (w 0x11fc2d24c3388f6 0x210a61bc6b3186b 0x1904321886f182e 0xe941d189889873)))))) (q (q (q (q (q (w 0x30f618d8b2c9877 0xe9c1d282b30c49 0xe941d184c6987f 0x18142bc86a69883) (w 0x31161a182d89887 0x11340d94c4781fe 0xe9c1d08994889b 0xe9c1d18afe9893)) (q (w 0x31362be86a69897 0x313e302858b0d4d 0x3146320854d0d15 0x24361a582b31219) (w 0x295a629c4790b41 0x138c4814c558d62 0x31663208a9498af 0x2f5a487c2b3121d))) (q (q (w 0x305c4374c5b8cb2 0x317e1b8839498bb 0x23c2630c3d309b1 0x30ec43b4c6381fa) (w 0x319e1b8839698cb 0x31a625a842b096d 0xe5a2a9c5530969 0x7242cd4c6b868a)) (q (w 0x31be153839a98db 0x1a6a638c5fb0b95 0x7442d34c7386e2 0x134c03384d698eb) (w 0x31e61eb84d498ef 0xacc63dc37105e9 0x31fe2bd859e98fb 0x1a7a640c12305e9)))) (q (q (q (w 0x19045834c8386e2 0x321624784e1160f 0x312643c5871639 0x18dc63b428d851a) (w 0x15dc4914c898c62 0x322e0dd83969247 0x138c58e4c8d8696 0x11cc2d04c8f8aee)) (q (w 0x324e23c85a49923 0x3dc64ac0770291 0x73c0e887d90f76 0x312c4154c97836e) (w 0xe7242cc85910fe 0xa2c30b4c4b837e 0x326e2bd85a09933 0x141a64ec56d12a9))) (q (q (w 0x306a64fc56f0cbe 0x168260dc3a7074a 0x31f2650c545039e 0x15f463a4ca38246) (w 0x32960e48c6298eb 0xb5a653c3450cf1 0x2340634ca9868a 0x1ab462d4cab88ee)) (q (w 0x2caa656c64718b7 0x312443d4b2b8d5a 0xda40e18396995f 0x26be24a89ae9963) (w 0xe5a659c49509ad 0xe141874cb58686 0x32e6325830e996f 0x130c31288730562))))) (q (q (q (q (w 0xe8c1b486970d26 0x32ee42c83a7074a 0x27ca65ec2830c05 0x17ec32c89f38c92) (w 0x172c445888f0aaa 0xe8c61189890986 0x32fe42c83a7074a 0x330629f86410961)) (q (w 0x15aa661c5750d41 0x1c1c10d456b8af2 0x4e41908396998b 0xcdc15a82d90c4a) (w 0x7d410b87050e1e 0x2a3c2e585bd0506 0x131c43d8c4910fe 0x220c3fd83a50746))) (q (q (w 0xbbc1d383a1001a 0x223a663c87310b2 0x2164326869113e6 0x2de2348c5fb0aaa) (w 0x1fec5bd83970632 0x216417780111106 0xe6c65d837896f3 0x1c2439b82170546)) (q (w 0x2de411b87150e4a 0x21641778011001a 0x21ba006c283040e 0x4e443b84a709ca) (w 0x1a44312800d0392 0xe941d185cb0ba2 0x130c08c83a70742 0x21cc1d283a3098e)))) (q (q (q (w 0x192465b400d998e 0x36006887e8d23 0xd841754b7989c2 0x21641608c39196f) (w 0x308c27188769873 0x16f40f38c391116 0x210c00683a710f6 0x3dc3ec80e9182e)) (q (w 0x21bc1d283a1094e 0x1f41f6400d96f2 0x30e647c82f696f3 0x7c00c80230f21) (w 0xdfc55f4cbb913a 0x9544d489d3157f 0x2602663c2ad0556 0x2c3417b836b0196))) (q (q (w 0x13ac2004cc985e6 0xddc4974ccb884a 0xa0c10b4ccd86ea 0x2a42667c5cb0ba2) (w 0x4f42cc4a9188ca 0x275e28c89d699a3 0x3272513c0db144d 0x58a64ec533092a)) (q (w 0x11b400f4cd3865e 0xdf42184cd588c2 0x335e47c82f48863 0xc9412a4cd98246) (w 0x336e343868304ea 0x2f7a400c80105b1 0x247a5efc647092a 0x10dc1e7491f8a7a)))))))) (q (q (q (q (q (q (q (w 0xdc42ae895e99bb 0x337e09182f692bf 0x33860eb81db1951 0x25a2671c55d11b9) (w 0x339e25c8ce58a12 0x202c03683b114a5 0x1744007822d078a 0x203c2de87ef1026)) (q (w 0x7643128483100e 0x193c0ee81d703b6 0x1c8c24483cc99d3 0x204c2e685d10bfa) (w 0x17ac1db873f0e96 0x18944078b1b0b7a 0x2c00281db03b2 0x205c3fd81dd03ae))) (q (q (w 0x180a005cce90c9e 0xedc1e3873f0ede 0x16f42f58a8f1516 0x7644078b1b1026) (w 0x8ec0ee81d7000a 0x13844b18a54800b 0x1af43c0423b8c8a 0x201c24784e10476)) (q (w 0x200c00581d5000a 0x1dbe270890a8477 0x1dbc403800b0009 0x3a002c23b1006) (w 0x202c273823b897a 0xf141f686170d62 0x17342e883b10bf6 0x2c6c40985bd0bd2)))) (q (q (q (w 0x1b43d8847d101e 0x2b14116829d054e 0x126c0ee81d703b2 0x1fbc002800b1046) (w 0x2e09a830a800b 0x1b6c2188be51025 0x20640ea81d90d5a 0x756002881f03ba)) (q (w 0x204c3b48ba708b9 0x7242cc85f30f32 0x8b403b823503ba 0x157421181d703b2) (w 0x203c00785bd0b76 0x75c3f781d51046 0x185a0eac00503ba 0x16ec2f4881317ca))) (q (q (w 0x7740eb81d9101e 0x2b1414e84790d66 0x7544058005103e 0x18b407340058fde) (w 0x6ec036814883ab 0x139e2aa84c4846b 0x131236dc5e90b75 0x1da43d247819236)) (q (w 0x1a641fe860108ba 0x7242cc85970836 0x7644b547b18aba 0x143fb87ef83b6) (w 0x76c0ec8cde901f 0x2b8240cc0050fee 0x203c4118c1306d2 0x337c00287f7100e))))) (q (q (q (q (w 0x76c0ec80050fee 0x1ab440788229217 0x1554353480f9216 0x18dc26e490b8bf6) (w 0x193c2ae86989237 0x2b162f8867292c7 0x17ec31b8b870ba9 0x7643538a5715c3)) (q (w 0x1ac42c4864703ba 0x2e1e27184d69637 0x204a5f2c4e309a9 0x2c6e40c88071636) (w 0x7643538ae10d49 0x212570c64703ba 0x2b8430586ab0c52 0x1624323880f103e))) (q (q (w 0x2c6c4058819100e 0xbdc08c8c1306d2 0x1fbc41181db03b2 0x1640980050fee) (w 0x1fca042c1b90291 0x1fca0ecc00519c2 0x252a3f7c00513ee 0x76c16d47f7866a)) (q (w 0x203e00287f303ae 0x1f3a409c5470d0d 0xcd41a186870a9a 0x252e0748a3e9033) (w 0x190400288190fe5 0x122432a86249033 0x14ba51fc1dd03b6 0x15744d24ae18836)))) (q (q (q (w 0x12042728a949637 0x207c3f788030c82 0x1acc40c4a9583b2 0x77454a86250c9a) (w 0x76440f87ef1006 0x76c0eb82d701d2 0x202c00287f3101e 0x16a2405cb1b03bb)) (q (w 0x262240cc47909ca 0x186e1fe84370c36 0x2b8420d87750e46 0x3d451f81c90b32) (w 0x205c3fd855d101e 0x143f987ef03b2 0xfda0eec1dd1016 0x3d419a87cf0a9a))) (q (q (w 0x208c32c82db05ae 0x19040eb81db03ba 0x76440f87ef1006 0xe720ebc0050fe6) (w 0x76440f41db8392 0x7764fb880283b3 0x2bda1fbc5f70d11 0x15343fdc48f0c82)) (q (w 0x201c27081dc9017 0x77600287f303ae 0x201c24787ef1005 0x24f40ec41d783ae) (w 0x203c07480f50f9e 0x143f981d703ba 0x2c4a002c7ef1006 0x22020ebc1d308f6)))))) (q (q (q (q (q (w 0x191436a41d98d62 0x1b563258c0883bb 0x2e3a3e7c5d91995 0x1ac43fe47ef8a46) (w 0x1ce632487388fe7 0x2d723fec64517b1 0x190c55548038c4e 0xb8e32282e2900f)) (q (w 0x342407c6431681 0x27845f940d184b2 0x1b2620d86c8902f 0x59a40fc41b172d) (w 0x191c59541678a46 0x205e32288169047 0x1002440c1ef1259 0x26524fbc50b0a2e))) (q (q (w 0x3cc58449958b56 0x8c5a24a3f800a 0x12e40248202952b 0x2efc344863704e2) (w 0x153408783611272 0x2e6c4c042718c82 0xb5c13e83170196 0x264c17b822b05b6)) (q (w 0x2606002820f0566 0x2604115825b05ad 0xb6a4c0c20f0566 0x216415989810056) (w 0x1e84301498185de 0x2bde0fc82da9557 0x2c2610880710459 0x25f2595c00517e9)))) (q (q (q (w 0x1ac461a4b418d5e 0x2c5658a8682968b 0x24e632d853b1271 0x2d76245811d098d) (w 0xbca5b4c64916d1 0x17325c7c3170632 0x9fc13e89919322 0x2efe0918144972f)) (q (w 0x18fa3afc8c10ebd 0xd7c3444bd98c92 0x13942cf435f8bee 0x32c5af4bf388f2) (w 0x2fd60028149028e 0x25fa604c11d0989 0x2374261811d078e 0x1e0c2b3497f800a))) (q (q (w 0x4445d84c138e52 0x12e41ed84b49763 0xaec17b4ccb9762 0x27142514cdf824a) (w 0xd43bc4ce18a46 0x1425284a30cea 0x33a612c81fe8ef3 0x30e2675c6f903fd)) (q (w 0x17ec14d4c398246 0x16e413085f299db 0x1eca677c61f0b7a 0x1f2400f80190046) (w 0x191c2ba84dc99e3 0x11cc2a285a499e7 0x330626f8cc099eb 0x33de23085790b49))))) (q (q (q (q (w 0x1d5a67cc0fd0f79 0xd2433a44f389e6 0x2dce0e28b7299f7 0x1352526c3871499) (w 0x2de267ec05b00be 0x1ec5e44b79877e 0x158434c4bc9802a 0x23d434d4cff8caa)) (q (w 0x34063a983ce91eb 0x142b08563125d 0x341615a868c9a07 0x341e23a84690031) (w 0x12e2684c6af16d1 0x165a315c62b0c76 0x270220dc5990836 0x1452f463b800a))) (q (q (w 0x211600288449383 0x21d252fc005154d 0x1435b4875800a 0x4e00280128d6f) (w 0x292235dc0050d75 0x143634a49800a 0x26de00289b68d8f 0x1c5a361c0050d85)) (q (w 0x1438c4717800a 0x1c4e00287128e33 0x1c3a360c0050d81 0x14121470f800a) (w 0x2a9e0028ba28487 0x281a55ec0051579 0x144974a07800a 0x2dee0028b7a925f)))) (q (q (q (w 0x2bba565c0051595 0x145dd4aef800a 0x2bc60028af09747 0x2d7a3a2c0050e89) (w 0x145e14b5f800a 0x2abe0028aae9777 0x2b0a5c6c0051719 0x146644ac3800a)) (q (w 0x33260028ccc9787 0x1dea002c0051001 0x2006570877b8e56 0x1e82570c6c30e2d) (w 0xa944974ccd936e 0x108c2f94d0b96a2 0x7bc2d589950b76 0x1e435b86ca9a1b))) (q (q (w 0x1c4c38382168d97 0x6400f87ac9a1f 0x1002688c8b70046 0xdac5654d138d8e) (w 0x2df268ac397073a 0x18842e64b7d8386 0x4bc26b4d1785ee 0x62a68cc4970c96)) (q (w 0xb6a0c4c189031e 0x14140b1418f83de 0x1dd429540e581ca 0x90c0b845058e46) (w 0x156c2ab875882e3 0x347613f86009a37 0x347e29380ff1425 0xfb2690c37d0d55))))))) (q (q (q (q (q (q (w 0x348e1df84b30076 0x44632281110971 0x1cfa640c2b31901 0x1d3c1e74d258d82) (w 0x18d44774d278eb2 0x190c3424d298c4e 0x264a695c5e10bce 0x270434d4d2d841e)) (q (w 0x1d7c0f789b89a5f 0x103c20486890a12 0x512698c5e10826 0x178c6264d3381fa) (w 0x34de1078c389a6b 0x34c269cc20f045d 0x34ac44e885301fa 0xc22698c5e1180e))) (q (q (w 0xbe2601c3071806 0x192c31f4d3b8d2e 0xb042f285e7091e 0x3c4294d3d8c8a) (w 0x34063638d009a7f 0x35064688c510fd1 0x166a6a1c48b0c49 0x191444e4d458a12)) (q (w 0x179c24084830c7e 0x179c4fa45e58bca 0x7340b149f58bc6 0xeaa6a3c1b3036a) (w 0x2632023c04701ba 0x34ac4684d498392 0x21c419a834b10a6 0x344a6a5c29d073a)))) (q (q (q (w 0x15042d24d4d8872 0x35460e4839a9a9f 0x48c572cae513d5 0x33062478cc09aa7) (w 0x2344345859d0d09 0x179c1ca88db066a 0x16762aa829d0bc2 0x3502342ca770971)) (q (w 0x179c19a8343068a 0x2b9c46a4a778bc2 0x130417c4ae786e2 0x2b9a6aaca8f1a83) (w 0x2b9e2f185e706d2 0x355e12f82650b75 0x2b9c1b8864711a9 0x179c3238cc295cf))) (q (q (w 0xd141ca4cc38bc6 0x356e09a83049ab3 0x357619b83410e31 0x357e15a82b714bd) (w 0x25aa6b0c34505b9 0x1d4a5c0c20f1702 0x24ba6b1c3cd0d8e 0xda46a34d658692)) (q (w 0x359e16083129a8f 0x2b9c6a84d69860a 0x49c5304ae7853a 0x97c1ce4a618796) (w 0x26dc38981c91ad7 0x35441b5836f14c2 0x175c57388ab19be 0xb4464829d110a))))) (q (q (q (q (w 0x21a41078d390456 0x232414e864915cf 0x1a8c1c28ae69adb 0xa742f185e71ada) (w 0x2b9e309883b1192 0x35b60fd86fb0e25 0x35be324838514ad 0x178c6b8c3691899)) (q (w 0x83c6aa8d369ae7 0x35d41c288689aeb 0x330c45588c91a6a 0x330e460883b1ae6) (w 0x2b9e57388b70c26 0xda41b88d5b10d1 0x356e0db839a9a6b 0x235446483c51701))) (q (q (w 0xb926b9c83b15ce 0xb926bbc6270c6a 0x35dc26e82b10c5a 0x8ac19a885303ce) (w 0x35cc62f896b1a5a 0x2b9c46a8371053a 0x35ce464883b041e 0x35cc6bcc55511d9)) (q (w 0xdc4464883b041e 0xbe26b9cae711aa 0x35cc08c883b041e 0x2b9c46a83711192) (w 0x22da6b9c2ef0622 0xe6c2718d7b8392 0x29b46bd4d7d853a 0x6dc30a86131afa)))) (q (q (q (w 0x29ea6bdc29d0736 0x17842f38335068a 0x4d46b3830e94f7 0x23546bd83691a6a) (w 0x35cc434864b15ce 0x271c47782029acf 0xda43138395066a 0xa7412583050616)) (q (w 0x14240c98c929ae7 0x21c468861312d2 0x22dc3e483610216 0x6ec0e481c50fd2) (w 0x34a419a839d036e 0xa74098812b0e7a 0x64e6b98ae711aa 0x11ec6bdc087017d))) (q (q (w 0x1fa445b87c914f2 0x6ec0e481c5066a 0x4ac39e839b072a 0xda40c881a30262) (w 0xa746b98193060e 0xecc0778d128323 0x142444e84a3094a 0x7442d385a509ca)) (q (w 0x158401388b71182 0xf2c1e385550aba 0x4ac26384c50e7a 0x22142eb81190262) (w 0x353c670889c8327 0x2a5c2aa85611382 0x193c46d83490676 0x1fa445b8d2b11a2)))))) (q (q (q (q (q (w 0x6dc0dd81c9066a 0xc3c1b4839b072a 0xa7444285e50326 0x185430982af1192) (w 0x359c455824f0496 0x8aa2f2cae711aa 0x2cbc0f38cfb14be 0x5e44688b490c9e)) (q (w 0x3dc07787e912ba 0x129446083b501d2 0x6bc2d285090946 0xa7444285d70bce) (w 0x1854309883b1192 0xabc57388d503a2 0x5e644e824f0496 0x355c118813d0739))) (q (q (w 0x2bcc4db871303d6 0x47402b88c10b56 0x13145e884c306e6 0x175c0bc85550b3a) (w 0x20ec464829d110a 0x2b9c46a8d671156 0x16760dd8d4a82f3 0x5e4695c5411031)) (q (w 0x744309859d0fd2 0x5e6127824b055e 0x5e42418d2b1139 0x359c45582af03a2) (w 0x92c309859d0fd2 0x267439e4179849e 0x54c04e80b5066a 0x6bc0d9839d0a12)))) (q (q (q (w 0x22dc2c681c91636 0x16743f48179039a 0x179431382fd05fe 0x92c0c882af0c26) (w 0xa74209840f049e 0x359c4558ae711aa 0xb5c0f788c0816b 0xc140c9862302f3)) (q (w 0x7143e4883b0626 0x29ec1ca839d06d2 0x2324429829d0c4e 0x22ac57388d50c2a) (w 0x22da0c8c6131ace 0x23440e4883b1a62 0xe6c1ca8335068a 0x644189830706d2))) (q (q (w 0x184c05a8853053a 0x2e046a088ec816b 0x20ec0c8c20f06e2 0x235446480b510d2) (w 0x2d66b388ab15ce 0xb044298a7b02f1 0x20ec309819110d2 0x22ac57388d51192)) (q (w 0x2d431782b11ace 0x5e602e8220816b 0x88410f80690da9 0x2bba17ec4e10327) (w 0x352c1ce859d8cde 0x15740e48b1b17a2 0x2522f2c29d0bae 0x74440c80bf0a82))))) (q (q (q (w 0x16e42ff85e5116e 0x16ac4ca8a8b03d6 0xfb41d886131182 0xabc23e81790812) (w 0x18c03480150496 0x93c17e88ab0442 0xa7405a82070456 0xe6a034c8c91076)) (q (w 0x22dc2c681c91a8e 0x94c347806909ca 0xabc14e8413081e 0x18c032801b0496) (w 0x93c05a82fd0442 0xe1430986a280d3 0x94e32485e30bce 0x2352209c6b11985))) (w 0x2d410f806904a6 0x1c643d34069849e 0x43f 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,2150098844208105591415719610859524),(5,9076766459352336187558),(6,1777731),(7,99512312578089),(9,1805979735667294212),(12,1053962173398220933),(15,1053962173398220935),(17,1053962173398220947),(18,702641815212294172),(28,7674638256168252850309),(35,7342691439533838475398),(52,15772328113),(66,15944260919304),(75,68722698330144),(82,67102983767830900373586054),(85,110621361538171436483854374),(90,15772033190),(102,85232664866591971570057243),(104,68726255132717),(114,116010960257179),(136,8117526774614708363397),(172,9224371956933029240979),(179,68725181653069),(180,981902380337037398),(181,134702322122836),(183,68725651497020),(184,38085074311363111413989420),(188,11678310537),(196,8228238752157111845004),(199,454892702778335252),(200,572013783363805225),(201,972895731307626663),(234,9039706321523815121043),(235,1013406683718885509),(236,1148541614803321039),(237,6510051376),(238,8117535783463230546077),(253,10773132750418941878276),(254,10773348923201055662084),(255,10773348927599370608644),(257,11544076420),(258,12080947332),(267,10846928735012546469894),(268,10847144907794660253702),(269,10847144912193109417990),(271,1652879341253935148),(272,11678310534),(282,9194151956),(285,118209647484969),(289,1806001728584532012),(312,1153060607123431581),(326,4564057206446336809721012212007047),(327,1416241616446957777358985134688689933623803908),(329,11208351878),(331,66800826099900788803485832),(351,463926291117498400),(369,544758000333941088814342766726),(374,828761848849604741),(376,76170185763930494244798588),(382,118211795599527),(386,855785096552431766),(390,9076653869361651949718),(428,9335106447525834768546),(429,9335106447525364908189),(431,1153060607593193645),(446,9408893424920318804130),(463,80273342496835),(468,887298196832829572),(469,896305396087570564),(470,950348591616016516),(471,124804368744580),(475,1459212463857246212),(476,1459221259950268420),(481,116561924366468),(484,463924642990972935),(486,1468220762757849094),(487,1468229558850871302),(488,6612337908430164117279736797970438),(492,117661570228358),(504,932341890627543180),(507,1153060607593250989),(510,572024229395554336),(512,15053020595190753755202),(514,923326993851793540),(517,932334193106534532),(520,986377388634980484),(521,17114685665),(522,119860593524899),(525,53332622811168),(527,7181475908),(536,633902378470239620021729198242),(544,38387453479846891496267846),(546,968383332164452484),(547,8302025742196852170900),(550,8191295734861366821014),(582,14351972260597132320786),(590,1148557009576755388),(591,1148557007965880501),(601,990910679573102740),(605,9261364524272049627284),(616,7933050320630238863494),(618,999917878962077846),(621,123709488226454),(627,122601385639958),(633,14757823148216879308818),(635,69826370846779),(638,74357940935342691024781490),(642,2150173130585465956269840052797468),(681,5111771402567281864138860839272596),(693,9445881522749001441487),(718,2211045118196136646883018658906140),(726,30239321489415),(727,227),(730,4501460462632102674469),(743,68723436609568),(760,1639370194458083372),(761,1639378441399271468),(768,1648378493358686254),(769,1648386740299874350),(774,269902968788186869195566759980),(781,4685909891720273322016),(789,1022438075987951764),(797,38387896255756103330676780),(818,1144052860663316666),(822,1837529677708247086),(827,4612235513113438953532),(830,140204712845502),(834,604181237950603191448037507108),(836,1153060608667254972),(838,46733271146546),(840,1148518522240155798),(851,1153061708313116862),(852,1351821),(859,1751936540138848260),(860,6509740040),(861,1769950938648330244),(862,972895731106373767),(863,69825297104947),(864,1751958533056086060),(865,1823994134176776196),(866,3318039),(867,1842008532686258180),(868,55531042119757),(869,19948751844240868136501252),(870,3252489),(871,3318025),(872,3350793),(873,53332488609824),(876,3318029),(877,130298906689572),(878,3318031),(879,3350799),(881,7181475876),(882,184668476852469765),(883,12064648055249806393410),(884,9076653868811560337447),(886,139104663273524),(887,3186971),(890,3318043),(891,3350811),(893,3252517),(894,3285285),(896,3350821),(897,50583239319571),(899,3252519),(900,3285287),(902,3350823),(903,1769972931565568044),(904,14646976032994075500562),(905,1783483730447679532),(906,14757656497436332810258),(907,1819512527466643500),(908,1842030525603495980),(912,17614096554156082120596519043035627536),(913,14352044320389790793794),(914,14499402080404399087634),(915,14905230450026009223186),(916,14499618272979467206722),(917,14794766178158820032578),(919,968356942811529316),(920,70730204196258027511496836),(922,3350845),(924,77078356106898277798420642),(926,129202415255684),(928,73752592410661058346459284),(929,105011884277854),(930,207993875794555024665588318212),(931,3318085),(933,3187015),(935,3252551),(936,3318087),(938,14942340130748496445506),(939,14757800630218742456338),(940,14610298737421724516418),(941,15052948535398095282194),(942,14499546213186808733714),(943,119860593524836),(947,792719855879069796),(948,3318097),(950,3187039),(951,118211795656837),(952,3219805),(953,3219821),(955,3318109),(956,170161456337568176345753891790966115942406),(957,12876304794493026664514),(958,3318111),(960,572017632124526614),(964,80273342496875),(965,80273342496808),(967,80273342496868),(968,954843394345042004),(970,1134987379439861884),(974,1143994578694602878),(977,963850593599782998),(980,819735405523927094),(981,80273342496870),(982,1008886589873487968),(984,38387896237738955572101136),(985,657604719426961424),(990,486444288650321940),(999,15053034108739421585474),(1005,810728206269186100),(1015,68726255427661),(1017,77078356066362584630313108),(1019,1153060607592603709),(1021,1139531666433941652),(1022,579420320474669516182225436829),(1024,20605184100368234344513846969725632540),(1025,9445872512247319167157),(1027,9445872497403912192181),(1029,1139528917520195732),(1031,633901773896631307477961785506),(1033,77380587633871626576560285),(1035,68010194880083211127767188),(1036,1153045214430666912),(1038,486444289657053225),(1039,68726255394893),(1041,77078356106898279945904290),(1046,454900949786730537),(1058,2150098844208105591415721020260358),(1068,1491011),(1069,9002839869819446263945),(1080,29140279623709),(1082,2048766033420227578026672261546020),(1084,98966516506685),(1086,9445746397716005191887),(1088,454893802491289620),(1091,121502545199136),(1092,9003002017000365129797),(1094,4361173682034490242070852326752391),(1096,69825297080375),(1132,463924093772251215),(1133,69827377741886),(1134,51682885672982),(1135,6383316631413488566420),(1136,454917442997919749),(1137,69825297276990),(1138,68725181440053),(1139,9408812373322977894598),(1140,463909248217432086),(1141,46732801212438),(1143,9002857885867424759941),(1144,47832447057940),(1145,1153061708313116883),(1146,572017629976780822),(1147,1013432525396541492),(1148,51682885394454),(1149,1747442840008957956),(1150,34088551882774),(1151,9445881522748330311893),(1152,562997787881611284),(1153,9408852906269715611798),(1154,6936791011218812985484),(1155,9113538349759926034565),(1156,9002984002601855647877),(1157,1153061705090981983),(1158,68723168157725),(1159,3691421725),(1160,60480052568134),(1161,12950091770787864870978),(1162,1148519072331514006),(1163,1148519072331612310),(1164,9076811512942943682710),(1165,9261373532570748764310),(1166,5192923331761571912103021705854988),(1167,9003024536647971258573),(1168,9445881522748867313852),(1169,1013428677843796103),(1170,69827176415287),(1171,1148541614467235975),(1172,9113790554088039424148),(1173,990910679573176468),(1174,30240126828564),(1175,262470492037476332793191841836),(1176,1148549309102653602),(1177,9003024538847128756372),(1178,9408695262688423854230),(1179,8117414159882596360340),(1180,1153060607526084765),(1181,12818186272),(1182,9335025395928627650708),(1183,1053947328648847525),(1184,1153060607593390268),(1185,1153060606586618013),(1186,972894631258988691),(1187,9334881264245931221140),(1188,604181237950540163048856125588),(1189,990910679572062229),(1190,47834460610569),(1191,1013428677844189334),(1192,69825498669118),(1193,950360688727212182),(1194,9335052421375286984858),(1195,77380587521269540660576461),(1196,46733808001044),(1197,9445881507353825247392),(1198,9445872513899069612189),(1199,572010484828921878),(1200,7932928714643804045462),(1201,572025879535558743),(1202,32989040254996),(1203,972894631258988692),(1204,69827377725500),(1205,69822679760934),(1206,954842291477291049),(1207,9371954918370892693659),(1208,628941247698974383220416757902),(1209,68725651243059),(1210,105007051849766),(1211,13540387581146570522690),(1212,274854729019115366590001463342),(1213,90712930852902),(1214,9445881522749001547998),(1215,144296839291692997547935750815164783443972),(1216,262474421784165260546250407945),(1217,32989040255012),(1218,34088820146205),(1219,67627213692964),(1220,572010484829143110),(1221,53332488618001),(1222,69822679744544),(1223,139102919516317),(1224,495452588020785190),(1225,34088551882790),(1226,463926291520200745),(1227,76774980719648480066453646),(1228,454892702644117542),(1229,69827377856604),(1231,54431530385428),(1232,76473634987712128990462130),(1233,436895898602479645),(1234,6510329948),(1235,68723033915412),(1236,1148555905367113890),(1237,68723033899040),(1238,88515182559248),(1239,1108005919353659542),(1240,98966516178965),(1241,130300517498972),(1242,68725651447861),(1243,1787965337157812228),(1244,414377898519330836),(1245,6509723656),(1246,8191210155471317213334),(1247,22542136033297),(1248,314470321470415540720478142508),(1249,10805764116),(1250,563017029805252677),(1251,9002857885867559002276),(1252,105011884277870),(1253,46732935602212),(1254,68725986992181),(1255,68726725247027),(1256,563009333827764284),(1257,8633927506343123763357),(1258,68725651431484),(1259,563003285440069692),(1260,9224371956933029675165),(1261,1148538865957093533),(1262,53332018757661),(1263,7674638258917837250696),(1264,9002839869819446468756),(1265,46732801359908),(1266,6510329936),(1267,9224227824150620029085),(1268,436895898602676292),(1269,47834259308599),(1270,436895898602283028),(1271,436900846605959197),(1272,53332622934045),(1273,1148555359906676919),(1274,1148553160681775199),(1275,123314344747336099095494722),(1276,122602056810528),(1277,68725651120160),(1278,9999482902),(1279,9445881522749001547966),(1280,47834460635158),(1281,1067457027616506011),(1282,30240126844950),(1283,2576128491365168170659189658861612),(1284,391851654179504150),(1285,68727664902197),(1286,29139205685253),(1287,8117414157133615890579),(1288,62870636653085369849487502),(1289,563000534983155732),(1290,68723033915421),(1291,47833453879334),(1292,7674624745369370738828),(1293,1144031959606616104),(1294,7859258829189088985235),(1295,959367336481177747),(1296,1148553160883421371),(1297,140204712566957),(1298,8117553784115428565140),(1299,999887088206897294),(1300,9076811516241478590614),(1301,311992929939422362203222278210),(1302,113260906021007),(1303,32988100558865),(1304,623995531322313148935049543828),(1305,69827377741879),(1306,572025878663061559),(1307,9445746397715198877729),(1308,454910295635566633),(1309,563005484463202345),(1310,8302025743849005645984),(1311,1823994134915096582),(1312,9002984003701568995476),(1313,8389001245),(1314,572025877857533981),(1315,59380406312996),(1316,262468981064678267941168398340),(1317,819740899793092629),(1318,9408839390520346411162),(1319,7674638264415596716168),(1320,562996688168656916),(1321,1013428126947508360),(1322,972895730301067411),(1323,9445881521099733999806),(1324,50583642480708),(1325,9076694401758298259591),(1326,108312969494662),(1327,2150190453584585897409895756611588),(1328,463918594066268167),(1329,7785354762053053759622),(1330,995397782700515474),(1331,9445746396616225038496),(1332,9445872500154570481824),(1333,1153045214162182304),(1334,9445746394417134698656),(1335,9445746394417134690464),(1336,77379554463061318959366301),(1337,972894630654935133),(1338,8781474434586324025489),(1339,129206910951477),(1340,846777897163235461),(1342,9408852906269715513494),(1343,74355727132375417770549383),(1344,8191210148874247389329),(1345,936845490254913671),(1346,1135011021691650204),(1347,9076874545743393079471),(1348,9076626847213997645974),(1349,60480052568102),(1350,8191183131675536392342),(1351,56631627399206),(1352,1071978770998018193),(1353,2150175606767775954911349197504528),(1354,8634058124478226407589),(1355,69827377872958),(1356,1135007172124975158),(1357,77380661402821425928437922),(1358,1053962173398220902),(1359,138548934918205),(1360,262473514794756239832709087236),(1361,633902378211967181993612247202),(1362,382843355748802580),(1363,262473817100029646078455365636),(1364,9445881522749001416894),(1365,1783494729120989230),(1366,91812442480676),(1367,1787965339640979460),(1368,76472122102460217629556876),(1369,495452590436704297),(1370,64079746868077093224218708),(1371,1270064574820999191),(1372,17594132267013),(1373,495452590638030889),(1374,25994340335139282386731012),(1375,9408965480865357799581),(1376,69827377455136),(1377,2150190453584733520903729460592644),(1378,110016861820443817507520556),(1379,968371786755506323),(1380,118209647976595),(1381,1819512527466668073),(1382,279253416822448149),(1383,56631627382820),(1384,46731391844371),(1385,12683968544),(1386,34088551628819),(1387,4161200147),(1388,53332421550148),(1389,572010485097168925),(1390,572010485097603104),(1391,1819515279198765102),(1392,262463237744553761983627837444),(1393,9445881522747390746814),(1394,391851654649405462),(1396,9076766462650871070886),(1397,572024229395554366),(1398,9445872510600199241915),(1399,307041168527758110209454997532),(1400,207993875794555023565875363844),(1401,55528558764037),(1402,69822209974304),(1403,454892702778163205),(1404,1765480330611507246),(1405,463926292258414633),(1406,9335151496716247924893),(1407,463924642386993193),(1408,73752592536779443454517405),(1409,77380587633871627382005948),(1410,1148536666665402575),(1411,1139529467276443853),(1412,56627600588807),(1413,69822679752751),(1414,56628540227631),(1415,247725470047715335),(1416,1144034165945630846),(1417,7674638256169058181253),(1418,633901773896676370955582980116),(1419,8191210144476200878225),(1420,37480722203628425615786028),(1421,69825498677335),(1422,122060287959175),(1423,563003285440167968),(1424,16912310332),(1425,8389484636),(1426,999917878961037335),(1427,11953868503918561271817),(1428,463901001544548359),(1429,30225949706249592599789572),(1430,549493036112371767),(1431,8389361723),(1432,68725651234845),(1433,9408965508355497582782),(1434,9002984002601856040981),(1435,990910129817165981),(1436,69827176046639),(1437,6174711875),(1438,69825296998447),(1439,262472608211085505201277476880),(1440,9408979023553500029150),(1441,8523702334),(1442,9408852909568585629841),(1443,37480722203628425615786033),(1444,1098981675319459988),(1445,122408425186410819356295234),(1446,110621398422651286210592814),(1447,486444287844851717),(1448,32039854998555396720312336),(1449,454917444675936324),(1450,119688342092277903713206338),(1451,30239858483222),(1452,1639378441399271473),(1453,454886104902991877),(1454,5839044627),(1455,3099395315889445421062),(1456,77380587498728999045275796),(1457,1108007568553975958),(1458,3726683693039495749671),(1459,1148557009711120606),(1460,1153061709319749815),(1461,56631627014151),(1462,1004420928631717972),(1463,563003286044188704),(1464,1148536114828992690),(1465,4026900497),(1466,436899746557460497),(1467,1148557008100319422),(1468,7969952820925654245509),(1469,262462330902642123870004674578),(1470,68725987065885),(1471,1153056760309465214),(1472,572013782222954537),(1473,77379960255384546129690686),(1474,1098981675520925859),(1475,9076811516241478566038),(1476,9076798001593969074199),(1477,959366236432547868),(1478,17614360195764928077450771906454241284),(1479,33539064520742),(1480,1824002384541089808),(1481,7674633752568625479820),(1482,68723637747741),(1483,463901001477644326),(1484,1098981675319328805),(1485,56631425687559),(1486,56631627227183),(1487,46731995906053),(1488,59380540940324),(1489,20605184100368234123130393486312914948),(1490,463924644064911430),(1491,463924644199129120),(1492,1837514832556367876),(1493,184724061036560),(1494,454917441185816581),(1495,1459212464192790532),(1496,7859209291242790887558),(1497,59380540940356),(1498,12684083232),(1499,55531578957860),(1500,1108004270019068111),(1501,37480722140567033904218156),(1502,42041825443638678169279933591151755396),(1503,47832446959624),(1504,73752444949314404689027219),(1505,17614360195764021198591594200123359236),(1506,8523702366),(1507,999917878961954951),(1508,65289816615538114251858055),(1509,69827377872990),(1510,66498484090639526938181777),(1511,1153061709319676109),(1512,8523595835),(1513,1468220762757849127),(1514,936844940499099788),(1515,1153061709118619823),(1516,77078245471472032650027186),(1517,6493974569610130817159),(1518,56631426162767),(1519,1148538315999994054),(1520,968356942006222948),(1521,55531511914501),(1522,1013431976379072662),(1523,53332622876701),(1524,9335178535360133865692),(1525,1053962173398220840),(1526,130299040931908),(1527,7010591510958125006983),(1528,16040648871),(1529,1153045214564942037),(1530,3099395315890183536646),(1531,62870636653085369849487496),(1532,9003002020299101733012),(1533,100615448461352),(1534,9076770979996407218326),(1535,815237854217158696),(1536,959366236432547880),(1537,9076653869361651925166),(1538,855785096552300583),(1539,9445872506202488479932),(1540,51682885648403),(1541,563003285842878496),(1542,1153045214564909216),(1543,1153045214564901024),(1544,52232909922324),(1545,311992929976338370547801489474),(1546,5839020087),(1547,5704802357),(1548,1946337300),(1549,69827377520690),(1550,9003002018649834406021),(1551,463901001544704022),(1552,53332488618013),(1553,68725986992195),(1554,29139205857302),(1555,53329870954518),(1556,6509740052),(1557,1153061707239112879),(1558,1153045214564942039),(1559,990910679572783237),(1560,7248584771),(1561,8302034753247350358161),(1562,9445746397716004733073),(1563,9335065933273747423377),(1564,51682885427238),(1565,69825498636355),(1566,441397847553171511),(1567,67074706038837),(1568,5839020054),(1569,1153061707440578750),(1570,29140413816852),(1571,46732801359901),(1572,55529833930793),(1573,32988570296337),(1574,1153061708313141438),(1575,140754602811582),(1576,9335178530960543547549),(1577,1013431976714764448),(1578,1148555360443572414),(1579,1148541614467727510),(1580,9335065929974743187604),(1581,140204713099439),(1582,14227628085),(1583,69823015346224),(1584,9076770979996205965462),(1585,391859900516835360),(1586,123153825849411),(1587,69823015346208),(1588,9002984002601856114836),(1589,68723637919776),(1590,6510313552),(1591,34087612186641),(1592,131398552535110),(1593,69827176546359),(1594,9445881507353825247377),(1595,9076798002144061571207),(1596,8191327264457945694343),(1597,69822679760918),(1598,69822679785494),(1599,9445746396616225063119),(1600,47832917008437),(1601,69826371108919),(1602,139102651064525),(1603,118761685901447),(1604,1130525566757953671),(1605,4161241117),(1606,8389115933),(1607,15101255815),(1608,8302034753247350726816),(1609,1153045214564941984),(1610,22542136016913),(1611,1013398432549199913),(1612,9445804952206936891567),(1613,8302025743848535875744),(1614,1139534415481462938),(1615,9408852908469007302810),(1616,8302034751047790600349),(1617,69824827285557),(1618,436896998315450421),(1619,68726725247029),(1620,68723033915428),(1621,7563957791726800871560),(1622,140204712845487),(1623,4496728105),(1624,105009870503965),(1625,9076798003793396162710),(1626,34088417493021),(1627,76473560916982665657426068),(1628,7932955736241568268438),(1629,981901280825409620),(1630,1648386740299874343),(1631,463924093772275779),(1632,1139534415213011140),(1634,14647174191377277050886),(1635,77077654891907956163715217),(1636,2576128490155799620174094440783916),(1637,604181237950603219490953248902),(1638,1652857348336697348),(1639,88859848212345678522023942),(1640,436900846270341129),(1641,981889732597473426),(1642,1053966022494265479),(1643,423386197889835030),(1644,51682885484599),(1645,5192923331761572821935160869372066),(1646,1468229559052197894),(1647,47832447107091),(1648,563017029335531597),(1649,572010484829167638),(1650,121504558719036),(1651,604179122219675351011686326332),(1652,10773348927599706152964),(1653,14315123789751604518916),(1654,7010555477762455486575),(1655,13429788187545255379012),(1656,981897982155816976),(1657,9408852905719624155286),(1658,9445746397714998100125),(1659,9445881507354093674656),(1660,486444290797903913),(1661,68727664771117),(1662,999917878961578119),(1663,69826371084375),(1664,30830486412040401280090116),(1665,2576128491667288936085707345477676),(1666,46733271195701),(1667,8634089656273022886021),(1668,1148557008301703351),(1669,2150158271677774314969489413120046),(1670,110016824841387825380556841),(1671,262460819745340580137078677510),(1672,1008926177124515936),(1673,262470492037476332790507159556),(1674,14905446626106859135008),(1675,495452587550883862),(1676,999917878961954963),(1677,119687567288493311217205314),(1678,1648378493358686257),(1679,562996686692458525),(1680,5172633493308538258687149508755618),(1681,8117540287063663362181),(1682,1463728156904374316),(1683,262474119257666047147430658054),(1684,1112492474403037317),(1686,463904850171043881),(1687,2576168108166508387948204992708652),(1689,46732801130504),(1690,8670938089729584783423),(1691,463922444504588329),(1692,463901001410486280),(1693,4685972946511357853718),(1694,1058464124227739829),(1695,1058399244517802025),(1697,549493036447842323),(1698,121502545084448),(1700,69825498374192),(1702,2150170653798360943369593620054020),(1704,6510067760),(1705,47833453936695),(1706,31133566525269388095316006),(1707,55531914371117),(1708,68723637919792),(1709,10805035056),(1710,1842030525804879918),(1711,2150190453584401461496005454520324),(1712,68723033800724),(1713,25994783133581884581265412),(1714,2535563670948496279326199804018734),(1716,855784546528182422),(1717,26391299268640),(1718,262460819671553603842240454660),(1719,1153061709118447799),(1720,1153061708313141311),(1722,3800484190579449061417),(1723,1112492474403037348),(1724,1004372540053184550),(1725,62870046285209169761992837)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2746011,get4 s2746011 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2746011 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf141578bc90441 0x2324204824b151e 0x1a412780b5040e 0x2372129c8c108f2) (w 0x1c5c68186c3023a 0xe522c6c8850bae 0x1fbc2c6833b06da 0x214c309895d11a2)) (q (w 0x2a2c0f781eb0bfe 0x1a444e88c90bce 0x254115802d0096 0x138c45581d1017e) (w 0xa74103883b045e 0xabc0bc847f04a6 0x54125840900c6 0x230405a824f0442))) (q (q (w 0x5e420988d482f3 0x1a5c2cb4179916e 0x1c643d389f70c06 0xe741cd8287062e) (w 0x20ec11581eb0392 0x227414e88850bae 0x2a3c545843f00d2 0x81c46488c102f2)) (q (w 0x193c3394069816a 0x5e62ae8c82816b 0xb5a129c50d1381 0x3b45c642af83de) (w 0x1354455441381f2 0x166408c85550aba 0x1f2403b81c7028e 0xf7c1f4847d1076)))) (q (q (q (w 0x17842f1861708aa 0x2abc38943df80d2 0x16361038a8a87d3 0x1796064809d0e79) (w 0xbca30ac2b505ad 0x17f434c46d58572 0xd43a248ed8abe 0x81c5ad8af092bb)) (q (w 0x16824cecb7d16de 0x2b8253dc57709be 0xe6c56b85ff01a2 0x22142eb8371152e) (w 0x150453d4ae79582 0x2f2637f81fa96b7 0x1e4a661c51114b1 0x1b0c5654d2b8d82))) (q (q (w 0x7ac15182309a63 0x214c1b48c6a9a83 0x179c3238b370d56 0x48c6674d478bc6) (w 0x352e2d58b6b0982 0x34e419d820b06f1 0x1dc1ce822f0736 0x23843634d4f854e)) (q (w 0x5240658b6b16be 0x23862d58885028e 0x1c406285e50d8d 0x1a4442806d00ea) (w 0x179447088c08bcb 0x1f2423e81cd1626 0x1d54200873b1a9e 0x1fa46a388ab0ab6))))) (q (q (q (q (w 0x14742908555113a 0x1664284850d0a32 0x1a444285d70b36 0x265239dc68f0392) (w 0x51c5b589cd17ea 0x267434848e18392 0x21a432482c113ea 0x2384429800f0246)) (q (w 0x52408c8b6b0196 0x23040e48885028e 0x155c1a28d3e91c3 0x194428685970cea) (w 0x2e9c470807716a2 0x1cec46085ab103e 0x23240e488850bae 0x20ec333858f0d6a))) (q (q (w 0x297c565822e91c3 0x2eb444285d70d86 0x5246a08b6b0196 0xe5a4cec5ab028e) (w 0xc4c1a289f59a6a 0x93c0c98d3d10a6 0x4d4110830e8327 0x192c1278369191e)) (q (w 0x74c589873c94bf 0x15543f48d19178e 0xb0452f88db191a 0x64c44e8a3b10a6) (w 0x1dc3e4806909c6 0x1c403a8ae710d2 0x232441d8ac1133a 0xb240958a1c8327)))) (q (q (q (w 0x1cf404a8a1d8926 0x102412584e516f2 0x4ec28884a48497 0x22142eb88f912fe) (w 0x47456844098906 0x15842b187550e4e 0x120c51d86250812 0xf64125889d0fde)) (q (w 0x74406380c5013a 0x1f2443481931156 0x1d4038807715ce 0x103c560899d00da) (w 0x20ec03488850bae 0x64e46485ab0c9e 0x1cf451d8ac910a5 0x2c4c5ad8c8f113a))) (q (q (w 0x6dc03481bb0fd2 0x8ba125c1c50f92 0x1314261813d0b92 0x19cc2f5850509da) (w 0xe3c1c685fd12d2 0x16842aa88db0d32 0x175c44e84e50a82 0x1fa40db864f110a)) (q (w 0x22dc12588ab0376 0xdcc08e8b7a881f 0x1cf62eb88db11ba 0x21a608e80ef0289) (w 0x23e60f883b50b79 0x297e10883cb151d 0x26dc2b085630eb1 0x175c6a088690e7a)))))) (q (q (q (q (q (w 0x1cf651d87ef110a 0x304451dc5630801 0x1cf409f85e50812 0x120c31288f914be) (w 0x22ac0c8840f0fde 0x1fa43e48b130496 0x64c0db81bb038a 0x20ec03488850bae)) (q (w 0x23242d5864f116e 0x11e435888d51182 0x1f220c9c8e1116e 0x7240e288b708fe) (w 0x1cec1ef88d48497 0x115423c88c9116e 0x1a42f085e30c2e 0x17920c9c1931076))) (q (q (w 0x1fa43b581cd1626 0x1dc3e48b3f08ba 0x2f442cc841b133a 0x22142eb855d1636) (w 0x232446085ab174e 0x26da204c1c900d2 0x278c3ac814301aa 0x175c5cf8add01fa)) (q (w 0x29dc4fa440f910a 0x108c207889d05fa 0x7bc4ca8ba11612 0x22ac00788530626) (w 0x23242d58ba70812 0x235441d824f1182 0x1acc45b81c90d5a 0x2e8a127c19311a2)))) (q (q (q (w 0x5240298031084e 0x1dc05880b3045e 0x1f24275855f054e 0x115423e859b0b32) (w 0x20ec44285d7049e 0x22dc0e486ad11aa 0x14e0c988d10d66 0x178c02984790c2d)) (q (w 0x2dfa058c0690bc2 0x1554341862707be 0x22dc2cd85990a12 0x185c22a824b0162) (w 0x17842f185e700a6 0x14e0c988d100d2 0x13da034c0fd1549 0x138c51e40b186da))) (q (q (w 0x64e03a86c28167 0x1394619424b8292 0x1c4c10689b6849f 0x1944275867085fb) (w 0x47409086c687bf 0x194c19e86728813 0x109e1b486a6881f 0x31aa2ebc3350d11)) (q (w 0x13942d045e18392 0x17962728c588bc7 0x48c028804f1411 0x346c36680788bcf) (w 0x53e18f814e8e77 0x1cf632581351451 0x1dae1b9836d0e2d 0x2dac50047c99696))))) (q (q (q (q (w 0x20ee21f84008fd3 0x1732429c6b10c2d 0x14745ba48858c32 0x22ae10a8a60913b) (w 0x22de14082870b99 0xb5a374c2b10dd1 0xacc1ca89930446 0x232622a83ec9183)) (q (w 0x7bc2d589810459 0x23560e58c6e91a3 0x238662386231345 0x260603881210289) (w 0x26760288059045d 0x102426389a3879e 0x27d639484010e9a 0x28261ce83470ed5))) (q (q (w 0x131a51ec57d1a11 0x2aa2530c8dd087a 0x97c38b4a778d5e 0x8c43618281062e) (w 0x4841cd839d045e 0x7fa552c1390276 0x8bc115813f1ad6 0x1b1c1e584c695a3)) (q (w 0x13ac52c4ae78812 0x29663a484010772 0xf2c117804d1401 0x18c1494a018422) (w 0x73c34883850366 0xc7418c83948527 0x1f3c2dc4b3f8e4e 0x13d43ac83b30946)))) (q (q (q (w 0x2a9446e84c7087a 0x177c07780fb0906 0x1b0c4db8b3f0c4a 0x3bc07d848315ce) (w 0x1672500c5ab1402 0x82c1cd839d062e 0x30c454781391a82 0x220c59d8c41129a)) (q (w 0x167607b8a010746 0x204e35983611025 0x25361d98b530945 0x28063eb86910fd9) (w 0x2d4e45d87391171 0x90438ac7150c49 0x10fc3014b758bbe 0x88c5bcca8b151e))) (q (q (w 0x1e6c3d38b591742 0xd843444b7f973a 0x1f6444585090bd2 0x2f425d6cb3b1862) (w 0x17f438b84010ac2 0x2e841118a8b0bb6 0x1b0c3cd8b7f16b2 0x297c14f82a315ce)) (q (w 0x222c3598bac96b3 0x3ec07b8b5910ee 0x120c2d5894d01de 0x88c2218a8a96ff) (w 0x14442de875912fe 0x120c38b8b2f0942 0x1b0c2d5829f0546 0x2dd407780fb136e))))))) (q (q (q (q (q (q (w 0x3bc07d84830026 0x2d945474bad8b56 0x2dfc5d683a30742 0x120c2d58a5f129a) (w 0x151c5b04b65859a 0x4e45304b618d66 0x144418e8759072e 0x194c597833b0c4a)) (q (w 0x120c36189b70e2e 0x1732530c0ef01f6 0xbdc1b886210c06 0x2b9c10787a705f2) (w 0x13bc3124b7f8246 0x1dfc59f852d178f 0x2a2a618cae70d86 0x311e2ed86e3044a))) (q (q (w 0x10f429687750e46 0x21a446e84c71822 0xe841668c31023a 0x129c1da84a50842) (w 0x30c652f85ab0906 0x2e964bf83c71749 0x18942ef8c6b8802 0x120c57386c3167e)) (q (w 0x24bc2f68ba098df 0x270269ac20b044a 0x34f6545822b03d6 0x34f411286e31a69) (w 0x16ac3278625057a 0x1e0c62387289a6b 0x131c21e8d350ace 0x31bc08e886911ba)))) (q (q (q (w 0x297c2d584830a22 0x4c5ba8c6a9a6b 0x144c0a1811d0812 0x297c69a8c310376) (w 0x10841d082cd0b56 0x120c25383b5094a 0x250c2bd8a9c9863 0x1acc1b089391926)) (q (w 0xa4a54ec053039e 0x10fc5e542938afa 0x34fe2b184c318d7 0x14444fa8293119a) (w 0x14242418a9d1196 0x247254ec2c1118e 0xc3c5e8863102a2 0x15f40408221119a))) (q (q (w 0x27c04e81a90aaa 0x7440628c37018e 0x190c00987c70de6 0x47409080770d66) (w 0x144c0a181491196 0x2a743f281bb14a2 0x219445982c108f2 0x10841d085091862)) (q (w 0x120c25383b5094a 0x250c2bd8bea8103 0x1acc1b089391926 0x1fa2379c053039e) (w 0x71403c47e98796 0x10040a186d1123b 0x31bc2b1811d10d2 0x20f428887e912fe))))) (q (q (q (q (w 0xb34149883f0de6 0x129421083a10a12 0x20e424184a7076a 0x20dc2d588290582) (w 0x1aec3828d4a97d7 0x50c5b5811d12fe 0x2fac3e981bb0a26 0x20441c8833106e)) (q (w 0xed425284210742 0x2e82040c483094e 0x8a4608843d168e 0x47443488dd098e) (w 0x129421083a116b2 0x31be24184a7076a 0x26dc5ba8ba50eb1 0x18925d2c4830026))) (q (q (w 0x2e8443a8669057a 0x23742638229087a 0x14445d2811d10d2 0xe842d58a5f18de) (w 0x129c1da84a50842 0x1a22434c29f0906 0x1acc040861115a6 0x29440a488cb00da)) (q (w 0x142454e87e50376 0xed425284210742 0x22cc4328483094e 0x2f4469840819862) (w 0x2374466811d0242 0x184646385550afa 0x12640af810501cd 0x21c04687ab0046)))) (q (q (q (w 0x2a4406280c7013a 0x14c30583eb07c2 0x168446589010fca 0xb043088c371926) (w 0x2194459847903a2 0xa7415388690f8e 0xe8428482cd0102 0x120c25383b5094a)) (q (w 0x30443bf852c8103 0xe8426384c30812 0x120c25284a70842 0x20345a9886082bf) (w 0x18460e885a887d7 0xde430c85ab0f61 0xc5c1aa82331aae 0x1ec60e48d51073a))) (q (q (w 0x2a762cc8cdd0985 0x21a411486e31a36 0x146c28c84210f62 0x26dc0a48077094a) (w 0x1aec39b84090ea6 0xe8408e86c30e66 0xed40e481430242 0x34f23d8c483094e)) (q (w 0x159c12086e3044a 0x1d2c3b68723079e 0x231c4fa476d887a 0x1db43ba852d1a6a) (w 0xed425284210742 0x30443d88483094e 0x1b9a3b6c071087a 0x21a411483cf0dc6)))))) (q (q (q (q (q (w 0x129421083a10eda 0x10f46088483094e 0x50c0dd876d80e2 0x46446e84c7028a) (w 0x120c16687b10102 0x4740908ba48103 0xe840dd85130286 0x120c25284a70842)) (q (w 0x1004368807890d3 0x1fa421e81c513eb 0x237426381450286 0x2fac41e81190a22) (w 0x10841d085090de6 0x21a43e98839094a 0x120c25383b50b56 0x2044198081059a))) (q (q (w 0x2d4e2be8b4495a7 0x20da5f5c6b1107d 0x1c82569c08115a6 0x131c0a183c7038a) (w 0x3443f48ba5023a 0x1f4c379883d0a22 0x20dc2d58b9d10d2 0x10841d08509059a)) (q (w 0x120c25383b5094a 0x2b4c04088331072 0x346c46c8a9c8de7 0x10244db87530802) (w 0x142c0a1811d0242 0x20441c86f30392 0x129c1d08421076a 0x1674040c483094a)))) (q (q (q (w 0x1bce0408b65059a 0x1024363899d098d 0x131c21e83ce8e43 0x131c21e89a28fd3) (w 0x267624188dd11b3 0x1c1410d823f1549 0x4ec090822f0d76 0x120c3908753133a)) (q (w 0x16824cec0ef01f6 0x155464b8a9d801a 0x21dc261850908f2 0x267424183a31676) (w 0x1f945b088ca95a7 0x8b40f388b316c3 0x3dc07488dd0276 0x30c668e84f696cb))) (q (q (w 0xfaa637c76b0ac6 0x1c4a1f5c05316c2 0x17745ba4b6198de 0x8b40f383ea96eb) (w 0x2d843f480e90276 0x86c5b2855516ea 0x4c3a987a70e0a 0x1b1c4db86bb0d86)) (q (w 0x3ec07b82cd0906 0x1fa614f82a301de 0x2d863d08c310e25 0x34744a686190d35) (w 0x1ca25b2c7a70802 0xc8c3cf8621129a 0x53427b86570c02 0x2d965b286f70e32))))) (q (q (q (q (w 0x79c1f585611686 0x1641c78391045a 0x131c0a38555087a 0x1fa4090807111ba) (w 0x3bc07b80e90906 0xfae569829f0546 0x18642d9833b0ce5 0x86c5308713045a)) (q (w 0x1aec009870516ea 0x120c09d8121136e 0xa7c15180ef01f6 0x1c4c2888b2e8b67) (w 0x14440b747e98eb2 0x2c845b28c1294c3 0x51c1c7839114c2 0x131c21e8d0100e2))) (q (q (w 0x199c3f785b311ba 0x3dc166848307d6 0xa7c15180ef01f6 0x155454e43eb95a6) (w 0x130c284847903a6 0x2cec43b87d90f76 0x2b4c15383eb0746 0x2e621f5c0f70906)) (q (w 0x2a92530c64306c2 0x4842d9801316ea 0x1fbc07780fb0906 0x20437983ea8b67) (w 0x25345d68b5887d7 0x32fc2d58a5f0b3a 0x167607780fb0906 0x165c21b850b0eb1)))) (q (q (q (w 0x120c2cc84c30836 0x2a76364859a8de7 0x1bcc2ad8d1b13ee 0x10244db801316ea) (w 0x2b4e0e484830242 0x51c2ad80711a01 0x120c56988dd098e 0x29844454b3b8392)) (q (w 0xe9c61187d90b7a 0xfac2ce8b3b0742 0x3ec07b80e9059a 0x18921d3c08101de) (w 0x20fc5e886550e4e 0x2e9438282931a96 0x46409086bb0d86 0x16ac4a688291056))) (q (q (w 0x1fa441e43eb8906 0x1c9c6848237047a 0x13d42b08625107e 0xf2c20089b70d86) (w 0x23742638555078e 0x16ac573894d07d6 0x20a441c882b0906 0xd842a3874087d7)) (q (w 0x19ca2cec1cf0c86 0xfac41b47e98bda 0x3bc07d82cd1066 0xb0404080f70fa6) (w 0x128a1f5c3a71052 0x1b1c4fb84010766 0x131c028855b0aae 0x724569814711ba)))))))) (q (q (q (q (q (q (q (w 0xe9c415883907d6 0x120c04080fb01de 0x176c6894081859a 0xe9e1078abb19be) (w 0x1d3411286e30e51 0xe9c68083cf19be 0x304421083b50bce 0x305425284a7177e)) (q (w 0x237424189eb087a 0xdc455543a78246 0x35d455d89b706de 0x10f468043eb94be) (w 0x8ba530c0ef01f6 0x83403882f9071e 0x3bc1f58a610b5a 0x10f460a83a701f6))) (q (q (w 0x48c46e848313d6 0x7142f389f487d7 0x2efc6088421076a 0x305425284a711e2) (w 0x237424189eb087a 0xdbc56149f58246 0xae441e877919f6 0x13d441986250b3a)) (q (w 0x26dc2008d1b09d6 0x16ac1e58ae7129a 0x120c4f5843d182a 0x3ec074812311ba) (w 0x27d407b87d301de 0x20dc04083eb1072 0x86a040c08107d6 0x1676116823104f6)))) (q (q (q (w 0x1c8a3bcc0770461 0x14b40af8775087a 0x129425384211822 0x10244fb415f8906) (w 0x12942c9855b0286 0x1c40a249f58906 0x2b0e20486c71557 0x1d342638009079d)) (q (w 0x100439484091586 0x131c02c822c95a7 0x36259dc12100e2 0x2b5c15d81b9029e) (w 0x1bdc36886c700f2 0x10841da85e70802 0x129c4788bbf1822 0x120c4f5843d094a))) (q (q (w 0x14b20a7c12311ba 0x47459549eb8eea 0x2d961d1812116b3 0x1a625ccc4210986) (w 0x23125d2c68b0c9a 0x304e43182c10d22 0x81c2e4838f0d3e 0xdc5cf822d0462)) (q (w 0x308e1d18b2b005e 0x9ec38382a30e25 0xdc116859d0462 0x2f145e88b99005e) (w 0x14b2618c1210246 0x1d441e783f90376 0x724382870b0ee2 0xbc01b8b9f0b3a))))) (q (q (q (q (w 0x130c3338c231732 0x47409181190906 0x2b12611c4210242 0x24bc3c98ac58ca6) (w 0x1a4264bc5110e46 0x32fe43588d70582 0xe3c34f8b21192e 0x81c10585c90546)) (q (w 0x2e7c11682310722 0xf1c595802f006e 0x19ca684c4210746 0xfe42968d318ca6) (w 0x2dd42f883cf0e1e 0xa8c3b887730ea2 0x9ec382870b0e12 0x8c40e481bb0722))) (q (q (w 0xdc5cf822d0b3a 0x308c6848b99005e 0xb3425284a70842 0x48c08c84830986) (w 0x1dc646e8121023a 0x7fc11782330435 0x2a92611c59d19d2 0x4843618bd11596)) (q (w 0xde41c94d09823a 0x7fc11b823304be 0x81c609439399d2 0x2dd46848393045a) (w 0x1b0c00987370dfe 0x3ec09c813b0d76 0x46404082cd0ee2 0x2374090811d0246)))) (q (q (q (w 0xe4e24184c30746 0x4743b8c3a11655 0x158c5a187229a6b 0x14b43ba838f1826) (w 0x18925a1c5930cce 0x171618c84f70b8a 0x27ae3918c9713d5 0x1bbc3608ab70645)) (q (w 0x186433985f10f26 0x158c2e58cbf0c42 0xe3c59089eb0886 0x4645a183910546) (w 0x9ec10385930982 0x8b409183a10376 0x2e7c01780370462 0x30444c084211a6a))) (q (q (w 0x120c2528081094e 0x158c60946ef8726 0x1c143848b750e52 0x4641d086ef0b3a) (w 0x8b4103811d0246 0x108469a802f006e 0xe4c6088981094a 0x120c25382cd0102)) (q (w 0x1d445f8aa08ddf 0x1bbc2638145087a 0x129c60883a10842 0xe4c0408483094a) (w 0xa8c19d8ac48ddf 0x346c2968aa51596 0x1dd43cc89b701ee 0x120c0098b750d6e)))))) (q (q (q (q (q (w 0x48407d80ef0d86 0x1c2627582cd0246 0xdb432b85c5072d 0x2a946748acb045a) (w 0xfbc28b85c58ace 0x4e41c984eb0e12 0x120c0098b750f06 0x1c1436186ff1846)) (q (w 0x3ec09d80ef0d76 0x20409181210dde 0x48469a4709859a 0x1e0c09c85c4958b) (w 0x1bfc611801316ea 0x4ec35d87050d86 0x166c16681230242 0x2b141f783f30832))) (q (q (w 0x20424187090946 0x4e407780fb0726 0x1716040887b0dde 0x1c843638ce91675) (w 0x7fc59d47098e02 0x8e45ba86fd0026 0x195c2e4869a8027 0x33a4565838f045a)) (q (w 0x1a541ca42398dfe 0x171c0ff862504be 0x8e41178231167e 0x10f43618d010dfe) (w 0xe3c37d8b608473 0x268c12c829f19d2 0x51c11c83cb1676 0x1c243a984c7087a)))) (q (q (q (w 0xc6431242398026 0x195c27b83970b86 0xc661518acb0ed6 0x2cfc34a85c70c49) (w 0x1bfc18c839b15a2 0x1c409f86c31a02 0x1e342b3813f8472 0x3bc62087090026)) (q (w 0x10f4166808101f6 0x13ac24185c5098e 0x4c4fb86ef0726 0x1c241c984c7087a) (w 0x3ec07785c51882 0x120c16680810dde 0xbe41068d008473 0x8e4106c3710322))) (q (q (w 0x131c21e84eb0ace 0x3104384878d0726 0x1bbc07d80ef0b8a 0xc6624182cd0102) (w 0x16b411f8b7f1a01 0x8e418c859313ee 0x1bbc07d80ef0e12 0x10f462082cd0102)) (q (w 0xe4c24185c5098e 0xc661f98a588473 0x10f409f45c78ace 0x3bc6208013098e) (w 0x4c2e3848301f6 0x1c243c684c7087a 0x120c07d80ef1882 0x10f4620820c8027))))) (q (q (q (q (w 0xc6209fc483098e 0x4c09f856707fe 0x1e341c984c7087a 0x3bc2e28c410e12) (w 0xb3404086ef01f6 0x10641dc40138906 0x1d2400981c90b36 0x3bc2e28c410e12)) (q (w 0xb3404086ef01f6 0x4e24182390946 0x4fe1168ce9045d 0x4e00980811069) (w 0x2a82040c02f1655 0x131c0a2843d005e 0x164c0178148841b 0x120c25384a513ea))) (q (q (w 0x2374608820c8473 0x120c25284a70842 0xe4e2e482f88633 0x26622e2c4190b35) (w 0x1c9c67f85c78b92 0x1a561ff8bd11596 0x7bc16e83411a19 0x1bf648b88568ddf)) (q (w 0xac434a86ef1082 0x13bc68085ab0c4a 0xe8c361852d07f2 0x7bc33782dc8d2b) (w 0x15f4649466f99f2 0x10fc5e588570d62 0x21444258401039e 0x46434a85110cde)))) (q (q (q (w 0x108428481210246 0x1e6c3bf84a5094e 0x120c26183a31586 0x1bbe0b288dd023a) (w 0x1bfe2ec85df1415 0x129c46e86ef1731 0x1002377c483094a 0x1e0e1d18d01188e)) (q (w 0x1e365658a090735 0x28f442b49a397a2 0x27d642088551096 0x7bc504c34305b9) (w 0xfec4d189f514b3 0x144c0dd81490f06 0x108409181190d2a 0x1dfc09086c3094a))) (q (q (w 0x130c1d18ac30f36 0x120c25388dd023a 0x240433787d48d2b 0x1bbc24184a50d2a) (w 0x129425388dd1732 0x172434f46958906 0xe4416e89f51862 0x237409184c3071e)) (q (w 0x1bbe24184a7094a 0x215c4258b530f6d 0xe3c1c888db05ba 0x8c40db86ef038a) (w 0xbc01b8b9f045a 0x129c2848695076a 0x315234ac483094a 0x215c31a8639070a))))))) (q (q (q (q (q (q (w 0x21044258d090dfa 0x1a5407e80fb10a2 0x237409181190626 0x4c24184c30746) (w 0x2b4c2d588688d2b 0x21444fa815f0ac6 0x129421083a11822 0x1bbe1d38483094e)) (q (w 0xb742ec834302bd 0x129c1d08cf903de 0x8320afc6ef0906 0xe844c088511a6a) (w 0xe844c08b58841b 0x120c25284a70842 0x177415b86248ddf 0x51418c80810bbe))) (q (q (w 0x57c106c20d0dde 0x10841d08c111302 0x57e24184a5094e 0x6cc14a80630441) (w 0xe1448a86390d56 0x158c42b86fd0c92 0x155408c84090802 0x1db40a2429590a2)) (q (w 0x21040e78295098e 0x19bc1d3884b0faa 0x129c21083a11822 0x57c4808483094a) (w 0x57e00986950626 0xe8460889810419 0x120c25284a70842 0x102451d89f4841b)))) (q (q (q (w 0x57c106429590a2 0x2d820afc6950026 0x2a944a6829f0b56 0x15842b1876b052a) (w 0x1b0c4db89f51a82 0x3bc24181210276 0xfac07e88511086 0xa562b089f4841b)) (q (w 0xa8c5658c6f13e9 0x1d5457387210f3e 0x214442184010e52 0x6dc61b4295852a) (w 0x1c415381470f6e 0x25342d58a61133a 0x834263843d052a 0x155424188550a8e))) (q (q (w 0x212c42180ef1362 0x2a92106c3eb01fa 0x3f409085b3175a 0xa563f783eb01de) (w 0x2cec1d3c6c30e4d 0x2cbc2d885b70c4a 0x13ac27a83df0946 0x31bc2b343df8906)) (q (w 0x1e1c3cf82a31596 0x1ca43aa8ae70e42 0x10f41ef84010e56 0x8343f78295098e) (w 0x210c077848307d6 0x1a5442680fd10a2 0x57e0af80fd0026 0xe4442b856313d5))))) (q (q (q (q (w 0xc4c48a81bb0546 0x3044003884110a2 0x108434a8b9f177e 0x51408c83b5094a) (w 0x8b4118827b040e 0x120c07d84a7006e 0x1e0af80750026 0x8c4003839105b9)) (q (w 0x1d45cf84a7006e 0x1e241815f01f6 0x237409187b11731 0x57e24184a5094e) (w 0x57e0af81c9173d 0x1bca106c3b313d1 0x3ec4db88510272 0x237408e812102be))) (q (q (w 0x57e24184c30746 0x25fc21b8cd10b39 0x1aec2ec89f70e0a 0xed467c81ef0812) (w 0x2374090811d0246 0x142c25384c30746 0x120c07e84a50a2e 0xf7e04089ba852b)) (q (w 0x12942538517052a 0x4841d1815f01fa 0x120c46e84c3023a 0x102403886b882bf) (w 0x156c68d8401136e 0x8e407780fb0aae 0x834421815f10a2 0x1064636420d8906)))) (q (q (q (w 0x1c2420089f70946 0x8e407d80ef041a 0x156c241884310a2 0x1c009815f0aae) (w 0xac41898916841b 0x50c31288670232 0x177c2ee88d318c6 0x3f425282390b26)) (q (w 0x57c2ae820d182e 0x1e0098483000e 0x57e1a081f505b9 0x1a7434f84ef1075) (w 0xac44d3420d8ed6 0xa5651e8917107a 0x57c20486c30419 0x47421080fd076a))) (q (q (w 0x10845b2420d8242 0xb741c686be87d7 0x5241f5803713c6 0xa5441f820d0102) (w 0x108441c882b0626 0x209c07e84a5094e 0x47408c84830986 0x237409188290242)) (q (w 0x1c41980070026 0x50c028891c8103 0x1b4420484c7028a 0x20fc08c8294841b) (w 0x100421e8563098e 0xed40a78829041a 0x129c21088391056 0x30444198483094a)))))) (q (q (q (q (q (w 0x209c07e83130102 0x14b20a7c0070026 0x283416e81bb068a 0x10243ba802f006e) (w 0x20fc2b184010e46 0x4640918829052a 0x20ac189814f0632 0x129425384211072)) (q (w 0x20460888330906 0x4c003882701fa 0x26dc0e486f28103 0x47424184a7076a) (w 0x20411c88dd0242 0x20ac41c882701fa 0x4841ef80070026 0x20411c88dd023a))) (q (q (w 0x3f425284a70842 0x1c413882b1072 0x1fa2003c4830026 0xcec69840138692) (w 0x53e66287128103 0x18c432687430611 0x8e601586e4841b 0xa5601580330461)) (q (w 0xc662ef85dd0c49 0xf7e0f4834105b9 0x7bc15981e9051d 0xfae04e806a851f) (w 0x120e32b83170d39 0x218c4588a3d1189 0x159e324830e8a5b 0x164e45885470fc5)))) (q (q (q (w 0x24b22d8c33d0c29 0x26a2d9c10103da 0xdbc3894285850a 0xbcc19086248c2b) (w 0x1a562c184148cdf 0x324a368c6ad16d1 0x26dc3cb46e5839e 0x7a41a682dc8ddf)) (q (w 0x19e421185f0869b 0x1c2610785d28de7 0x22ea390c73911a5 0x212a393c6ad0d66) (w 0x20c0b647438d66 0x206c39088668edb 0x49456a472180a6 0xdc017822c824b))) (q (q (w 0xf3a3baccdf0d8e 0x25d4353477f841e 0x1c242e885fb0c42 0x14c12a4783841e) (w 0xd6e029835a84ab 0x24fa3c3c05313a5 0x14c1be479780a6 0xd66029835886fb)) (q (w 0x623d8c0531545 0x14c00f401980a6 0x8e0298022803f 0x208a39cc0530e71) (w 0x14c40747e980a6 0x1ff602987fc901f 0x336a398c0530e61 0x14c218482380a6))))) (q (q (q (q (w 0x20ee0298cc68863 0x341a434c05319a9 0x14c54a48dd80a6 0x14e0298d209203) (w 0x233a337c2b90cdd 0x194c596491d9646 0x25fe00c87da927f 0x167a4cec36f0e2d)) (q (w 0x8c3d449a388f2 0x74461b49a78032 0x278e011879493a7 0x64011801f0f55) (w 0x17ec2138d5493d3 0x25fa213cabb041e 0x1e2a4bfc023003e 0x1ec24f5c0190046))) (q (q (w 0xe1c6154a3b97ae 0x95254ac35914c3 0x189c4944aa1870e 0x2a8e30e82d69253) (w 0x278e00c801f13c5 0x2a9619b83410e2d 0x212a561c34b0fa5 0x2a8c33a4ac581fa)) (q (w 0x2a3a2dbc5b715a3 0x1eba569c911197a 0x77c1744ad5838a 0x73c2d24ae783c6) (w 0x1a2429d8d109657 0x18141ad85f71286 0x1ab440687e106fa 0x2a5424f43838706)))) (q (q (q (w 0x1bc0a34a958d5a 0x2cfe0aa8254965b 0xd6c0c581850116 0xe041bd82549687) (w 0x232603688c896b3 0x64011801f0049 0xe665ce839896c3 0x34425b2c1530fb5)) (q (w 0x2a525bac5830b16 0x7c4f54b7f8afa 0x269e00f89a693d7 0x1eb25ccc09f017d) (w 0x1b1a5d6c12b0262 0x25325dfc0ef01f6 0x186434e494d8b56 0x1a6c68e839497af))) (q (q (w 0x1acc23385a49827 0x2d644de82548b4b 0x308e59c8394937b 0xb6c16c825f03f9) (w 0x30c607b87e09857 0x51a620c0f70fd9 0x48c6714c47838a 0x9544d48abe98ab)) (q (w 0x54c0ea82e69353 0x16920eac2c5020a 0x160c3534abf8af6 0x26a63c389a898c7) (w 0x1002637c36914ad 0xdcc46d4c97977e 0x33166648d2e997b 0x331e29a85450045))))))))) (q (q (q (q (q (q (q (q (w 0x33463ea89b113d9 0x3356299854312fd 0x308a66dc2d30b79 0x296c1d54c2386e6) (w 0x148c288892e99d3 0x341e69585f099f3 0x24ba684c1b70285 0xf1c68941f583ea)) (q (w 0xdac4ce4d218796 0x34ae0398a0c933b 0x61a697c02d05b9 0x18d40734d3582a6) (w 0x160c2c589a69a7b 0xa3e0f6828e9a8f 0x352e34485e91039 0x16ea6a7c3711a59))) (q (q (w 0x11445544d6783de 0x26fa6b5c6590d46 0x71c64a49bf838e 0x35ce0f789ca992b) (w 0x28121a6c34d1089 0x1fdc3de4a058246 0x9bc06147f785ba 0x28161078a049aeb)) (q (w 0x9526bec5f704a9 0xaac5274d7f86fe 0x18a40ad8506949f 0xd0c51c415b8c5a) (w 0x36062fa8b109473 0xd8c6c1c6070861 0xadc16d436386b6 0x361e2858b189b0b)))) (q (q (q (w 0x30161158b591809 0x2c526c4c1bb0fc1 0xdb44e04b158bea 0x2a826c5c69d0d32) (w 0x2d640d94aa186fe 0x31fe2308c7e9b1b 0x5226c7c4570b31 0x2a926c8c077038a)) (q (w 0x2dd45b44d938d86 0x36562c189ea96eb 0x51a6cbc7550ed5 0x160c4f44d9980e2) (w 0x367615a892e9b37 0x15aa6cfc1e905ad 0x162c526456b8d5e 0x204e3218812949b))) (q (q (w 0x2d6a5a9c1d116a5 0xe945244b5b839e 0x1fa62c487e89493 0x14a5ddc25d1775) (w 0xe8c68040538c92 0xd8e35683629a03 0x332a5baca3d16e9 0xe8c6934ccb8c8a)) (q (w 0x34861d18d209a4f 0x8325cbc213172d 0x2f1431d420d8c72 0x347e1a88d1e8c77) (w 0xe1c6d0c37f101d 0x167a6d1c6591022 0x35f26d2c5710a66 0xd6c34386890cba))))) (q (q (q (q (w 0x2d6454089bc9b4f 0x2a0604f81b0937b 0x6ba581cb031241 0x7b416d4da982ae) (w 0x311e03b8c469b57 0x2aea6d6c0f70fa1 0xae43894daf8bf6 0x36ce07b87d29b63)) (q (w 0x95264dc4611935 0x2bb6321835915da 0x7c0118019075d 0x36d619b8bba875f) (w 0x50a3fbc1ef0fed 0x7e40024db7823a 0x130a6dcc15f05ba 0x1d443aa8cdd09da))) (q (q (w 0x36ee09084c499bb 0x36f63aa8cdd09da 0x168210dc04f0435 0x15244f54dbf88d2) (w 0x124c49e4dc18a6e 0x1142594dc3820e 0xe7411482dc9b8b 0x372619b8aca9b8f)) (q (w 0x372e0f181e10615 0x18426e6c29f15e9 0x1f3429f84e508f6 0x73c12746119176) (w 0x21c086818a849f 0x65c46e80be9b9f 0x37460c188dd82ae 0x15ec6e9c0a10365)))) (q (q (q (w 0x6cc22580c49bab 0xa2c12a4dd78142 0x14dc2a48b609bb3 0x1f8458d87ec9bb7) (w 0x25fa6eec5090a9a 0x2eec2dd4ddf8b06 0x14fc2a387dc9bc3 0x37962118d029bc7)) (q (w 0x237604381cf11b9 0x379e19c83470e2d 0x2fa26f4c02f0b79 0x37ae2fa8b070c6e) (w 0xb626f6c2a11aa1 0x41c3ed4def856a 0x283e0838a0e9be3 0xe726f9c4691975))) (q (q (w 0x37d61a082dd04b2 0xe5a61bc1d3186d 0x37e619a8df78392 0x37ee1d183a50985) (w 0x10fc0a380711a01 0x13123c0c4c90f02 0x15545f94dfd8902 0x36660908d989bff)) (q (w 0x12444ec4e01947e 0x257a701c54d0cb6 0xdb45654e058246 0x38261ce83971c0f) (w 0x250a705c1590045 0xeec25c4e0d86c6 0x14dc2a4897e9c1f 0x384e24484c49c23)))))) (q (q (q (q (q (w 0x7345a14e158ac2 0xddc10489929687 0x386604e80be9c2f 0x20b2093c127161d) (w 0x10b425c4b0f866a 0x291e52382ae9c37 0x1a0c45885e903de 0x20b407488889c3b)) (q (w 0x22c2444c6410fee 0x12ca6b3c5e91ace 0x252c16e4e1f81d2 0x19b24a5c1ef105a) (w 0xa9c14a466d8e32 0x388e15982ae9c43 0x389616e82b716bd 0xd3260fc2b3183d))) (q (q (w 0x3d40a180f50242 0x180c3ba87a69c4f 0x120430f86848eeb 0x6ac4b781b29c53) (w 0x313a4b7c09f1bae 0x1e94301437f86fe 0x1054248863e9baf 0x185a715c1e303ca)) (q (w 0x38b622585f704d2 0x38be32c83871045 0x190444486371c39 0x12e41d8881c9c3b) (w 0x1a2440ec6370bd2 0x387419a8e318d0e 0x387632087f701d2 0x18dc31086db17d1)))) (q (q (q (w 0x14fc3208889055e 0x207434346db83de 0x3a436d8335180e 0x1b6e29f86410fee) (w 0x2dd240ec6370961 0x38b44be4889979e 0x2dd630286490862 0x327c1948e0306c9)) (q (w 0x124429f883f0ade 0x23142b78bf28653 0x17dc29f83290db6 0x1d7c36d89ea8653) (w 0x14fc27281d886cb 0x231436d883e993f 0xca41b28c9f1c07 0x23fc70143298bea))) (q (q (w 0x12e2194c3290a7e 0x50c07484b507ca 0x1f8432081bb0246 0x181c218886104e2) (w 0x316a1f2c80d1446 0x20341ac83e50c66 0x185c1458c4e87cb 0x14dc3408d1108c6)) (q (w 0x20341ac860707ca 0x155466c43e5979e 0x200c4ff897d06d2 0x181421888610622) (w 0xf9424f85371a22 0xf964068bcf1446 0x27f2340c58b14c1 0x139440c8c59036e))))) (q (q (q (q (w 0x360c57648038a7e 0x2b9c27287f293fb 0x14fc5bf47f38c82 0x316c60c87d098b7) (w 0xc4413887f301d2 0x205c31e88028fe7 0x1fb40dd814301d2 0xbbc09183110fe6)) (q (w 0x27f23f9c53f04e2 0x1904324856b1c56 0x2f3c32c853f06be 0x27f43fc8b7e93fb) (w 0x13125bfc7f30a7e 0x15ec0da4c5b9bfe 0x4645ac8d810146 0x12440728be918b6))) (q (q (w 0x14fc32086370902 0x1842072c24d104a 0x1794074814900ee 0x21b40dd8aed01ca) (w 0x2dfc41f88250fda 0x14fc1af82710fe6 0x14dc2a48d1081cb 0x17961078a16836b)) (q (w 0x18cc24084e71551 0x25941b480e90972 0x139e09186411902 0x167a308c0db0225) (w 0xeb250bc4e508da 0xd7c5764aa9882a 0x234610788d086bf 0x35fa1f2c3e51095)))) (q (q (q (w 0x242a576cc4f0d02 0x3894157490b86d2 0x108c2f48921066a 0x7bc52f89951742) (w 0x15343f24b7f800e 0xabc19a83430d0e 0x22f432c8641106e 0x2cec3614c5b8566)) (q (w 0xad415b80351596 0xabc41682dd0c46 0x368264fc1ef0dc6 0x366a66cc6a714c2) (w 0xdfc4f44d7f8b16 0x2a545308537101e 0x196440a884f1afe 0x160c54a437f979e))) (q (q (w 0x313c3af8537152b 0x33626bfc84d1b46 0x288c32c84311a8e 0x7bc37188d08863) (w 0x1fb42a68e3099b3 0xabc07483350686 0xacc320883f1102 0xd0c64f88709103)) (q (w 0xa0c49748718386 0x34566f38d14993f 0xe6a6a3c51f0b35 0x34546c0c36f053e) (w 0x2b6c3aa878c9b07 0x366e6f3839c8f1b 0x165c5af85091a95 0x291a6a5c0070836))))))) (q (q (q (q (q (q (w 0x1a1c47f83350bd2 0x291e32c81ef0c82 0x32c6a58b5f161d 0x3a471484c51676) (w 0x106c2cb85090fee 0x2c3e0f78641000e 0x1f4c62783431961 0x139a5afc54d1b82)) (q (w 0x17a419a85b90762 0x33645af88ff0d0e 0x220432c8c5b0b56 0x313c6ca44e78c82) (w 0x20a45e7838516d2 0x2da43eb4881907e 0x108c3ac4b5f8fda 0x2cec4db89951742))) (q (q (w 0x38a407c80ed119a 0x153452387f701d2 0x15542ad855716be 0x7bc3718c490c82) (w 0x1fb42c58b5e8dc7 0x2c3a523c54d1bb6 0x21c43718b0f8392 0x139e27388811892)) (q (w 0x196462786811b41 0x27ac6e08a948d03 0x20fc4138bcf0d02 0x2bec30146e38fe2) (w 0x318a438c79f1576 0x313c55d897f0bf6 0x1fd45e78e2f109e 0x16e254ac64110ae)))) (q (q (q (w 0x83c55d8afb0eea 0xdbc1bf85ab14be 0x17a419a8df7182a 0x127e54a88ff093e) (w 0x48c2d68a3f1851 0xd7c0e182791a2a 0x127c46988250fda 0x1b8c60a8a9504e2)) (q (w 0xda41078d54893f 0x70c627884f0b2e 0x1dd642b87d512fe 0x109e2aa842706fd) (w 0x70c3e886811bb5 0x153428484270b2e 0x11643aa8d14884f 0x2a4417c87cd06de))) (q (q (w 0x2a3c2fd83c50982 0x234c60a820f1576 0x155c2aa84350386 0x70c2cb859b119a) (w 0x1dd421387ed1622 0x14242a685370a92 0x2da2213c6e3093e 0x1fd44208b751bbe)) (q (w 0x10c434a86a6893f 0x2e841118a8b0bf6 0xe741b48c4f06fe 0xcd447f85e9072e) (w 0x19643208687093e 0x269a1bfc1c9179e 0x2da43fc88410d02 0x291c0e185970aaa))))) (q (q (q (q (w 0x2f3c1bf85090a6e 0x10dc48888cc86ff 0x379c51744318876 0x143c218875516a2) (w 0x234c2cc85970836 0x10c613c81c3111e 0x2e84111c2231515 0xe745a388cd093f)) (q (w 0x1d543cf8de70c06 0x9e444788d30e52 0x16e42d588cc8d03 0x147c2cd8419083a) (w 0x10c42ad85570d02 0x22dc6f344318386 0x2d4415388d5073a 0x16e2340c1c30eaa))) (q (q (w 0x16ac3408419083a 0x156c2ab8681919a 0xd7c28485970b36 0x9c43f681c30862) (w 0x234c447882510ae 0x139c213888106fe 0x2e9c0fa437f8cce 0x2eec41b85ab1742)) (q (w 0x2b6c1cb839d06e6 0x2f1461d86670686 0x7d62ae841b17a2 0x36e45dd82d31741) (w 0x17a45d042d3873a 0xb4c19a82cf0d12 0x2624262862500ae 0x2e9c40084890caa)))) (q (q (q (w 0x30ec00386670b56 0x165c2cc8bd1178a 0x9e441b855d0836 0x19040fa87d31b4e) (w 0x1f4a0fac1c90fe2 0x14242a685970386 0x1574587855d03ea 0x24bc1a38b7283eb)) (q (w 0x9e4167c61b16a2 0x165c20d850906be 0x1f4c0e18adb0b32 0x30ec3f8882704e2) (w 0xb4e2ae8bd1178a 0xe9c213c0751a81 0x16ac312843196f6 0x3502273c7e5023a))) (q (q (w 0x2dec1d381eb1bd2 0x213c2d5862501aa 0xdcc02b84e704e2 0x19544a88989098a) (w 0x186c3c688010912 0x199c2cc85970836 0x2f445e28c3b000e 0x38140fa82d30aba)) (q (w 0x389a0fac37f0392 0x22fc1a1839d053e 0xb4e0fa883510f6 0x83c09382391785) (w 0xa8c1598c5b12ca 0xcd41b1839d10c6 0xb4c3f1854d0d0e 0x21ec40888bf0c82)))))) (q (q (q (q (q (w 0x35fc32c81f5106a 0x7d40e48811179e 0xe741538b50824f 0x1f12169c34315b6) (w 0xcd43b3839d054e 0x83418286870512 0xda408c8a1f0626 0x369c2448951098a)) (q (w 0x186c16987e31002 0x166420d88630a12 0x199c1668e050b2e 0x204445f8641000e) (w 0x15740e4883510f6 0x106c56d82ce85a7 0xb3e2ae8bd10b32 0x204445f835f04f2))) (q (q (w 0x72413887e310f6 0x157444382d3109a 0x7d40e48127118a 0x316c4448860824f) (w 0x20cc32083e516fe 0x92a0fac1271162 0x366a125ca3f1b6e 0x4843c042d39596)) (q (w 0x92c004800114be 0x21d2125cbd105a6 0xe5c1b686970446 0x2a3a111c5ab073a) (w 0x5245d084c1044a 0x1a2451f85e90286 0x297c11183351bce 0xdfe12585610ac6)))) (q (q (q (w 0x22ca088c3bf0221 0xd7c3f0827906fe 0x21dc70e884b04e2 0x22c4419880d116a) (w 0xdfe09381f51176 0xf9651f84c10285 0x21d2273ca5f1222 0x1a5c0a4839b0452)) (q (w 0xce46f384e7147e 0x22cc2d58a5f0446 0x10d46e6824b0ac2 0xdfc2a681b50fc2) (w 0x22c441988b510ee 0x6d609381f51176 0x387442582711b11 0x7d42a68d8883eb))) (q (q (w 0x49c41988b1036a 0x6d61558254824f 0x6c20fac21b0455 0x2074343421b8142) (w 0x2e143fa42238c82 0x139e1078d1686ff 0x106c3b5861b1721 0xa8c15383970b32)) (q (w 0x354234ac55d073a 0x286c1678373167a 0x20ac25e86ad107e 0x5b2167c1c31072) (w 0xa607981490052 0x3ce15881191269 0xac62c782cf024d 0x1da43618d2b1755))))) (q (q (q (q (w 0x25441b981c9154a 0xb3e24484c5023a 0x80c5d080271a01 0x2d2412b825f04ca) (w 0xb3c4138aef021e 0x1f4c41c882b066a 0x7242cc861b17a2 0x262402b895106e6)) (q (w 0x20d424484c5023a 0x20dc5fa8bb28dc7 0x20ac0038db90276 0x34023bac1c91072) (w 0x17045d08bf5005e 0xd840878b4903ce 0xe745dd8775104e 0x2f443e986410dc6))) (q (q (w 0x262402b895106e6 0x200424484c5023a 0x72420d85990c36 0x20fc58d82b11072) (w 0x286c33380071056 0x12f42c781270d5a 0x2a0c3c542b1906a 0x14ba371c1cd1626)) (q (w 0x1dd65db852f8ef6 0x7bc1578e251059 0x1e0603a84088ef7 0x50c0a380711745) (w 0x1d455c48018812 0x220603a8a0c903b 0x1e34444c61b0b31 0x72c5a848ff97a2)))) (q (q (q (w 0x199c29785970b2a 0x171c66e4935800e 0xdcc34a8aa50716 0x234a2e3c5990b2e) (w 0x200420049a7978a 0x1e6c5d78cee9003 0x130c26484090e92 0x143c40e8801086e)) (q (w 0x106c2cb8599134e 0x1172287c1c31bf6 0x1d84204859b137e 0x1d8639184011002) (w 0x1d8428f86810b35 0x155c44788d3103a 0x1ab4287855d0ab6 0x163c09380070cce))) (q (q (w 0x24d4287c1c30562 0x49c35689a71bf6 0xbc377451f8b1e 0x23344ca8d0d17ea) (w 0x1c333877b0682 0x1de615387788d03 0x1aa40c581cd0f9a 0xd840878b4903ce)) (q (w 0x19043f6868110ae 0x16ac6de8ade8d03 0x37342e384310c4a 0x1a045e8895119fe) (w 0x14242778123023a 0x269c6fd850f0b2e 0x122426184c500ae 0x49c356851f13ca)))))))) (q (q (q (q (q (q (w 0x10c60e482b10b1e 0x1324090811d0d01 0x166430d8509086e 0x1ab428782b10b2e) (w 0x10c46fd858f024e 0x43c1b087408863 0x10c2277c54d0c82 0x72420d44318392)) (q (w 0x2d3a218c4310a3f 0x1d45798149168e 0x2bf442b45c78ec2 0x186e32081e703de) (w 0x166c20e84190b81 0x7242e3861b0eea 0x155c44788d30fda 0x1ab4218855d0ab6))) (q (q (w 0x163c09380070cce 0x23fa218c50f0562 0x171e0e1850f8aba 0x1a5230dc55d1111) (w 0x131409081c9059e 0x1f12167c55d0912 0x2d240e681e70ef2 0x2134087836109de)) (q (w 0x165c2cc852f059e 0x157432080070cce 0x171c3f181c90c36 0x163c09386ad118a) (w 0x10c415888bf10f6 0xd1c151839c8563 0x15740e1841a859f 0x157428f82b08b8f)))) (q (q (q (w 0x163c09386ad118a 0xa1c30042b18862 0x11944f544318d32 0x171c287446588e2) (w 0x147e32a89248a1f 0x1b1a2e3c1231849 0x351a340c0f901da 0x355c5b9469588b2)) (q (w 0x187c25f85ca8e83 0x28340fc8de8897f 0x79c1d889488ec3 0x1a2c2f48ba10b72) (w 0x1b022dcc5ab0c82 0x7f437c86b71106 0x9f415a82b70242 0xb640a18df505ba))) (q (q (w 0xd0c07a839d072e 0x1dd6697814883fb 0x7f61a180f503fa 0x218445888d11095) (w 0x1de645a88b31066 0x2fcc2aa8dfd1005 0x1b6c42048018a7e 0x200e359882910c6)) (q (w 0x200c35981231001 0x1c9a3bcc2b10ef2 0x49c41988610322 0x1fca401c2b11166) (w 0x3923f9c6b318ce 0x219c43187d70496 0x201c19a87f31052 0xac41af82790622))))) (q (q (q (q (w 0x155440c81b710b2 0x1de4138853f17e6 0x20523bcc8030d66 0x1de43f887f91a6e) (w 0x14fc3598bf30aaa 0x17fc34d47799006 0x1e4c32686c106e6 0xd043f08d0d18a2)) (q (w 0x1dec19a8343066e 0x297c6b38ba10846 0x199c2d581ef132a 0x22c415888b5000e) (w 0x49c39388331096 0x28fc70347f38562 0x6ec0a48397073a 0x2e842118bf49007))) (q (q (w 0x79c2d585bd036e 0x43c5a488b109de 0x1c40187e106c2 0x20cc45a88770c82) (w 0x201e15881270e4e 0x222651f8db70d85 0xe5c1ce836d1596 0x73427748ff8376)) (q (w 0x1f0c47f89358fc2 0x21dc403807500ee 0x49c3938833116a 0x28fc16948078562) (w 0x6ec19c8dcd0292 0x22d443b84ef0fc2 0x92c57749499066 0x37340a384c117a2)))) (q (q (q (w 0x199c4a48d41036e 0xb3441988b510ee 0x92a4f2c2b11162 0xce46e682d307ca) (w 0x1dc3e189350376 0xf2c40388b113ca 0x1c9c41988b510ee 0x22c2169c2b1024e)) (q (w 0x92a1f2c2b114be 0x2e840dd83391bca 0x13bc11287e10b7a 0x20cc45a88771292) (w 0xac445885ab1aae 0x79c31b868489df 0x16ac3208b490b72 0x1d43618de68b73))) (q (q (w 0x50c0a487e1023a 0x6dc2dc80e9021e 0x244454785ff09de 0xb4c40383351162) (w 0xf9439388b510ee 0xb4e1588833024e 0x13be47f88891bcd 0x37740dd881d1b9a)) (q (w 0x1c9c3f983e505a6 0x22cc09388330d5a 0x49e1588877116a 0xb4e41f83290939) (w 0x1acc3db86db0f89 0x14fc32082d28653 0xd92169c8270d66 0x31fc6d28be90bea)))))) (q (q (q (q (w 0xc4c4008119041a 0x1394320882705a6 0x1acc5f9855508f2 0x1b6c29642d38a7e) (w 0xd96359866713ea 0xe7415381d10651 0xd941068687066a 0xb4c18988010232)) (q (w 0x6dc17782b10c82 0x1acc5f985551032 0x19046f5420d8a7e 0x27aa169c4e50a7e) (w 0xca63598c7f1b4a 0x36943af824b16c1 0x37346fd89a718fe 0x9c4169832901ca))) (q (q (w 0x6dc2aa820d13fa 0x139423c881917e6 0x1de4093853f0d66 0x17ec6b840e58562) (w 0x83651f8de6824f 0x276a125c621116d 0x11bc00c42b18922 0x6ec65a432988c6)) (q (w 0x4841e584c886cb 0x14b62458c0887cb 0x7f22dcc1d31865 0x73c64d41fd8376) (w 0xdcc0908db88d0b 0xd9407a8343184a 0x355c57743658376 0x360c2d68a3e8db7)))) (q (w 0x2612393c1bb1832 0x4840a3477986da 0x1c6a3f9c1bb1006 0x20a2400c2a90d82) (w 0x134a401c83f06e2 0x403c57509c6 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,2150098844208105591415719610859524),(3,712789),(5,9076766459352336187558),(6,1777731),(7,99512312578089),(9,68727664844845),(12,119860593524869),(15,119860593524871),(17,119860593524883),(18,702641815212294172),(20,270233571774644229),(28,7674638256168252850309),(35,7342691439533838475398),(41,77078245444448234050519202),(52,46733808074805),(64,8389492795),(66,15944260919304),(75,68722698330144),(82,67102983767830900373586054),(85,110621361538171436483854374),(88,8523726907),(89,1013430876867526816),(90,69827377856572),(102,85232664866591971570057243),(104,68726255132717),(114,16980287575),(121,9408695262688422813719),(136,990909030104211589),(146,47832917008403),(147,1153061707439792191),(159,88255274414892394825711620),(167,262474118076966323544475885574),(172,9224371956933029240979),(173,9039904516195933970589),(175,55528894341140),(179,68725181653069),(180,981902380337037398),(181,134702322122836),(183,68725651497020),(184,38085074311363111413989420),(188,572017632325853239),(196,8228238752157111845004),(199,454892702778335252),(200,572013783363805225),(201,14942159959821339664390),(218,837766849014022289),(234,6936804533562567213203),(235,1013406683718885509),(236,1148541614803321039),(237,6510051376),(238,8117535783463230546077),(250,727939572700668332718904606729),(253,10773132750418941878276),(254,450407795049955357),(255,10773348927599370608644),(257,11544076420),(258,12080947332),(262,32038969464750270773895174),(267,10846928735012546469894),(268,10847144907794660253702),(269,8191286718314249928849),(271,1652879341253935148),(272,11678310534),(273,77380587498748243787415740),(282,9194151956),(284,22542538678277),(285,118209647484969),(289,1806001728584532012),(293,56629077106735),(295,8302034753247149006993),(297,21104030009139818081447655068085469228),(298,102266259734690),(312,1153060607123431581),(322,1216014784571498502),(326,4564057206446336809721012212007047),(327,21103644531929143198848045331077283846),(329,9408852888125290291350),(330,26391030702085),(331,66800826099900788803485832),(343,454896551270432809),(344,1148538865957118109),(351,463926291117498400),(359,24741763350557),(361,139103322153165),(369,544758000333941088814342766726),(374,828761848849604741),(376,76170185763930494244798588),(382,17613609726801645310645872814238875652),(386,855785096552431766),(390,9076653869361651949718),(396,7181320242),(404,14631444613),(422,2150098844208105591414070947512326),(428,1139514621721690274),(429,1139514621251829917),(431,9445872497403442348194),(433,9408978992213727133853),(434,38387305937419498271711261),(446,1148522920622260386),(447,1098981675520778292),(449,631425893412187144059192344604),(457,4095641094161963606038),(460,3800484176835419430944),(463,80273342496835),(467,163425616602537183589726994436),(468,887298196832829572),(469,896305396087570564),(470,950348591616016516),(471,124809201172684),(475,1459212463857246212),(476,1459221259950268420),(481,116561924366468),(484,463924642990972935),(486,1468220762757849094),(487,1468229558850871302),(488,6612337908430164117279736797970438),(492,117661570228358),(495,29140078370836),(498,56631157776391),(500,262463237744594295481530769412),(501,7305658333200229924999),(504,932341890627543180),(507,1153060607593250989),(510,572024229395554336),(512,15053020595190753755202),(514,923326993851793540),(516,1842020080779714564),(517,932334193106534532),(519,68726724976693),(520,986377388634980484),(521,17614360195764928077464284904494039061),(522,119860593524899),(525,53332622811168),(527,7181475908),(531,55528357437445),(536,110621398517228527652814911),(544,38387453479846891496267846),(546,968383332164452484),(547,8302025742196852170900),(550,8191295734861366821014),(562,119860794368040),(577,69825297096763),(582,14351972260597132320786),(590,1148557009576755388),(591,4058770141607484596265),(601,990910679573102740),(605,9261364524272049627284),(607,495452590235639891),(616,7933050320630238863494),(618,999917878962077846),(621,123709488226454),(627,495452587550908438),(631,21103644583925042368377804664550244356),(633,14757823148216879308818),(635,69826370846779),(638,74357940935342691024781490),(642,2150173130585465956269840052797468),(647,314468810091766577251376955421),(655,69825297342519),(662,6308945939),(663,2515281262251981731506388558430236),(681,5111771402567281864138860839272596),(691,9408695262138332397718),(693,1148557009711014095),(710,91816603738213),(713,1139532208471277596),(718,88859811120683203371794438),(722,9335065933273747808416),(726,30239321489415),(727,227),(728,68723436593188),(729,382836208453361669),(730,4501460462632102674469),(731,37782953708079374922121269),(732,8302034753247350333585),(738,436899746557763616),(739,391843407708028957),(743,68723436609568),(747,1153060608667254845),(752,68725986803765),(753,8302034753247149424800),(754,463918595073040425),(755,47832446869511),(760,1639370194458083372),(761,1639378441399271468),(768,1648378493358686254),(769,1648386740299874350),(774,269902968788186869195566759980),(776,810733704968315012),(778,14610298722576975192108),(781,572010484829118496),(789,1022438075987951764),(797,4686022489958167199788),(818,1144052860663316666),(822,33551602663459632861003820),(823,441397847418920998),(827,4612235513113438953532),(830,140204712845502),(832,1842008535035191302),(834,1013430876934627485),(836,1153060608667254972),(838,46733271146546),(840,1148518522240155798),(842,436891497200328721),(851,1153061708313116862),(852,1351821),(859,1751936540138848260),(860,6509740040),(861,1769950938648330244),(862,972895731106373767),(863,69825297104947),(864,1751958533056086060),(865,1823994134176776196),(866,3318039),(867,1842008532686258180),(868,55531042119757),(869,19948751844240868136501252),(870,3252489),(871,3318025),(872,140204712902839),(873,53332488609824),(874,34088820334630),(876,3318029),(877,2515281264670128415047038104092700),(878,3318031),(879,3350799),(881,7674638254519052541992),(882,1153045214564941981),(883,12064648055249806393410),(884,9076653868809680478247),(886,139104663273524),(887,1643850149081956356),(889,110016861721360227189096492),(890,3318043),(891,3350811),(893,3252517),(894,55617340021349719261298740),(895,8389484597),(896,3350821),(897,50583239319571),(899,3252519),(900,495452588557656105),(902,3350823),(903,1769972931565568044),(904,14646976032994075500562),(905,1783483730447679532),(906,990388907281733631615105925138),(907,1819512527466643500),(908,1842030525603495980),(912,9335052399928568274998),(913,14352044320389790793794),(914,14499402080404399087634),(915,3911007011441152860182),(916,14499618272979467206722),(917,14794766178158820032578),(919,968356942811529316),(920,8043748802220791185540),(922,3350845),(924,9408979010355669147810),(925,144295842390971137499199861702962712723460),(926,1013431976379195575),(928,55531914240017),(929,1157564204535513140),(930,207993875794555024665588318212),(931,3318085),(933,3187015),(935,3252551),(936,3318087),(938,14942340130748496445506),(939,14757800630218742456338),(940,14610298737421724516418),(941,15052948535398095282194),(942,14499546213186808733714),(943,119860593524836),(944,454917441991213061),(947,792719855879069796),(948,3318097),(949,1819524075560099884),(950,44530679470490663348213389820904472580),(951,118211795656837),(952,3689691126247949647876),(953,3219821),(954,270245116848013317),(955,3318109),(956,69822948048925),(957,30528476340580330452099078),(958,3318111),(959,98530332310453589293457414),(960,15089828501748629823497),(961,77380661294669605875671081),(963,851279847053607069),(964,80273342496875),(965,80273342496808),(966,21103644608687471038461502757770887197),(967,80273342496868),(968,954843394345042004),(970,1134987379439861884),(971,105015844151461),(974,1143994578694602878),(977,963850593599782998),(980,819735405523927094),(981,80273342496870),(982,1008886589873487968),(984,77380661402821424854696098),(985,657604719426961424),(990,486444288650321940),(996,314468810091802611547632033836),(999,15053034108739421585474),(1005,810728206269186100),(1012,1148557007630278818),(1015,68726255427661),(1017,314468809722737116886476234760),(1019,77380587498685011130130452),(1021,1139531666433941652),(1022,64382089111547529435299997),(1024,32038674262801896899411984),(1025,139650191056936),(1027,9408947486809692717254),(1029,1139528917520195732),(1031,77380587633839737786450082),(1033,1139548159779184797),(1035,68010194880083211127767188),(1036,1153045214430666912),(1038,22542136090629),(1039,68726255394893),(1041,633901773896676362166604251298),(1046,454900949786730537),(1053,9408654726442077364369),(1058,2150098844208105591415721020260358),(1065,9408911464060658778288),(1068,1491011),(1069,9002839869819446263945),(1076,123709689569415),(1080,118479379365666524575940649),(1082,2048766033420227578026672261546020),(1084,98966516506685),(1086,9445746397716005191887),(1088,29139809861637),(1090,67627347927078),(1091,121502545199136),(1092,122406949266705198939684868),(1094,4361173682034490242070852326752391),(1096,69825297080375),(1102,563003284902903825),(1109,56630687752199),(1115,56631426015279),(1120,279256165937225769),(1124,972886384317177865),(1128,3911173669917072728105),(1130,53330475032593),(1132,807167736727741344533778341910),(1133,69827377741886),(1134,68007870329103000978653317),(1135,6383316631413488566420),(1136,53332018634781),(1137,69825297276990),(1138,68725181440053),(1139,9408812373322977894598),(1140,463909248217432086),(1141,46732801212438),(1142,572024229798355023),(1143,9002857885867424759941),(1144,47832447057940),(1145,1153061708313116883),(1146,572017629976780822),(1147,1013432525396541492),(1148,454917444138770437),(1149,1747442840008957956),(1150,34088551882774),(1151,2576128489248662461534013315137540),(1152,981897982156251301),(1153,9408852906269715611798),(1154,6936791011218812985484),(1155,9113538349759926034565),(1156,9002984002601855647877),(1157,1153061699789250623),(1158,68723168157725),(1159,3691421725),(1160,60480052568134),(1161,12950091770787864870978),(1162,1148519072331514006),(1163,1148519072331612310),(1164,9076811512942943682710),(1165,9261373532570748764310),(1166,16912310364),(1167,9003024536647971258573),(1168,9445881522748867313852),(1169,1013428677843796103),(1170,69827176415287),(1171,1148541614467235975),(1172,1112492474403037332),(1173,990910679573176468),(1174,30240126828564),(1175,262470492037476332793191841836),(1176,1148549309102653602),(1177,9003024538847128756372),(1179,8117414159882596360340),(1180,1153060607526084765),(1181,12818186272),(1182,9335025395928627650708),(1183,563003834994483255),(1184,1153060607593390268),(1185,1153060606586618013),(1186,972894631258988691),(1187,9334881264245931221140),(1189,66498890031566697129222185),(1190,463926292661289037),(1191,1013428677844189334),(1192,69825498669118),(1193,950360688727212182),(1194,9335052421375286984858),(1195,77380587521269540660576461),(1196,46733808001044),(1197,9445881507353825247392),(1198,207994783005536658841307095046),(1199,572010484828921878),(1200,7932928714643804045462),(1201,572025879535558743),(1202,32989040254996),(1203,972894631258988692),(1204,69827377725500),(1205,69822679760934),(1206,954842291477291049),(1207,42207532655818064223487422742362464392),(1208,628941247698974383220416757902),(1209,68725651243059),(1210,105007051849766),(1211,13540387581146570522690),(1212,274854729019115366590001463342),(1213,90712930852902),(1214,9445881522749001547998),(1215,981897982156111924),(1216,47831507435527),(1217,32989040255012),(1219,67627213692964),(1220,572010484829143110),(1221,53332488618001),(1222,69822679744544),(1223,139102919516317),(1224,495452588020785190),(1225,34088551882790),(1226,463926291520200745),(1227,76774980719648480066453646),(1228,454892702644117542),(1229,69827377856604),(1230,1819512527802261548),(1231,54431530385428),(1232,76473634987712128990462130),(1233,1153045214564942040),(1234,6510329948),(1236,9408654724793481052317),(1237,68723033899040),(1238,88515182559248),(1239,1108005919353659542),(1240,98966516178965),(1241,130300517498972),(1242,68725651447861),(1243,1787965337157812228),(1244,414377898519330836),(1245,6509723656),(1246,549700692145365843807141281937),(1247,53329065590801),(1248,314470321470415540720478142508),(1249,10805764116),(1250,563017029805252677),(1251,9002857885867559002276),(1252,105011884277870),(1253,46732935602212),(1254,68725986992181),(1255,68726725247027),(1256,563009333827764284),(1257,1139534415682830481),(1258,68725651431484),(1259,563003285440069692),(1260,9224371956933029675165),(1261,1148538865957093533),(1262,53332018757661),(1263,7674638258917837250696),(1264,9002839869819446468756),(1265,1135026966690889852),(1267,9224227824150620029085),(1268,119860593524838),(1269,119860593524776),(1270,436895898602283028),(1271,436900846605959197),(1272,53332622934045),(1273,1148555359906676919),(1275,123314344747336099095494722),(1276,122602056810528),(1277,68725651120160),(1279,9445881522749001547966),(1280,53803323994527483543601180),(1281,1067457027616506011),(1282,463918594066391081),(1283,2576128491365168170659189658861612),(1284,29139474292756),(1285,68727664902197),(1286,29139205685253),(1287,8117526762517664342163),(1288,62870636653085369849487502),(1289,563000534983155732),(1290,68723033915421),(1291,9445746397716005167309),(1292,7674624745369370738828),(1294,117110270566547),(1295,959367336481177747),(1296,1148553160883421371),(1297,140204712566957),(1298,8117553784115428565140),(1299,999887088206897294),(1300,9076811516241478590614),(1301,311992929939422362203222278210),(1302,113260906021007),(1303,32988100558865),(1304,623995531322313148935049543828),(1305,69827377741879),(1306,572025878663061559),(1307,9445746397715198877729),(1308,454910295165706269),(1309,77380661420849020724936866),(1310,140204712927415),(1311,1823994134915096582),(1312,9002984003701568995476),(1313,8389001245),(1314,572025877857533981),(1316,32039670540121858879045636),(1317,819740899793092629),(1318,1148531716178313370),(1319,936844940499099784),(1320,562996688168656916),(1321,1013428126947508360),(1322,972895730301067411),(1323,9445881521099733999806),(1324,454892702174257172),(1325,9076694401758298259591),(1326,108312969494662),(1327,463926292795170823),(1328,140754602934447),(1329,7785354762053053759622),(1330,995397782700515474),(1331,9445746396616225038496),(1332,9445872500154570481824),(1333,1153045214162182304),(1334,9445746394417134698656),(1335,9445746394417134690464),(1336,77379554463061318959366301),(1337,972894630654935133),(1338,8781474434586324025489),(1339,9408979023552627589310),(1340,846777897163235461),(1341,8302025743299115614368),(1342,9408852906269715513494),(1343,74355727132375417770549383),(1344,8191210148874247422097),(1345,936845490254913671),(1346,1135011021691650204),(1347,9076874545743393079471),(1348,9076626847213997645974),(1349,60480052568102),(1350,8191183131675536392342),(1351,56631627399206),(1352,1071978770998018193),(1353,2150175606767775954911349197504528),(1355,69827377872958),(1356,1135007172124975158),(1357,77380661402821425928437922),(1358,3726679202636424126496),(1359,138548934918205),(1360,140200551743650),(1361,67623992074276),(1362,1819512527668027438),(1363,262473817100029646078455365636),(1364,65894242622850078675615876),(1365,22541464928263),(1366,91812442480676),(1367,1787965339640979460),(1368,76472122102460217629556876),(1369,495452590436704297),(1370,64079746868077093224218708),(1371,1270064574820999191),(1373,495452590638030889),(1374,25994340335139282386731012),(1375,1139534415548506272),(1376,69827377455136),(1377,85770296074280),(1378,1008905279020638229),(1379,968371786755506323),(1380,118209647976595),(1381,1819512527466668073),(1382,279253416822448149),(1383,56631627382820),(1384,563000534983155748),(1385,13503584172140067930182),(1386,85771570913308),(1387,4161200147),(1388,53332421550148),(1389,572010485097168925),(1390,572010485097603104),(1392,262463237744553761983627837444),(1393,9445881522747390746814),(1394,391851654649405462),(1395,1098979476296196244),(1396,9076766462650871070886),(1397,572024229395554366),(1398,1153061706232332450),(1399,307041168527758110209454997532),(1400,207993875794555023565875363844),(1401,55528558764037),(1402,69822209974304),(1403,454892702778163205),(1404,1765480330611507246),(1405,463926292258414633),(1407,463924642386993193),(1408,73752592536779443454517405),(1409,77380661434362020106969276),(1410,1148536666665402575),(1411,1139529467276443853),(1412,56627600588807),(1413,69822679752751),(1414,56628540227631),(1416,1144034165945630846),(1417,7674638256169058181253),(1418,633901773896676353913152749588),(1419,8191210144476200878225),(1420,37480722203628425615786028),(1421,69825498677335),(1422,122060287959175),(1423,563003285440167968),(1424,16912310332),(1425,8389484636),(1426,999917878961037335),(1427,11953868503918561271817),(1428,463901001544548359),(1429,9445746397716005126301),(1430,17593662578695),(1431,8389361723),(1432,68725651234845),(1433,9408965508355497582782),(1434,9002984002601856040981),(1435,990910129817165981),(1436,69827176046639),(1437,391858250309730311),(1439,783720904035377307),(1440,9408979023553500029150),(1441,76472675441733133644497041),(1442,9408852909568585629841),(1444,1098981675319459988),(1445,122408425186410819356295234),(1446,110621398422651286210592814),(1448,32039854998555396720312336),(1449,140202833838225),(1450,119688342092277903713206338),(1451,30239858483222),(1452,105015642783906),(1453,1013428127954239645),(1454,5839044627),(1456,981897982155915292),(1457,1108007568553975958),(1458,6641535016898080571444),(1459,1148557009711120606),(1461,56631627014151),(1462,1004420928631717972),(1463,563003286044188704),(1464,1148536114828992690),(1465,4026900497),(1467,1148557008100319422),(1468,13503584172140067668006),(1469,262462330902642123870004674578),(1470,68725987065885),(1472,572013782222954537),(1473,77379960255384546129690686),(1475,9076811516241478566038),(1476,9076798001593969074199),(1477,959366236432547868),(1478,17614360195764928077450771906454241284),(1479,33539064520742),(1481,7674633752568625479820),(1482,68723637747741),(1483,56628540219439),(1484,7674633752568625463432),(1485,56631425687559),(1486,56631627227183),(1487,46731995906053),(1488,59380540940324),(1489,20605184100368234123130393486312914948),(1490,626471413061253009550160543838),(1491,463924644199129120),(1492,1837514832556367876),(1493,184724061036560),(1494,1008906931979452512),(1496,7859209291242790887558),(1497,59380540940356),(1498,12684083232),(1499,55531578957860),(1500,1108004270019068111),(1501,4575283464424686755886),(1502,42041825443638678169279933591151755396),(1503,1842018981268070406),(1504,73752444949314404689027219),(1506,8523702366),(1507,441403896880578610),(1508,14905203422929881440260),(1509,69827377872990),(1510,66498484090639526938181777),(1511,1153061709319676109),(1512,8523595835),(1513,1468220762757849127),(1514,936844940499099788),(1515,69825632911422),(1516,77078245471472032650027186),(1517,6493974569610130817159),(1518,56631426162767),(1519,1148538315999994054),(1520,968356942006222948),(1521,55531511914501),(1522,1013431976379072662),(1523,53332622876701),(1525,141302344695848),(1526,130299040931908),(1527,7010591510958125006983),(1528,16040648871),(1529,1153045214564942037),(1531,62870636653085369849487496),(1532,9003002020299101733012),(1533,100615448461352),(1534,9076770979996407218326),(1535,815237854217158696),(1536,959366236432547880),(1537,9076653869361651925166),(1538,455617249159676937409933942820),(1539,9445872506202488479932),(1541,563003285842878496),(1542,1153045214564909216),(1543,1153045214564901024),(1544,52232909922324),(1545,110621398517228526578942012),(1547,5704802357),(1548,1946337300),(1549,69827377520690),(1550,9003002018649834406021),(1551,463901001746030614),(1552,53332488618013),(1553,69827176136751),(1555,53329870954518),(1556,6509740052),(1557,88255274419400942389723140),(1558,1153045214564942039),(1559,990910679572783237),(1560,1008892084881104917),(1561,8302034753247350358161),(1562,9445746397716004733073),(1563,9335065933273747398801),(1564,51682885427238),(1565,69825498636355),(1566,441397847553171511),(1567,67074706038837),(1568,1144000075715485717),(1569,1153061707440578750),(1570,29140413816852),(1571,2751643665),(1572,55529833930793),(1573,32988570296337),(1574,1153061708313141438),(1575,140754602811582),(1577,1013431976714764448),(1578,572010484829167671),(1579,1148541614467727510),(1580,9335065929974743187604),(1582,14227628085),(1583,69823015346224),(1584,9076770979996205965462),(1586,123153825849411),(1587,69823015346208),(1588,9002984002601856114836),(1589,572025878461669447),(1590,6510313552),(1591,9445881521099733999679),(1592,131398552535110),(1593,69827176546359),(1594,9445881507353825247377),(1595,9076798002144061571207),(1596,8191327264457945694343),(1597,69822679760918),(1598,69822679785494),(1599,1153045214430691535),(1600,47832917008437),(1601,69826371108919),(1602,139102651064525),(1603,118761685901447),(1604,1130525566757953671),(1605,4161241117),(1606,8389115933),(1607,15101255815),(1608,8302034753247350726816),(1609,1153045214564941984),(1610,53329065574417),(1611,262470492295739762522475110406),(1612,9445804952206936891567),(1613,1013430876934627488),(1614,1139534415481462938),(1615,2251609936497372893390938084573223),(1616,8302034751047790600349),(1617,69824827285557),(1618,436896998315450421),(1619,68726725247029),(1620,68723033915428),(1621,7563957791726800871560),(1622,140204712845487),(1623,4496728105),(1625,9076798003793396162710),(1627,76473560916982665657426068),(1628,7932955736241568268438),(1629,981901280825409620),(1630,69827377741871),(1631,76169005104756330836492342),(1632,1139534415213011140),(1633,68725584339012),(1634,172883715272962920245334912622559960162348),(1635,1013431426018943123),(1636,2576128490155799620174094440783916),(1637,66498779337645340180627590),(1638,1652857348336697348),(1639,88859848212345678522023942),(1640,6641530481409327251508),(1641,981889732597473426),(1642,9335065932723052249140),(1643,423386197889835030),(1644,463926290647785513),(1645,3726683693039764267029),(1647,47832447107091),(1648,563017029335531597),(1649,572010484829167638),(1650,121504558719036),(1651,604179122219675351011686326332),(1652,609126650177158998776142250116),(1653,14315123789751604518916),(1654,7010555477762455486575),(1655,13429788187545255379012),(1656,981897982155816976),(1657,9408852905719624155286),(1658,9445746397714998100125),(1659,9445881507354093674656),(1660,2535563671855448907461402672087084),(1661,68727664771117),(1662,999917878961578119),(1663,69826371084375),(1665,2576128491667288936085707345477676),(1666,46733271195701),(1667,32947139744644019507281964),(1668,10804707348),(1669,2150158271677774314969489413120046),(1671,262460819745340580137078677510),(1672,1008926177124515936),(1673,262470492037476332790507159556),(1675,495452587550883862),(1676,999917878961954963),(1677,119687567288493311217205314),(1678,1648378493358686257),(1679,68725181423645),(1680,262474421489161483201370275844),(1681,8117540287063663362181),(1682,1463728156904374316),(1683,32040297760945562395926534),(1684,1112492474403037317),(1686,463904850171043881),(1688,68726724984891),(1689,46732801130504),(1690,8117414157133615882380),(1691,463922444504588329),(1692,463901001410486280),(1693,4685972946511357853718),(1694,9113637413006729183379),(1695,572025877991931983),(1696,55528357437448),(1697,549493036447842323),(1698,121502545084448),(1700,69825498374192),(1702,2150170653798360943369593620054020),(1703,572013781216305193),(1704,6510067760),(1705,47833453936695),(1707,55531914371117),(1708,68723637919792),(1709,10805035056),(1710,1842030525804879918),(1711,2150190453584401461496005454520324),(1712,68723033800724),(1713,25994783133581884581265412),(1714,2535563670948496279326199804018734),(1716,855784546528182422),(1717,9445881522749001294014),(1718,262460819671553603842240454660),(1719,1153061709118447799),(1720,1153061708313141311),(1721,454910295300022313),(1722,62870636653088118829883534),(1723,1112492474403037348),(1724,1004372540053184550),(1725,62870046285209169761992837),(1726,1139541010336301218),(1728,30239724216352),(1729,14905446623357140467741),(1730,29139474219027),(1731,2515288691101253948370709012561964),(1732,123155772080161),(1733,314473646016437503046470615084),(1734,67102135271651103980306574),(1735,436900846203306001),(1736,2751627281),(1737,262463237855265752722788368388),(1738,1148540514352070696),(1739,314468809833471633322033012780),(1740,47831507533831),(1742,2150158270771006118239079124811820),(1743,270245118056177705),(1747,77380587606836831250038941),(1748,8191340761509778399382),(1749,238718270792957957),(1750,89620667342869),(1751,1076416942568824873),(1752,14610298718178458845228),(1753,85767611547669),(1754,37480722140568683440119854),(1755,47830903455763),(1756,262473816140686350512724017158),(1757,51682885648391),(1759,68010268698602297288294545),(1760,1139532216055480360),(1761,1139529467276009619),(1762,8117540287062857785477),(1763,2213848002167532847113),(1764,14905446626656480796713),(1765,1107986675685154966),(1766,69822142816288),(1767,66498779238544706290983045),(1768,37388999907751830774237726857619374213),(1769,8191286718314249896081),(1770,8301967182756507205777),(1771,1819523526139953198),(1772,860289795288826018),(1776,307039658735623721469522329636),(1777,1139534415614607388),(1779,1819512527667970077),(1782,53330475081745),(1783,32989308690452),(1784,64381941429492603098791988),(1785,68010121088617062100770900),(1786,29140078297108),(1787,6510067772),(1788,12684369982),(1792,122406949266710146943524885),(1794,69825498636343),(1796,14905541226988136898592),(1797,75566055071188231870718099),(1798,77380661434337277001351325),(1799,9003002017000365596820),(1800,9335047913926496256052),(1801,51683154124822),(1802,69825095983126),(1803,571987392802971689),(1804,7674566190327542120583),(1805,73752592523266994969149581),(1807,990910679573102613),(1808,22541397794821),(1809,454896551404675113),(1812,73752592523232903128834084)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2746011 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x219a49ac9cd1135 0x26164548949826a 0x17645d081ef1071 0xb042c6830a934f) (w 0x261445f89a710a2 0x231c433864b0bb6 0x282c428458d9152 0x176420f83b103ba)) (q (w 0x226c3f388bf0bbe 0x247428485190a42 0x18920eec8a9119e 0x1aec3ae80f90e4a) (w 0x26fc64a80cb177e 0x17741ff82410bbe 0x1c8418943ff9106 0xffc22e85990aaa))) (q (q (w 0x1d3c3868765042e 0x1641e6874d0ea6 0x8fc1fd85cb0b9a 0x7742ee85db07ea) (w 0x7760e4858d118e 0x172a1fac4e31169 0x29f41e285dd0bb6 0x134a1fac8b507ea)) (q (w 0xfd21fdc48f09be 0x234c45481dd1292 0x72c51741dd918e 0x17742ed85cc87eb) (w 0x123c26f893c87ff 0x3f407a889b0fce 0x18b4269441f81d2 0x18b64e48cb88b1b)))) (q (q (q (w 0xc3c10385d5118d 0x135426b83c50c7a 0x176c54b8369026a 0x138c467864b0bba) (w 0x175643388a903ba 0x231c1ff82070c59 0x4d416085db0bbe 0x17643de88be8bbb)) (q (w 0x214420f883910a2 0x219c45481dd0bba 0x107e45485770baa 0x175645a800f1071) (w 0xc1410383ff118d 0x176c2ef869b06d2 0x7742ea8313026a 0x7764548867083e))) (q (q (w 0x1682104c20905f9 0x36fa17ec5710a62 0x11342d0441f8af6 0x187c261444d8af6) (w 0xbda2eacbdd0872 0x3b407c8209155e 0x14cc4d145dd8566 0x1c8631384d68c5b)) (q (w 0x141a372c5330dc9 0x124434386831406 0x14cc32d88930c82 0x30d43df475d8dca) (w 0x7f23b2c1b70372 0x22841b283431b8e 0x5242e3885d147a 0x211c3ee80f50eca))))) (q (q (q (q (w 0x1d74072889b10de 0x20ba0fec6e50a66 0x3940e887bf00ee 0x171e091814686cb) (w 0x28f445087f3105d 0xcd41b285c710ba 0x1a1c072886f1136 0x196c299866702d6)) (q (w 0x3943ee87651926 0x5ae29981fd0dca 0x5ac44984e50c59 0xe220b5c62d09c6) (w 0x79431f41fd8532 0x1c424436583c6 0x1c3c84389908e 0x2024343c0e50b8f))) (q (q (w 0x1b960108017003a 0x21f23aec3d309a5 0x221434d47658ae6 0x15cc271875c8fe7) (w 0x21f62718a6e8ebb 0x24760b480071975 0x18b249ec6471681 0x189c2c649498ada)) (q (w 0x201e32388068b1b 0x21f643e89c309b5 0xea2158c5390561 0x50a09bc137025e) (w 0x16ea015c1470056 0xcec68141f783ee 0x2cbc38949858692 0xab406349a393f6)))) (q (q (q (w 0x15d453b49a788fa 0x13455349c38c8e 0x27265f181430292 0x10024f2c34f1b3d) (w 0x2c6c20d89f58a1a 0xde432783fd0aba 0x72438c870f0e6e 0x1340178a4893fb)) (q (w 0x50c0a484a9094a 0x13c02885d09407 0x2d4250dcb6b028e 0x43c4994a478542) (w 0x4bc07349338c8a 0xe6a24bc4970592 0x13c5704a6f96ae 0xbe401581470572))) (q (q (w 0x29de56b8a6f05ea 0x2a5631a863d09a5 0xda41b889c30f39 0x217c003885c9573) (w 0x5ae2b8816a95bf 0x2252517c1c5145d 0xe2257ec00701ca 0x1052587c84901ca)) (q (w 0x19bc3874b3d8a6a 0x2d061e68a490e9a 0x7ac5d0825d0455 0xbdc15c870e968f) (w 0x2d043018b9b0f3e 0x3546b14b4f800e 0x34e417c82f300a2 0x2d7e1078b97116e)))))) (q (q (q (q (q (w 0x2da62ba88f3100d 0x2dd6247864106c9 0x25a259ec5451679 0x10942824b7f90f2) (w 0x2dd632c8b74970b 0x24f2489c9130ac9 0xdc447a493d8aea 0x2e4601a8d5e91eb)) (q (w 0x10525bac64716e9 0x32425d7c57f0b0a 0x10f44974bc38a8a 0x2fa64c7841497bb) (w 0x299a5fac4870949 0x27542524a678a7a 0x78c5c582e89813 0x1ea260ac1df003a))) (q (q (w 0x78c010837115d2 0xda40f0801d002e 0x1fd45c582ea984b 0x31461ba84f6986b) (w 0x3f46d68cb70fe9 0x316e0ef81e301d2 0x206c3ff86e70799 0x17345e985ca8dcf)) (q (w 0x316c32187f497a7 0x43c1b34c5b81fa 0x78c123837f05d2 0x91e3fa825103be) (w 0xcd41a2834b1869 0x77e0ef801d03c6 0x94629389d514a1 0x73c64d8bc30829)))) (q (q (q (w 0xdfe09a869086cf 0x24ca4eac1e103c6 0x15846dd49338a82 0x3b429586c30912) (w 0x1ddc07c80fd01ea 0x294620f84148ac3 0x30d629e85310829 0x844b289d50f51)) (q (w 0x5124eac01d002e 0x11ec0594c63809e 0x32c609a89bc9923 0x32d607780fb0d85) (w 0x60265bc6450961 0x3a45394cdd8116 0x14845c584b894e7 0x522680c6450a12))) (q (q (w 0xb045ec4d0d8376 0x34562b98c7697b3 0x522695c56d18ed 0x2fe24aec14712ba) (w 0x26741cd4bf98c8a 0x351e07686ba9a5f 0xe662d588b70731 0x21640928c8115e1)) (q (w 0x9646b6412585de 0xe5c19088750452 0xc0088399073a 0x89405543218b56) (w 0x193c3d386f903f6 0xc57787190d82 0x22dc15f40ab8636 0x19ac2dd41fb8b56))))) (q (q (q (q (w 0x355c0fd8aef0156 0xc6427a83210636 0x50c07680cf0c4a 0x3862055c5ab028e) (w 0x25cc15742bf80f6 0x13d62d58ba68643 0x24da335c1fb125d 0x6ec3f68541021e)) (q (w 0xd145684937836e 0x352e0248dc49903 0x355609681330f39 0x357e2a585390031) (w 0x352c29e85310031 0x12dc313875c9ac7 0x355402480451ac6 0x32026b3c48f09be))) (q (q (w 0x309c3f64c818a12 0x215c64088d70a9a 0x359c45d811903ce 0x32042708d4a9903) (w 0x359c45d883f0476 0x35b600782049903 0x12f46b388bb1902 0x12f46b64c81907e)) (q (w 0xd445684d67907e 0x113c588854b0fda 0x136426b88d709f6 0x12dc28486270c82) (w 0x12424781e71a96 0x8ec42b84e1008a 0x2284640883f1ace 0x12dc2b987208477)))) (q (q (q (w 0x137c24780451ac6 0x1e742b98c78808b 0x14f429881091622 0x8143228cb7096e) (w 0x11626f848f008a 0x137c08489230f39 0x22ec0228049040a 0x113e4508c810476)) (q (w 0x31a429884db1201 0x814322844f096a 0x22ec26f80450092 0x22842478c810476) (w 0x8163138918808b 0x3060608195018d 0xe720cac6451781 0x60211dc26504ba))) (q (q (w 0x652227c0db01c6 0xcf410441958926 0x260c4f280ed01f2 0x215c15982f7125a) (w 0x235c0f3888f11a6 0x1c8641f812301ca 0x180a480c53117f1 0x345c5ab8075199a)) (q (w 0xf1c66f822b045a 0x179609185e5041e 0x12dc1d885bd1189 0x360a48cc4810c3e) (w 0x17944664923947e 0x22bc0e485ad0bcb 0x2b4644781e7008a 0x2cec0f3888f0bc9))))))) (q (q (q (q (q (q (w 0x2b4445d84e51232 0x1c8432281e701d2 0x17964508045115e 0x1504223826d126d) (w 0x1fb445d810f1233 0x179460c8c290286 0x11445787210246 0x1c643e745e59142)) (q (w 0x17962f2883e8e43 0x1c740908b2d0551 0x9f438b870f0d86 0x1dea090c39d072e) (w 0xc746924ad1868a 0xe5457983b70502 0xaf435b4b578456 0xaf61db873f0d82))) (q (q (w 0x9b46fb89371175 0xd41018b7b0292 0xaf4013800300ea 0x2cec2f2888f11a6) (w 0x79c02288af1142 0x2d5c14f88570c46 0x2b4431085bd11a6 0x39446b86231676)) (q (w 0x79c02288af1142 0x25743a38b2684db 0x23624aec3911596 0x82c08e852d0e96) (w 0xedc15e83a70e7e 0xd2c4ae822b15e6 0x2cec568826d0676 0x17b42f5883f0b7a)))) (q (q (q (w 0x235c0f3888f11a6 0x11445788a101ca 0x9b631186210bca 0xd1445d893710ad) (w 0xe546a8839b066a 0xc741408170857b 0x79c469822b057a 0x9b613688c48b7b)) (q (w 0x1c4408e80cf0285 0x16f414f83910e26 0x282c1a4833b107e 0x234c30e826d0ce6) (w 0x22bc45080e511ae 0x1b02136c5e5008a 0xedc15e873f0502 0x2bcc5db822b0b82))) (q (q (w 0xd244698671118a 0x235c0f3883f0676 0x228402288af01ca 0x17062dd88c48b7b) (w 0x16f60f385bd0c32 0x19cc30c81e70b81 0x228407288d70b7a 0x22ea2dec045115e)) (q (w 0x269a2e0c1c91232 0x1b403b87cd039a 0x79c41f826f0462 0x111e2a0844684df) (w 0xe7445d833b13f9 0x234c2e084470476 0xaf41158281111e 0x39446b81e7107e))))) (q (q (q (q (w 0x235c52187ed04de 0x1fb408788af01ca 0x215c2f285bd1486 0x235c0f3826d1952) (w 0x11445788a101ca 0x165c21c845c84df 0x2a0c3ce42bd8b36 0x4640e68a1f1626)) (q (w 0x1b44ef4447828e 0xa9c3e6847d088e 0x9bc14e85e510da 0x1702223c83f1142) (w 0x32a442b8447021e 0x39446b81e704da 0x111e4508045115e 0x1aec2f88e291675))) (q (q (w 0x1b42ce445d8ee6 0x1aa431280c70b56 0x28fc3cc85f11c52 0x79c074845d0e0a) (w 0x11764db86d70eda 0x47424580eb01b1 0x74423f8d9908ba 0x142421285211176)) (q (w 0x2cbc3298d31063e 0xa8c40e87cd02e2 0x223c469883f054e 0xe5c13e829d0c8a) (w 0x32a442b834b0376 0x1fb407288d703ce 0x1794136826f088e 0x1164508045115e)))) (q (q (q (w 0x32ca06cc34b1895 0x14e425a426d8ada 0x25bc14483ea84df 0x178a18fc09d12e2) (w 0x42425a43eb8a82 0x319a223c6450926 0x59c2cd445d8696 0xf4c00c41678a32)) (q (w 0x11a44bf459d8e62 0x167426c45bd88ea 0x123c6428b630b02 0x5408945c1826a) (w 0x179609a88408bc7 0x1b5e233847312fd 0x21022d4c1d30b51 0xae410447318e7a))) (q (q (w 0x13e41d98cc88e97 0x1bd4311814b0946 0xddc104871705ee 0x8265af8b4e8297) (w 0x37c26b85010c7d 0x4b43ed40df81b6 0x4d432584dc86ef 0x11f44c587b68edb)) (q (w 0x11e4284884b08aa 0x236647988e68ee7 0x522473c1c9163d 0xc603980ad0062) (w 0x21444d881bb1405 0x364441340ad8faa 0x10d466a89d30f6e 0x2c3c2bb89b1015a)))))) (q (q (q (q (q (w 0xfbc4e4884c9233 0x1f5442881bb1232 0x2e6c59443ef9362 0x24de4c787d49233) (w 0x146c28381570fa9 0x25762cc859b0aaa 0x25c62c0858712fd 0x212c3a184e31291)) (q (w 0xc0426e498b961e 0x146c05643018c7a 0x11ec63a40ad8faa 0x277e2c4885693a7) (w 0xef61de80910865 0x281c6858d570739 0x166442b850b17a2 0x2942aa85890b2e))) (q (q (w 0x24445d385d10506 0x210c059884b0396 0x16ac1e983c510a2 0x105c3db884d109e) (w 0x54c0968c85108e 0x17d42a783bd0fb6 0x1fd44c7859d08de 0x2be2052cb0f07aa)) (q (w 0x165c2858729140e 0x2a0e3238b66943f 0x2c644db83b51765 0x2a0c42b8add16aa) (w 0x17ec3a08a1f0aaa 0x286c4888ba703f6 0x2940db81cf1096 0x211c1de87db0192)))) (q (q (q (w 0x11bc2fa8c850a9e 0x210c4c7859d082e 0xf541e287f510a2 0x199c587884f0b56) (w 0x2d2a052c7b7109a 0x6fc42888430d2a 0x138c66a859e8d2b 0x2c3c425874308f2)) (q (w 0xe5c34a8de68e83 0x15543a081c110a2 0x213c2ff869707a6 0x11c4aa4695961e) (w 0x123c64284b10b3a 0xf543fa88470dda 0x1a543ea4a1f961e 0x1a5454188568d2b))) (q (q (w 0x24442aa8b0f0bf6 0x1a5642783c5109a 0x14242708a1f0ff5 0x7044f78597108e) (w 0x287e58783d30e82 0x212c42381c113dd 0x287c4b88577190a 0x2c3c05287d50d2a)) (q (w 0x4d465940a58f6e 0x1fd42fa859d0383 0x2ba234acb0f0c96 0xab412a837b058e) (w 0x287e32587f50556 0x287c30b83e10d29 0x174410380a508fa 0x213448885fb0b56))))) (q (q (q (q (w 0x2b46587884f078a 0x209c5688b811081 0x24442fd8a8310ae 0x2c3c42783c5109a) (w 0x7245a8895c95a3 0x132c27488470766 0x1a545d9859d09c2 0x17a42fa867b0cfe)) (q (w 0x29c3fa88511086 0x210456885fd014a 0x2a0c42b88271702 0xf4c3a089110bf6) (w 0x2c3c42783c5109a 0x2c3c32581c08997 0x166c56e8b508383 0x10cc0638509036e))) (q (q (w 0x105c6428089108e 0x34643ed81c10b3a 0x132c1f083e307ba 0x209c5c08841143e) (w 0xf543fa88511086 0x81c052847d014e 0x215c2fe85ab0ba2 0x1d0448885fb1506)) (q (w 0x213c1e2884d07a6 0x15dc4254089961e 0x83c50f8840814f 0xf1415582210ba2) (w 0x2c3c42785ab07aa 0x70641380a5109a 0xf8658789710111 0x23e4524808d19a1)))) (q (q (q (w 0x105c64288470182 0x17442fe821107c2 0x214435688570b96 0x213442785ab078a) (w 0x2c3c04480a508fa 0x8460e083e3104e 0x17ec30b85f512e1 0x2c3c42783c51222)) (q (w 0x224052847d109a 0x22405382110382 0x15dc3a04089961e 0x296587884b0806) (w 0x211c2a3850907dd 0x25fc3b2884b0a7e 0x138c3a1898b014a 0x2922052cb0f1096))) (q (q (w 0x2e9c4888a8b00b2 0x35143648cd117c6 0x21442848e11108e 0x2c3c54185fb014a) (w 0x29e426884f0b56 0x369c344815b1af9 0xd6c4a1897f0a76 0x29c2eb415b8fea)) (q (w 0x28ec2fb81c3072e 0xda414c815b0faa 0x2943fa8b771506 0x1ab432c8b0f0c8e) (w 0x2c3c42b858910ae 0x2b7427a8a92814f 0x105c42888430392 0x23541b986da82b7)))))))) (q (q (q (q (q (q (q (w 0x213c2d5815b07ea 0x21344288bd117ce 0x2945878c85108e 0x7d20adc667104e) (w 0x1b6c12f8d410b56 0xdb41b983710ed6 0x70638582a711aa 0x73415f8b65030d)) (q (w 0xcd40e087b7011a 0x34d20e0c7d510a2 0xafc5ea87db06b6 0xfd43db808d039a) (w 0x1f542a783bd0382 0x17d4237884d0fea 0x1e320e0c667014a 0x157c0e081c30ef2))) (q (q (w 0x210c413815b1696 0x29c052841710a2 0x2f9c2af80ac82b7 0x135458e83768383) (w 0x8461b88bb483eb 0xd541198b4d1aad 0xe741508d0a877b 0x2d44396879f077a)) (q (w 0x16645e887230e52 0xef65f389368543 0x2b21f0c0a5161e 0x15542af895502ae) (w 0x125405283e1015b 0x16040fa43e1961e 0x2c3c044884709c2 0x145c3648c6c87c7)))) (q (q (q (w 0x21341f183e107df 0xfbc42643e1814a 0x125405643e3814a 0xef41f180a5161e) (w 0x3072056c0a5161e 0x2b442386ed09c2 0x2b6587849507c2 0x211c3ea83e30381)) (q (w 0x2940538e110a76 0x25fc056815b12fe 0x34ea053c0a702b6 0x213c4138abb041e) (w 0x1db442084d50232 0x146c4e440ad8aaa 0x21443ea89b1037a 0x26dc5578b2c82b7))) (q (q (w 0x1b240778b5516a2 0x2f8c2ac859b1392 0xef60e480a48383 0x17ec42785ab17a5) (w 0xf8621a84bd1522 0x2b5c04d8031136d 0x2f4c50d86970bfe 0x1edc427874f0b56)) (q (w 0x1b7c5aa874f07c2 0x7042c889f70a2e 0x2b42708847077a 0x2c3c25e88511086) (w 0x29c21a8089109a 0x181454140ad814a 0x1db405688408383 0x29c0e088570112))))) (q (q (q (q (w 0x147c15040ad961e 0x2134428884302ca 0x199c20d80a7086a 0x348c0fa42a1814a) (w 0xa840ad884709c2 0x1edc0e385970a12 0x10d4044884d1522 0x29c0e0885708c6)) (q (w 0x320a150c0a5161e 0x70442b82a10bf6 0x1db44208b0f014e 0x161c0568089161e) (w 0x1a72056c0a7161e 0x2d2c55780090296 0x2d3c5a086550a16 0x2d7c49787170e26))) (q (q (w 0x2aec5a3866f151e 0x210c413820f11f2 0x25342d584bd10a2 0x213c0ad81650902) (w 0x2b424788471082 0x2940538435161e 0x1d8c5d54009909a 0x71c18e80cf0e4a)) (q (w 0x2b743128595094a 0x1954285855912a2 0x286c06581288297 0x1edc0e389bf192a) (w 0x1bac3a7897107c2 0x2144421872b0eb2 0x10d42018089097a 0x209c00482ef0b56)))) (q (q (q (w 0x211c4268481129a 0x213c0528b0f091e 0x2a0a044c0ad014e 0x2220adc6050b0a) (w 0x21342d584810296 0x56c42b800905de 0x123c42380a7109e 0x260528b0f015a)) (q (w 0x167a044c4310d39 0x73465840a58dae 0x169c3b985a2814f 0xb24097830a815b) (w 0x152c089414b8c96 0x25c41dd8c690962 0x6c26c84d50c4e 0x123c27083d5002a))) (q (q (w 0x2442a41c18266 0xef60868df08543 0x1f521eac7f50b39 0xf86284854b13e2) (w 0x25fa1f1c55512e2 0xf8c42585730a7a 0x4cc1bb43e389f6 0x5760ae8ac686ef)) (q (w 0xf8e1f1892b12e1 0x167426b84ff1a79 0xefc3ed81f506ee 0xf8c24787f50382) (w 0x135c1df837683eb 0x123c0fa84b50c4e 0xae464f41f587c6 0x332454b82f505f2)))))) (q (q (q (q (q (w 0x157c1f7ca330ab2 0x17ac09a88411466 0x25a44cd811904ca 0x142426b8855109a) (w 0x12dc25986270c82 0x2144421884b03ea 0x21520fac3e3091e 0x15042478c5916fe)) (q (w 0x10420fac1f50a12 0x16741df850701c6 0x135c63b8403891e 0x12cc31386290b1a) (w 0x123c3fa81f5096a 0xf041bb41f587c6 0xf8c31384d70966 0xdde24781f518d2))) (q (q (w 0xd4c1e0c3ef0bc9 0x1f541f089690abe 0x142429e854b1096 0x135c42a811906ee) (w 0x105c63486270c82 0x214442183e303ea 0x4641e041f5891e 0x21021bbc8511086)) (q (w 0x135c325884f198a 0xff456d855506ee 0x25a419f83530b2e 0x21543ea864f037a) (w 0x14f42a4854b1096 0x123c42888430a12 0x16ac49f433f882e 0x1d5c42789c10be2)))) (q (q (q (w 0x33243cc811b152e 0x15645a583ef0e56 0x210c4cd8a3304ca 0xd4e24d84bd10a2) (w 0xdde3ea81c10779 0x25a21e0c1f50a42 0x35921a9c3c106a6 0x1a745e582870906)) (q (w 0x8ec3b543c18c9e 0x1d541e086730392 0x155434e89a50a1a 0xd4c420864b09ae) (w 0x105c24788511086 0x213a1f0c84b0c9e 0x212c32783e111da 0x81448f43e18542))) (q (q (w 0xef2102c48f07c2 0x11cc53d43e18266 0x4640748d09067e 0x1f5219fc1f5040a) (w 0x212c0a181bd07c2 0x3a41028119067e 0x14e44ec420583ea 0x32241eb897f067f)) (q (w 0xef44b8813309aa 0xf8610281f5091e 0xd4a1f1c01b0bc5 0x21542af899b083a) (w 0x142470885971842 0x192c42083d5081a 0x46426a848f09ae 0x6f40fa80e90286))))) (q (q (q (q (w 0xd4e10283e10faa 0x11e25880470a0d 0x189c31883d506a6 0x123c3fa84d509ae) (w 0x6f40a18119040a 0xf841f180e90faa 0xd4e102897103ea 0xf562b6857312fd)) (q (w 0x16f4050829714f5 0x6dc0dc806d0f6e 0xa5e0748143028a 0x25fc14b811909b5) (w 0x8141a9884b03ea 0xe5c1b88730852f 0xf542d081b70696 0x212c14b8531040a))) (q (q (w 0x11e4004885506a6 0x7d41bb83531096 0x8161b88df683eb 0xfc214bc6290a0d) (w 0x96c1cd43538116 0xdc453b820506ef 0x7d21f0c1c907ab 0x27406141f589c2)) (q (w 0x18a41dd840287c7 0x134c1de84b50966 0x1fd42708b630382 0x7d442b8647091e) (w 0xeec1de84b2881b 0x29da0e0c1c109c2 0x34433543bd84b6 0x10c60fa89de81a3)))) (q (q (q (w 0x25f2231c6ad179d 0x196435288230532 0x14840e087d48907 0x1ac405241c19096) (w 0x14240fa885709be 0x142420381c10862 0x1ab424140a58542 0x24c402941c18c82)) (q (w 0x1424218840c80a7 0x212c29082a0881b 0x50a265c40d0faa 0x167432f84031c3e) (w 0x6ec05287f50a12 0x31dc1fd840d0faa 0x240c08c84310c8e 0x137c24781f510ae))) (q (q (w 0x133c35540a58996 0x286c5704403899a 0x351a206c5ab173a 0x10dc2ea443181f2) (w 0xc941348dd88997 0x3e4016892c899b 0x11c415f44cf941a 0xc3c51681aa88e3)) (q (w 0x1f7a26cc2c702aa 0xbc1db44ff81ea 0x326c2b889e2876f 0x222c072886e8a3f) (w 0x13f624c84fc8b47 0x26822dec34b0fb9 0xa7c0b845d5892a 0x20bc00388308baf))))))) (q (q (q (q (q (q (w 0x17966b4830e8bc7 0x1c8c54b84430d39 0x25e2335c5f10f26 0x1a6c13f844309d6) (w 0x199c59083950d3a 0x25a43278a0b084a 0x14f44f5466f868a 0xa9c06c467b8a62)) (q (w 0x9f420e892e8cff 0x2cbc1ce83970cf2 0x3d4042469593f6 0x20746cc89b68d93) (w 0x304c21289768db7 0x13ac32789690ce6 0x236c221864f0cea 0x30d42cf46eb952e))) (q (q (w 0x2c142ba84790d62 0x1fd2376c4e1091e 0x17840ef87258c8a 0x1bb4406872d9bee) (w 0x256a376cb751042 0x1ac41b48397036e 0x77c1a287248e63 0x11e4272873103bf)) (q (w 0x1a1c410872d101a 0x841b486ed1012 0x2362376c01d002e 0x167c59e860507a6) (w 0x1ac423c857509c6 0x3ec20688108e4b 0x59c21c8a0301de 0x72428c8b6f163e)))) (q (q (q (w 0x1e8c392880d1aa2 0xd2c1a48025000e 0x7400b80210676 0x1cb640a881b0ffe) (w 0x9439280071011 0xe5c0e481bb101a 0x5c01083690e5a 0x1cb63768805003a)) (q (w 0x17542408b150829 0x1e8c0f281e306ca 0x8400b801d000e 0x944a18be883cb) (w 0x1fd44ea8343066a 0x191c0ad81e50c86 0x196462d86ad0f46 0x20143968821000e))) (q (q (w 0x7400b80210dda 0xd960e98b4483cb 0xbe401580590249 0x4960918d5311e2) (w 0xd241ca825d0ce5 0x1cb60aa81b08ddb 0x1cf2398c6451829 0xb2c0ae473d8aee)) (q (w 0x1d060e88dd482bb 0x30da3a1c53d142d 0x139448f47578a8e 0x1dce24a8d2a8ec7) (w 0x2ba23bcc1d11921 0x124419f478d8c96 0x16162c288d8867f 0x26f2336c5db0cd9))))) (q (q (q (q (w 0x3b46c247ff839a 0x206e1b78a6e902b 0x8fe685823f148d 0xf02411cb231345) (w 0x2c8c34a43c1978a 0x14d42b88b2a8d2b 0x247e1be8a9a91b3 0x247a498c34916e5)) (q (w 0x7941be491f8c92 0x24de2be891e86fb 0x260a4a6c46708a5 0x256e1a780b504c2) (w 0x22ca4aec2451509 0x19d24b8c8b1132a 0x225a4bbc65109d6 0x262e452897d800e))) (q (q (w 0x5240a3811f177d 0x24c2fc84329343 0x11c604684708bf3 0x2e4a4d1c6b3180d) (w 0x39444c49b188fe 0x304448949bd800e 0x1d5e2bb875693ab 0x229a230c46113d1)) (q (w 0x27662bb89bd937a 0x73c4c784610b41 0x27a2230c9bd0a8e 0x26f423085730ada) (w 0x27640e78bc288c3 0x138c4de446188c2 0x10f4635446188c2 0x10ec21c8bca93b3)))) (q (q (q (w 0x60426681b093bf 0x20ba4f4ca2702a6 0x174a4f8c83d01ca 0x1342143c281050e) (w 0x150461744d194b6 0x23a610788e8941b 0x141a50bcbc30b39 0x37da50fc1570a6a)) (q (w 0x29da513cd5104b6 0x906120823706d6 0x1a924d3c08b134d 0x258251dc65f0b06) (w 0x46c0a149618582 0x20746c186c3147e 0x1cc1544a478376 0x1c6c52dc1491493))) (q (q (w 0x379c36086c3147e 0x47c08d898d1616 0x8141f08339068e 0xf8408f8a470392) (w 0x3472102c2ef10b2 0x86610c870d0f4e 0x5221a3cbf10805 0x25a1f0c1430f02)) (q (w 0x7ec10f40978546 0x213c1e2884d15a6 0x165c2aa843909a6 0x191c63689fb165e) (w 0x123c0fa84e110ae 0x211c0e48851014a 0x87e2ae8cbc814b 0x1d543d28ad30c19)))))) (q (q (q (q (q (w 0x2b62be80ac8807 0x23ea3c0c6b117e5 0x6dc05648fb8e46 0x136410e8254815b) (w 0x13660988b59061e 0x6d2537ca871805 0xab41a941b5855a 0x29c60e78a7086a7)) (q (w 0x1c5a53dc6290d41 0x33e43384a85996a 0x70c290859a950f 0x2b1e11d80b49527) (w 0x106c4fe850d0782 0x87c1fe88db0b2e 0x157432781c91582 0xbbc42188510783))) (q (q (w 0x1f5443c8c8a93fb 0x28660458a1895a3 0x212a569c0cf0c49 0x18344cd43c18782) (w 0x2b74476816713f6 0x2b6e32781c90a32 0x16ac50d83a70c49 0x213442782ef1086)) (q (w 0x3ec0778651090a 0x10e45978a031456 0x2dbc473851902ce 0x1c42188510392) (w 0x16241c28b7710aa 0xe9e24d838910ae 0x1ac452b863718ad 0xe141d3884b11cf)))) (q (q (q (w 0xe2409a864b10ae 0x2e1c1c443a78936 0x1342515c84b0936 0xe2431e864b0626) (w 0x15dc5158be50936 0xe2409a864b1096 0x23b406844d18936 0x193c56d87ef1582)) (q (w 0x34615081c915ba 0x134442188511aa2 0x342476c3a7109e 0x1344427884310a2) (w 0xd243e440d1874e 0x3441ce82a116de 0x7241d3884310a2 0xa82068c8ed09a2))) (q (q (w 0x13440e480d102ce 0x2a2c374862481a3 0x14245bf43a78b56 0x12fc1d3884c89a3) (w 0x1a6c1b48bcb1092 0x2c3c42a864f109e 0xe9e068884703ea 0x13941f584d10b41)) (q (w 0x12fc0e78ad0897f 0x2c3c42a88db0aaa 0x4c42644bf83ea 0x25a428a8529140e) (w 0x210c42887d510f2 0x7d458788550c9e 0x18bc2fc84d889a3 0x23dc3b183bb08e2))))) (q (q (q (q (w 0x30bc1f5844d0fb6 0x13442a08a1d039e 0x11e425f83690d2e 0xe9c2ff85fd09ca) (w 0x344423884f0fea 0x21544fe8848874f 0x34442381f5161e 0x1d8c47b83ea89a3)) (q (w 0x189c3ea81cf08f2 0x211c268884b074e 0x340c6c543a781a2 0x290c1b6837304ba) (w 0x193c421885115a2 0x2d428a852902ca 0x213c1d3834b12d2 0x7d458788551092))) (q (q (w 0x25a21d3c0d1108e 0x1f5443c8c1914e6 0x2c3c42a83bf141a 0x4ac3ed84e503ea) (w 0x46406888470262 0x2c3c42a83c1074e 0x210c42881f51092 0x7d6068884705de)) (q (w 0x192409a858916c5 0x27cc30586a4874f 0x192418986fd0c72 0xf060fa8857070a) (w 0x1d540fd8dd71515 0x17942658207109a 0xe14324884310a2 0x106c42b83a71092)))) (q (q (q (w 0x21542cc85970a1a 0x344423884f0012 0x212c0e483c10aaa 0x2ac42643c183ea) (w 0x50c01581030916 0x1a542cd40ab909e 0x1366290834b0207 0x1edc05081cd1af5)) (q (w 0x1c8c20b889d12fe 0x2ac15886e10652 0x21442ad84d90faa 0x1b460588471086) (w 0x2442a81c9028e 0xf945be8af08157 0x50c3ed80ab0a5a 0x464098812b0056))) (q (q (w 0x21541d388490782 0x211c42788430012 0x7240fa885701a2 0x9fc2e940ab9096) (w 0xa1e143839b04f6 0xe5c1b486b10d49 0x1cf442343298c9a 0x19d21d3c0ab01a2)) (q (w 0x14242a088790652 0x21543588781015a 0x1924068884709ca 0x2c3c05581f510ae) (w 0x7d442b857d074e 0x18422940ab8156 0x167c3ed897f0c16 0xfb425583bf0776))))))))) (q (q (q (q (q (q (q (q (w 0x139424884930dae 0x131c1e284c50aaa 0x120424788490232 0x2b606888470156) (w 0x1f6c0dd8a0d0fa9 0x2b4036805b028e 0x2ac249811909ca 0x298a056c0d1108e)) (q (w 0x254a0fac0150626 0x7d43ed805d0626 0x211c05584930fea 0x25fa0fac0ad01a2) (w 0x12ac1dd885703b2 0x33a41b483ed097e 0x18cc3fa83130612 0x7d427280ad0c7a))) (q (q (w 0x124424987db10d2 0x7d606888470156 0x2b441b483130611 0x18cc27281f5141a) (w 0x123c58788550c7a 0x2b406888470156 0x134418986fc815b 0x120431e84c50232)) (q (w 0x211c055848f1092 0x7d6056884b01a2 0xe144f9831314dd 0x7d42aa855d10ae) (w 0x212431e86370c66 0x34442380ab091e 0x19c2055c0ad1096 0x2b628e8595083a)))) (q (q (q (w 0xfba068c639068d 0x21044218759155e 0x21444d285590156 0x1564421860d17c6) (w 0x146442889a50abe 0xdc456641f5908e 0x338421186230952 0x1464055884102ce)) (q (w 0x19c413281f50c9e 0x211c28c864f0cea 0x1cfc14386c083eb 0x27ec3b883b900ae) (w 0x214406581c902ce 0xca64238519165e 0x18746708cfb169d 0xbdc1b7843f0b86))) (q (q (w 0xca468b82f911d2 0x214425284a30472 0x210410788470a32 0x2e242e843298156) (w 0x188c240861f05ee 0x16ac5a38208868f 0xecc55d8afb151e 0x129425183290472)) (q (w 0x2144427820f068e 0x191c28c84bd1086 0x2ac41388410b12 0x8261c48857108e) (w 0x822194c36f0d81 0x7d642582a103ea 0x2bc466f820f109d 0x291c09181430056))))) (q (q (q (q (w 0x72405285ad1092 0x7d424d884310a2 0x2ac41388411096 0x25e2004c00910aa) (w 0x70c26c40a58a1a 0x2423c84be83eb 0x826055884106e2 0x83c5c08b2505f1)) (q (w 0x15dc42782a186e2 0x211c003884909c6 0x2ac00488410412 0x35c40044209904e) (w 0x21241e28cf2868f 0x188408c812315fe 0xd1c47982f305f2 0x2ac420820f0afa))) (q (q (w 0x18dc63743478012 0x2124179864719e6 0x46409183c50c42 0x17ec68b85d30b9a) (w 0x21041078009068e 0x215c358884f0156 0x2600488270412 0xfaa055c3931aa5)) (q (w 0xd1e2be8209839e 0x30e21c4c4e3142d 0x2a5a1d3c1231a76 0x10f42e543c186e2) (w 0x108621089c487df 0x12ae2b7857902d1 0x12fe29380f71811 0xbc2268c4cb16a1)))) (q (q (q (w 0x46c5c642f18212 0x1dcc68a801e8a4f 0x170e11c8af08b2b 0xc8a01ac03511f5) (w 0x174e32b82b906ea 0x7340d8817517a9 0x1acc4ab45f9813e 0x1836072897c8c17)) (q (w 0x18be4318a351189 0x1e3c248832701cd 0x27c04e875f04aa 0xc9e40881ab0142) (w 0x1d7c19f832b04a9 0x204405081a5013e 0x1e3a0d2c08d0116 0x1d7a19fca1d0262))) (q (q (w 0x1b5e15886958b16 0xcfc431811912bd 0x6940d886d7118a 0x22c043817b064e) (w 0x1b860468175039a 0x1ba62b8857b0ebd 0x229437ec13317c1 0x6c437488b10dc2)) (q (w 0x22c0e68327034a 0x5d40bd8087011a 0x161c2c0875e82f7 0xc9e51a88c2834b) (w 0x22c40d28e051149 0x11ec1f546e18dd2 0x1b8419a8df71162 0x2d645508863118a)))))) (q (q (q (q (q (w 0x734408817b06d2 0x114a0bdc08d0116 0xa6403580b98172 0x7c0d983d70522) (w 0x6143c781570266 0x5ec04381cd141e 0xf5e04681a5013e 0xf5c0bb86fd0359)) (q (w 0x21c04681cd034a 0x28d443143d7813e 0x293419f862e8dc3 0x230c3af88b1035a) (w 0x153429c854102ee 0x5e414e8cec82ef 0x11a414641799a92 0xa6c05d8452851b))) (q (q (w 0x5e405dc8c50c12 0x194431828d1162 0x66419f805b00ce 0x5dc507878f003e) (w 0x21c0bd81cd013e 0x2e20ccc157011a 0x1124062405f80be 0xa64145805f00d6)) (q (w 0x7c0cc81b30522 0x283c0c2878f02ae 0x21c04681cd02ee 0xf5c452809f02f6) (w 0xcfc0bc88628173 0x7341458289063e 0x2314452809f010e 0x14e451241779162)))) (q (q (q (w 0x2dc02e829a82f3 0x27c0d0819b063e 0x17453a86e08333 0x5dc06240b7816e) (w 0x6142a688c3016e 0xf5c452809f0332 0x1ba445886d7118a 0x5e43af844b08a2)) (q (w 0x2e404681cd02f6 0x218c2a68326816f 0x2dc3c78a1d141e 0x1b5c37488c51162) (w 0x7341eb88a50172 0x2de0bd8087011a 0x2e6550858b0361 0x28d4452815d0e5d))) (q (q (w 0x1cb40d68b5910c6 0x1b820aec1551022 0x1b820bbc81116b2 0x22940bb81ab067e) (w 0x2e4462815d034a 0x15342a088c31162 0x2dc12a8155030a 0x284043808b1022)) (q (w 0x7340bd81790ebe 0x31f443140b7811a 0x1b5c08c833f118a 0x2340e681b10356) (w 0x274087800902e6 0x21c05b81070f1e 0x6b408c88fc8173 0x43c0048173039a))))) (q (q (q (q (w 0x2dc083878f013a 0x2d644318369010e 0x57604588110172 0x5740d28ca31149) (w 0x2d645508863118a 0x2dc08780090172 0x2de046808b1022 0x69405cc0071149)) (q (w 0x2dc44b808d02bb 0xb2c0bf89e682ef 0x9543c7866302b2 0x28404f809d0ebe) (w 0x21c046808b1022 0x338c05d417b82ee 0x194452828d1162 0x1e3c099805b00ce))) (q (q (w 0x54c12a81190ebe 0x6c439681b302ae 0x22c0e6881102f6 0x2dc44b8087011a) (w 0x3154452406582ee 0x11a403588b10266 0xa2c02f80c50892 0x218c12a81fd0522)) (q (w 0x204455088c516b2 0x265c09980b880bf 0x2a845ac805f049a 0x2dc4be405f9022) (w 0x55c0d68133114a 0x2340e6805f0ebe 0x1940bb80b7112e 0x4b405c405f8116)))) (q (q (q (w 0x17c3c78153035a 0x21c05b8897039a 0x5f4283405f82ee 0x1264198832d01ce) (w 0x6743af82550f1e 0x68c050809f013a 0x21c0bb806500be 0x17e408808b011a)) (q (w 0x19645889cd1185 0xcc40c38a1f0a76 0x7344088255064a 0x19e0d4809f00be) (w 0x2429d8cc700c9 0x1ae0838897020a 0x21ec45f866b1415 0x230c32689b50a46))) (q (q (w 0x276c4aa8e0b118a 0x13a4033825700d6 0x2841b481530ebe 0x41c44b80e10352) (w 0x10ca033c1050012 0x31c12a827507ce 0x61c2d084cd064a 0x22035ccc708ea)) (q (w 0xd6c55840b7939a 0x1ac45880b71186 0x41c082889700ce 0x54c02f81cd1022) (w 0x19e0d4809f0142 0x152c035c9cd112d 0x39e66380bb9162 0x39c3af82b100d5))))))) (q (q (q (q (q (q (w 0x230c4588969118a 0xd6c2848cc70012 0x6040c183350f0e 0x2044050809f00ce) (w 0x19e0a9805f039a 0x30c214844b0ebd 0x6040c184cd09f6 0x5740d6406b9022)) (q (w 0x230a073c897039a 0x15142a788b1016e 0x1ba205bc89701ce 0x1b44dd88b108ea) (w 0x61c26680bd0186 0x3a40838105016e 0x204403381ad00d6 0x19e0a9805f039a))) (q (q (w 0x22c2035c469198d 0x30c036806b0d72 0x36c4f48183017a 0x19c08c81a3034e) (w 0x54c02f81cd1022 0x1ae27d869480cf 0xac40048ca5112d 0x28404f875f0f0e)) (q (w 0x734408806b0362 0x1554540878680d7 0x225c65289a50012 0xdc4462806b0a96) (w 0x14240e688111bf2 0x2842bd81b080d7 0x229403588b1198e 0x36c09688630306)))) (q (q (q (w 0x54c02f81cd0256 0x2ec3af406b80ce 0x2840d784fb198e 0xd6c46187870012) (w 0x7340a981ab013e 0x15dc05c40b79022 0x41c44b89cd1162 0x2446180b70306)) (q (w 0x6ac04f878706b6 0x734408806b035e 0x1ae033815300be 0x225c663854f00c9) (w 0x2408380a10ebe 0x6040d781ab09f6 0x1ac2278187120a 0x17c0e6815300ce))) (q (q (w 0x1960e6847080bf 0x19e23b85f50865 0x227a035c2bb0e95 0x2a9a05bc8ad000e) (w 0x242205dc51917c6 0x4ec11640e7821a 0x46c08f828f125a 0x83c4c98c1f06ea)) (q (w 0x5762b88a1e8267 0x11120bbc4cf155d 0x56632f857f02b2 0x166a0bdc53d1255) (w 0x35320bec1491192 0x12140178419023e 0x50c2cd8149090e 0x3dc4f689dd13de))))) (q (q (q (q (w 0x166a017c1bd0a36 0x1b4c4e4417f8872 0xd4429089728333 0x13842e0419b942a) (w 0x100468d8d8e833b 0x68e15b8d428343 0x26e20d2ccf90949 0x1c45041a781fa)) (q (w 0x1f720fec8af035f 0xc12116c7df000e 0x5ea02dc05d00b6 0x1c44c417b89ca) (w 0x203c0044275914e 0xa3613082dc8517 0x138435e8b8b0969 0x1f72147c645091e))) (q (q (w 0x137214cc5190a42 0xec205429b8b3a 0xb2e20d852e8077 0x67218fcafd1145) (w 0x1834452419d8c96 0x2b3c21183b6864b 0x147412943279742 0xcb619b8d0484a7)) (q (w 0xcc66e68aa51c11 0x282a19fc5831b51 0x12c6dc43518c3a 0xf5e1a48718876f) (w 0xc821a8c35105b1 0x221f3c94b0a12 0x14d400c400f801e 0x1e1c0c544498a8a)))) (q (q (q (w 0x113e4e6800e8897 0x11463ee810b1569 0x136224cc5470b51 0x155c70944cd92ee) (w 0xbd403582f889b3 0x2302035c2ef10b2 0x1244137452f868a 0x16a61b8852e84df)) (q (w 0x6c22e0c9871415 0x33721c3c09f070e 0x54c1c389a90f0e 0x331c1d54609820a) (w 0x6455444498892 0x18be561883c8c1b 0x252331c34b0fbd 0x25606280bf04d6))) (q (q (w 0x2b8205fc4431225 0x373456b85ad173e 0xdc417788591582 0x19ae00f860c84d7) (w 0xea234ac5811a21 0x12c460e850701ba 0x19de28e867681bb 0x27944b285dd0e25)) (q (w 0x1ae615982ef10b2 0x2b52369c5771149 0x6dc61986d78376 0xca61b583288dc3) (w 0xe2374c54d185d 0x1fa400446fd836a 0xcae19586648e47 0x1a8430b864d1365)))))) (q (q (q (q (q (w 0x1cb668080088ccb 0x22397c58b1b29 0x162c6e9473f91de 0x84c10a8a848e97) (w 0x146c2e28a028427 0x20e43e98db313ba 0x1354096878a842b 0x1716270876f163a)) (q (w 0x196c2c08b1d01b9 0x138464287fb13d6 0x37043208831091e 0x20bc3f8883d13e2) (w 0x1dc609684d481bb 0x214a3b9cac70ed5 0x110c2cc883308f2 0x100c488843b0bf6))) (q (q (w 0x17a434788391056 0x24bc32981a28807 0x7e420183c71a42 0x17ac1cc829d159e) (w 0x16ac5d9839d0bda 0x20d441c882b106e 0x243c3e941a3868a 0x20a460081070012)) (q (w 0x24cc004410794aa 0xe66087800883f3 0x100e333862f068a 0x1a8a2f6c4730c15) (w 0x1b8a351c6071932 0x26dc03987b508ca 0x73470c47b79056 0x115405487b5011a)))) (q (q (q (w 0xa743db8d1b0b32 0x101c20b88391056 0x1f26036811d0096 0x27aa3eac3451425) (w 0x27aa3edcc4f1476 0xb1400447e98b0e 0x37d46ce82d8858b 0x1fd61cb839d04fa)) (q (w 0x112a407c50d0b2d 0xe1451d410f821e 0x233c072889a8897 0x6ec07a8df49023) (w 0x282c12c8aa2904f 0x21061a0823b073a 0x32ea421c50916a5 0x274508484799ea))) (q (q (w 0x212e23a8df29093 0x21365b0834b13c5 0x221aec35d0011 0xb9400442018402) (w 0xba6174800885cb 0x22176c2ed0011 0xb9c004430d861a 0xbae175800885cf)) (q (w 0x44a427c9050011 0xb3408b4113859a 0x42e0858008822f 0x22082c1050011) (w 0xb8400441098212 0x190e321800885c3 0x22322c6450011 0xb0400442df85be))))) (q (q (q (q (w 0xb0e16180088583 0xc4a1abc3570011 0xd840044313859a 0x21464a3800886c3) (w 0x22429c9c70011 0x241c00447878f0e 0x215e53c800890ab 0x22434c9e10011)) (q (w 0xd6400448799462 0x2326544800886b3 0x22476cac90011 0x1ce4004485b90b6) (w 0x23be51180088e73 0x2247bcb490011 0x2e2c00447fd8ffa 0x241e59b8008920b))) (q (q (w 0x22171c2e30011 0x205c004492b97fe 0x1dbe3b78008902f 0x2241dc83b0011) (w 0x24e400449339996 0x9c613880089273 0x224a3cbb10011 0x34a400449539aee)) (q (w 0x204e409800892ab 0x2b124abccbf0011 0x26a4004495f859a 0x7560ea800892e7) (w 0x22494c9290011 0xd7c004497d95ce 0x1cc6398800886bf 0x22166c2cd0c21)))) (q (q (q (w 0x32dc0044447888e 0x25fe5ec80088c23 0x22480c9010011 0x25840044195832a) (w 0xa3e147800892c3 0x22088c1110011 0x114400442f185e2 0x1826304800888a3)) (q (w 0x224c3cb010011 0x43c00445c58b8a 0xed44ac8af68013 0xda42de8396821f) (w 0x6dc31b84490d4a 0x249c26d890314fa 0x20142718c2d181e 0x249e35885750c8e))) (q (q (w 0x236a4acc11f1555 0x2fe327869b017e 0x1e8a4cbcaaf0289 0xfa24d2c1310256) (w 0xfa615982f71c2e 0xfa24d4c0f91b55 0x7b40f4899306ea 0x26ce08d86c287d3)) (q (w 0x303a4dcc81f125d 0xcec1eb49bb8aea 0x357c1e9858c87af 0x123c2708c2f01ce) (w 0x15bc29a8364938b 0x123c2708b0486cb 0x276e0758db6938f 0x10ca4f0c5750f01)))))))) (q (q (q (q (q (q (w 0x28a4166803f0c1e 0x189c30885770e86 0x11b41dd848f0ec6 0x11b45ad817b09c6) (w 0x307414b8018807f 0x1d7451482cd031a 0x63601f848f09c6 0x135401080470045)) (q (w 0x3074166811309b6 0x123c27186270c62 0x6346294047807e 0x15542718047031b) (w 0x11741784297991e 0x27845f9879d0d66 0x24143d987a90372 0x1de414b876f088e))) (q (q (w 0x155439e84e3191e 0x15b40238cb2852f 0x111c06d84db0046 0x36e01f84e30036) (w 0x1acc1b888db05e1 0x30743d4879d17e6 0x138c3138647008e 0x323c14b873d091e)) (q (w 0xe5a023c0db0aee 0x3554612829783be 0x1ecc17889e10372 0x1dbc4828933177a) (w 0x1de4647803f0c8a 0xfec514848f0eba 0x15dc023818d0aee 0x2d6a023c4e301b6)))) (q (q (q (w 0x11e02380db88f2 0x1ea43ca890d0049 0x12cc1df87fb0e7a 0x12d431385950c8a) (w 0x138c01f848f008e 0x38c283418d81b6 0x634011856d1966 0x12d431386290eba)) (q (w 0x123c271803f008e 0x8c09684da807f 0x11e01f853d0a62 0x12b41f68cfd0075) (w 0xec484840a8077 0xee1e9858d091e 0xec29f83c11041 0x11c23c8573191e))) (q (q (w 0x1fe441284e3007e 0xfc2718c8f0076 0x15cc4e38479008e 0x38e247875d0c96) (w 0x1ecc0dc8371052d 0x1fe43e888251042 0x18401d8a91002e 0x14fc07185fb129a)) (q (w 0x11e4023803f0a82 0x138c2b984db138e 0x123c3ae864b07a6 0x193c42686748077) (w 0x278c1d588071622 0xec00f8c350032 0x14c429e8541008e 0x123c01f85090a7e))))) (q (q (q (q (w 0x1f742de8c8a8077 0x2264150882e807f 0x285c26a813510ba 0x168435885351142) (w 0x15dc40281cf14da 0x31d2023c4e308f2 0x19fc3df40618d62 0x138c23c86b118ea)) (q (w 0x38e023882f0fba 0x38c4508371007d 0xa9c4c6403f808e 0x7440ad87bf1142) (w 0x18b430585a71976 0x6ec01f889f0d66 0x1f7427184790aee 0x1efa01fc82f008e))) (q (q (w 0x25a433f85090ef2 0x16f449388a101c7 0x32cc2ce860b113e 0x2174325813509aa) (w 0x15dc402882f007e 0x11c3ee84e308f2 0x2d44bb8b84807f 0x73c67a404792d2)) (q (w 0x83c1d38d16825b 0x20bc44981231132 0xbcc3108afe831b 0xa5e56788968373) (w 0x1ac446c857d108d 0xf1463888f285e3 0x138c2ba8a7d1206 0x15fc35043a78d62)))) (q (q (q (w 0x22521e0c6470cbe 0x20bc2d4800f007e 0x1de201fc18d097a 0x18d4174418d8a12) (w 0x83c0dc43fb8c4e 0x26c22c80308373 0xd141f344338552 0x117621285f087cf)) (q (w 0x1172236c3fd125d 0x8dc2d8840f03de 0x165c2ad84cc846f 0x20c4419862f0fa6) (w 0x12b629f831e88bb 0x19aa25ac1b70291 0x952248c4930922 0x162c2298a210146))) (q (q (w 0xd141a840a38c0a 0x1b6c07583e088a7 0xf846cc86808927 0x26ac14e86e2899b) (w 0x117441e4507907a 0x20cc3e981c31056 0x163c0b2883d0a42 0x15b600389f088bb)) (q (w 0x20ba2cac8310cce 0x1ac43ed80070e86 0x15f44188649070a 0x1cf42ca845d1066) (w 0x1ac467a87da8b2b 0x16543e981cf0afa 0x1ca22cac3850c92 0xf5c59786770a1a)))))) (q (q (q (q (q (w 0x180c3cf87a70e1e 0x17ec355864d0026 0x16ac54581fb174e 0x27c44158839106e) (w 0x20cc0e488310936 0xe142f282070b2a 0xe622d4c68f0c92 0x18e470789170626)) (q (w 0x183e2a586290c6e 0x50c4d587c90f15 0x3a41cc810d0292 0x43624d89f10392) (w 0x68c22b80351b71 0x141c13e87b5106a 0x20e41a285e11356 0x165c28684171056))) (q (q (w 0x166422a849b13e2 0x11743e98a1d0392 0x20dc1f2872f01ca 0x20cc2c488310aaa) (w 0x24c0c440358b2a 0x1e2c10e878712e6 0x12042618d21004e 0x18ac01a864512fe)) (q (w 0x17943f888390776 0x152c20b8649070a 0x15542cb850d0a5a 0x183c24d89f10392) (w 0x11743e98a1d021a 0x1cbc2c4883101ca 0xd641b85951066 0x76c52180070a09)))) (q (q (q (w 0x20ac41c8d8b04ba 0x193c33a80b5084a 0x31ca049cbcb0bfa 0x2ae09183710156) (w 0x178c64682090fa5 0x15542ae883308f2 0x15b4086c4bd11b6 0x116c0e280308313)) (q (w 0x27ac23884170f6a 0x287417e844d0f16 0x9c5fd81cf0a82 0x9e419847909ca) (w 0xa433a84f10125 0x199c3e9862f0376 0x2c6a018c56d0c9e 0xa14018802704a6))) (q (q (w 0x1dac36e87690d86 0x14b42f188350026 0x12f441588390d2e 0x15b432780ab1052) (w 0xdb41b483cb078e 0x11e41f540278312 0x2f2c2aa81cf0063 0x258c4198007105e)) (q (w 0x8ec39041898ada 0x18bc0dd8675016a 0x199c41588390fa6 0x6241b683730c9e) (w 0x6262b68bcb0ac6 0x24c1a48d0f0ba1 0xf94261861f0912 0xdb40c48697004e))))) (q (q (q (w 0x193c055883906e6 0x9e2b6810d0ada 0x107a049c773072d 0x2faa055c54103a6) (w 0x169c284862f12d2 0x2ac0e8857b083e 0x20c42b680e508d2 0x1ac462140ab8076)) (q (w 0x14a428a8d96821b 0xda4086883f12d2 0x6fc06c8397054a 0x10d441588390c5e) (w 0x20c42b680e50fa6 0x2ae05587b50076 0x2ae05585410d09 0x3a420183b70731))) (q (w 0x28340bd88350f16 0x249465e8829143a 0x27ac2398ca10aaa 0x193c055882b1072) (w 0x36601d88310ada 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,2150098844208105591415719610859524),(3,712789),(4,544757999005658408721193205812),(5,9076766459352336187558),(6,1777731),(7,53332085735465),(9,68727664844845),(12,119860593524869),(15,119860593524871),(17,119860593524883),(18,702641815212294172),(19,69825901289512),(20,270233571774644229),(21,2147663877),(23,3911146639523953696797),(24,1013431976244543645),(26,9408843897419045453864),(28,7674638256168252850309),(29,15101255893),(31,954832948380205111),(34,139649050722388),(35,21104029996758301994582019126065594396),(41,77078245372370848803291298),(45,855785096552194183),(47,86321528971364),(48,1148541614534819985),(50,112710479126663),(51,9335043405928150999180),(52,46733808074805),(53,32038821863774984626946052),(64,8389492795),(66,15944260919304),(68,13503588686185123004494),(73,14905541237436584525856),(74,515044717463179285298995593348),(75,68722496970784),(81,77078097735379410222416034),(82,20771439044079435365527062735395242030),(83,67103315912816914985099409),(85,1013428677710045224),(86,563017030140936269),(88,8523726907),(89,1013430876867526816),(90,69827377856572),(91,138552828133500),(92,14362116181),(93,309517050082244055185573969926),(95,2576175536713659888931101622157374),(96,8228184702363708260488),(102,85232664866591971570057243),(104,77077027855743933876691111),(108,68010121106633656479244328),(109,123709488275613),(110,113258019848232),(111,4990076945549871644891738849583251),(113,4564074539116273034472543584854045),(114,16980287575),(115,9002984002601855721605),(121,9408695262688422813719),(129,309514329667076999896671682592),(130,86321663205428),(131,534855084593293335124532838440),(132,117107988783156),(133,86321663090740),(134,140202833731774),(135,454910295165534213),(136,990909030103818292),(137,702643465285042229),(139,954845044417790005),(144,17614035677211874224287235610173915140),(146,3210111805282712813596),(147,1153061707439792191),(150,1153045214564819101),(153,38387305946415151916163113),(155,7932987261437885997188),(159,88255274414892394825711620),(165,968375087236694163),(167,262474118076966323544475885574),(172,631415919036265032420110344324),(173,140204712845519),(174,1126023616599310493),(175,55528894341140),(179,563003285440143392),(180,981902380337037398),(181,1153060607929049172),(183,68725651497020),(184,38085074311363111413989420),(187,14647012062340917231639),(188,8080633274370245238932),(189,123709353992340),(190,65289300052602023869415444),(191,436901396831920160),(198,123709487718493),(199,454892702778335252),(200,572013783363805225),(201,14942159959821339664390),(202,972894630654926900),(204,32040260898990309553471508),(205,68725986730013),(206,1139528917520408738),(208,67798659881706363680014104443079622673),(210,20771337580031890126993015319470374932),(211,50583239565348),(215,139652204838999),(218,102266460979345),(220,463909248687333417),(224,77078356160941475810156706),(234,6936804520367957893172),(235,1013406683718885509),(236,1148541614803321039),(237,6510051376),(238,7181353014),(239,117108928127037),(242,17114325155),(250,4612122917074501124125),(251,486444291670253573),(252,1013428127953821748),(253,56631627210784),(254,139652339761278),(255,10773348927599370608644),(256,95118829854772),(257,11544076420),(258,572015433302335517),(262,32038969464750270773895174),(264,103912372101152),(265,2150190459327278751542655389589525),(266,5755821046895714041888),(267,10846928735012546469894),(268,274853519207667371243443904518),(269,8191286718314249928849),(271,572025878663061551),(272,11678310534),(273,77380587498748243787415740),(278,117661972529180),(282,9194151956),(283,13429792686745225437225),(284,22542538678277),(285,7315234848),(287,262470492148165809932799000625),(288,297270014690721814),(289,1806001728584532012),(291,9298258008569030139956),(293,56629077106735),(295,8302034753247149006993),(296,562996686692261908),(298,102266259734690),(309,314474552821442126820361445408),(310,9076811514592278274198),(311,9002997515050206601364),(312,1153060607123234868),(314,14363033702),(323,56629546836000),(325,77380587633839737316589620),(326,490925348289355796),(327,8117535783462357073948),(329,9408852888125290291350),(330,26391030702085),(331,954819751489077284),(332,954848891298914397),(333,609133602755144512689226924182),(336,67103352950395507508174889),(343,454896551270432809),(344,140202431127709),(350,12396648917279309037584),(351,936836693155217543),(352,12282388532),(353,12550823988),(354,12013690932),(357,168797668231356120405593561662920270807068),(358,702644564997996597),(359,24741763350557),(361,139103322153165),(367,134702859493428),(368,101715899752500),(369,544758000333941088812128059444),(370,9002857885867223318580),(371,9002857885867223187508),(372,9002839868169239298100),(373,9002857882567748780084),(374,828757449729155124),(376,631417429935253612325409890388),(382,8302021240249244057760),(384,74357129229051205103542439),(386,855785096552431766),(390,9076653869361651695668),(393,1515573),(396,7181320242),(399,139103255052384),(400,4612140932571314167849),(402,16980295780),(403,11953954086056383250441),(404,1751958533391704108),(405,1144052860663316669),(406,5704736821),(408,14905541226987667136544),(415,9408825870374608806038),(419,1148541614333493405),(422,2150098844208105591414070947512326),(424,563009331076177940),(425,932340241360199825),(427,103916399468596),(428,1139514621251829812),(429,1139514621251829917),(430,103915459944500),(431,9445872497402972487732),(432,139100905775156),(433,9408978992213727133853),(434,1148541614735728785),(435,68010268698603397403926685),(443,34088954470432),(446,140200551833772),(447,1148536114761842854),(449,631425893412187144059192344604),(451,9408839372927153684625),(452,557140121105158535093331165341),(457,4095641094161963606038),(460,117108525670452),(463,80273342496835),(467,9408852905715596845154),(468,887298196832829572),(469,896305396087570564),(470,950348591616016516),(471,124809201172684),(476,1459221259950268420),(478,262463237892195274617109348374),(480,1153061708313092311),(481,116561924366468),(484,463924642990972935),(486,1468220762757849094),(487,1468229558850871302),(488,6612337908430164117279736797970438),(490,38387305919393554151768086),(491,1842040974185308206),(492,117661570228358),(495,29140078370836),(496,15089828501748629897236),(497,7674638256168252833927),(498,56631157776391),(499,7969952775289411379241),(500,314468808947924322346483367973),(501,8302034749398522790045),(503,495452590437032015),(504,932341890627543180),(506,53330340814865),(507,1153060607593250989),(509,1112490274037334068),(510,572024229395554336),(511,7181492262),(512,15053020595190753755202),(514,923326993851793540),(516,1842020080779714564),(517,932334193106534532),(518,17614360282423148789742580150055354372),(519,68726724976693),(520,986377388634980484),(521,17614360195764928077464284904494039061),(522,119860593524899),(525,53332622811168),(528,68727664648261),(531,55528357437445),(536,1769950940997263366),(537,3390080791251400998552736499807782449195302917),(544,38387453479846891496267846),(546,968383332164452484),(547,990910679572701236),(548,68010231742054406217244806),(549,1153061708849963191),(551,563003285507317801),(552,7822090597270244720668),(553,68726724927508),(558,1135024760351424541),(560,139103321694310),(561,140204712829133),(562,119860794368040),(566,172883715272948064964789656042571206852640),(577,633902378470275654318923940002),(582,14351972260597132320786),(584,117112150016204),(585,123627312162239812714364957),(587,968374535534575763),(588,77380587521266241588404369),(590,1148557009576755388),(591,4058770141607484596265),(597,9408852910117939150934),(598,1139532216122646624),(601,990910679573102740),(602,10804690952),(605,9261364524272049627284),(607,68725181480989),(613,56630687965263),(614,15089828501749435277344),(615,30240126795781),(616,262474421489161485950485282832),(618,999917878962077846),(620,53332421566486),(621,123709488226454),(627,495452587550908438),(631,21103644583925042368377804664550244356),(633,14757823148216879308818),(634,463926293466570784),(635,69826370846779),(638,74357940935342691024519315),(639,963856087936049173),(643,623984649735386863674788741152),(647,314468810091766577251376955421),(655,623989790105423748993664680060),(659,17614360195764928077450771906454282244),(662,6308945939),(663,562984041973194793),(681,5111771402567281864138860839272596),(688,8214690355266556165292224770646037),(691,9408695262138332397718),(693,1148557009711014095),(694,8322211880),(706,77380661366789332052598982),(710,1103503968993730758),(713,1139532208471277596),(718,981902929958592674),(721,68175560081475),(722,9335065933273747808416),(724,631416523314698383001448652840),(726,30239321489415),(727,227),(728,68723436593188),(729,382836208453361669),(730,4501460462632102674469),(731,37782953708079374922121269),(732,8302034753247350333585),(734,954848891298807869),(736,563009333827641380),(737,1703885830509474444964259659137030),(738,8191322759758201913384),(739,954843394345042007),(743,68723436609568),(745,571990141984759834),(746,76473634987712128990503090),(747,311992928758686608703602655273),(750,8052379075887457752606388582162453),(752,68725986803765),(754,1107989974220062870),(755,47832446869511),(758,1139534415682797773),(760,1639370194458083372),(761,1639378441399271468),(764,67103057689934427164221585),(768,1648378493358686254),(769,1648386740299874350),(772,631416521395998294261552521268),(773,9335065933273479381197),(774,8043730788922128744582),(776,8117540287063797563444),(778,14610298722576975192108),(781,572010484829118496),(791,138548934582312),(797,4686022489958167199788),(801,16980549684),(802,16443416628),(817,963856090553565245),(818,5192928282312582728862953171296348),(821,981900731069595794),(822,4095636594410358423596),(823,4686036000755170132021),(829,1013431426489106472),(830,140204712845502),(831,68722228437009),(835,1139490979067232343),(836,1153060608667254972),(838,46733271146546),(840,1148518522240155798),(842,8265145765950108827744),(849,77380661420849021664755887),(851,1153061708313116862),(852,1351821),(859,1751936540138848260),(860,309517048569435384261571362857),(861,1769950938648330244),(862,972895731106373767),(863,69825297104947),(864,1751958533056086060),(865,1823994134176776196),(866,3318039),(867,1842008532686258180),(868,29139004432392),(869,19948751844240868136501252),(870,3252489),(871,3318025),(872,140204712902839),(873,123710024220758),(874,34088820334630),(875,10470162465),(876,3318029),(877,119989097627480888594112530),(878,3318031),(879,3350799),(880,8302034753247350325281),(881,7674638254519052541992),(882,16980295843),(883,49267047950581860596768774),(884,1139529467276009605),(885,38388006936220543708807228),(886,68727664525357),(887,1643850149081956356),(889,110016861721360227189096492),(890,3318043),(891,3350811),(893,3252517),(894,62871005538427247334113413),(895,8389484597),(896,3350821),(897,50583239319571),(899,3252519),(900,495452588557656105),(902,3350823),(903,1769972931565568044),(904,14646976032994075500562),(905,1783483730447679532),(906,990388907281733631615105925138),(907,1819512527466643500),(908,1842030525603495980),(913,1148557007630123060),(914,1148541614467342493),(915,3911007011441152860182),(916,14499618272979467206722),(917,14794766178158820032578),(918,527425932572828993108897931316),(920,959367886638841884),(922,3350845),(924,9408979010355668992052),(925,144295842390971137499199861702962712723460),(926,123709488275639),(927,9002857885867223064628),(928,1013423728363749521),(929,1153045214564884685),(930,207993875794555024665588318212),(931,3318085),(933,9408771827179080302737),(935,3252551),(936,3318087),(938,14942340130748496445506),(939,1139534415212552337),(940,14610298737421724516418),(941,15052948535398095282194),(943,119860593524836),(944,454917441991213061),(945,1099002018432434381),(946,9445746396616225120463),(947,792719855879069796),(948,3318097),(949,1819524075560099884),(950,999917328870719671),(951,118211795263540),(952,999917878962077843),(954,270245116848013317),(955,3318109),(956,123709823836305),(957,30528476340580330452099078),(958,3318111),(959,98530332310453589293457414),(960,1148541614937571541),(961,77380661294669605875671081),(963,851275997957562420),(964,80273342496875),(965,80273342496808),(966,968378385771675814),(967,80273342496868),(968,954843394345042004),(970,1134987379439861884),(971,105015844151461),(974,1143994578694602878),(977,963850593599782998),(980,819735405523927094),(981,80273342496870),(982,1008886589873487968),(984,77380661402821424854696098),(985,657604719426961424),(987,8052656407705370582337280301670406),(990,486444288650321940),(999,15053034108739421585474),(1002,68725651185684),(1012,1004422578101125160),(1015,68726255427661),(1017,572017632728301606),(1018,2150158270771006118242927549612052),(1019,77380587498685011130130452),(1021,1139531666433941652),(1022,64382089098034530724585524),(1023,67102135271651103778979985),(1024,32038674262801896899411984),(1025,139650191056936),(1027,1148541614467727558),(1029,1139528917520195732),(1031,563003286044237856),(1032,68176902283348),(1033,1139548159778988084),(1034,3557064723),(1035,68010194880083210926194740),(1036,1153045214430666912),(1037,30239724142614),(1038,22542136090629),(1039,68726255394893),(1041,1783494178089844768),(1043,3557138461),(1046,454900949786730537),(1053,9408636703796895031348),(1056,68723033874464),(1057,140202833223773),(1058,2150098844208105591415721020260358),(1060,62870636653085369849487495),(1061,8302016734450324480084),(1063,6936696433976699617332),(1064,9334881264244320534580),(1065,9002857885867558862900),(1066,9113538349757912621108),(1067,846777894210412596),(1068,1491011),(1069,9002839868168165466164),(1076,9002839868169843277876),(1080,118479379365666524575940649),(1082,2048766033420227578026672261546020),(1084,623995531322313147284305641524),(1086,1153045214095073300),(1088,29139809861637),(1090,67627347927078),(1091,121502545199136),(1092,122406949266705198939684868),(1094,4361173682034490242070852326752391),(1096,69825297080375),(1102,563003284902903825),(1109,56630687752199),(1115,56631426015279),(1120,279256165937225769),(1124,9076626847213594787892),(1128,3911173669917072728105),(1130,53330475032593),(1132,1153045214363517085),(1133,69827377741886),(1134,68007870329103000978653317),(1135,6383316631413488566420),(1136,53332018634781),(1137,69825297276990),(1138,68725181440053),(1139,9408947486809692553366),(1140,463909248217456662),(1141,46732801212438),(1142,118208037281844),(1143,140204712501300),(1144,47832447057940),(1146,69826370789398),(1147,1098981674178478132),(1148,454917444138770437),(1149,262470492258846274375257702404),(1150,34088551882774),(1151,2576128489248662461534013315137540),(1152,8302021238598835273780),(1153,9408852906269715611798),(1154,959348643239198748),(1155,990910129816969268),(1157,1153061699789250623),(1159,3691421725),(1160,60480052568134),(1161,262472306053458114634320543810),(1162,1148519072331514006),(1164,463924641380319239),(1165,9261373532570748764310),(1166,981902380739707084),(1167,9445881505702342918306),(1168,9445881522748867313852),(1169,262463237633850772946902228998),(1172,1112492474402766900),(1173,707147064106450984),(1174,30240126828564),(1175,262470492037476332793191841836),(1176,8388976657),(1177,66498779337645338905329716),(1178,954831847660724277),(1179,9445881507351610359970),(1180,1153060607525888052),(1181,12818186272),(1182,1148557009174143191),(1183,563003834994483255),(1184,1153060607593390268),(1185,1153060606586618013),(1186,972894631258988691),(1187,7859209280796557885492),(1188,9445872500154771898583),(1189,66498890031566697129222185),(1190,8781663611061588770958),(1191,1013428677844189334),(1192,69825498669118),(1193,1112492474402897972),(1194,1112492474402644020),(1195,76168451630363331237691444),(1196,30239321391111),(1197,572025875844210733),(1198,138551150108828),(1199,1008859098793811989),(1200,7932928714642998607924),(1201,572025879535558743),(1202,32989040254996),(1203,972894631258988692),(1204,69827377725500),(1205,69822679760934),(1206,954842291477291049),(1207,42207532655818064223487422742362464392),(1208,1008859097652961321),(1209,9408623198495906701364),(1210,105007051849766),(1211,68725852823612),(1212,274854729019115366590001463342),(1213,90712930852902),(1214,1098979475088113716),(1216,47831507435527),(1217,32989040255012),(1218,2576175536713622981926657091674158),(1219,73752592536779443454320692),(1220,572010484829143110),(1221,14363033700),(1222,69822679744544),(1223,139102919516317),(1224,495452588020785190),(1225,34088551882790),(1226,463926291520200745),(1227,14647012062338702442500),(1228,454892702644117542),(1229,69827377856604),(1230,1819512527802261548),(1231,54431530385428),(1232,15089819494550314680328),(1233,1139540463198052540),(1234,963870935705747542),(1235,779210707002597512),(1236,29140413915141),(1237,68723033899040),(1238,88515182559248),(1239,1108005919353659542),(1240,8301823051074750234764),(1241,14942159967518256578564),(1242,68725651447861),(1243,1787965337157812228),(1244,20771337619648389346498925411229351980),(1245,1153061707440644256),(1246,16980295782),(1247,53329065590801),(1248,314470321470415540720478142508),(1249,1148557008301646014),(1250,999917329071710341),(1251,140202162692303),(1252,32040260876468462656159764),(1253,46732935602212),(1254,68725986992181),(1255,68726725247027),(1256,563009333827764284),(1257,1153061707440652433),(1258,2150173131189781296628164591108116),(1259,563003285440069692),(1260,69827377619015),(1261,47830903529491),(1262,53332018757661),(1263,69827377635407),(1265,1135026966690889852),(1266,562979093835259945),(1269,119860593524776),(1271,436900846605959197),(1274,1010196854899879905402200621122),(1275,123314344747336099095494722),(1276,122602056810528),(1277,68725651120160),(1279,9445881522749001547966),(1280,53803323994527483543601180),(1281,32039928803546090067722260),(1282,463918594066391081),(1283,2576128491365168170659189658861612),(1284,29139474292756),(1285,68727664902197),(1286,1013428677709635717),(1292,7674624745370176069774),(1293,463926293533294599),(1294,117110270566547),(1299,6510067757),(1302,113260906021007),(1303,4026867729),(1305,69827377741879),(1307,9445746397715198877729),(1308,454910295165706269),(1309,1153061708849963198),(1310,140204712927415),(1311,1823994134915096582),(1312,9002984003701568995476),(1313,8389001245),(1314,572025877857533981),(1316,91880170278820815613009925),(1317,819740899793092629),(1319,936844940499099784),(1320,557139516642253234127217361041),(1321,1013428126947508360),(1324,454892702174257172),(1325,752682354924100121503320932357),(1326,108312969494662),(1327,463926292795170823),(1328,140754602934447),(1329,7785354762053053759622),(1330,995397782700515474),(1331,9445746394417000456352),(1332,9445872500154570481824),(1333,1153045214162182304),(1334,9445746394417134698656),(1336,9445746394416664912029),(1339,32038969469258819210313750),(1341,9445881518900643741918),(1343,74355727132375417770549383),(1345,1148557009174118615),(1347,20771662155538044174073443522212905004),(1349,60480052568102),(1350,8191183131675536392342),(1351,56631627399206),(1352,1071978770998018193),(1353,68725986951197),(1354,999917878962077875),(1355,69827377872958),(1356,1135007172124975158),(1357,77380661402821425928437922),(1358,3726679202636424126496),(1359,138548934918205),(1360,140200551743650),(1362,1819512527668027438),(1363,262473817100029646078455365636),(1366,91812442480676),(1367,1787965339640979460),(1369,495452590436704297),(1371,1270064574820999191),(1372,626465669888513292906875314231),(1373,495452590638030889),(1374,25994340335139282386731012),(1375,1139534415548506272),(1376,69827377455136),(1381,1819512527466668073),(1383,56631627382820),(1385,549493036112060435),(1387,4161200147),(1388,53332421550148),(1390,572010485097603104),(1391,117661972742198),(1393,9445881522747390746814),(1394,391851654649405462),(1397,572024229395554366),(1398,1153061706232332450),(1399,307041168527758110209454997532),(1400,207993875794555023565875363844),(1401,55528558764037),(1402,69822209974304),(1405,463926292258414633),(1406,139103254085719),(1407,463924642386993193),(1409,77380661434362020106969276),(1411,1139529467276443853),(1412,56627600588807),(1413,69822679752751),(1414,56628540227631),(1417,7674638256169058181253),(1419,8191210144476200878225),(1420,37480722203628425615786028),(1421,69825498677335),(1422,122060287959175),(1424,16912310332),(1431,8389361723),(1432,68725651234845),(1433,9408965508355497582782),(1434,9002984002601856040981),(1436,69827176046639),(1437,391858250309730311),(1438,1013431426018992285),(1439,783720904035377307),(1441,76472675441733133644497041),(1443,463926289976598566),(1445,122408425186410819356295234),(1447,94294533977179900340212753463207972001172012923142148),(1448,32039854998555396720312336),(1449,140202833838225),(1450,119688342092277903713206338),(1452,105015642783906),(1454,5839044627),(1455,17115798334821213157640881565178601476),(1456,981897982155915292),(1457,1108007568553975958),(1460,9445881514501254865094),(1461,56631627014151),(1462,1004420928631717972),(1464,1148536114828992690),(1466,1148557007630540963),(1467,1148557008100319422),(1468,13503584172140067668006),(1469,262462330902642123870004674578),(1470,68725987065885),(1473,77379960255384546129690686),(1474,2211045119104011747347490360803356),(1478,17614360195764928077450771906454241284),(1479,33539064520742),(1480,17614360203194986091019809019274780693),(1482,68723637747741),(1483,56628540219439),(1484,7674633752568625463432),(1485,56631425687559),(1487,46731995906053),(1488,59380540940324),(1489,20605184100368234123130393486312914948),(1490,626471413061253009550160543838),(1491,463924644199129120),(1492,1837514832556367876),(1494,1008906931979452512),(1495,1148540514956050595),(1497,59380540940356),(1500,1108004270019068111),(1501,4575283464424686755886),(1503,1842018981268070406),(1505,8302034751047588905117),(1507,441403896880578610),(1508,14905203422929881440260),(1509,69827377872990),(1510,66498484090639526938181777),(1512,8523595835),(1513,12027772588649064611918),(1514,936844940499099788),(1515,69825632911422),(1517,6493974569610130817159),(1518,2150170653798176453410861072367660),(1519,1148538315999994054),(1521,55531511914501),(1522,1013431976379072662),(1523,53332622876701),(1526,130299040931908),(1527,7010591510958125006983),(1530,50583239294995),(1531,62870636653085369849487496),(1533,100615448461352),(1534,9076770979996407218326),(1538,455617249159676937409933942820),(1541,563003285842878496),(1542,1153045214564909216),(1543,1153045214564901024),(1544,52232909922324),(1547,5704802357),(1548,1946337300),(1549,69827377520690),(1550,9003002018649834406021),(1551,463901001746030614),(1553,69827176136751),(1555,53329870954518),(1556,6509740052),(1557,88255274419400942389723140),(1558,1153045214564942039),(1559,990910679572783237),(1560,1008892084881104917),(1562,1013431426489106595),(1564,51682885427238),(1565,69825498636355),(1566,441397847553171511),(1567,67074706038837),(1568,1144000075715485717),(1570,29140413816852),(1571,2751643665),(1572,55529833930793),(1574,1153061708313141438),(1576,69826370822199),(1581,139099160354837),(1582,14227628085),(1583,69823015346224),(1584,9076770979996205965462),(1585,21441953300487),(1586,123153825849411),(1593,69827176546359),(1594,9445881507353825247377),(1595,9076798002144061571207),(1597,69822679760918),(1598,69822679785494),(1599,1153045214430691535),(1602,139102651064525),(1603,118761685901447),(1605,4161241117),(1606,8389115933),(1607,15101255815),(1609,1153045214564941984),(1610,53329065574417),(1611,262470492295739762522475110406),(1613,1013430876934627488),(1614,1139534415481462938),(1616,8302034751047790600349),(1619,68726725247029),(1621,7563957791726800871560),(1622,140204712845487),(1623,4496728105),(1626,1824004582758588422),(1628,7932955736241568268438),(1632,1139534415213011140),(1633,68725584339012),(1639,88859848212345678522023942),(1641,981889732597473426),(1643,423386197889835030),(1644,463926290647785513),(1645,3726683693039764267029),(1647,47832447107091),(1648,563017029335531597),(1650,121504558719036),(1651,604179122219675351011686326332),(1652,609126650177158998776142250116),(1653,14315123789751604518916),(1655,13429788187545255379012),(1656,981897982155816976),(1658,9445746397714998100125),(1659,9445881507354093674656),(1660,2535563671855448907461402672087084),(1663,69826371084375),(1665,2576128491667288936085707345477676),(1667,32947139744644019507281964),(1670,1946320904),(1671,262460819745340580137078677510),(1672,1008926177124515936),(1673,262470492037476332790507159556),(1677,119687567288493311217205314),(1678,1648378493358686257),(1679,68725181423645),(1680,262474421489161483201370275844),(1683,32040297760945562395926534),(1686,463904850171043881),(1687,14905446623357610328096),(1688,68726724984891),(1689,46732801130504),(1691,463922444504588329),(1692,463901001410486280),(1695,572025877991931983),(1703,572013781216305193),(1704,6510067760),(1705,47833453936695),(1708,68723637919792),(1709,10805035056),(1710,1842030525804879918),(1711,995412629462950021),(1712,68723033800724),(1717,9445881522749001294014),(1719,1153061709118447799),(1721,454910295300022313),(1722,62870636653088118829883534),(1724,1004372540053184550),(1728,30239724216352),(1729,14905446623357140467741),(1731,2515288691101253948370709012561964),(1732,123155772080161),(1734,67102135271651103980306574),(1736,2751627281),(1737,262463237855265752722788368388),(1740,47831507533831),(1750,89620667342869),(1751,1076416942568824873),(1752,14610298718178458845228),(1753,85767611547669),(1754,37480722140568683440119854),(1755,47830903455763),(1756,262473816140686350512724017158),(1760,1139532216055480360),(1761,1139529467276009619),(1764,14905446626656480796713),(1765,1107986675685154966),(1766,69822142816288),(1767,66498779238544706290983045),(1768,37388999907751830774237726857619374213),(1776,307039658735623721469522329636),(1777,1139534415614607388),(1779,1819512527667970077),(1782,53330475081745),(1783,32989308690452),(1786,29140078297108),(1787,6510067772),(1792,122406949266710146943524885),(1794,69825498636343),(1798,77380661434337277001351325),(1802,69825095983126),(1803,571987392802971689),(1804,7674566190327542120583),(1805,73752592523266994969149581),(1808,22541397794821),(1809,454896551404675113)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2746011 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x73c06c85710061 0x4840a8802881b3 0xe7437a82a51582 0x7443da89db0126) (w 0x20ac41c84e905fa 0x39431787d30ada 0xa606c803b1062 0x188c24082d90c21)) (q (w 0x24c28a87551a7e 0xeec074864f0cea 0xa44f5841702f6 0x19ec2b6882b1072) (w 0x39431787d30156 0x11e406c803b1062 0x3640dd87d28053 0x15f43c040298052))) (q (q (w 0x2ac33d8029107e 0x9c052402989ca 0x20ac41c89d91636 0x1574056821f12c6) (w 0x15b432780291066 0x9c30d8978814b 0x258c41588390392 0x193c2ae80ad043e)) (q (w 0x2944c484890ada 0x16a2013c0291066 0x48c4148835006a 0x10dc26480358232) (w 0x20fc25e855b0b32 0xa441980270392 0x2ae2d48834814b 0x1b1a01ac4bd0069)))) (q (q (q (w 0x1324015814700a2 0x106c2868401006a 0x20ac41c852d0b2e 0x9c0e4883f0ada) (w 0xd605280291066 0x2874283883b0dc5 0x179c3da882908ca 0xac40e487f100de)) (q (w 0x20cc25e845d0fa6 0x9c41f80e50052 0x166c22a80a281b3 0x18dc25c872d1abe) (w 0x7242b68a5d00a6 0x191450e86490aaa 0x1fc44b9824d002a 0x9c22e87d3107e))) (q (q (w 0x20cc01a80e5097a 0x142408840a38052 0x14c31b864d0cea 0x93405182eb066a) (w 0x1f4c2b687f112e6 0x155407284bd08ba 0x20fc0148833006a 0x14e1608645004e)) (q (w 0xd74051c20105d5 0x12f422e87d300a6 0x191407280291066 0x2fec05540538582) (w 0x2bc45ae83c500a6 0xac2aa849b1056 0x51c06c814301d2 0x117401a883f0392))))) (q (q (q (q (w 0xa441984bd004e 0x1f3c698405381ca 0x26dc36381711046 0x21044d580ed04fa) (w 0x20a402985e1068a 0x2942b6882b1072 0x3640158143006a 0x20cc01381c9028e)) (q (w 0x227403c40538052 0x7244ce892f0d9e 0x27ec28e873a8243 0x206c09281211262) (w 0x51c06c80530482 0x126c41588390056 0x39425e845d0ada 0xd42ab80a50392))) (q (q (w 0x20a2029c0291066 0x14c08c81230156 0x9c41f80350aaa 0x66c4194027897a) (w 0x3442f240358052 0x4d45b8876d09ae 0x191c1b588290b12 0x103441a405386d2)) (q (w 0x4643c5802b0192 0x27145b18c77106e 0x1384247882b1072 0xaa2052c0271062) (w 0x166420d823f08ae 0x1c6c0528555101e 0x9f442080530d82 0xc4c0e485e1073a)))) (q (q (q (w 0x191c1a280350fa6 0x20cc4158839107e 0x9c418848f0052 0x974560846c806b) (w 0x308c1ce851d0a1a 0xd144b48a0b0392 0x156440740538c9e 0x2ae2c087e8814b)) (q (w 0x20cc415883900a5 0x2f3201ac0350052 0x152c48340c98a96 0x1712068c0271062) (w 0x1fc406880ab0b3a 0x34601a80271062 0x20c40688539120d 0x2df201ac035004e))) (q (q (w 0x19442cd81f50872 0x18bc068c5210cea 0x20ac0e480350fa6 0xd633380291066) (w 0x20e40ce82051051 0x1f4c01488330fe2 0x37044e3883f0a9a 0x9c4188035107a)) (q (w 0xf4c083878a8053 0x307405580dd163a 0x138458380290ff6 0x123c01a883d0c82) (w 0x9e24d80271062 0x37ba014c0591a1d 0x15dc6164035866e 0xcd434683608157)))))) (q (q (q (q (q (w 0x36634c8ba50c3a 0x1fd2055c6b30155 0x37619a836101fa 0x1f4c3178db304a1) (w 0x41e41e8027105e 0x4864978cf902dd 0x54632f849502b9 0x5be043810b0315)) (q (w 0xe5a0c4c2591305 0x1d345e941a386ee 0x13dc34d870f0c32 0x2ce413d8884837f) (w 0x8063598c2c83eb 0x95c15280a70f69 0x146c0bf42098fe2 0x9c41787d3042a))) (q (q (w 0x8562ff8a9682ff 0x23f210ec76b0e2e 0x27ba02ac99300aa 0x7243e9817f82fe) (w 0x280a10fc027105e 0x275a120c4a90832 0x14641a28ca70b6e 0x250c351835a84a3)) (q (w 0x2f4a129c46f0bea 0x1d343cf827b8c06 0x1c8c411883c850b 0x286c07e80ef136e) (w 0x16ac0fd8be30332 0x20ac3f88839106e 0x9c41781c9106a 0x1dac11f8d50854b)))) (q (q (q (w 0x27ec5978b4b06ef 0x157c56e859b0fde 0x20da1dbc1c90b2e 0x1be037814716d6) (w 0x20e45aa8b51136e 0x72456e88351056 0xf2e2af8027105e 0x1074251861f0b7d)) (q (w 0x23dc0f383cb0766 0xedc41e83610c86 0x166c07480fd01de 0x20fc5f181990b2e) (w 0x20ac41c8509054a 0x9c41781c9106a 0x1ed422c83ca8807 0x23dc354818b039a))) (q (q (w 0x3f407783610c86 0x165c2cd883d01d2 0x20e41db8be30332 0x100c0e488351056) (w 0x20da1dbc027105e 0xd5412f82651742 0x27dc11f873503b6 0x146441a882b1072)) (q (w 0x8fe013882f0a2e 0x10ec4f585f501b1 0x8fc013882f086a 0x72456e81650c86) (w 0x16445e88519107a 0xdda06cc027105e 0x1b3c3b5423f8eaa 0x10ec22b869f00f2))))) (q (q (q (q (w 0x57c087804d047e 0x36407e88eb0292 0x20ac41c859117a2 0x145c0e48add106a) (w 0x357206cc027105e 0x13403c876b1bda 0x5240af810f0fea 0x72456e80fd11d6)) (q (w 0x85c5478d1c847f 0x1edc11e80b115ae 0x35441cb829d06aa 0x59441a88390ed6) (w 0x1e94399870b0392 0x76c13180ae8163 0x200c3ff82090f6a 0x95c119809b144e))) (q (q (w 0x46402683cd0162 0x1a3c3f881430292 0x23b436f874f0aaa 0x27dc5aa86cd047e) (w 0x3642cc855f1696 0x100c28c883d131e 0xedc28b81c9097a 0x20ac013882f106a)) (q (w 0x1bc3da409b9072 0x23dc354818b039a 0x26c07480fb1746 0x374366823f0c86) (w 0x157c5a58b5513ee 0x20f44c780d90b32 0x2b741db85190a2e 0x72441a882b1072)))) (q (q (q (w 0x1be2018027105e 0x1ab41ad894313d5 0x20f44c78cad02b6 0x1bc41f82a50a32) (w 0x1be013882f0fe2 0x20cc04dc5470155 0xc4417340ab80de 0x25a409a892b066a)) (q (w 0x163426a8a95136a 0x2cc28485350712 0x20fc2bb8c8f039e 0x138c013882f0fe2) (w 0x20f4037883308f2 0x18142c240ab8156 0x14d44f580af8b3a 0x15d4358859f0a8a))) (q (q (w 0x20cc27184790156 0x43a037c7f100de 0x32d45e440ab8202 0xd8434440b181f6) (w 0x1c41740dd8d66 0x1bc4188101804e 0x43e2bb860a80df 0x136c083894913d6)) (q (w 0x36cc0dd81430232 0x1bc3e98027105e 0x11e4080883109c6 0x20cc037821e8203) (w 0x291441f41018202 0x1acc358883d0c5e 0x1bc3e98027105e 0x70c0bf41018202))))))) (q (q (q (q (q (q (w 0x9c41781011066 0x2502013c06f0fa6 0xfa44e5406f8a86 0x41e3638ba88203) (w 0x5fe44086c30661 0x277c2fe85630881 0x85e009876a8413 0x1ada040c081150d)) (q (w 0x325210fc11b023e 0x522119c00f01fa 0x2c240bf423d80ea 0x4a40018078847f) (w 0x118c255878080f3 0x2ecc4de425f8a7e 0x268c11185e90762 0x206427281b70422))) (q (q (w 0x22bc359853f114a 0x2bd2108c85f04be 0x100404983d71672 0x72c44e80a50eaa) (w 0x2fdc4b940938c9e 0x17020e5ca4f1076 0x161c34a422383de 0x98e221866c84bf)) (q (w 0x99630e86bf18e6 0xa960e48d6f1145 0xe5c413827d0009 0x5240a1839d009a) (w 0x5a2002c0f50686 0x1faa0b4c4fb085e 0x27411043559832 0x162405381b3048a)))) (q (q (q (w 0x11dc061435b870a 0x152c004809f0512 0x21c03e80bc8013 0x13945064377813e) (w 0x15f41c28b168713 0xb0417786d71402 0xede0dd868f036e 0xa4e1db82c10525)) (q (w 0x23400380091129 0x1d2c1ad8d111146 0x1f0c1c28691067e 0xb0414987e1101a) (w 0x6ec0e481c5036e 0xa4e41d83768013 0xa4c4b987870145 0xb0400388950c8a))) (q (q (w 0x228c5d6810b101a 0x28e3f087c3026a 0x11fc2a0800705e1 0x1ecc3d1810d16a6) (w 0x28ec00c4293870a 0x15f4358810d025a 0x4d4098812b0526 0x240518649070a)) (q (w 0x6dc0e281c90376 0x192435887b08527 0x86a178c57d0fa2 0x14f42988b6102c6) (w 0xe1a0b1c249045a 0xbc210dc24d14ca 0xe142be821b02c6 0x8b427286e082c7))))) (q (q (q (q (w 0x15f409a812b02c6 0x2405182930dae 0x6dc0e281c90376 0x28e0e48d888013) (w 0x58e3e080070f7d 0xe0452e813117dd 0x1ff450e84b907f6 0xb042a083990e62)) (q (w 0x86e319862702ca 0x212c043803d1731 0x1c0e287910f7e 0x9360958131036e) (w 0xf40208dd102c5 0x4ac12687a3038a 0x8aa01ec1b70262 0x155410388db071e))) (q (q (w 0x6dc5468305004e 0x104672803c8083 0xcd43c381e716b2 0xfec434897d016e) (w 0x189c16088511252 0x7f4319863102ba 0xf632580090436 0x4c44d2800708a1)) (q (w 0x93600387a28083 0x11d470c429388a2 0x1d040d5801f02e6 0x18c40ae830300ba) (w 0xafa178c09d0c66 0xc145ac808b08f6 0x740e2816305e2 0x42c08280410526)))) (q (q (q (w 0x6dc325821b007a 0x29fc70c403d82ca 0x22c42787910262 0x86e16082ed06ba) (w 0x21c42b88dd0301 0x6045ea87868303 0x11443c880870303 0x2d6418681310256)) (q (w 0x86e0b288050436 0x21c5ac81810619 0x606404810b05da 0x7543d1805d1c31) (w 0x23245ac87870116 0x6044d2830d0616 0xb0410d80071012 0xf40db816308f6))) (q (q (w 0xe6440b4181838a 0x60616081810a82 0x2d641768ce917c9 0x15dc4768dcb061a) (w 0xb0401e8181026a 0x6060e487c2807b 0x7243d682ad1119 0xc345ac82ed0116)) (q (w 0x192c09a88ed1b96 0x7140c081b70582 0x1c44a41d5807a 0xb0446487fd0437) (w 0x216c05e42bf901a 0x19143fe809f0512 0x2d641838007112a 0x2eb408582ed010e)))))) (q (q (q (q (q (w 0x21e40682c1057e 0xcd40248ce71129 0x42c42a83fb000e 0x1263198627175a) (w 0x216c182828912dd 0xbb44aa8b590f0e 0x2f631382c10216 0xe043d6805b12dd)) (q (w 0x22543fe8a1d0556 0x12405e82c1000e 0x22ec043831f1172 0x7540e4880d1146) (w 0x2401e81c50302 0x11ec01c403d836e 0x1e5c4294039813e 0x8b404786450186))) (q (q (w 0x6b42bd857716c2 0x2d64098801b19a6 0x6e04e837b003a 0xc2c4a982671ae9) (w 0x6c203809500ba 0x2d6409880150582 0x30a00ac09d003a 0x11ec00a826904e6)) (q (w 0x6dc0dd86d7013a 0xf400e8b590146 0x8b43b18b60802b 0x6cc0dd857b0ae2) (w 0x189c319864b00c6 0x4c400a830d060a 0x5601e80a3036e 0x8b44ae890505c5)))) (q (q (q (w 0xc14531864b0442 0x205a00dc7d1061a 0x6c09a822d120a 0x199c16089690a12) (w 0x257448289288037 0xc143258221045a 0xcd400d4049861a 0x8b401286450e7e)) (q (w 0xb0402481350256 0x1fb400a80a30cce 0x6e004803d0376 0x1263ef80e50459) (w 0x12432581350619 0x6ec01e801b0fd6 0xe0411089608037 0x1914482887880b7))) (q (q (w 0x16a02ec22d0092 0x6ec00d805d026a 0x5600a803d0582 0x1b5c00dc18d12d1) (w 0x341c1f98564807b 0x1df42ff85fd0102 0xe3410e869b11b6 0x1f6401e833b0692)) (q (w 0x12f432781bb0fce 0x18940778710807b 0x17fc2428c110e26 0xe3434d88db017e) (w 0x4c00d864f0676 0x1b5c01e85ab0fde 0x193c0dd87e70fb2 0x1cf43ee87e5097a))))) (q (q (q (q (w 0x1fb405181c905de 0x1f9200dc1bb0012 0x10845d9403d8376 0x2614023405b8bd6) (w 0x1a6c46d85ff0bfa 0x14b44db405d8c9e 0xdb4681871315e6 0x16c02e8373071e)) (q (w 0x193c0dd8a5f0026 0x1c01e87e300bb 0x724013801b0fbe 0x6ec3f687e70fb2) (w 0x150c3bc401b8012 0x18e3bc8048807b 0x18c29984db16c1 0x1fac0248135007a))) (q (q (w 0x28c0dd86d70036 0xeac2bb876c8037 0x6448e8023003e 0x18dc32d85f504e2) (w 0x204c06e86b3157e 0x12600d8547036e 0x1a1c3d987571011 0x1240108017003a)) (q (w 0x135a024c1c50036 0x138c5e189af0c1a 0x18e2bb8c8f09b6 0x18a040c3ab0ed9) (w 0x6c325813511da 0x4140c24063836e 0x2740d5408782a6 0x6141cc82930082)))) (q (q (q (w 0x106043816f02ca 0xe64149817307c5 0x1d0400f409582ca 0x191425c40bd8262) (w 0xea41d680070f22 0x62c04680bd0f46 0x55c0aa81b5012a 0x21c0b7847f0082)) (q (w 0x62c04a81868083 0x1045ac808b055a 0x10623f816f010e 0x8c1d682ff0c7d) (w 0x7c1d7832b0356 0x15ec2b88175011a 0x17e404f89b10072 0xd743c38b590556))) (q (q (w 0xe623f82c105be 0x21e0d882fb0359 0x55405e86fd0755 0x28640438b5902a6) (w 0x155448e80a1129a 0xe3454b88db0bf6 0x2dc0fe864f0cea 0x142429a85450a82)) (q (w 0x12423f80390082 0x18c0db80150036 0x15ec01840398012 0x10c4808cf08083) (w 0x65c3d981830122 0x28741cc85410262 0x60c3198e1a8087 0x6a40cf8cf1061e)))))))) (q (q (q (q (q (q (q (w 0x28b402180310ae2 0xe6432285410582 0x6ac1c087868087 0x5ec6784049830a) (w 0x15040db804902ae 0x1260e2801b0732 0x12409883890f65 0x58c50e80410086)) (q (w 0x71400d81b70072 0x15c420a403980c6 0x20141cc817b07d6 0x15ec1274041800e) (w 0x11fc40285410082 0x7440487b3000e 0x18c01c8021002e 0xe60e2801b036e))) (q (q (w 0x1eb40da807b17b5 0x234345816f0cba 0x190c406854f0bea 0xd4c053404186c2) (w 0x263c020825f1a22 0x22ca020c8ed101a 0xdcc1c681210bfa 0x4c5e588db0fde)) (q (w 0x228c02088b90c9e 0x60400d81b7000e 0x2f4445a8877038a 0x72401c80091176) (w 0x17414788a28083 0x109429583f90cda 0x1ddc4b480b50a12 0x236c3b58373071a)))) (q (q (q (w 0x9c32780131796 0x22d443b801b02ca 0x225400488bb17a2 0x10e0e480390082) (w 0x10c45c819d063d 0xe44068041112a 0x72401c88b10392 0x34442a78b428083)) (q (w 0xab413b83f105c2 0x29c12285f70116 0x20341b0831f131e 0x11dc0ab8d108087) (w 0x9dc5c182e111be 0x25a44cd838d0bd2 0x22c1f8835d0c9e 0x2862024c1b7055a))) (q (q (w 0x55c04e801f08ee 0x14240b781870f5a 0x22c15683f10092 0x203447680a706ba) (w 0x155402188b90d6a 0x6c0e281810082 0xe400488bb036e 0x2cfa024c1c9002a)) (q (w 0x1b450c8087149e 0x3444118846b0142 0x23dc064817903ce 0x19141cc83350722) (w 0x1c2b18895008e 0x10c45c80491146 0x9c0db80410aaa 0x7140c0801b02ca))))) (q (q (q (q (w 0x22ec45a880d10ee 0x72400a80390012 0x24846b58168802b 0xdf424e86ad0e72) (w 0x23bc37286430c92 0xe61038cb88037 0x2c0a020c6b300dd 0x39456f40438cb2)) (q (w 0x124c200404790be 0x10742ad80499a36 0x19d432886790b2e 0x14840de80270b36) (w 0x18e468800e80bb 0x12f43c484e30f5a 0x190459a406f8f1e 0x8cc0e387910292))) (q (q (w 0x11e43d987ad00ee 0x3364007408788fa 0x2d8407b8d0c8123 0xec35984990f22) (w 0xfb4036807f1a22 0x244037866b010e 0x21e01384bd0f1e 0x1e4462d84b514d1)) (q (w 0x2563598c85080a 0x15cc08a8a9510b5 0x1fc04a8499010e 0xbbc1888a5300da) (w 0x1acc4a484790076 0x2ae4696864300de 0x1eac25e80910f5a 0x6e2043c0270f1e)))) (q (q (q (w 0x1eb455c8087078a 0x1e3c25e87ab0122 0x43c1e14087804e 0x2443d6803b08f2) (w 0x9c3c7808700de 0x2462037c7ab097a 0x2d7c37387190572 0x2bec54788f90802)) (q (w 0x1e3c3f785ab168e 0xec41cf87891986 0xea425e87ab041e 0x1e54013803b0f22) (w 0x27643ce408780de 0x8943928401151e 0x50c0a38dad177e 0x286c3f7839f0f12))) (q (q (w 0xec3c887ab0b56 0xda405f879c8123 0x24408c8cb9074e 0x2b3c4ca87ef002a) (w 0x78c1cf87890b56 0x21c3fc858f03c2 0x12f43d580271986 0xec401d87910752)) (q (w 0x1c437740878f1e 0x2542438cef11f2 0xf0c25385ab082e 0x21c4108c5b0f1e) (w 0x138c1d8839f004e 0xea401d87910f56 0x2460f2810c810f 0x1ecc0e882fd14a1)))))) (q (q (q (q (q (w 0x9c4b48509145e 0x139423c83a903be 0x24461a40958776 0x15bc20a40bd8752) (w 0xea405e878103b2 0x208205ec4e50776 0x2f43ce809501ca 0x171c1d480870f46)) (q (w 0x3a043c0870f46 0x2c405d4095932a 0x7245d38a1b1632 0x2c62058c2610b56) (w 0x62c28c81b7174e 0x45c07e83350952 0x98404a80b100d2 0x2b645678bb3004a))) (q (q (w 0x1e243d585ab13ba 0x105c3c783b1073e 0x1eb41e1842d0856 0x1a62e38791010e) (w 0x1e4c2ac8bd10d81 0x166a058c5f31632 0x2e9c058841d084a 0x2b3c13081c903f6)) (q (w 0x1e243d585ab1766 0x1e743c783b1073e 0x1eb43d1806916ea 0x2c61d48821010e) (w 0x1ca405dc977101d 0x77c1ce82a90e3a 0x91a05ec1c903f6 0x2ebc26940bf8c8a)))) (q (q (q (w 0x24c1ee88250c8e 0x13840e48ba7017a 0x2ecc13085eb0776 0x1eac2d58acf012a) (w 0xec41cf87890162 0x1e3c04387ad0752 0x2c603487a3091e 0x15741fe80a5140d)) (q (w 0x181454840a58c9e 0xac420a83dd0b16 0x17ac3d980a5104a 0xe5c012825d04fa) (w 0x1740ed89d107ea 0x1e24072879503be 0x2c43c783b1073e 0x1eb40e480690776))) (q (q (w 0x1fe202ec3a9010e 0x78c08c81230ace 0x174013406983c2 0xc4c325800a80bb) (w 0x1eb4007806f0ff2 0x7840f184bd1982 0x2e372805d004e 0x21f44a4803d0829)) (q (w 0x36443d986b309c6 0x37d42118d86807b 0x2540cc84f50f7a 0xf43d681c9001e) (w 0x1c62d87a30f56 0x1e24013800b0f22 0x2e3ca878f073e 0xf6258854d0225))))) (q (q (q (q (w 0x1352043c0e50f29 0x1424614811913f2 0xeac520861101d2 0x2c1d681c90c82) (w 0x1e5402e8cc10f5a 0x1e8c27080870f46 0xf45204095810e 0x21c3d1809509c2)) (q (w 0xeb43ca805d0c82 0x7240be403d8016 0x1e4407e83ab00ba 0x151c3d6800b007a) (w 0xfb2043c7950a12 0x942a88479046a 0x3f402e83ab010e 0x1014208803d0f22))) (q (q (w 0x7240cc40878016 0x1e4407e878f0f12 0x21c27187ad007a 0x1014208803d123a) (w 0x21e284800b0816 0x104401e806f1239 0x1e54005840b080a 0x16640c780d880df)) (q (w 0xa6c55e8555056e 0x66408c8025009a 0x50c47080ab0292 0xeb41cf87890392) (w 0x1e4407e878f000e 0x21c03787a90c96 0x1014208803d123a 0x9a04ac00b0816)))) (q (q (q (w 0x2543d686b30fee 0xf43c880fd0f1e 0x2a943fa40958f2a 0x7bc01340a58eaa) (w 0xf43c8878f034e 0x21e04380948163 0x7245d381fb0149 0x16ac05885170a16)) (q (w 0x1e7440387ab0f5a 0x1e243c780fd010e 0x24741d683ab073e 0x2c20584050822) (w 0x168a043c03d0f22 0x1c4084095800e 0x2e010800a814b 0x112a058c5750955))) (q (q (w 0x15dc12f40bd8c92 0x3260e281808187 0x33da06cc6350601 0x139453340dd8d62) (w 0x43e322898681df 0x341a08acb3d0891 0x17c3b341178bb2 0x37e07080de80bf)) (q (w 0x23ea070c5db12f1 0x84304412b8742 0x54e13f81f48263 0x8220aac64f1845) (w 0x16ac50d4157878e 0xe6c1de839682d3 0x1044040891c82df 0xeb4202803d0816))))))) (q (q (q (q (q (q (w 0x1be03787a90016 0x30c040c00f004d 0x24743c8800700de 0x101401e840b0822) (w 0x26e201ec0870016 0x155c3c787ab03f6 0x27ec2cb859b0ab6 0x1e241cf81c9165e)) (q (w 0x17401e83ad0e5a 0x7bc6b0406f8f5a 0x9c3c780fd007a 0x3b428e8d12810f) (w 0x2e9c3b08db90206 0x2ec3d585ab02d2 0x1e3c1ce8df704fa 0x1e241cf81c9068a))) (q (q (w 0xec3d640c3807a 0x30e04387910186 0x12cc07a85090fa9 0x17401e8113004a) (w 0x36e41f2863a82e7 0x55469f8d03022e 0x73c40c86b10f3a 0x19a42128623056a)) (q (w 0x114c16c82dd04c2 0x150425980e90faa 0x1e241cf834502e6 0x30c3d1803d00ba) (w 0x188c59d417389ca 0x5fa0bac2d70ef6 0x8dc41141799b32 0x3b436189b71596)))) (q (q (q (w 0x3664440879b108a 0x6820bec345099a 0x1c7441182a90a3a 0x3b421889b70d8e) (w 0xd1405d8db901f2 0x5fe2f0827d0392 0x1e3c0bf81690f55 0x1784420827d02fa)) (q (w 0x1e241cf81c91356 0x1e8c0b987ad007a 0x21c3c840c38186 0x191c47340878186) (w 0x51c08c83710f3a 0x1ac44dd40c386d2 0x32d438b8b0b0f3a 0x940fc81cf0f22))) (q (q (w 0x52419d834b0692 0x1e241cf839b072e 0xbe408f803d010e 0x83c01340c38186) (w 0xd9a061c0c30f56 0x136c1d581150aee 0x253c32584e304da 0x4640a480f7004a)) (q (w 0xec2718791028e 0x2002061c0c30f52 0x2cf42dc41159672 0x89c2bb8a43004a) (w 0x1e3c3d985ab0ba2 0xeac1e9802700ee 0x138c1f687ab078a 0x1b401e805d08f2))))) (q (q (q (q (w 0xa8401340258186 0x303c3d586b10f3a 0x543d481b709c6 0x960128577010e) (w 0xbe415c828304c9 0x25dc08140c385ea 0x2020b9c59b0872 0x1eb40438081897a)) (q (w 0x26dc411417f804a 0x165a0c0c16903f6 0x5fc126417382e6 0x14740958ace8307) (w 0xac1ce81030452 0x1a40ef84d9028e 0x1eb403784f503ca 0x1e440438789073e))) (q (q (w 0x5fc3d1803d0306 0x2441ec4069804e 0x1fa048c17f0756 0x1ac404883ed13a6) (w 0x5403484e508f2 0x21c02e879d0f56 0x1ea43c781830f22 0x1224296871480bb)) (q (w 0x55c02d87551a06 0x90c38b864f0b56 0x373456080130f56 0x21c3c4839f002a) (w 0x1ea4013817f0f46 0x1e3c02e803d0c9e 0x34dc48582f880bb 0x1eac091820f1576)))) (q (q (q (w 0x1a60bf87a3004e 0x1ac418880bf00dd 0x21c01e866700d2 0x60c3c8817f0f46) (w 0x4c061406985de 0x1be327837118e6 0x48c034879d0322 0x1e8c01e802700ba)) (q (w 0x230a01ec78f02fe 0xb416d405d9516 0x34ca034c0f9028a 0x1e32027cb6b009e) (w 0xc4c16080151276 0x3dc042407f90d6 0xd0c3ba8004810b 0x233c002c1bb01ea))) (q (q (w 0x2fd436140919116 0xf6c26b40bf996a 0x17f448840c389ba 0x40e28c8ca681f3) (w 0x3832095cb9b0281 0x15dc44941418d5a 0x41e579810682ff 0x14602880570289)) (q (w 0x15e3b781950f59 0x140c31f84af092d 0x16bc164859d0a02 0x4dc06187ad17fa) (w 0x192c40683bf0776 0x30ba061c48f0d7a 0x14e40ac41379abe 0x5664e3813717be)))))) (q (q (q (q (q (w 0x17ec31089751665 0x616107870915fe 0x9a0c3c3e71161 0x15a0c5c6171b5e) (w 0x15e24786bd0186 0x52c18482910441 0x3012061c2c9025e 0x4be12b81e90546)) (q (w 0x13120a5c33d1bdd 0x1b520cac4c7087a 0x65e1518acb133a 0x2f720ccc3730429) (w 0x1a6c4888bcb116e 0x67e32785ab1382 0x1a8a042c0770109 0x10c34183590852))) (q (q (w 0x68632186590bea 0x22e418f880d0e45 0x2a2c5c88a58834f 0x21dc4588971055e) (w 0x95c1a188b3116a 0x34b4430891f0706 0x2b8c2fd83691166 0xc7c406857f0782)) (q (w 0x28240f788b08353 0x3444231889501fe 0x3fe18f815b0352 0xcd44308e231161) (w 0x3fc3f089430282 0x20340d381a91a22 0x3fe45c831f02b6 0x7400541a7804e)))) (q (q (q (w 0x83c4c8400b802e 0x7c01180248353 0x6ae2a185330032 0x2da20d6c3f7123d) (w 0x14d44f1859d0c0a 0x2c2ba8c2d0a8a 0x6ce3138a7a8363 0x64011801f010d)) (q (w 0x15d408686a50cbe 0x6401e40878c8e 0x303200cc023003e 0x15bc00c401f89ca) (w 0x7e077801f0af2 0x149a011c1a10031 0x13b45e340ef9bea 0xa642de81728343))) (q (q (w 0x1ab40d3417390de 0x28f405b41a79172 0x24604887ea838f 0x75609c821305f1) (w 0x766241856b0355 0x56c2fb81ab0d11 0xcbc64e41df8d62 0x77c303801904aa)) (q (w 0x270c49e815b0082 0x2c391886a8083 0x43451d80188017 0x28400c41df8d62) (w 0x78e302866483c3 0x8400b801d0049 0x15d435881d8804b 0x17ec59941d98c8e))))) (q (q (q (q (w 0x263c129801883cb 0x191c32c86ad02b6 0x15fc29d81ac83cf 0x56c0a083630032) (w 0x5dc0a141ad8d5a 0x2ca0bbc2ef10b2 0x56c0d540b388f2 0x7d40d8809083eb)) (q (w 0x6c62ba86b1185a 0x7d60a5811708a5 0x35743a887a704f5 0x16ac0fd8ba7154a) (w 0x2dc51e8ade83f3 0x1f740e181728413 0xb64125817082e7 0x28448e42138296))) (q (q (w 0x74406380c5011a 0x5a41e68cce842b 0xd2c25f421d8b56 0x62118c7e1044f) (w 0x942a28535015e 0x15d43588c2d09c6 0x4642408902804b 0x1fac07b8355094a)) (q (w 0x5c00e8182815f 0x5cc44f42338042 0x8ec2118b1882e7 0x8d64378ba1052e) (w 0x3ce16c80f30285 0x1c4a119c2331009 0x160c00c417782ee 0x91616182e48487)))) (q (q (q (w 0x26844ce80a90735 0x216422b84010eaa 0x2a622c81c905de 0x8e358856b0045) (w 0x91e1cd8dc9072d 0x4641e2891b0d49 0x34b460f878306d2 0xf140c2424b8c8e)) (q (w 0x191c26b84d50c6e 0x9360788bf4830b 0xbe4273836903c9 0x18dc40341e5841e) (w 0x15d447481e5078a 0x138c2ba81850232 0x4ec37c813e830b 0xee209dc239043e))) (q (q (w 0x4fe253818f0a2e 0x3c4243824d056e 0xee425340f18006 0x2e433e88c283cb) (w 0x37d40b882811332 0x69c19680fd0392 0x1c0ee83690d1e 0x1c8c45c40b9804e)) (q (w 0x8cc05c800f1146 0x273405cc007004e 0x257c0978212843f 0x8cc34788b30626) (w 0x2e401388b5068a 0x4be10f8861026a 0x87c09780071145 0x9c003844e825f))))))))) (q (q (q (q (q (q (q (q (w 0x212210fc0b90427 0x88423e81b5039a 0x81c11780770f86 0xdfc13c89730492) (w 0x1f8400388a302e2 0xe741a583490676 0x22d443082c1002a 0x8cc347812f043e)) (q (w 0x232a05cc0b9004e 0x19f4467412f8cfa 0x7241ef8176843f 0xdbc1b5802701fa) (w 0x3c1b480b9043e 0x45a0bbc4bd004e 0x40c4eb89e50846 0x40e1a282b304a2))) (q (q (w 0x275a10fc32919d5 0x2d3a110c5190de6 0x16ac5478b4711f2 0x9261078abb15f6) (w 0x5dc08184bd001d 0x9c05c836b06de 0x307c0f485268207 0xdac17788590566)) (q (w 0x83c115802d06de 0x21c410f41779a72 0x7a61b7836b0e1e 0x5dc0f48b471149) (w 0x34e4107822b005a 0x1a3c00388a71152 0x40e08180b9004e 0x32e15d80cb05ed)))) (q (q (q (w 0x1aac2fd8ab31165 0x45a0bbc64d0c32 0x7a633a86730a46 0x48410fcafb1165) (w 0xdbc1b582ef10b2 0x69c45887ef116a 0x48605c80270206 0x9c081821f1161)) (q (w 0x33427c421f8172 0x15a467c892f090a 0x1a3c090834b043e 0xdbc1b582ef10b2) (w 0x22d44ce877d0dea 0x16240bb88b10fde 0x40c0d388a30c8e 0x1c05c802706d2))) (q (q (w 0x5dc00988b0819b 0x1c45186470b12 0x40c06681a7004e 0x159a05cc3690172) (w 0x1fc18340cd840e 0x17ec465805d040e 0x1a9443586a70c72 0x1ac432389c30aea)) (q (w 0x217a02ec0b906d2 0x2e4003805d038e 0xe7451b867480bb 0x19c42848c2c80ff) (w 0x1c043cd85f10207 0x8ac117802d03fe 0xd1419d81710502 0x774013868f00fe))))) (q (q (q (q (w 0x105c326805d000e 0x1a9432f801908e6 0x43435885750c8e 0x2a7a016c0b906d2) (w 0xa045458121825a 0x77403f833b02e2 0xb42398667000e 0x193432f85fb0032)) (q (w 0x191c2ba86a50d4e 0x2e408686b10d1e 0x1fa016c05d06d2 0x4b4239864d0cc6) (w 0xda42be81df1ade 0x192405c86b1000e 0x1c02e802d10be 0x1760c288ca805b))) (q (q (w 0x40e20b81170205 0x1fc0818abb0241 0x197c00c805d08e6 0x1a9c35285fb0c9a) (w 0x1ac432389c30aea 0x2292081c027021a 0x31342fd82751576 0xdac1b781030243)) (q (w 0xb401386b106d2 0x2a6a016c0b9000e 0x40e35886470aea 0xb412b86b1126d) (w 0x2b7a0e3c2330172 0x95c08181c70242 0x2e400386b1005a 0xb6013823306d2)))) (q (q (q (w 0x218205ccd51034d 0x2e41a280150392 0x2e6016839b072a 0x21aa081c02d1aa1) (w 0x1ab445c4121870a 0x4f417c40ff81fe 0x22cc09ecd39041e 0x2e401680270736)) (q (w 0x356c67a40b98206 0x1ac45bb80870122 0x10409040878aea 0x8cc0438395066a) (w 0xe6a043c0b9005a 0x21c0058103802a 0xa941cd4087805a 0x21c05b8adf0cb2))) (q (q (w 0x2e43588007005a 0x1a9432f8018810f 0x15d432386b1021a 0xc443cb82e4834f) (w 0x142431c86610cca 0x181406e86a10366 0x69c0a8801908ce 0x5419a8a9919ea)) (q (w 0x1ac41cd8395036e 0x35642ba86470cce 0x37601680b9010e 0x356406e810315bd) (w 0x26ea043c02d010e 0xb4358839b036e 0x4f413a40b98172 0x21c01380b90736)))))) (q (q (q (q (q (w 0x338408b402d805a 0x2740c14087939e 0x7340538a191626 0xaf204ec47d11da) (w 0x1e4c110839102ce 0x2cbc38b86c10ed2 0x162404e40b98a32 0x1f0c14e82310466)) (q (w 0x21ac0f387d6813b 0x230c0d687e281bb 0xad41d98de08207 0x7bc157882d0c42) (w 0x1b0c584812e827b 0x7bc0558c1701e2 0x4f46ae8749154a 0x7740168027053e))) (q (q (w 0x3740818385000e 0x3fc007823311c2 0xaf2055c007004e 0x1fbc56587690392) (w 0x77428c80b9165e 0xa8c14f82a7000e 0xc8425082dc8173 0x22c41a2897103de)) (q (w 0x9c153809c81e3 0x2e443080f1005a 0x27601680270156 0x23845f385550e71) (w 0xe440fc40ab8466 0x262c00d829f027a 0x2dc05587df06c6 0x1c01682330d1e)))) (q (q (q (w 0x229c451844f004e 0x1c0ee809d15be 0x1624125401b804e 0x2746b988bc813b) (w 0x127c463409d804e 0x2ae2ec85db117e 0x1ab446588d11185 0x9c01680ab013a)) (q (w 0x1c013800f013b 0x22a403188a48157 0x6c07f80ab114e 0x21a031c007004e) (w 0x21e30e86230572 0xe2c0f4858902ed 0xa8c323836906d6 0xae467c80868157))) (q (q (w 0x6a40dc82f3087e 0x22d417788590156 0x21e1518b97041e 0x2e5c04387ef0491) (w 0x84c45a88b31146 0xb4347800700c6 0x1c4a00dc0270036 0x6c400d4063932e)) (q (w 0x8cc39c88c2810f 0x6c2ba8863010e 0x372043c007114a 0x1faa005c00b1472) (w 0xcd41a18041004a 0x2ba020c29f027a 0x942718c2d0a12 0x8cc00580410e72))))) (q (q (q (q (w 0x21c01680270d62 0x6c104801b0aea 0x76404e86428017 0x174005801b0466) (w 0x106013801b0016 0x9240c583b317d9 0x58c4c5847f04ea 0xa9c14f80411152)) (q (w 0x1c016829d0d1e 0x2c013801b0d62 0x14240f180188017 0x31d411387ae8083) (w 0x1ac4012847909c6 0xb401382a70016 0x33d402040258036 0x2c358829d1926))) (q (q (w 0x58c1b281d308fe 0xb401382a7004a 0x89c116857d0036 0x192400d80250016) (w 0x85403d81828083 0xd940eb857d0262 0x89c472822d03a6 0x2c14e804115be)) (q (w 0xa9c012816308fe 0x2e013801b005a 0xb2406c8b130889 0x4d45b88915039a) (w 0xfd414e87bf08fa 0x8cc1a283131356 0x72401386d1113e 0x1b440b980810016)))) (q (q (q (w 0x2c44a800b10ba 0x6e005868f16da 0x2ddc2fd83690351 0xd1435c40259506) (w 0x3c016c36f06d6 0x106013800b1136 0x227c02085e1001d 0x9c25e800b004a)) (q (w 0x6c005868f16da 0x6e0058899112a 0x76c04b829f02f9 0x226c1a280258392) (w 0x1b4444f889310de 0x2c013801b112a 0x1760fd88968083 0x2c4c040c07b0079))) (q (q (w 0x73423e81310396 0xe743df8087853a 0x1740b8833b07ea 0x1a3c0208009012e) (w 0x227c44c889b0466 0x225442e86d102e6 0xe6a02ec00b004e 0x1efc0208009010e)) (q (w 0x1b440b9805d11aa 0x217401388950466 0xb440d040418016 0x7bc3fb877b046a) (w 0x132c44b8a5f0b56 0x165c2cc841b0a12 0x2c44f86ad004e 0x1f740a0824280bb))))))) (q (q (q (q (q (q (w 0x8cc6b5805d0386 0x227c35685550c92 0x221c1af405d8016 0x27fc02e86070012) (w 0x8cc44f86ad070a 0x1554324800b1132 0x166405d84d080bb 0x6420b81c9068a)) (q (w 0xd141fa85830b16 0x155444c886f1136 0x224c42e804100ba 0x6c0058027112a) (w 0x1b1c7108b50810f 0x10046cc852d07c2 0x166420d850d0996 0x17404380090b2e))) (q (q (w 0x226c42e80410aaa 0x224c44c889510de 0x26013801b0016 0x226c01388d1112d) (w 0x58400c40418016 0x2bb416183330086 0x190c14583591542 0x1ab4530804111de)) (q (w 0x2444c82330cb2 0x8e447840418016 0x65c6974043841e 0x17402186c280bb) (w 0x337c437889b012e 0x2c01388ab041e 0x2264020889f0392 0x6c44988950012)))) (q (q (q (w 0x155461c40418016 0x224c004820f0082 0x2c01388990036 0x6e0f781748013) (w 0x240058a3d113d 0x1fc5a9896c8083 0x77c33a84730a12 0x15f46b783850c9a)) (q (w 0x243588041068a 0x1060058649004e 0x1924011856f0e71 0x19d442187be8047) (w 0x4b43ee85bd0cfe 0x35bc1c2864d03be 0x227c32480270d62 0x8cc00480410046))) (q (q (w 0x2174004857d0016 0x61400440238016 0xbe2020c0270046 0x224c09184e7024e) (w 0x1ac4005820f0082 0x226401180270012 0x3bc61440098016 0x2e0e482b3161a)) (q (w 0x704011c5370031 0x106323846302b6 0x2a021c34b01a1 0x7242678965066e) (w 0x5c00e803c8017 0x309c3f540178042 0x860e18042803b 0x56422289450b39))))) (q (q (q (q (w 0x5c4e384e1026e 0xb1427e85528087 0x11144a380431266 0x1dbc63b84d30b5e) (w 0x176247864709c2 0x14ba00ec01d1171 0xf9c3f1402d805a 0x464021801d0336)) (q (w 0x191c2708b6309a6 0x240208027091e 0x13840c3401d802e 0x24020801d1172) (w 0x17200ec017004e 0x22021c0170c8a 0x10a020c0170082 0xec0208009003a))) (q (q (w 0x45200ec5890012 0x312020cac10126 0x10e0e68cab03c2 0x177c2ed8c7303b9) (w 0x28642c38d8c80bb 0x73409a846b0142 0x30c3ce407f802e 0x1546c940878c96)) (q (w 0x15670b83711182 0x2764f282af022d 0x321400c85af01bd 0x123c166811318c2) (w 0x2ae2c080188143 0x62057c4611165 0x15dc0e7812d0b4a 0x73c05940b98d66)))) (q (q (q (w 0x25243b280188177 0x282068c6b30bda 0x123c27087fb183a 0x62050c64b0c82) (w 0xf206cc54b0a72 0x287435e8bb9026e 0x376270848f0c96 0x138c26d826d0031)) (q (w 0x3be00b825481bf 0x102a078c0170f0d 0x5c2ce40ff802e 0x44e00b883a8207) (w 0xd8a08ac01716b1 0x5c1af4127802e 0x29e00b80a6825b 0x672097c0170369))) (q (q (w 0x5c0e54131802e 0x4de0ae8018802f 0xacc56b832d1719 0x4061078100827b) (w 0x1faa07fcc8701fd 0x1cf4458414181ba 0x56631484ba82a3 0x12720adc479068d)) (q (w 0x2e143394127824e 0x2f2a0aec64f12d2 0x7bc0fa416181c2 0xe2450e803c82c7) (w 0x5ce165859682cf 0x73458980810189 0x31663f80188103 0x21120bac815047d)))))) (q (q (q (q (q (w 0x29ac00c417782aa 0x53455786f082fb 0xdd4191855911fa 0xbbc42c86571122) (w 0x3b407a89830066 0x232a019c2b305b2 0x3943ef414d937a 0x46c02a41838fd6)) (q (w 0x52c031405598fa 0x172c01485cc80c7 0x7f407288d68053 0x15843cc411b897a) (w 0x52e2078237084a 0x229a05cc98f0171 0x21b20c2c8cd003a 0x22b20c3c85f003a))) (q (q (w 0x2220c5c8d7003a 0x22d2044c7a116aa 0x21820cbc5db12c6 0x67637f885900a6) (w 0x69e451801d1175 0x6a626f853f01a1 0x104a019c33d0065 0xdcc6a841ad8566)) (q (w 0x2afc00c415382a6 0xacc58685268363 0x22a400e88d28367 0x21cc00e888e836b) (w 0x70657e88b88373 0xd42023c04710d5 0x4ca0e3c34f051a 0x317a099c20f07fe)))) (q (q (q (w 0x8a0c4c3410312 0x2bc3f240238a92 0x1340a440af9196 0x188466d41cb8286) (w 0x1fb440588a083a7 0x72c03c41d9915e 0x229203cc1430292 0x22620efc8c5003a)) (q (w 0x1f920f0c14d0076 0x3f407a88991016 0x4543c641e381d2 0x24b40f68054822b) (w 0x12f4463818503c6 0x15601382ef10b2 0x2fc15b80d7027d 0x1b143a3804d0252))) (q (q (w 0x22040a181491132 0x2bc0e481310662 0x21fc43281e3000a 0x12f402a81dd004e) (w 0x53446584bd030a 0x15603b86c8809b 0x15740e4852d02f1 0x4c609887d680ef)) (q (w 0x28408c8c610045 0x13842478165184e 0x1d3410e40a18c96 0x145c4fb87290e1a) (w 0x77456e8ba71392 0x263c021413f8b56 0x53605281dc8087 0x6241cb83370365))))) (q (q (q (q (w 0x216402e837118fa 0x3f40ec417985de 0x5e40da800b01d2 0xbbc48784cf10b2) (w 0x5e600e84bd0392 0x30ac2d58ba70439 0x1e40948073056e 0x1b143a886fb0e0e)) (q (w 0x72c38b87130d9e 0xd46fa81430292 0x1af443140738392 0x13843748dc3007a) (w 0x6b203cc48f0262 0xbbc42c8341066e 0x6b2098c2b3161a 0xe5c4c1825906d6))) (q (q (w 0x7240058131073a 0xacc58682ef10b2 0x4c605288a88017 0x60c457854d024d) (w 0x2c02380e50c82 0x240fe4127800a 0x1f14097805e830b 0xe6c1b48309058e)) (q (w 0x50c0a481190452 0x192c0f781c91b22 0x4bc07e8896825f 0x7bc03c88630fc6) (w 0x724189800502ea 0x9c0268d4f029a 0x31740508078825f 0x353c09788591892)))) (q (q (q (w 0xc9203cc027009a 0x5340e4817503de 0x25443940a19a9e 0x9c02680790142) (w 0x39c35e808680f3 0x21e320848f09c2 0x2af415b818f03bd 0x228407e88eb0396)) (q (w 0x61c00287ed010e 0x12f400e8179036a 0x612043c1c91102 0x21e0438131024e) (w 0x1e404380950371 0x1e602680270626 0x3f4028804f151d 0x82c1b987f2809f))) (q (q (w 0x18641f740878bfe 0x17463981bf0d3e 0x17f41e640a186e2 0x1884014c029199e) (w 0xc000812900d2 0x1c1438b87510d8a 0x602e80350e1e 0x1445cd8c630ba1)) (q (w 0x188415b86c30007 0x1b0437c80011856 0x601a805d0e2e 0xc55e86cb0289) (w 0xb7431082b703e6 0x37d41a081c505b2 0x1d4401440018002 0xe38787050e2e)))))))) (q (q (q (q (q (w 0x1e12014c0bb0fb9 0x10f45e985650e9e 0x1a7c30c86550b96 0x1462ff83730d36) (w 0x129c242856511c5 0x1c5c01b85fd0efa 0x6244e5813d0142 0x3f4028805d06e2)) (q (w 0x57c0014037865a 0x402785ab006a 0x607e803700a2 0xe439803b10dd) (w 0xd604a8c1710ee 0x1f8407380c30079 0x1904247864b0d7a 0x2254430800509c2))) (q (q (w 0x1884038812a806f 0xd0c0dd8c45069a 0xec014405181ea 0x53402880371bc6) (w 0xa601a80871a9e 0x19a01bc07f0031 0x153c04689710762 0x1f843e1898f006e)) (q (w 0x1b4c100403790c2 0x12f4359887d0356 0xa407e8d91006e 0xd4043814d00a2) (w 0x205436140379a9e 0x7bc2d588f9009e 0xf7c38b8037009f 0xd401480fd065a)))) (q (q (q (w 0xa66a7814d010e 0x36d40834037864a 0x20545d084230ef6 0xdc0f789951612) (w 0xc9201bc087006a 0xcb41ef8717009e 0x534014803701fa 0x9c1898d4f010e)) (q (w 0xa60268079006a 0x7445d803b1141 0x167c23180b0806f 0x139445786af08f2) (w 0x61418f80e5095a 0x1de43e64037806e 0x1fb46c888bb0a8e 0x14013800903fa))) (q (q (w 0x126c07e8007036a 0x1e401a8029006e 0x140a0886a8053 0x134467888b0016) (w 0x1da01ac029113e 0x22b4013888b119e 0x1ca01ac029006a 0xa4467800b02a6)) (q (w 0x13401a800701fa 0x145c06b81e48017 0x1d1c05f86c303de 0x2e7c19881750396) (w 0x3f400581c911d6 0x233c445804d006a 0xe44083400b8052 0x252c296841702ea))))) (q (q (q (q (w 0x155428f81ef132a 0x73c02580311186 0x21ac048854102ce 0x139445680270266) (w 0x222c026889f0076 0xa400588b9119e 0x233c44580008063 0x328406f4001800e)) (q (w 0x1f2c23d8577026a 0x21ac3258d910122 0x2dc27180010202 0x22e4018849b01fa) (w 0x233c445804d0016 0x19401e40018052 0x1d2c06c80191b9e 0x1f2c08c8335039a))) (q (q (w 0xac464a814301e6 0x230a005c009143a 0x2a941bc82b5055e 0xb541154031919e) (w 0xc4105829f03b6 0x10c43618737048e 0x3664440800b01da 0x4840e480910626)) (q (w 0x21ac46b88cf1116 0x62c0268027140a 0x242005c0290002 0x2400588b902b6) (w 0x6014800111ae 0x1f7a005c5870155 0x2282014c7ed003a 0x37443940318012)))) (w 0x67402987d918ba 0xd637f819b0b1e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1015861),(1,123700830175299),(2,58278545891357),(3,712789),(4,2089172),(5,14967038156),(6,1777731),(7,53332085735465),(9,68727664844845),(10,12281348129),(11,77076695566629534834950196),(12,14631420108),(13,30528587057082366291255337),(14,2089175),(15,1153061707440627872),(16,68725986836509),(17,139103053717710),(18,309517049934625056153055698985),(19,40),(20,85770363387932),(21,2147663877),(22,563008231229005865),(23,3911146639523953696797),(24,14228111444),(25,4686035998005921243189),(26,4686035998007733174325),(28,7932955736241568137255),(29,15101255893),(30,9798992004),(31,954832948380205111),(32,172884214057987323003069829895270974160928),(33,76472491127422480460947592),(34,139649050722388),(35,117659959001142),(36,144295842390978568464424461939687890878493),(41,4686036002956273795125),(42,29139809837073),(43,67707815860250106464567348),(45,563017030543646797),(46,8523702358),(47,96767560523876),(48,1148541614534819985),(49,20771337532982007462438882750022877188),(53,32038821863774984626946052),(55,4686036000757518884886),(64,7674638254519052542094),(66,46731995881489),(67,69825900961833),(68,8032148676692188641883245681147970),(73,38388006936217795735076881),(74,8322211907),(75,68722496970784),(77,139103322169501),(78,2535571094356827459098052686889001),(81,15033663521),(82,8322375767),(83,8191322743263783526545),(84,262472608100423056806059016209),(86,563017030140936269),(87,68176566812700),(89,123709823836320),(90,69827377856572),(91,138552828133500),(92,1139534415548571805),(94,140754602909879),(95,14942277077604128309252),(96,8228184702363708260488),(98,9445746396616359346380),(100,15033565217),(101,30239120072723),(102,9408695262138332266535),(104,9335065933273747882199),(108,121510330744989),(109,123709488275613),(110,118211795673245),(111,1108009217821343894),(112,33551455035463848864268334),(113,4564074539116273034472543584854045),(114,16980287575),(119,12483674284),(120,103915527053364),(124,572013784303525958),(127,972895730904744068),(129,119861197504711),(130,86321663205428),(132,117107988783156),(133,86321663090740),(134,140202833731774),(135,8117540287063797243956),(136,990909030103818292),(137,1148515222295814196),(138,968374537145385126),(139,4021840609816753848364),(141,139646433460311),(146,3210111805282712813596),(150,1153060607593136180),(152,14362312811),(155,9224385462233481183389),(157,247607957162475754192420134933),(159,172880558255046026562739379157564955820052),(165,21104029971998594219280722237323550741),(167,262474118076966323544475885574),(168,968391030154756192),(170,69827377463343),(171,572025879065714767),(172,1130524467246309524),(173,140202833780893),(174,21104029996758301810114578388970078236),(176,2576175535504660282335779562733614),(177,309507981367479808267179565076),(180,56631627087879),(181,1153060607929049172),(183,3911007015290383106070),(184,38085074311363111413989420),(185,20605184110272963805990943480818696220),(187,21104029996749233759523193965762478086),(189,123709353992340),(190,9445746395516713402528),(191,1013432525932642388),(192,309516143387856815767108599812),(193,963887428715642908),(195,100064014549046),(197,138546921832534),(198,123709487718493),(200,572013783363805225),(201,14942159959821339664390),(202,47834259382294),(203,1008876143908839511),(204,69827377815599),(206,8264961069981437968437),(207,21104029996760417836154294109888528428),(208,53882311630898),(209,4161118240),(210,20771337580031890126993015319470374932),(211,123153758814294),(212,1139534415682789589),(213,1139534415615680718),(215,139652204838999),(216,9335065932174101938336),(218,8456593494),(224,123153624596567),(227,68723033874452),(229,2147647495),(233,454900949316952085),(234,17614360242809067680224902387725508629),(235,1013406683718885509),(237,6510051376),(238,7181353014),(239,8456536150),(240,123703380459604),(250,37782621554074615445553172),(251,486444291670253573),(253,56631627210784),(254,139652339761278),(256,1139534415682830551),(257,11544076420),(258,572015433302335517),(262,32038969464750270773895174),(264,9335065928875231330390),(267,122106193817089299616407615),(268,274853519207667371243443904518),(269,123159530176599),(273,563009333827641385),(275,8389304349),(278,117661972529180),(285,7315234848),(286,22542136016901),(288,32039928803547739469381652),(290,9002857887516893413428),(305,4095636603756207259692),(309,314474552821442126820361445408),(311,9002997515050206601364),(314,14363033702),(322,118479379365664877389135918),(323,56629546836000),(330,26391030702085),(336,67103352950395507508174889),(352,12282388532),(353,12550823988),(354,12013690932),(359,24741763350557),(361,139103322153165),(371,9002857885867223187508),(372,9002839868169239298100),(373,9002857882567748780084),(382,8302021240249244057760),(396,7181320242),(400,4612140932571314167849),(402,16980295780),(403,11953954086056383250441),(408,14905541226987667136544),(427,103916399468596),(432,139100905775156),(452,123709353599109),(457,4095641094161963606038),(460,117108525670452),(484,463924642990972935),(487,1468229558850871302),(488,6612337908430164117279736797970438),(490,38387305919393554151768086),(496,15089828501748629897236),(499,7969952775289411379241),(500,314468808947924322346483367973),(506,53330340814865),(510,572024229395554336),(511,7181492262),(512,15053020595190753755202),(516,1842020080779714564),(518,17614360282423148789742580150055354372),(525,53332622811168),(531,55528357437445),(537,3390080791251400998552736499807782449195302917),(547,990910679572701236),(582,14351972260597132320786),(584,117112150016204),(601,990910679573102740),(613,56630687965263),(618,999917878962077846),(620,53332421566486),(631,21103644583925042368377804664550244356),(633,14757823148216879308818),(639,963856087936049173),(647,314468810091766577251376955421),(662,6308945939),(688,8214690355266556165292224770646037),(710,1103503968993730758),(713,1139532208471277596),(726,30239321489415),(727,227),(728,68723436593188),(729,382836208453361669),(730,4501460462632102674469),(737,1703885830509474444964259659137030),(743,68723436609568),(745,571990141984759834),(746,76473634987712128990503090),(747,311992928758686608703602655273),(750,8052379075887457752606388582162453),(752,68725986803765),(758,1139534415682797773),(768,1648378493358686254),(778,14610298722576975192108),(781,572010484829118496),(801,16980549684),(802,16443416628),(817,963856090553565245),(822,4095636594410358423596),(823,4686036000755170132021),(831,68722228437009),(840,1148518522240155798),(861,1769950938648330244),(864,1751958533056086060),(865,1823994134176776196),(867,1842008532686258180),(873,123710024220758),(876,3318029),(877,119989097627480888594112530),(878,3318031),(879,3350799),(885,38388006936220543708807228),(886,68727664525357),(891,3350811),(895,8389484597),(897,50583239319571),(903,1769972931565568044),(904,14646976032994075500562),(905,1783483730447679532),(907,1819512527466643500),(908,1842030525603495980),(915,3911007011441152860182),(917,14794766178158820032578),(927,9002857885867223064628),(929,1153045214564884685),(930,207993875794555024665588318212),(933,9408771827179080302737),(935,3252551),(936,3318087),(938,14942340130748496445506),(940,14610298737421724516418),(941,15052948535398095282194),(943,119860593524836),(946,9445746396616225120463),(948,3318097),(949,1819524075560099884),(951,118211795263540),(952,999917878962077843),(959,98530332310453589293457414),(960,1148541614937571541),(1002,68725651185684),(1015,68726255427661),(1021,1139531666433941652),(1037,30239724142614),(1038,22542136090629),(1039,68726255394893),(1056,68723033874464),(1068,1491011),(1076,9002839868169843277876),(1082,2048766033420227578026672261546020),(1086,1153045214095073300),(1092,122406949266705198939684868),(1096,69825297080375),(1130,53330475032593),(1132,1153045214363517085),(1133,69827377741886),(1142,118208037281844),(1144,47832447057940),(1146,69826370789398),(1148,454917444138770437),(1151,2576128489248662461534013315137540),(1161,262472306053458114634320543810),(1169,262463237633850772946902228998),(1174,30240126828564),(1175,262470492037476332793191841836),(1178,954831847660724277),(1180,1153060607525888052),(1183,563003834994483255),(1185,1153060606586618013),(1192,69825498669118),(1195,76168451630363331237691444),(1196,30239321391111),(1197,572025875844210733),(1202,32989040254996),(1203,972894631258988692),(1204,69827377725500),(1205,69822679760934),(1213,90712930852902),(1216,47831507435527),(1221,14363033700),(1222,69822679744544),(1231,54431530385428),(1232,15089819494550314680328),(1235,779210707002597512),(1236,29140413915141),(1238,88515182559248),(1241,14942159967518256578564),(1243,1787965337157812228),(1247,53329065590801),(1253,46732935602212),(1257,1153061707440652433),(1258,2150173131189781296628164591108116),(1274,1010196854899879905402200621122),(1275,123314344747336099095494722),(1280,53803323994527483543601180),(1285,68727664902197),(1294,117110270566547),(1303,4026867729),(1305,69827377741879),(1311,1823994134915096582),(1313,8389001245),(1316,91880170278820815613009925),(1317,819740899793092629),(1319,936844940499099784),(1325,752682354924100121503320932357),(1334,9445746394417134698656),(1336,9445746394416664912029),(1339,32038969469258819210313750),(1349,60480052568102),(1351,56631627399206),(1353,68725986951197),(1354,999917878962077875),(1355,69827377872958),(1358,3726679202636424126496),(1363,262473817100029646078455365636),(1366,91812442480676),(1367,1787965339640979460),(1371,1270064574820999191),(1374,25994340335139282386731012),(1376,69827377455136),(1385,549493036112060435),(1387,4161200147),(1390,572010485097603104),(1391,117661972742198),(1394,391851654649405462),(1397,572024229395554366),(1399,307041168527758110209454997532),(1400,207993875794555023565875363844),(1401,55528558764037),(1413,69822679752751),(1417,7674638256169058181253),(1421,69825498677335),(1422,122060287959175),(1424,16912310332),(1431,8389361723),(1432,68725651234845),(1443,463926289976598566),(1445,122408425186410819356295234),(1448,32039854998555396720312336),(1450,119688342092277903713206338),(1454,5839044627),(1468,13503584172140067668006),(1469,262462330902642123870004674578),(1470,68725987065885),(1479,33539064520742),(1482,68723637747741),(1487,46731995906053),(1491,463924644199129120),(1494,1008906931979452512),(1501,4575283464424686755886),(1505,8302034751047588905117),(1509,69827377872990),(1512,8523595835),(1515,69825632911422),(1521,55531511914501),(1530,50583239294995),(1541,563003285842878496),(1548,1946337300),(1549,69827377520690),(1556,6509740052),(1560,1008892084881104917),(1565,69825498636355),(1566,441397847553171511),(1567,67074706038837),(1568,1144000075715485717),(1571,2751643665),(1576,69826370822199),(1582,14227628085),(1586,123153825849411),(1593,69827176546359),(1597,69822679760918),(1602,139102651064525),(1603,118761685901447),(1605,4161241117),(1606,8389115933),(1607,15101255815),(1610,53329065574417),(1611,262470492295739762522475110406),(1613,1013430876934627488),(1616,8302034751047790600349),(1623,4496728105),(1626,1824004582758588422),(1628,7932955736241568268438),(1643,423386197889835030),(1647,47832447107091),(1648,563017029335531597),(1663,69826371084375),(1665,2576128491667288936085707345477676),(1679,68725181423645),(1680,262474421489161483201370275844),(1683,32040297760945562395926534),(1695,572025877991931983),(1704,6510067760),(1705,47833453936695),(1724,1004372540053184550),(1728,30239724216352),(1729,14905446623357140467741),(1736,2751627281),(1740,47831507533831),(1752,14610298718178458845228),(1755,47830903455763),(1766,69822142816288),(1779,1819512527667970077),(1792,122406949266710146943524885),(1794,69825498636343),(1802,69825095983126),(1803,571987392802971689)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2746011 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x163c61d819700a5 0x12e28e89f4806f 0x1362ad84cb0b31 0x326c0ac8491026d) (w 0x73c2a084e502f6 0x19bc2b08216809f 0x1bfc02787d90fc6 0x25a405a84250c9e)) (q (w 0x682028c0e9068a 0x1f8c0ae85ab03a6 0x12cc1d8804f0fb2 0x142437f834509ca) (w 0x14c43c0406581d2 0x13c27f40678032 0x37a034c0e90076 0x73c09a80739786))) (q (q (w 0x5fc42e84e30c96 0x1de01f87dd1126 0x1ce09a864b00e5 0x139401d83e71149) (w 0x1203cc0270002 0x259468f81dd0006 0x58a001c34501ea 0x148c0e382dd02aa)) (q (w 0x1fe1a280fd0faa 0xfa2001c00300ee 0x9a031c063044a 0xe03c80010006) (w 0x16cc70b80631395 0x1f8203cc0fd038e 0x21dc451800501ba 0x174016819d006a)))) (q (q (q (w 0x30fc031892c806b 0x26a44ad8e170c9e 0x1fc44a40638566 0x31740ee8053006a) (w 0xc0008027006a 0x22d403c889480a7 0x1774031407998ba 0x1e401989350e26)) (q (w 0x14c62e8e1712b6 0x40018027006a 0xce1a281768007 0x19201ac1c703e9) (w 0x109401a805102ae 0x25a45058155000a 0x163c32783e7068a 0x1bfc65784e5000e))) (q (q (w 0x26040e38032806b 0x385469f815c8067 0xcc404e81390c46 0xcc2b0814b00a3) (w 0x282c0aa8005084a 0x163c327834512d2 0xd4003889b18ba 0x10942b08050800b)) (q (w 0x25a450581550296 0xd607a864f068a 0x401380050005 0xce0cb8032800b) (w 0xcc07e80370069 0xc0028c65032e 0x62001c0270002 0x2f41c28743021a))))) (q (q (q (q (w 0x1f02002c6b10afa 0xec27288af00c2 0x6343ea403388f2 0xcc00481fd0f9a) (w 0x1a401840359b22 0x401a800301fa 0x175a01ac003004e 0x17840ed802d1082)) (q (w 0x7bc2d883450392 0xd40d381b503be 0xb600180270002 0x1c01884e507cd) (w 0x1f8c02a87c4806b 0x2314358815b13a6 0x1c018803509ca 0xc84212801a806b))) (q (q (w 0xd4000401b8446 0xd6001802d004e 0x9200dc3450035 0x6c1a288b110f6) (w 0xd401680270002 0x600086ff0936 0xb40008009035d 0x1dc401e40018006)) (q (w 0xefc0818587190e 0x1fec25b85370046 0xe320848f09c2 0x6e09a864b01bd) (w 0xe2001cc850005 0x48c1ea402386d2 0x1046a840258392 0xdc40e486ed15d6)))) (q (q (q (w 0xb632782ef10b2 0x337c5ae81950efd 0x21643a789b70916 0x170a01ac12305de) (w 0x8ec08b40378002 0xec02b40398a52 0x362020c00109c2 0x123c08788ed01fe)) (q (w 0x150408740518002 0x35e415040538002 0x268202ac371041e 0x27dc4db871f1492) (w 0x22441fe8b551696 0x146428b8aef0636 0xaa202bc00104b6 0x9040548cb50e3e))) (q (q (w 0x15c2cb859b0abe 0xbc585825b023e 0x2b740b7839715ae 0x7241b8805d131a) (w 0x40e68016805f 0x41ab8244802f 0x1ec03e803c80af 0x18e00082e880c3)) (q (w 0xbaa032c00105cd 0x41cc40698002 0x1ee000810880f3 0x190a03ec0010589) (w 0x4322407f8002 0x24600082c0811b 0xd8204ec0010585 0x407840a18002)))))) (q (q (q (q (q (w 0x2ae00088688153 0x1c42058c00111d9 0x45bd40bb8002 0x30e0008aee817b) (w 0x1d1206bc00115e1 0x400740d98002 0x376000873e801f 0x44a073c0010edd)) (q (w 0x449c40e98002 0x3c6000895681db 0x111a079c0010259 0x408840f58002) (w 0x3fe000810481fb 0x52080c0010215 0x409d40158002 0xcec1a482628003))) (q (q (w 0x41637588db152e 0x188c15c80010349 0x1a72000c2f305f2 0xf2083c65509d6) (w 0x66400041018202 0x193c37685db041e 0xdc454b8a330886 0x4e467089d48003)) (q (w 0x4264b582f90c46 0x148c288891302c1 0x73c46c817c8217 0x1bdc55b8c7a821f) (w 0x100415c833b0ba6 0x244574111925e 0x22c03080c68227 0x31e538810e8117)))) (q (q (q (w 0x11f405880610085 0x138458e803c8087 0x1384028410f81ce 0x8143f5405181ce) (w 0x39e007805d005a 0x321403d800b021d 0x14407380038006 0x1c6c1068a5a8017)) (q (w 0x1c4c360811f155e 0x17412d833914ee 0xdc44c683971616 0x1f5c010886a80f7) (w 0x2c42c80510006 0x1b1c219872a8017 0x1d6c279871b0dbe 0x39e0e4800f091a))) (q (q (w 0x39c61e85ab1131 0x30c32b889107fa 0x2c2c4a8811f04b6 0x1ec0b7839715ae) (w 0x21741b8803f1aa2 0x216400588971136 0x862005c1c9001e 0xff40738c3d0b56)) (q (w 0x195c5c78c511122 0x254408f825b0186 0x5bc1cb8ad71616 0xdc40168d5100f6) (w 0x2c42f88a51152 0x2e42c800f0392 0xe44a80031171 0xc1a580510fc1))))) (q (q (q (q (w 0xe1b88895072e 0x228c00180510145 0xe0058861112a 0x9a005c0dd0405) (w 0x104451402d801e 0xe001802d112a 0x325a020c5171539 0x16ac0b4813f174e)) (q (w 0x21940208add001e 0x3c01788630392 0x1f82017c05d10b2 0x360c3e188b90086) (w 0x1b0c14e82a704d6 0x2e7c4c681a30b5a 0x2c02b404186e2 0x4e4035400b813a))) (q (q (w 0x1fbc22189d501f6 0x193c5198013152e 0x2a4005807f1172 0x11f44d38a4f01de) (w 0x28c06480b100c2 0x9c1888041036e 0xdc456b88b110b2 0xc02e802f10c2)) (q (w 0x7ac55681148017 0xbe04882570546 0xe743e1829d0085 0x5445c80c3145e) (w 0x16d4253404182ca 0x26dc0a1848701aa 0x8bc1158071196a 0x17a423e861680a3)))) (q (q (q (w 0xa9c1c587c3016a 0x32e41038051053a 0x2f2c35a83690bf6 0x104333864f11b6) (w 0x4d401787170e26 0x21dc458809117a2 0x1a3c00a8dcd173e 0xa9c02187c280af)) (q (w 0x1041b6839b053a 0x10600a8dcd1172 0x11f40e6808b014d 0x2c414e82a70f86) (w 0xe6c01180508087 0x2b0438b87130086 0x4d401780410c9e 0x77404880570aaa))) (q (q (w 0x2e7c43b88b105de 0xb400a80271b9a 0x16ea011c0030016 0x2eec114838b17ae) (w 0x117c1e8402f97a2 0x81c02886931516 0xbc1cd83691972 0x14943aa808302da)) (q (w 0x2fc06980990a26 0x1b6436e87510ed2 0x2f4438b8713157a 0x2e7c17781dd0122) (w 0x364411382cf1b9a 0x50c08c81cb0292 0x3e4459402f802a 0x2fd429289d5087a))))))) (q (q (q (q (q (q (w 0x50c0e5802f157a 0x2e7c01187e11862 0xb44588877004e 0x2c17781dd002a) (w 0xb445140038006 0x3fc08040038006 0xed44cf88f88017 0x216405280248047)) (q (w 0x14345a8402585de 0xff458d85990126 0x7240568c65032e 0xb632780030aba) (w 0x130c2e48b470179 0x12244a88cff0342 0x1d62017c5ab0aba 0x106c00381730db6))) (q (q (w 0x109c4db40418392 0x33fc01780890cda 0x106c020802f8caa 0x14b45e8861b1636) (w 0x233c4458dcd1b32 0x1060e4855d1186 0xc02080e50005 0x10601380031c0a)) (q (w 0x5ca021c1c30a1d 0x373430d841b005e 0x7246cc852d1636 0x21bc5e88043004a) (w 0x1c020898b1136 0xc013855d097a 0x2ac1014025805a 0xbe19288c2805b)))) (q (q (q (w 0x10601281c10005 0x23d4572839300dd 0x22c4021c12306e2 0x21d2028c003004a) (w 0x7c457986250912 0x50a02bc6c30176 0x15c08e848b15a6 0x366443b85ab02ae)) (q (w 0x4c6e687130e2e 0x2b0445a88b10c9e 0xc0128861002a 0x2d740ca83ce80bb) (w 0x1ae6cc811d0916 0x1b0c037c0370479 0x1740a7806b0db6 0x366438b87130ea2))) (q (q (w 0x5456080271b9a 0x22c4009805110c2 0x193c24d88b510ee 0x10600180250082) (w 0x48c2d6802b0069 0xc020821a806b 0x2e43f14003804a 0x360a012c58f0b26)) (q (w 0x72c0a4807b0326 0x225c01280f70376 0x21ec56b86d30352 0x22940018371117e) (w 0x218c2c78150804b 0x2844a1875e8083 0x163c2c987e30eca 0x1b4c06840518d66))))) (q (q (q (q (w 0x14407b887d0356 0x229400186b309c6 0x24403f85af0baa 0xc02088970c96) (w 0x230c452802510c6 0x9425e802e804b 0x10601d8002804b 0x9443d8001004d)) (q (w 0x64528041112e 0x2c2c14181090735 0x110c1b880030b1e 0x1063278c731466) (w 0x1040858b2f0cd9 0x22fc43d80010b1e 0x28cc22183710dda 0x94327800318e6))) (q (q (w 0x36c64687e28003 0x22941b88001112e 0x6a000c0250006 0x89c36987e31942) (w 0xec2718479112e 0x443188a50006 0xae43364001804a 0x31ec2b182830b92)) (q (w 0x354c63986ed05f2 0x193c1b881231466 0x13a028c0250002 0xe405a404f80f2) (w 0x54560834b12d2 0x554012805110c6 0x1f8a012c0250696 0x1c44b8025009e)))) (q (q (q (w 0x1f1a000c0010006 0x2bc536808503a2 0x1540f088cb0d66 0x163c01384e308f2) (w 0x2abc6d840258006 0x23e44b582f9168e 0xdc42d5820f010e 0x60201cc2ef10b2)) (q (w 0x16ac07d893f03aa 0x4144ea8485020e 0x323402087ef0222 0x236c22180030b1e) (w 0xbbc42c8a970bb6 0x456b864f0dda 0xec01f404186e2 0x9601280030082))) (q (q (w 0x227c0bf85ed0035 0xc271803b10ba 0x2a9c0c687ca807f 0x3dc042816901f2) (w 0x32841e287eb1196 0x4d400d8b9f09aa 0x138c43580150aee 0x6c52540518006)) (q (w 0x17b40d5854710fa 0x15dc35984e30402 0x11e401f802700a2 0x9400081dd0006) (w 0x1dc1a580e2807f 0x192028c0030076 0x40c19a858d152a 0x2cc284853512d2)))))) (q (q (q (q (q (w 0x323c0e7800b1942 0x138c18887d70aee 0x2fa005c00308f2 0x1fbc0b4819f0a22) (w 0x32843f287d900ab 0x2e7c38b85770036 0x2c00a8ac11b9a 0x138c23c8051044e)) (q (w 0x193c00981dd0006 0xfc0128001004e 0x6e0e781b08017 0x224c013803904e9) (w 0x400188ad0422 0x96177800b1152 0x13c3ef86631915 0xdc400180411126))) (q (q (w 0x6a012c00b004a 0x151c05080ed1286 0xe6001801b8d66 0x14fc16984e50189) (w 0xfe359889302d6 0x1c0c527850901e5 0x1f0455e806d03a2 0x8c0a181490396)) (q (w 0x1f7c01f80f7010a 0x5443980270072 0x11e445686b310be 0x2c01280010006) (w 0x2e7c02a88a68073 0xc439804f1126 0x4c0138dcd0e2e 0x456088a90c9e)))) (q (q (q (w 0x9442f80150072 0x67c453403f8016 0x198c4b485290a2a 0x2b04009803f0fbe) (w 0x5445488730002 0xe4327802510be 0x138c039400b8016 0x2a012c1cf0aee)) (q (w 0xa01cc0010086 0x2ec312403f809e 0x340c38984890a5a 0x1063f387d9125e) (w 0xce41068db70819 0xe6c0278183103a 0x29425e83970346 0x10e00a8d99012a))) (q (q (w 0xb3c40e88890ed5 0xc021804f0306 0x366404a80a5097a 0x2c00080151b9a) (w 0x1d4403586c28087 0x60c40e88ff1bce 0x29425e8043007e 0x546e68d99012a)) (q (w 0x207427740438016 0x10c05b801b045a 0xc00a8d991b9a 0x2c04a80a5097a) (w 0x17bc0fb86ba8037 0x384300866d0f3e 0x16414186210572 0x31ec70a82f9087a))))) (q (q (q (q (w 0x2b5c6a988f519ae 0x11c091819106e2 0x425e80950036 0x14b402b401b8016) (w 0x16ac02d81571a06 0x1c4c005864f0002 0x2f460d40438e2e 0x207459088ff0022)) (q (w 0x3664333834b191a 0x13c02040119b9a 0xc2d5805b02ae 0x106005864f0002) (w 0x1d4c035806f136d 0x366438c8713029e 0x13c3f387d900a3 0x373456080110082))) (q (q (w 0x4c0018007002a 0xe400580010c9e 0x460dd80108007 0x44001803f0fad) (w 0x432780130072 0x10c02840038016 0x546cc8dcd1582 0xc44d886f15be)) (q (w 0x193c00980390022 0x9c00384bd0036 0x18a000c00b0002 0x45bc4003805a) (w 0xf2400082848017 0x2cbc38b870f017e 0xa008c5ab17c6 0x5c589806100fa)))) (q (q (q (w 0x4e074847d039a 0x5c4034828112f5 0x23541fa8317066a 0x6e0008027054e) (w 0x5e23e8061002d 0xe24188863d0005 0x1394046807900a6 0xd404b87128007)) (q (w 0x48c0e485cf1036 0x235c016c027001e 0x400788d301ca 0x11f40404039804e) (w 0x2a43e6809f0556 0x287403c80690036 0x840e480970fda 0x23400780e511ae))) (q (q (w 0x21b4048888f11a6 0x11401c80270002 0x234c39340398002 0x1fb40008027111e) (w 0x22bc43681230006 0xe445d80010076 0x23c077403f8002 0x18400c80c1149e)) (q (w 0x142407a8c9b0b42 0x74418a8b3105fa 0x9f43e6829d02e2 0x1fb45ca867f1486) (w 0x46c00a8097009e 0x22bc23c84e511a6 0x9c00082ef0076 0x401c88bb007e)))))))) (q (q (q (q (q (q (w 0x83c01688ca8073 0xaec24580cb0632 0x30a46cc802b01ae 0x9c00781230392) (w 0x3c0728859005b 0x36201fc02702ca 0x32544df82a7052a 0x4c3dc4041804e)) (q (w 0xc440e48d990082 0x2340b28079007e 0xfe013800f10b2 0x28fc01088cf1b05) (w 0x724614802d1b32 0x2164013800f0246 0xb6013800f01ca 0x207c21c85570091))) (q (q (w 0x1f5c0de8a9316fa 0xb44338863008e 0x7442c800f007e 0x9a016c0270072) (w 0x4c3e1403f988e 0x228c0918311007e 0x23403c8861003a 0x360c7008c188027)) (q (w 0x1f8401381230146 0x218445a88a30026 0xe400e8859005a 0x10400b87ca8027) (w 0x5940e48d99143a 0xb6013800f01ca 0x1b0c26082870e2d 0x12c03a8597165e)))) (q (q (q (w 0x13401b83e10292 0x72404b8d9907fe 0xde013800f023a 0xdc02080170f8d) (w 0x46450e8691040e 0x3c0e48d990122 0x9c01c802d02ca 0x10e40f859a8083)) (q (w 0x194c38c892f0096 0x25c2d581fb0c4a 0x10a022c0270632 0xc640228d270a3a) (w 0x1f14074805e8087 0x33c5ae81950086 0x26fc01580d70916 0xb40208c0b0286))) (q (q (w 0x3c0e48d990072 0x1eea016c02702ca 0x641c289ad0e96 0x259c04b81190036) (w 0x3404a84c704de 0xb41d183a51106 0xe4046816500f2 0x724007809105de)) (q (w 0x7ec005400d804e 0x1e9c10388cb0017 0xbbc08c840901e2 0xbc00781c9103a) (w 0x660008027003a 0x9c0058225064d 0x1b1c3d287491196 0x50c0a380eb147e))))) (q (q (q (q (w 0x1fac017881d0032 0x7246cc8039003a 0x4c006800f01ca 0xdc3f2400b804e) (w 0xbbc08c8a01040e 0x4010800d0122 0x2d740ca80428033 0xac06b848b019e)) (q (w 0x1f8c00c814309b2 0x7246cc800b0042 0x9c009800d001e 0x290c2eb8b948017) (w 0x1f6404b85211662 0x340058883012a 0x3c00982ef0392 0x362005c0270002))) (q (q (w 0x3644153803f15e6 0x59450e80170f86 0x22c46cc88770072 0x2c0d38013002a) (w 0x2a3a006c001004e 0x3f46908bad019a 0x16ac31284810916 0x142428a85291166)) (q (w 0x5c4329831d1662 0x20745218369053e 0x25c00687e1172a 0x22d40d381c1002a) (w 0xbbc01c800b1162 0x9c00080130122 0xe7415380328017 0x8443ef818b0696)))) (q (q (q (w 0x3601380010076 0x4c43f5892311e1 0x4e013885910d6 0x4942e780350c29) (w 0x5601387d70fce 0x4342be874300cd 0x541a5839706d2 0x3946cc8013012e)) (q (w 0x7c0db800d0076 0xe401380030d62 0x2c01c80050016 0x9a001c0010062) (w 0x3c0d340059b02 0xa005c0270002 0x1c005400d8936 0x714002400b8006))) (q (q (w 0x83c5a380110f9a 0xf4466850903ae 0x31c30980b311ae 0x234c0e7809b0162) (w 0x323c27188c5111e 0x9c001800108f2 0x6ec4d98d82800b 0xa40118c1912b2)) (q (w 0x1c44788d31882 0x40018027118a 0x3c002800a801f 0x400381870226) (w 0x17b2002c00d0006 0x4640c580df0aee 0x31040148c19044e 0x1c271864b004a)))))) (q (w 0x2c00280030002 0x3400180070226 0x3400440018002 0x2) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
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
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h28 h32 h44 h58 h59 h64 h76 h79 h100 h116 h120 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u115 := (R u120 (R u116 (R u100 Z2679 100) 116) 120)
  have u114 := (R u120 (R u116 (R u100 Z2685 100) 116) 120)
  have u124 := (R u120 (R u116 (R u100 Z2690 100) 116) 120)
  have u84 := (R u120 (R u116 (R u100 Z2692 100) 116) 120)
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
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2746011 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3992,(R u1 Z3 1),(R u1 Z3 1)⟩,Z926,(R u37 (R Z1888 u5 5) 37),(R Z2829 u56 56)⟩,⟨⟨Z247,(R Z4090 u115 115),Z247,Z247⟩,(R u21 Z1140 21),Z2064,Z3204⟩,⟨Z479,Z1381,(R u101 Z2316 101),Z3496⟩,⟨Z718,(R u79 Z1596 79),(R u79 Z2421 79),Z3750⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4014,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z985 u84 84) u115 115),(R u37 Z1910 37),(R u57 Z2927 57)⟩,⟨⟨(R u79 Z335 79),Z4123,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u32 Z1190 32),Z2135,Z3258⟩,⟨(R u12 Z521 12),(R u21 Z1462 21),Z2345,Z3551⟩,⟨(R u79 Z766 79),(R u37 (R u1 Z1666 1) 37),Z2483,Z3821⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4034,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1057 21),(R u37 Z1971 37),(R u121 Z2978 121)⟩,⟨⟨Z402,(R Z4143 u114 114),Z402,Z402⟩,(R u121 Z1265 121),Z2188,Z3323⟩,⟨(R (R (R u12 Z586 12) u28 28) u140 140),(R u32 Z1511 32),Z2368,Z3633⟩,⟨Z792,Z1756,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3908⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4056,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1083 21),(R u100 Z2042 100),(R u121 Z3144 121)⟩,⟨(R u65 Z441 65),Z1328,(R u100 Z2251 100),Z3412⟩,⟨(R u79 Z660 79),Z1545,Z2394,Z3689⟩,⟨(R u85 (R u65 Z868 65) 85),(R u116 (R u100 Z1852 100) 116),(R u101 (R u85 Z2736 85) 101),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3998,(R u1 Z9 1),(R u1 Z9 1)⟩,Z941,(R u101 Z1892 101),Z2852⟩,⟨⟨Z286,Z4094,Z286,Z286⟩,(R u85 Z1156 85),(R u57 Z2076 57),Z3208⟩,⟨Z495,Z1390,Z2329,Z3503⟩,⟨Z722,(R Z1601 u96 96),(R u79 Z2427 79),Z3755⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4018 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1001,(R u101 Z1933 101),(R u121 Z2931 121)⟩,⟨⟨Z372,Z4127,Z372,Z372⟩,(R Z1205 u56 56),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3262⟩,⟨(R Z538 u15 15),(R u85 Z1481 85),Z2349,Z3559⟩,⟨(R u79 Z770 79),(R u101 (R u65 Z1692 65) 101),Z2487,Z3854⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4040,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1062 85),(R u101 Z1985 101),(R u121 Z3038 121)⟩,⟨⟨Z406,(R Z4149 u115 115),Z406,Z406⟩,(R u121 Z1277 121),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3328⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R u32 Z1515 32),Z2372,Z3641⟩,⟨(R u32 (R u12 Z796 12) 32),Z1784,Z2613,Z3913⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4060,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1104 85),Z2046,Z3166⟩,⟨Z459,Z1338,Z2276,Z3425⟩,⟨Z690,Z1553,(R Z2407 u15 15),Z3694⟩,⟨Z894,(R u116 (R u100 Z1861 100) 116),Z2753,Z3956⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4002 u114 114),(R u1 Z16 1),(R u1 Z16 1)⟩,Z946,(R u101 Z1898 101),(R u120 (R u116 Z2898 116) 120)⟩,⟨⟨Z291,Z4102,Z291,Z291⟩,(R u85 Z1166 85),(R u121 Z2096 121),Z3225⟩,⟨Z505,(R (R (R (R Z1445 u76 76) u84 84) u96 96) u124 124),Z2335,Z3519⟩,⟨(R u79 Z756 79),(R u32 Z1620 32),Z2437,Z3774⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4024 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1940 101),(R u121 Z2935 121)⟩,⟨⟨(R Z378 u136 136),(R Z4133 u114 114),(R Z378 u136 136),(R Z378 u136 136)⟩,Z1235,Z2164,(R u120 Z3298 120)⟩,⟨(R u79 Z555 79),(R u85 Z1488 85),Z2356,Z3602⟩,⟨(R u79 Z774 79),Z1712,Z2547,Z3898⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4044,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1069 85),(R u101 Z1998 101),(R u57 Z3111 57)⟩,⟨⟨(R u1 Z415 1),Z4159,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1294,Z2211,Z3359⟩,⟨(R (R Z644 u5 5) u15 15),Z1519,Z2377,Z3649⟩,⟨(R u79 Z812 79),(R Z1789 u36 36),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3942⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4082,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u85 Z1109 85),(R u100 Z2050 100),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z469,Z1358,(R u37 Z2285 37),Z3445⟩,⟨(R Z697 u142 142),(R u32 Z1560 32),(R u79 Z2412 79),Z3703⟩,⟨Z899,(R u37 Z1874 37),(R Z2776 u56 56),(R Z3982 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4006,(R u65 Z23 65),(R u65 Z23 65)⟩,Z959,(R u37 Z1906 37),(R u57 Z2923 57)⟩,⟨⟨(R (R Z321 u5 5) u15 15),(R Z4117 u115 115),(R (R Z321 u5 5) u15 15),(R (R Z321 u5 5) u15 15)⟩,(R u85 Z1170 85),(R u121 Z2109 121),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z512,(R u21 Z1452 21),Z2341,Z3525⟩,⟨(R u79 Z762 79),(R (R (R u32 Z1630 32) u64 64) u160 160),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3816⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4028 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1048 21),(R u37 Z1960 37),(R u121 Z2941 121)⟩,⟨⟨Z392,Z4139,Z392,Z392⟩,(R u57 Z1248 57),Z2168,Z3318⟩,⟨(R u12 Z566 12),(R u32 Z1503 32),Z2362,Z3610⟩,⟨(R u12 Z788 12),(R Z1735 u36 36),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3902⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4051,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1077 21),Z2026,(R u121 Z3132 121)⟩,⟨(R Z429 u137 137),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2220,Z3378⟩,⟨Z651,Z1533,Z2385,Z3665⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1817 u115 115),(R u37 (R u21 Z2710 21) 37),Z3947⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4086,(R Z164 u36 36),(R Z164 u36 36)⟩,Z1129,(R u120 (R u100 Z2054 100) 120),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u12 Z473 12),(R (R (R Z1366 u28 28) u59 59) u155 155),(R Z2299 u173 173),Z3488⟩,⟨Z707,(R Z1579 u15 15),Z2416,Z3745⟩,⟨Z903,(R u37 Z1879 37),(R u120 Z2795 120),Z3986⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3995,(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R Z932 u84 84) u114 114),(R u101 Z1889 101),(R Z2830 u56 56)⟩,⟨⟨(R Z270 u5 5),Z4091,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1142 21),(R u57 Z2067 57),Z3205⟩,⟨Z484,Z1385,(R u101 Z2317 101),Z3498⟩,⟨Z719,Z1597,(R u79 Z2424 79),Z3752⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4015,(R u65 Z32 65),(R u65 Z32 65)⟩,Z990,(R u37 Z1911 37),(R u57 Z2928 57)⟩,⟨⟨(R u79 Z346 79),Z4124,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u32 Z1193 32),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3259⟩,⟨(R u12 Z522 12),(R Z1470 u157 157),Z2346,Z3553⟩,⟨(R u79 Z767 79),(R u37 (R u1 Z1672 1) 37),Z2484,Z3823⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4036,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1972 37),(R u121 Z2979 121)⟩,⟨⟨Z403,(R Z4146 u114 114),Z403,Z403⟩,(R u121 Z1268 121),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3325⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R u32 Z1512 32),Z2369,Z3635⟩,⟨(R u32 Z793 32),(R Z1763 u114 114),Z2606,Z3909⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4057 u114 114),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1084 21),(R u120 (R u100 Z2043 100) 120),(R u121 Z3150 121)⟩,⟨(R u65 Z443 65),Z1335,(R u100 Z2254 100),Z3413⟩,⟨(R Z669 u69 69),Z1546,Z2399,Z3690⟩,⟨(R u85 (R u65 Z873 65) 85),(R u116 (R u100 Z1854 100) 116),(R u101 (R u85 Z2742 85) 101),(R Z3953 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3999,(R u1 Z10 1),(R u1 Z10 1)⟩,Z943,(R u101 Z1894 101),(R u120 (R u116 Z2890 116) 120)⟩,⟨⟨Z287,Z4099,Z287,Z287⟩,(R u85 Z1157 85),(R u57 Z2080 57),Z3209⟩,⟨Z502,Z1391,Z2330,Z3505⟩,⟨Z723,(R u32 Z1608 32),(R u79 Z2428 79),Z3756⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4020 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z1936 101),(R u121 Z2932 121)⟩,⟨⟨(R Z374 u136 136),Z4128,(R Z374 u136 136),(R Z374 u136 136)⟩,(R u120 Z1218 120),Z2148,Z3263⟩,⟨(R u79 Z550 79),(R u85 Z1482 85),Z2351,Z3560⟩,⟨(R u79 Z771 79),(R u101 (R u65 Z1698 65) 101),(R u57 Z2490 57),Z3866⟩⟩,⟨⟨⟨Z88,Z4041,Z88,Z88⟩,(R u85 Z1064 85),(R u101 Z1986 101),(R u121 Z3041 121)⟩,⟨⟨(R u1 Z408 1),(R Z4152 u115 115),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u121 Z1280 121),Z2198,Z3351⟩,⟨(R (R Z639 u5 5) u15 15),(R u32 Z1516 32),Z2373,Z3642⟩,⟨(R u32 Z797 32),Z1785,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3916⟩⟩,⟨⟨⟨Z139,Z4063,Z139,Z139⟩,(R u85 Z1105 85),(R u120 Z2047 120),Z3167⟩,⟨(R u12 Z460 12),Z1339,(R u37 Z2278 37),Z3427⟩,⟨Z691,(R u32 Z1554 32),(R Z2408 u15 15),Z3696⟩,⟨Z896,(R u116 (R u100 Z1864 100) 116),Z2770,Z3959⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4003 u115 115),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z954,(R u101 Z1901 101),(R u120 (R u116 Z2903 116) 120)⟩,⟨⟨Z293,Z4114,Z293,Z293⟩,(R u85 Z1167 85),(R u121 Z2100 121),Z3226⟩,⟨(R Z506 u76 76),(R (R (R (R Z1446 u76 76) u84 84) u96 96) u124 124),Z2336,Z3521⟩,⟨(R u79 Z757 79),(R (R u32 (R Z1627 u28 28) 32) u160 160),Z2439,Z3810⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4025 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1044 21),Z1957,(R u121 Z2937 121)⟩,⟨⟨(R Z379 u136 136),(R Z4134 u115 115),(R Z379 u136 136),(R Z379 u136 136)⟩,(R u57 Z1239 57),Z2165,(R u120 Z3304 120)⟩,⟨(R u79 Z556 79),Z1496,Z2358,Z3603⟩,⟨(R u79 Z775 79),Z1729,Z2548,Z3899⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4045,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u85 Z1073 85),Z2009,(R u57 Z3112 57)⟩,⟨⟨(R u1 Z417 1),Z4160,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1296,Z2217,Z3372⟩,⟨(R u79 Z645 79),Z1520,Z2379,Z3651⟩,⟨Z818,(R u100 Z1796 100),(R (R (R Z2619 u52 52) u59 59) u179 179),(R Z3943 u84 84)⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4083,(R u12 Z152 12),(R u12 Z152 12)⟩,(R u85 Z1110 85),(R u120 Z2051 120),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u12 Z470 12),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u37 Z2287 37),Z3446⟩,⟨Z702,(R u32 Z1562 32),Z2413,Z3706⟩,⟨Z900,(R u37 Z1875 37),(R Z2777 u56 56),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4007,(R u65 Z25 65),(R u65 Z25 65)⟩,Z962,(R u37 Z1907 37),(R u57 Z2924 57)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4118,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,Z1180,Z2117,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u12 Z515 12),(R u21 Z1456 21),Z2342,Z3545⟩,⟨(R u79 Z763 79),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3817⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4029 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1049 21),(R u37 Z1961 37),(R u121 Z2942 121)⟩,⟨⟨Z395,Z4140,Z395,Z395⟩,(R u57 Z1251 57),Z2169,Z3319⟩,⟨(R u12 Z567 12),(R u32 Z1504 32),Z2365,Z3611⟩,⟨(R u32 (R u12 Z789 12) 32),(R u100 Z1749 100),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3904⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4052,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1078 21),(R (R Z2032 u36 36) u56 56),(R u121 Z3137 121)⟩,⟨(R u65 Z434 65),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2221,Z3380⟩,⟨Z654,Z1536,Z2387,Z3666⟩,⟨(R u21 (R u1 Z847 1) 21),(R u100 Z1846 100),(R u37 (R u21 Z2716 21) 37),Z3948⟩⟩,⟨⟨⟨(R u100 Z174 100),(R Z4087 u114 114),(R u100 Z174 100),(R u100 Z174 100)⟩,(R u21 Z1130 21),(R u100 Z2055 100),Z3186⟩,⟨(R u12 Z474 12),Z1373,(R u101 Z2304 101),Z3491⟩,⟨Z714,(R u79 Z1591 79),(R u79 Z2417 79),Z3746⟩,⟨Z904,(R u37 Z1880 37),Z2806,Z3989⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3996,(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R Z933 u84 84) u114 114),(R u101 Z1890 101),(R u120 Z2840 120)⟩,⟨⟨(R Z272 u5 5),Z4092,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u21 Z1143 21),(R u57 Z2070 57),Z3206⟩,⟨Z491,Z1388,(R u101 Z2320 101),Z3500⟩,⟨Z720,(R u79 Z1598 79),Z2425,Z3753⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4016,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z992,(R u37 Z1913 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R Z349 u69 69),(R Z4125 u114 114),(R Z349 u69 69),(R Z349 u69 69)⟩,(R u32 Z1196 32),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3260⟩,⟨Z528,(R u85 Z1475 85),Z2347,Z3555⟩,⟨(R u79 Z768 79),(R u37 (R u1 Z1677 1) 37),Z2485,Z3824⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4037,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1060 85),(R u37 Z1974 37),(R u121 Z2982 121)⟩,⟨⟨Z404,(R Z4147 u114 114),Z404,Z404⟩,(R u121 Z1271 121),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3326⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u32 Z1513 32),Z2370,Z3637⟩,⟨(R u32 (R u12 Z794 12) 32),Z1765,Z2607,(R Z3910 u114 114)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4058 u115 115),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1085 21),(R u100 Z2044 100),Z3155⟩,⟨(R u65 Z450 65),Z1336,(R u100 Z2260 100),Z3417⟩,⟨Z671,(R Z1547 u96 96),(R Z2404 u15 15),Z3691⟩,⟨(R u85 (R u65 Z875 65) 85),(R u116 (R u100 Z1858 100) 116),(R u101 (R u85 Z2745 85) 101),(R Z3954 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4000,(R u1 Z11 1),(R u1 Z11 1)⟩,Z944,(R u101 Z1895 101),(R u120 Z2894 120)⟩,⟨⟨Z288,Z4100,Z288,Z288⟩,(R u85 Z1158 85),Z2086,Z3210⟩,⟨Z503,Z1392,Z2332,Z3506⟩,⟨(R u79 Z751 79),(R u32 Z1609 32),Z2429,Z3757⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4021 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R (R Z1013 u28 28) u52 52) u148 148),(R u101 Z1938 101),(R u121 Z2933 121)⟩,⟨⟨(R Z375 u136 136),Z4131,(R Z375 u136 136),(R Z375 u136 136)⟩,(R u120 Z1224 120),Z2161,(R u120 Z3292 120)⟩,⟨(R u79 Z551 79),(R u85 Z1484 85),Z2353,Z3598⟩,⟨(R u79 Z772 79),(R u101 (R u65 Z1703 65) 101),Z2511,Z3868⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4042 u114 114),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1066 85),(R u101 Z1988 101),Z3105⟩,⟨⟨(R u1 Z411 1),(R Z4153 u115 115),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1288,Z2201,Z3353⟩,⟨(R (R Z640 u5 5) u15 15),Z1517,Z2374,Z3644⟩,⟨(R u79 Z805 79),(R Z1787 u36 36),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3917⟩⟩,⟨⟨⟨Z141,Z4064,Z141,Z141⟩,(R u85 Z1107 85),(R u100 Z2048 100),Z3168⟩,⟨(R u12 Z462 12),Z1340,(R u37 Z2281 37),Z3428⟩,⟨(R Z692 u142 142),(R u32 Z1557 32),Z2409,Z3697⟩,⟨Z897,(R u100 Z1866 100),Z2771,Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4004 u115 115),(R u65 Z19 65),(R u65 Z19 65)⟩,Z956,(R u101 (R Z1904 u69 69) 101),(R u120 (R u116 Z2904 116) 120)⟩,⟨⟨(R Z298 u69 69),Z4115,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1168 85),(R u121 Z2102 121),Z3227⟩,⟨(R Z507 u76 76),Z1447,Z2339,Z3522⟩,⟨(R u79 Z759 79),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3811⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4026 u84 84) u114 114),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1045 21),Z1958,(R u121 Z2938 121)⟩,⟨⟨Z382,Z4135,Z382,Z382⟩,(R u57 Z1242 57),Z2166,(R (R Z3313 u96 96) u124 124)⟩,⟨(R u79 Z557 79),Z1500,Z2359,Z3604⟩,⟨(R u79 Z776 79),Z1732,Z2551,(R Z3900 u84 84)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4048,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 (R Z1075 u69 69) 85),Z2011,(R u57 Z3117 57)⟩,⟨⟨(R u1 Z420 1),Z4161,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1305,Z2218,Z3373⟩,⟨(R u79 Z647 79),Z1525,Z2382,Z3661⟩,⟨Z830,(R u100 Z1800 100),(R (R Z2620 u59 59) u179 179),Z3944⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4084,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u85 Z1111 85),Z2052,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u12 Z471 12),(R (R (R Z1364 u28 28) u59 59) u155 155),(R u37 Z2290 37),Z3447⟩,⟨Z705,Z1566,Z2414,Z3742⟩,⟨Z901,(R u37 Z1876 37),(R u120 Z2793 120),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4008,(R u65 Z26 65),(R u65 Z26 65)⟩,Z979,(R u37 Z1908 37),(R u57 Z2925 57)⟩,⟨⟨(R u79 Z331 79),Z4119,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1182,Z2122,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u12 Z516 12),(R u21 Z1458 21),Z2343,Z3546⟩,⟨(R u79 Z764 79),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2464,Z3818⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4032 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1050 21),(R u37 Z1969 37),(R u121 Z2944 121)⟩,⟨⟨Z400,(R (R Z4141 u114 114) u115 115),Z400,Z400⟩,(R u57 Z1254 57),Z2170,Z3321⟩,⟨(R u12 Z570 12),Z1507,Z2366,Z3613⟩,⟨(R u12 Z790 12),(R u100 Z1751 100),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3905⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4054,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1080 21),(R (R Z2034 u36 36) u56 56),(R u121 Z3138 121)⟩,⟨(R u65 Z437 65),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2222,Z3388⟩,⟨(R u79 Z656 79),Z1543,Z2388,Z3668⟩,⟨(R u21 (R u1 Z849 1) 21),(R u116 (R u100 Z1847 100) 116),(R u37 (R u21 Z2719 21) 37),Z3950⟩⟩,⟨⟨⟨(R u100 Z180 100),(R Z4088 u114 114),(R u100 Z180 100),(R u100 Z180 100)⟩,(R u21 Z1131 21),(R u120 (R u100 Z2056 100) 120),Z3188⟩,⟨(R u12 Z475 12),Z1374,(R u101 Z2310 101),Z3493⟩,⟨Z715,Z1592,(R u79 Z2418 79),Z3747⟩,⟨Z906,(R u37 Z1882 37),Z2823,Z3990⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3997,(R u1 Z7 1),(R u1 Z7 1)⟩,Z936,(R u101 Z1891 101),(R u120 Z2841 120)⟩,⟨⟨Z284,Z4093,Z284,Z284⟩,(R u21 Z1144 21),(R u57 Z2074 57),Z3207⟩,⟨Z492,Z1389,Z2325,Z3501⟩,⟨Z721,(R u79 Z1599 79),(R u79 Z2426 79),Z3754⟩⟩,⟨⟨⟨Z35,(R Z4017 u84 84),Z35,Z35⟩,Z995,(R u37 Z1914 37),(R u121 Z2930 121)⟩,⟨⟨Z353,(R Z4126 u115 115),Z353,Z353⟩,(R u32 Z1199 32),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3261⟩,⟨Z532,(R u85 Z1478 85),Z2348,Z3557⟩,⟨(R u79 Z769 79),(R u37 (R u1 Z1678 1) 37),Z2486,Z3825⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4039,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1061 85),(R Z1983 u167 167),(R u121 Z3037 121)⟩,⟨⟨Z405,(R Z4148 u115 115),Z405,Z405⟩,(R u121 Z1274 121),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3327⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R u32 Z1514 32),Z2371,Z3639⟩,⟨(R u12 Z795 12),Z1782,Z2610,(R Z3911 u115 115)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4059,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1103 85),(R u120 Z2045 120),Z3158⟩,⟨Z455,Z1337,(R (R Z2272 u76 76) u124 124),Z3422⟩,⟨Z681,(R Z1550 u96 96),(R Z2406 u15 15),Z3692⟩,⟨Z883,(R u100 Z1859 100),(R u101 (R u85 Z2746 85) 101),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4001 u114 114),(R u1 Z15 1),(R u1 Z15 1)⟩,Z945,(R u101 Z1896 101),(R u120 (R u116 Z2896 116) 120)⟩,⟨⟨Z289,Z4101,Z289,Z289⟩,(R u85 Z1159 85),(R u121 Z2093 121),Z3211⟩,⟨Z504,Z1393,Z2333,Z3517⟩,⟨(R u79 Z754 79),(R u32 Z1614 32),Z2435,Z3773⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4023 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z1939 101),(R u121 Z2934 121)⟩,⟨⟨(R Z377 u136 136),Z4132,(R Z377 u136 136),(R Z377 u136 136)⟩,(R (R Z1229 u84 84) u96 96),Z2163,Z3293⟩,⟨Z554,(R u85 Z1487 85),Z2354,Z3599⟩,⟨(R u79 Z773 79),(R u101 (R u65 Z1704 65) 101),(R (R Z2537 u114 114) u115 115),Z3896⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4043 u115 115),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1068 85),(R u101 Z1995 101),(R u57 Z3106 57)⟩,⟨⟨(R u1 Z414 1),Z4158,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1293,Z2204,Z3357⟩,⟨(R (R Z642 u5 5) u15 15),Z1518,Z2375,Z3645⟩,⟨(R u79 Z807 79),(R Z1788 u36 36),(R (R Z2617 u52 52) u179 179),Z3941⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4081,(R u12 Z146 12),(R u12 Z146 12)⟩,(R u85 Z1108 85),(R u120 (R u100 Z2049 100) 120),Z3178⟩,⟨(R u12 Z463 12),Z1341,(R u37 Z2284 37),Z3441⟩,⟨(R Z693 u142 142),(R u32 Z1558 32),Z2411,Z3699⟩,⟨Z898,(R u37 Z1873 37),Z2772,(R Z3981 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4005,(R u65 Z22 65),(R u65 Z22 65)⟩,Z957,Z1905,(R u120 Z2909 120)⟩,⟨⟨Z306,(R Z4116 u114 114),Z306,Z306⟩,(R u85 Z1169 85),(R u121 Z2106 121),Z3231⟩,⟨(R Z509 u76 76),(R u21 Z1449 21),Z2340,Z3524⟩,⟨(R u79 Z761 79),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3813⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4027 u84 84) u115 115),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1046 21),(R u37 Z1959 37),(R u121 Z2940 121)⟩,⟨⟨Z391,Z4136,Z391,Z391⟩,(R u57 Z1245 57),Z2167,Z3317⟩,⟨Z558,(R u32 Z1501 32),Z2361,Z3608⟩,⟨Z777,(R Z1734 u36 36),Z2560,Z3901⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4049,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1076,Z2020,(R u57 Z3118 57)⟩,⟨⟨(R u1 Z421 1),Z4167,(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2219,Z3375⟩,⟨(R u79 Z648 79),Z1532,Z2383,Z3663⟩,⟨(R u21 (R u1 Z836 1) 21),Z1809,Z2700,Z3945⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4085,(R u12 Z158 12),(R u12 Z158 12)⟩,Z1128,(R u120 Z2053 120),(R (R Z3183 u58 58) u190 190)⟩,⟨(R u12 Z472 12),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u37 Z2291 37),Z3449⟩,⟨Z706,Z1571,(R u79 Z2415 79),Z3743⟩,⟨Z902,(R u37 Z1878 37),(R u120 Z2794 120),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4013,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z984 u84 84) u115 115),(R u37 Z1909 37),(R u57 Z2926 57)⟩,⟨⟨(R u79 Z334 79),Z4122,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u32 Z1187 32),Z2124,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u12 Z520 12),(R u21 Z1461 21),Z2344,Z3550⟩,⟨(R u79 Z765 79),Z1659,Z2482,Z3820⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4033 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1052 21),(R u37 Z1970 37),(R u121 Z2945 121)⟩,⟨⟨Z401,(R Z4142 u114 114),Z401,Z401⟩,Z1256,Z2181,Z3322⟩,⟨(R u12 Z576 12),Z1510,Z2367,Z3632⟩,⟨(R u32 Z791 32),(R u100 Z1753 100),(R (R Z2566 u58 58) u178 178),Z3907⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4055,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1081 21),(R (R Z2037 u36 36) u56 56),(R u121 Z3143 121)⟩,⟨(R u65 Z440 65),Z1327,Z2250,Z3390⟩,⟨(R u79 Z657 79),Z1544,Z2390,Z3670⟩,⟨(R u85 (R u65 Z862 65) 85),(R u116 (R u100 Z1850 100) 116),(R u37 (R u21 Z2720 21) 37),Z3951⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4089 u115 115),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,(R u21 Z1133 21),(R u120 Z2057 120),Z3198⟩,⟨Z478,Z1377,(R u101 Z2311 101),Z3495⟩,⟨Z717,(R u79 Z1595 79),Z2420,Z3749⟩,⟨Z908,(R u37 Z1885 37),Z2824,Z3991⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
