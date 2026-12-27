import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s2516497 : Store4 := (node (node (node (node (node (lf 155653) (lf 1387141674136125460) (lf 8523735119) (lf 17047249022)) (node (lf 113261375774854) (lf 811075) (lf 3227941) (lf 113261375774854)) (node (lf 120407060603027) (lf 14027448519) (lf 3424633) (lf 120407060603027)) (node (lf 6912598055) (lf 123160135155916) (lf 13423108168) (lf 6912598055))) (node (node (lf 4630585349) (lf 1548349) (lf 3080313) (lf 1015892)) (node (lf 1220629) (lf 98531217785703672605851654) (lf 3408183) (lf 1220629)) (node (lf 6375858199) (lf 114912724066449) (lf 3441023) (lf 6375858199)) (node (lf 10994736881380318609442) (lf 8523604047) (lf 11274977320) (lf 10994736881380318609442))) (node (node (lf 4764917767) (lf 1564735) (lf 1720444884026638398) (lf 15436054630)) (node (lf 85771907383428) (lf 110514207752328) (lf 3162443) (lf 85771907383428)) (node (lf 53330676293661) (lf 1761367) (lf 10939990040) (lf 53330676293661)) (node (lf 15906349229) (lf 1013431976714698912) (lf 876596) (lf 15906349229))) (node (node (lf 84122371432581) (lf 35738356260897) (lf 3514795) (lf 84122371432581)) (node (lf 117657945956486) (lf 6241787981) (lf 3178845) (lf 117657945956486)) (node (lf 319523) (lf 14967070875) (lf 10469408796) (lf 319523)) (node (lf 4362477613) (lf 991305) (lf 13423370312) (lf 4362477613)))) (node (node (node (lf 1204357) (lf 170428463464470) (lf 140203773452495) (lf 126457259802696)) (node (lf 82209907429036952849072136) (lf 46734412161093) (lf 3309863) (lf 82209907429036952849072136)) (node (lf 1286173) (lf 13893165199) (lf 3187075) (lf 1286173)) (node (lf 127004935774343) (lf 1826911) (lf 15033720928) (lf 127004935774343))) (node (node (lf 9463472261) (lf 68723570860085) (lf 8523833435) (lf 14362173526)) (node (lf 46732801122323) (lf 118210990497927) (lf 3359035) (lf 46732801122323)) (node (lf 2214830105) (lf 941365585509941392) (lf 10939924496) (lf 2214830105)) (node (lf 1053944579064430754) (lf 140202833862871) (lf 11275165736) (lf 1053944579064430754))) (node (node (lf 11208302727) (lf 4362592303) (lf 140203706269886) (lf 1015928)) (node (lf 204823) (lf 647235) (lf 3342667) (lf 204823)) (node (lf 88521223381137) (lf 1540282755446259734) (lf 10201096216) (lf 88521223381137)) (node (lf 3288719375) (lf 1153045214430625952) (lf 12885450816) (lf 3288719375))) (node (node (lf 92919001391241) (lf 1441187618913386528) (lf 3211535) (lf 92919001391241)) (node (lf 1261025489527685140) (lf 7315628109) (lf 3408225) (lf 1261025489527685140)) (node (lf 1351717) (lf 68725718605909) (lf 10469670940) (lf 1351717)) (node (lf 106114751783081) (lf 893035) (lf 14362894422) (lf 106114751783081)))) (node (node (node (lf 1335431) (lf 106115288604825) (lf 1144045712696787118) (lf 13422788680)) (node (lf 7674638256168252850316) (lf 13490495621) (lf 3309867) (lf 7674638256168252850316)) (node (lf 8117414157133615939724) (lf 6510223439) (lf 3391869) (lf 8117414157133615939724)) (node (lf 3288670247) (lf 53332690001999) (lf 1335416) (lf 3288670247))) (node (node (lf 11074117765) (lf 68723839311917) (lf 1711436586065690716) (lf 139652339056726)) (node (lf 46730922074117) (lf 127008023044231) (lf 3440961) (lf 46730922074117)) (node (lf 2214797329) (lf 5704933395) (lf 13087408144) (lf 2214797329)) (node (lf 7315267629) (lf 1843297) (lf 12885426228) (lf 7315267629))) (node (node (lf 11208417415) (lf 516143) (lf 3187075) (lf 11208417415)) (node (lf 188435) (lf 1679555) (lf 3490133) (lf 188435)) (node (lf 123705863938193) (lf 122060220711062) (lf 117657945423896) (lf 123705863938193)) (node (lf 11879702671) (lf 15973802182) (lf 117660629778496) (lf 11879702671))) (node (node (lf 86321394720901) (lf 9445602264933595545760) (lf 3178773) (lf 86321394720901)) (node (lf 101715094462613) (lf 14027432077) (lf 3539297) (lf 101715094462613)) (node (lf 11611218085) (lf 68725987057741) (lf 10469998620) (lf 11611218085)) (node (lf 106114751766673) (lf 1941739) (lf 15436636262) (lf 106114751766673)))) (node (node (node (lf 873787397950718084) (lf 4094124083) (lf 1007699) (lf 15435874388)) (node (lf 82814444134824463330082835) (lf 56630687899719) (lf 3424565) (lf 82814444134824463330082835)) (node (lf 4228128791) (lf 123709085573321) (lf 3539325) (lf 4228128791)) (node (lf 792726454291169416) (lf 6376087639) (lf 105564391079976) (lf 792726454291169416))) (node (node (lf 1543577607) (lf 95507501207548606221221916) (lf 2089087) (lf 15033401440)) (node (lf 83417800140907063963435012) (lf 114912455614601) (lf 3547567) (lf 83417800140907063963435012)) (node (lf 6509830161) (lf 1531274456545771588) (lf 9664659472) (lf 6509830161)) (node (lf 15906250925) (lf 1585320401457250336) (lf 688180) (lf 15906250925))) (node (node (lf 40133852274697) (lf 140200686117051) (lf 3326211) (lf 40133852274697)) (node (lf 5838659591) (lf 1794243) (lf 3424599) (lf 5838659591)) (node (lf 123708011454617) (lf 6376104027) (lf 10201530392) (lf 123708011454617)) (node (lf 16040583343) (lf 991335) (lf 12885884992) (lf 16040583343))) (node (node (lf 112710479093893) (lf 1597507) (lf 3490073) (lf 112710479093893)) (node (lf 828750302635278484) (lf 6376005711) (lf 3391859) (lf 828750302635278484)) (node (lf 1368103) (lf 105180088500219139439820828) (lf 548899) (lf 1368103)) (node (lf 3959857203) (lf 8389500973) (lf 1597560) (lf 3959857203))))) (node (node (node (node (lf 548871) (lf 1387137825643986964) (lf 8523735087) (lf 13422461000)) (node (lf 26939175854089) (lf 1614019) (lf 3309861) (lf 26939175854089)) (node (lf 120409073885339) (lf 14966989007) (lf 3449251) (lf 120409073885339)) (node (lf 6912532487) (lf 123160135155868) (lf 1335380) (lf 6912532487))) (node (node (lf 2483200005) (lf 35738222026805) (lf 8523849851) (lf 17046683732)) (node (lf 29138736029715) (lf 118211393167559) (lf 3424567) (lf 29138736029715)) (node (lf 10551816850932691550222) (lf 123709085556881) (lf 3506559) (lf 10551816850932691550222)) (node (lf 1433773) (lf 123710025195735) (lf 117659019165736) (lf 1433773))) (node (node (lf 4765048839) (lf 4362592315) (lf 140754603065566) (lf 139653412798566)) (node (lf 1237015) (lf 114362699792520) (lf 3244363) (lf 1237015)) (node (lf 35736342700049) (lf 1540282755446358086) (lf 92369177608216) (lf 35736342700049)) (node (lf 15906218125) (lf 1153045214564941984) (lf 983092) (lf 15906218125))) (node (node (lf 92919001325701) (lf 1441187619047702576) (lf 3547567) (lf 92919001325701)) (node (lf 117657878806662) (lf 7315529805) (lf 3277149) (lf 117657878806662)) (node (lf 417827) (lf 122060556427418) (lf 105563585773596) (lf 417827)) (node (lf 35737416572945) (lf 991273) (lf 688195) (lf 35737416572945)))) (node (node (node (lf 1335429) (lf 170427658059798) (lf 140203773452463) (lf 13422649416)) (node (lf 6493974569610265067656) (lf 46734143692805) (lf 3195179) (lf 6493974569610265067656)) (node (lf 88521223397517) (lf 16040845519) (lf 3219847) (lf 88521223397517)) (node (lf 783718705347707014) (lf 53332690034775) (lf 15435874339) (lf 783718705347707014))) (node (node (lf 10000343173) (lf 35738221977645) (lf 8523833403) (lf 15772336214)) (node (lf 29139004497941) (lf 127007083520135) (lf 3178813) (lf 29139004497941)) (node (lf 2214830097) (lf 1008921229322190992) (lf 92368640737296) (lf 2214830097)) (node (lf 1417261) (lf 140202833862863) (lf 11275272232) (lf 1417261))) (node (node (lf 13355786375) (lf 8523358271) (lf 141304358772929) (lf 17046683768)) (node (lf 5838675991) (lf 745539) (lf 3375445) (lf 5838675991)) (node (lf 106113677893785) (lf 12617996332616565440534) (lf 13087473688) (lf 106113677893785)) (node (lf 7449485359) (lf 15839297700) (lf 13087801408) (lf 7449485359))) (node (node (lf 110511187435657) (lf 141300197728441) (lf 3457297) (lf 110511187435657)) (node (lf 1261021641035644936) (lf 14027432133) (lf 3440993) (lf 1261021641035644936)) (node (lf 29140078370853) (lf 53332555767885) (lf 117658213859356) (lf 29140078370853)) (node (lf 106114751783057) (lf 909419) (lf 15033172035) (lf 106114751783057)))) (node (node (node (lf 1597575) (lf 12886417576) (lf 909421) (lf 139651399532616)) (node (lf 7674638256168252850312) (lf 918844288368394372) (lf 3326251) (lf 7674638256168252850312)) (node (lf 8117414157133615890572) (lf 6510223437) (lf 3416479) (lf 8117414157133615890572)) (node (lf 101716705222823) (lf 6510338135) (lf 1335420) (lf 101716705222823))) (node (node (lf 13221601413) (lf 68723839311901) (lf 1711436586065690684) (lf 126458870415456)) (node (lf 46732801155093) (lf 1646665) (lf 3473729) (lf 46732801155093)) (node (lf 4362346521) (lf 6107619411) (lf 109960827043856) (lf 4362346521)) (node (lf 4094009381) (lf 1585320401457348688) (lf 548916) (lf 4094009381))) (node (node (lf 13355901063) (lf 8523341871) (lf 3227907) (lf 13355901063)) (node (lf 5838659603) (lf 1794253) (lf 3539285) (lf 5838659603)) (node (lf 123708011454621) (lf 14899929238) (lf 123155503644696) (lf 123708011454621)) (node (lf 16040468655) (lf 15973802150) (lf 123158187999296) (lf 16040468655))) (node (node (lf 95117487743109) (lf 9445602264933595480224) (lf 3375385) (lf 95117487743109)) (node (lf 101715094462601) (lf 13758931085) (lf 3285391) (lf 101715094462601)) (node (lf 11342749829) (lf 68725987057693) (lf 11275624488) (lf 11342749829)) (node (lf 106114751733905) (lf 1958123) (lf 876611) (lf 106114751733905)))) (node (node (node (lf 872488965) (lf 94905178124558541550665754) (lf 1007667) (lf 876628)) (node (lf 10134659219) (lf 47833655336967) (lf 3506485) (lf 10134659219)) (node (lf 6375858209) (lf 114912858284177) (lf 3359103) (lf 6375858209)) (node (lf 828755251310133384) (lf 8523604059) (lf 11274838056) (lf 828755251310133384))) (node (node (lf 2617319431) (lf 106115557187741) (lf 1720444884832075870) (lf 139653010145376)) (node (lf 83418980732527781374738436) (lf 114912455598217) (lf 3178821) (lf 83418980732527781374738436)) (node (lf 6510092321) (lf 1531274456545771540) (lf 139647641436176) (lf 6510092321)) (node (lf 12684992677) (lf 1585320401323032608) (lf 14362001460) (lf 12684992677))) (node (node (lf 79791760605864921497911300) (lf 140200686117039) (lf 3350935) (lf 79791760605864921497911300)) (node (lf 118207768879251) (lf 1053962173398220994) (lf 3490135) (lf 118207768879251)) (node (lf 123708011454609) (lf 6376087635) (lf 10201563160) (lf 123708011454609)) (node (lf 16040452239) (lf 843849) (lf 12885917760) (lf 16040452239))) (node (node (lf 918828891648401540) (lf 565315) (lf 3522841) (lf 918828891648401540)) (node (lf 828750302635278472) (lf 7449747535) (lf 3252619) (lf 828750302635278472)) (node (lf 3154452519) (lf 105181121531399715726917660) (lf 1597475) (lf 3154452519)) (node (lf 483379) (lf 130307833036972) (lf 1015875) (lf 483379))))) (node (node (node (node (lf 9518817198302440767492) (lf 1387141674136010772) (lf 69826438291535) (lf 117661166649416)) (node (lf 44533509398543) (lf 1630403) (lf 3162407) (lf 44533509398543)) (node (lf 119857237680274) (lf 16040730831) (lf 3506553) (lf 119857237680274)) (node (lf 88859811084653856798556166) (lf 121510666272924) (lf 14362001443) (lf 88859811084653856798556166))) (node (node (lf 4630683653) (lf 35738222026781) (lf 8389615707) (lf 123159664394326)) (node (lf 46730922074131) (lf 127007486189767) (lf 3506487) (lf 46730922074131)) (node (lf 10551960982613844508686) (lf 123709085524113) (lf 3539327) (lf 10551960982613844508686)) (node (lf 1532077) (lf 140202833862875) (lf 123156577386536) (lf 1532077))) (node (node (lf 9597689991) (lf 532543) (lf 140754602934462) (lf 983147)) (node (lf 1677910035) (lf 114362699776136) (lf 3260747) (lf 1677910035)) (node (lf 53330676293657) (lf 1540282755446358038) (lf 10200973336) (lf 53330676293657)) (node (lf 3288719399) (lf 9445746397716005126304) (lf 1015860) (lf 3288719399))) (node (node (lf 110511187370117) (lf 1441187619047702560) (lf 3383707) (lf 110511187370117)) (node (lf 1253401) (lf 6241755205) (lf 3318163) (lf 1253401)) (node (lf 1351843) (lf 1810525) (lf 10469531676) (lf 1351843)) (node (lf 4362477609) (lf 598057) (lf 1597524) (lf 4362477609)))) (node (node (node (lf 1597573) (lf 170428463366166) (lf 1144045712696983758) (lf 15772221512)) (node (lf 7674566190327676371080) (lf 11953832472922519257092) (lf 3244331) (lf 7674566190327676371080)) (node (lf 8117288054694580748428) (lf 16040714383) (lf 3277179) (lf 8117288054694580748428)) (node (lf 1384489) (lf 69825498701915) (lf 15436374118) (lf 1384489))) (node (node (lf 11074084997) (lf 35738221977629) (lf 114248139091603012690067514) (lf 14362280022)) (node (lf 46731190542357) (lf 127008023109831) (lf 3375425) (lf 46731190542357)) (node (lf 4362346525) (lf 5839167571) (lf 9664102416) (lf 4362346525)) (node (lf 3288703013) (lf 140202699612375) (lf 11275305000) (lf 3288703013))) (node (node (lf 10134610055) (lf 8523341883) (lf 17249059008) (lf 17046683772)) (node (lf 1677910023) (lf 12175328519692063703106) (lf 3391829) (lf 1677910023)) (node (lf 123705863938201) (lf 122609976533143) (lf 109961363914776) (lf 123705863938201)) (node (lf 4228243495) (lf 1892455) (lf 109964048269376) (lf 4228243495))) (node (node (lf 110512261177481) (lf 141300197695665) (lf 3358995) (lf 110512261177481)) (node (lf 1261025489527685128) (lf 14832771277) (lf 3490145) (lf 1261025489527685128)) (node (lf 29139809902597) (lf 68725987057749) (lf 126454307012636) (lf 29139809902597)) (node (lf 106114751766697) (lf 876643) (lf 15033983072) (lf 106114751766697)))) (node (node (node (lf 1335443) (lf 12886417560) (lf 7449976881) (lf 14362001492)) (node (lf 7674638256168252833928) (lf 1630279) (lf 3375413) (lf 7674638256168252833928)) (node (lf 2214813719) (lf 6510223433) (lf 3441021) (lf 2214813719)) (node (lf 97318121824393) (lf 6510338127) (lf 17046986878) (lf 97318121824393))) (node (node (lf 7231862348606289805445) (lf 68723570810925) (lf 1711436586065559612) (lf 15772418144)) (node (lf 46732801187861) (lf 40136939708425) (lf 3506497) (lf 46732801187861)) (node (lf 6509830169) (lf 5839151123) (lf 9664364560) (lf 6509830169)) (node (lf 7315234853) (lf 1585320401457348640) (lf 1597492) (lf 7315234853))) (node (node (lf 1122313) (lf 1040447) (lf 3252619) (lf 1122313)) (node (lf 188423) (lf 1695939) (lf 3359063) (lf 188423)) (node (lf 106113677861009) (lf 14430027926) (lf 126454038577176) (lf 106113677861009)) (node (lf 16040452263) (lf 130857387475110) (lf 126456722931776) (lf 16040452263))) (node (node (lf 95118293082253) (lf 9445602264933327044768) (lf 3408153) (lf 95118293082253)) (node (lf 6789122479188201341064) (lf 15906480269) (lf 3482023) (lf 6789122479188201341064)) (node (lf 11611185285) (lf 68725718556749) (lf 1335348) (lf 11611185285)) (node (lf 864788446912544936) (lf 1941613) (lf 1925187) (lf 864788446912544936)))) (node (node (node (lf 1409359877) (lf 12685107355) (lf 679987) (lf 1925204)) (node (lf 10403094675) (lf 47834057990151) (lf 3522869) (lf 10403094675)) (node (lf 6375858203) (lf 123709085573265) (lf 3383707) (lf 6375858203)) (node (lf 828759099802173576) (lf 6376054863) (lf 13087604776) (lf 828759099802173576))) (node (node (lf 4764803079) (lf 106115557073053) (lf 1720444884832075838) (lf 15772467302)) (node (lf 86321931657363) (lf 114362699792580) (lf 3293509) (lf 86321931657363)) (node (lf 18143888220177) (lf 1531270608053633044) (lf 85772107743256) (lf 18143888220177)) (node (lf 11611185293) (lf 123709890896033) (lf 15033172020) (lf 11611185293))) (node (node (lf 92919001325703) (lf 105565935583406) (lf 3416479) (lf 92919001325703)) (node (lf 118207768879239) (lf 1679437) (lf 3539287) (lf 118207768879239)) (node (lf 1335331) (lf 104576584825608357357961242) (lf 139648178307096) (lf 1335331)) (node (lf 1450033) (lf 843817) (lf 139650862661696) (lf 1450033))) (node (node (lf 1171471) (lf 581699) (lf 3522847) (lf 1171471)) (node (lf 828750302635262088) (lf 6375989319) (lf 3375481) (lf 828750302635262088)) (node (lf 2751782919) (lf 123709890977949) (lf 1335363) (lf 2751782919)) (node (lf 417811) (lf 1957999) (lf 1597564) (lf 417811))))) (node (node (node (node (lf 1106053) (lf 170428463464486) (lf 69826438291503) (lf 123158724870216)) (node (lf 82209907429036952849072140) (lf 1613893) (lf 3211559) (lf 82209907429036952849072140)) (node (lf 119859250946194) (lf 14027448463) (lf 3539321) (lf 119859250946194)) (node (lf 127005338443943) (lf 123160135041180) (lf 14362632278) (lf 127005338443943))) (node (node (lf 4630814725) (lf 68723839311931) (lf 8389615675) (lf 126458199326806)) (node (lf 29139004465171) (lf 127008023060679) (lf 3522871) (lf 29139004465171)) (node (lf 1318945) (lf 1008921229322191048) (lf 85771570872336) (lf 1318945)) (node (lf 1532079) (lf 123710025162959) (lf 126455112319016) (lf 1532079))) (node (node (lf 10134560903) (lf 8523358271) (lf 1153061708313116862) (lf 1925240)) (node (lf 1677910035) (lf 647245) (lf 3293515) (lf 1677910035)) (node (lf 53330676293649) (lf 1540278906820018198) (lf 105563317338136) (lf 53330676293649)) (node (lf 4228259887) (lf 1153045214564843680) (lf 17046683700) (lf 4228259887))) (node (node (lf 110512261111941) (lf 1441187619047604256) (lf 3178761) (lf 110512261111941)) (node (lf 10330320810210796666888) (lf 7315497029) (lf 3375457) (lf 10330320810210796666888)) (node (lf 1368227) (lf 53332555817045) (lf 109961632350236) (lf 1368227)) (node (lf 4362477585) (lf 8120770601) (lf 14362001475) (lf 4362477585)))) (node (node (node (lf 1204359) (lf 1396149972701069334) (lf 1076488969238724782) (lf 13422755912)) (node (lf 7674638247921714299016) (lf 13758963909) (lf 3260715) (lf 7674638247921714299016)) (node (lf 8117414157133615939732) (lf 1712209) (lf 3375485) (lf 8117414157133615939732)) (node (lf 22542605918217) (lf 6510338139) (lf 983075) (lf 22542605918217))) (node (node (lf 13221568645) (lf 68723839311925) (lf 68727731888189) (lf 14362312790)) (node (lf 29138736029701) (lf 118211393151111) (lf 3408193) (lf 29138736029701)) (node (lf 6509830173) (lf 6107603027) (lf 9664225296) (lf 6509830173)) (node (lf 4094042157) (lf 140202699579599) (lf 139649252048936) (lf 4094042157))) (node (node (lf 13355835527) (lf 8523341883) (lf 3162371) (lf 13355835527)) (node (lf 5838675991) (lf 1695949) (lf 3424597) (lf 5838675991)) (node (lf 106113677893777) (lf 14899929286) (lf 10201235480) (lf 106113677893777)) (node (lf 7449468967) (lf 56631493189671) (lf 12885590080) (lf 7449468967))) (node (node (lf 110512261243017) (lf 7121298999747529801888) (lf 3522835) (lf 110512261243017)) (node (lf 1261025489527668744) (lf 15906513101) (lf 3514795) (lf 1261025489527668744)) (node (lf 10773096719422698307588) (lf 53332555767837) (lf 10469965852) (lf 10773096719422698307588)) (node (lf 97318390276241) (lf 1007723) (lf 15435874371) (lf 97318390276241)))) (node (node (node (lf 1597587) (lf 4228358203) (lf 893009) (lf 15033172052)) (node (lf 1543675923) (lf 47834058006599) (lf 3391797) (lf 1543675923)) (node (lf 4228128795) (lf 6510223377) (lf 3506557) (lf 4228128795)) (node (lf 828759099802173604) (lf 8523620447) (lf 11274715176) (lf 828759099802173604))) (node (node (lf 1105927) (lf 68723570810909) (lf 1711436585126035516) (lf 15033368672)) (node (lf 46732801122309) (lf 114912455614661) (lf 3522881) (lf 46732801122309)) (node (lf 4362346513) (lf 51132995510293) (lf 117657408552976) (lf 4362346513)) (node (lf 7315365933) (lf 12986944728738600452128) (lf 13422362676) (lf 7315365933))) (node (node (lf 40133852209159) (lf 8523341871) (lf 3293443) (lf 40133852209159)) (node (lf 712727) (lf 1794255) (lf 3408215) (lf 712727)) (node (lf 123705863905425) (lf 122060220711062) (lf 10201423896) (lf 123705863905425)) (node (lf 12819226767) (lf 15503769766) (lf 12885778496) (lf 12819226767))) (node (node (lf 112710479126669) (lf 9445602263833815416992) (lf 3424537) (lf 112710479126669)) (node (lf 720660063086346376) (lf 1695823) (lf 3359091) (lf 720660063086346376)) (node (lf 774711505958748292) (lf 68725718556701) (lf 12886237248) (lf 774711505958748292)) (node (lf 434227) (lf 8389501005) (lf 983107) (lf 434227)))) (node (node (node (lf 2483101701) (lf 104466222637210) (lf 1666398938913718322) (lf 983124)) (node (lf 10403111059) (lf 56630687883271) (lf 3359031) (lf 10403111059)) (node (lf 6375530511) (lf 123709085556937) (lf 3408255) (lf 6375530511)) (node (lf 828759099802157192) (lf 8523604055) (lf 109962437656616) (lf 828759099802157192))) (node (node (lf 2617434119) (lf 105565801365676) (lf 1720444884831944766) (lf 15436021862)) (node (lf 86321931657349) (lf 936859236700815496) (lf 3342663) (lf 86321931657349)) (node (lf 35736342732817) (lf 1531274456545656852) (lf 10200834072) (lf 35736342732817)) (node (lf 15906218149) (lf 1153045214564942032) (lf 15435874356) (lf 15906218149))) (node (node (lf 110511187370119) (lf 1581121) (lf 3449251) (lf 110511187370119)) (node (lf 117657945956498) (lf 5436448837) (lf 3391835) (lf 117657945956498)) (node (lf 303139) (lf 14832853147) (lf 92369446043676) (lf 303139)) (node (lf 4362477615) (lf 8121016361) (lf 13422362691) (lf 4362477615))) (node (node (lf 9961593105863934074886) (lf 680003) (lf 3178789) (lf 9961593105863934074886)) (node (lf 1269787) (lf 7449862223) (lf 3408249) (lf 1269787)) (node (lf 6912548903) (lf 123709890863261) (lf 13422362659) (lf 6912548903)) (node (lf 1387141674136125476) (lf 8523735143) (lf 17046683715) (lf 1387141674136125476))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x992216c3ef0859 0x13aa327c12d048a 0xed4275c4770a06 0x1946059836d01d2) (w 0x954329c423087d 0x195e19683448cab 0x196621884190671 0x96612c825b0351)) (q (w 0xf2232dc419087d 0xbcc03d465d8896 0x7dc059820080f7 0x19861d7834e8cbf) (w 0x127a331c51d09a9 0x824239849f8a3a 0x199e0fb80e90ccb 0x1442334c3970ca9))) (q (q (w 0x5ec103466b8a26 0x12340b781a104a6 0x114c228845508fe 0x10f2336c005089e) (w 0x874083466f87fe 0x11ca338c10d0226 0x19d61a286738cc6 0x129421f841b0411)) (q (w 0x136c22f84610a42 0x10741a2467789b2 0x19ee0fb82088cf3 0xcb419d467d81ae) (w 0x1a0628e851a8cff 0xcb4341c0d7068d 0xe7c33b83448d0b 0xd42343c32d01ae)))) (q (q (q (w 0x802344c3a70546 0x147427e468b8156 0x1a3e210868d8a36 0x1a4626a851d0995) (w 0x16aa349c513095d 0x139a34ac5d90422 0x13dc20f46978a3a 0x112c1e144f788ca)) (q (w 0x1a6e28184988d33 0x133234ec49f0929 0x1a86274869f8a26 0xf5a26ac69709a9) (w 0x13bc2764697854e 0x1a9634984968d47 0x1562353c2a706a9 0x140c26746a98d2a))) (q (q (w 0x1ab615483508d57 0x1ab2357c247087d 0x147425646b18752 0x1ad624f84ac8d67) (w 0x80a35bc1ed0351 0x8442cb46b983ee 0x118428246bb8b62 0x131a276c4ed0842)) (q (w 0x684166849109ca 0x68422d84928d7b 0x125c28984fe8927 0x1b0635c86bf8842) (w 0x1b0e16082eb0585 0x62362c513092d 0x126a2fcc5910bf2 0x1b2626886c789de))))) (q (q (q (q (w 0x1342359c6b30a35 0x5642d846cb89de 0x5642e746cd8b7a 0x59c0cd46cf8c2e) (w 0x140c280419b82ca 0x1a7c27f46d18962 0xcb4369c421067a 0x1ab61d186ac8dab)) (q (w 0xcf236bc429087d 0x12440d046d9883a 0x40608083628923 0x145232dc65b0689) (w 0x140c28a469b8d36 0x1a6e34d84348db7 0x144236ec06b01ed 0x1b7e13286938d26))) (q (q (w 0x1362370c0bf01f9 0x1b8e29084d98a06 0x128e29085030945 0x82a372c43f040e) (w 0x146c33446e781ae 0x13ec229446588ca 0x59c0c6818a8a37 0x6e40df819e8dd3)) (q (w 0x92c32941bf87f6 0x1428d84c28dd7 0x7dc0ff44c3859a 0x1bb60fb82068a37) (w 0x62a22cc45b08b1 0x1a8c1d9418b82ce 0x116e33483970a46 0x1294291c4ef09b5)))) (q (q (q (w 0x114425d828c8cd3 0x1bbe16684c10977 0x1bb2378c4230861 0x108c21a46f3848e) (w 0x1bde19683428deb 0x80437cc6a504c9 0x1184252867c8df7 0x19a410544db89b6)) (q (w 0x1bf61fc84328cd3 0x11ea37fc4150865 0x2b42b0447b88c6 0x1aae35585148e03) (w 0x1c0e21a84190675 0x117c230851509a2 0x12230c4990936 0xcea229c45508a6))) (q (q (w 0x145420e845f099e 0x115623084350402 0x117e1fa81690795 0x1266101841d0675) (w 0x115222dc30f08b5 0x129a267c0b3045e 0x61c0d444a788c6 0x1ae605986b88a2b)) (q (w 0x802231c4630939 0x127620d846188c2 0x133e267822f0166 0x10c2246c48d0341) (w 0x10d2382c33b0832 0x133428883390832 0x144c23a470788ba 0x2cc1014709892e)))))) (q (q (q (q (q (w 0x1c0605987008e17 0xcfa386c0710225 0x10fa266c45d099a 0x1a7c23a470f8836) (w 0x114422780048e23 0x1425d844e88a3 0x12ee3348346889f 0x1c4e19d871101d1)) (q (w 0x11da38ac0c90415 0x3a425884778a06 0x1c5e0fb820a8a07 0x18c238cc24b04c9) (w 0x2bc077471b8726 0x80420d84348e3b 0x117424b85110e3f 0x11e4363820088bb))) (q (q (w 0x145c24d871e8a23 0x1b1e030808c8937 0x1a1a07ac0c301e9 0x914376468784aa) (w 0x8dc05a84608e43 0x1be637c81fe88c3 0x126e26884ef0935 0x134628984a10e41)) (q (w 0x8fa363c0710d8d 0x1bc07e421d843a 0x1a7634e82008e47 0x1ad613386b50419) (w 0x98a24bc4d1092d 0x4cc07644d1848a 0x140e28182688e4b 0x1aba230c37708c1)))) (q (q (q (w 0xddc22a4727873e 0x1aac21a4729846e 0x8dc05a83770cfe 0x1cb61bb867e8e57) (w 0xddc19d472f815a 0x1cce1d3834e8e63 0x192a39ac3a3069d 0x1cde22584350846)) (q (w 0x1ce632b86910675 0x1cee11d823d0351 0xd1a39ec04901f5 0xcb414c867f0d22) (w 0x1d061cf86548e7f 0x1d0e1d1837d0785 0x3e23a2c0650dc1 0x1402015c0fb0056))) (q (q (w 0x1b6e21a85018db6 0x195a3a3c66309f9 0x35c1cf87410dc6 0x1d2602583d68dc7) (w 0x110222cc4590009 0xaac16146b38d66 0x1d361d483528e97 0x38e004800701c5)) (q (w 0x37a25bc4b9096d 0x1cc206fc0e1001e 0xcb439c40e1816a 0x11f625c847c8e73) (w 0x99a393c4230e4d 0x11123a7c4210da2 0x1d4620d82090482 0x1ea3a9c3f70ddd))))) (q (q (q (q (w 0xfcc206407b8066 0x103e1f9840e881b 0x1042149c2830525 0xfc41fd441187e6) (w 0x5de0b2817687f7 0xa320c2c1610309 0x9f4150428d84f6 0x5be0af816e8543)) (q (w 0x6fa363c1490d8d 0x2d439441bf87e2 0x1ca61f4875287e3 0x120afc15f0cd9) (w 0x11b404c400588ae 0x266237809888af 0x682236c48b0341 0x12a410d41a1891e))) (q (q (w 0x11be26082cc8437 0xb32245c4c50599 0x1324166448f898e 0xd7626f835c859b) (w 0x10b220fc4f9083d 0x147422b442d8a1a 0x86e28e821a88af 0x107a1aec51306b9)) (q (w 0x13d4235441f8a26 0x11e6277847888d7 0x121204cc4b90131 0x142423744858a12) (w 0x11b6285846c88df 0x682240c4fb0901 0x13cc24541a189e6 0x12a627284bc8917)))) (q (q (q (w 0x123a002c4e50009 0xb5400c448f89ca 0xa0e141801885ab 0x6225cc57b0031) (w 0xa1400c427984f2 0xb461688018850b 0x6216cc2d90031 0x178400c44bd8b3a)) (q (w 0x13162f280188983 0x62263c5cb0031 0x180400c44c98bfa 0x13962f4801889bf) (w 0x62277c5f10031 0x17b400c44f38a96 0x13e62da801889eb 0xb6a00cc5310031))) (q (q (w 0x3416d4017802e 0x4e00982da801b 0x9e20aec15d0971 0x15cc25e42798afa) (w 0x12e62c084c085b7 0x131a25ec5830989 0x164c26444c18aee 0x131e2ca84de898b)) (q (w 0x13ba264c58709c9 0x150427944df8b1a 0x13be2c484f489cb 0x62279c57509f1) (w 0x9ec39440198a52 0xddc24d80e089eb 0x8bc2b8449b816a 0x5c2fc44f9845a))))))) (q (q (q (q (q (q (w 0x13ee323800d0026 0x142612280d70411 0x142e29284a70411 0x35c0fb82550e82) (w 0xe941d580128a1b 0x14760fb85088a27 0x14a611782330ac1 0x9140fb869d0cf9)) (q (w 0x152e36884208a63 0x9d22bbc2330c9e 0xcbc261457b84b6 0x1c4419f44c38662) (w 0x1a7c36c82008afb 0x127422a45898d8a 0x7c40f581a888ab 0x7ae1c686d68353))) (q (q (w 0xe3618883130599 0x14e224ec38f0769 0x16562c886470352 0x31c0fec1fd0411) (w 0x16d6050833c8b3b 0x12722e5c027067d 0x314074436786ce 0x107410440c5814a)) (q (w 0x11cc34f849f0676 0x127606480e908ea 0x178612a83970881 0xd4a2f2c2a30cc1) (w 0x1d404545e98186 0x17c618983ba8bdb 0x822127c24f087d 0xdb41dd45fd8192)))) (q (q (q (w 0x11bc25582388c03 0x12ae1f784308473 0xce2336c4270869 0x110234ec27f04f6) (w 0xd3a0e5c1c70396 0x71410646d1854e 0xfa425546d7838e 0x1b660d784368957)) (q (w 0x141a388c2270cd9 0xa9c1e8472988f6 0x89c12182648ea7 0x6c60d886d8844f) (w 0x196236cc0170509 0x132216fc2df05c6 0x18ac00b800d0026 0x11dc25882648cb3))) (q (q (w 0x12c6359826688ef 0x10fa359c46900fd 0xa9c161443f8d02 0x1b7e36f86f48eab) (w 0x1b623abc36d0769 0x82236cc2a30552 0x62a3acc4ad093e 0x62e1eb83d103aa)) (q (w 0xbe161802f0579 0x10ea0ecc1d9081d 0xc1420842bd8846 0x1d7634e85e28eb7) (w 0x1d7e06482450411 0xee23b0c4ed0769 0xeb41a74763872a 0x1d9e27f84208ecb))))) (q (q (q (q (w 0x1dae34e87698d3e 0xeca3b6c22f0865 0xb4c1c1476f862a 0xc641e34383870e) (w 0x1dc620f851e870f 0x1d223b9c3f50795 0x10641a240498092 0xed426a83448e93)) (q (w 0x1dd603080fc89ab 0xffc2204777817e 0x1de606b865687ff 0x9a214cc2990691) (w 0x10f20d8c2310362 0xcea3bdc4230d1e 0xd1a1adc35906b6 0x1d1c210477d819e))) (q (q (w 0x9fc13e877d0eff 0x9fc05986d28f03 0x108c2fd478384f6 0x1e161e1844b0bfe) (w 0x10843c3c49f09f9 0x1e2e0fb82008f13 0x3a23c6c09f06a5 0x1a7c19c457d8afa)) (q (w 0x1e461b6869c8f1f 0x143c13186ff0879 0x107c27b84af0a3e 0xa0413f81f7045e) (w 0x802287c2470846 0x1da43c846c98d92 0x17ec3c8c5e30dff 0x1e5627e84208f27)))) (q (q (q (w 0x9fc3c2879789ee 0x198c34247858502 0x1e123ccc42109fa 0x1e4c2f5815903ee) (w 0x1e161b0835f0bee 0x1e6e1af83610785 0x179a3c2c7850b65 0x3243a8479d8f02)) (q (w 0x1e7e1f085de8ea3 0x15243d0c7830bc5 0x1e162d985f70f0a 0x1a0a0d0c1a10859) (w 0x1e7a216c27f04fa 0x17a42f347a3864a 0x129c12285090412 0xd840fb84210a0e))) (q (q (w 0x16cc2fb87850b92 0x11b404186b28bd3 0x1b5c07681230462 0x11ec23e8265044e) (w 0x1d3c28384b7094e 0x17cc2bc82c90842 0x32409982450006 0x8cc1bb86de8107)) (q (w 0x48e093814d0aca 0x10b2041c0ff0105 0x179c21084fd0cc6 0x1ace3c885ea844f) (w 0xf4236fc77f068d 0xd0a3c2c409054a 0x15923c8c3890efe 0x24c236810b044a)))))) (q (q (q (q (q (w 0x1fc0348469011e 0xee418780850a5e 0xb2421085050d46 0x77400185f30af2) (w 0x72403e8265035e 0x99c07f847d024a 0x1f609d8245096e 0x11b40fd8191040d)) (q (w 0x166c0f1807f08d2 0x4940d781c900fa 0x129c23e826504ce 0x17cc2bc82c9096e) (w 0x4ec12280ff0006 0xc28384208007 0x107c0e281a08007 0x16cc0fb86ed0446))) (q (q (w 0x9940d785e30dfe 0x141c27f84b7094e 0xc1cb84210e9e 0x15e413f82450276) (w 0x17ac16582810be6 0x1e433840038b92 0x9e4082800d00f3 0x534082407d8bea)) (q (w 0x21605086d280ff 0x23e1d383190781 0x9e408280bf00f9 0x1d4c2f7407d811e) (w 0x4dc25883df07fa 0x166c297838903c6 0x1bc03583c1048e 0x1d3407b831f0bfe)))) (q (q (q (w 0x1f404e809f002e 0x1f63cf85f5011e 0x1d342ff81230bf5 0x1f403f809f048a) (w 0x9f41a3407d8bc6 0xf9c2cd409384fe 0x179a085c06301ff 0x1724001807d085a)) (q (w 0x111a001c77f0bd2 0x1a4434e407d8756 0x1e3403f4123885a 0x48c2f383a9078e) (w 0x5c0068278824b 0x178c1b2876a8323 0x179a001c0030343 0x2d410041238246))) (q (q (w 0x7262828420838b 0x412085c10b0bbd 0xa9c0c542258296 0xf9c1ef85df0bde) (w 0x19407e42c98b36 0x1d72112c279044a 0x52c2f5856506de 0x42a165c5e302b2)) (q (w 0x3f404f8279044a 0xb242f3410b81f2 0x198c0858211085a 0x1a7c2f482cb09fa) (w 0x178c2da800309fe 0x9ec13f84ff0d3e 0x90410440038842 0x12040b7410b8192))))) (q (q (q (q (w 0x15243d085b2844b 0x129c28440038006 0xb2618e83c684f3 0x19f2165c1f70bf9) (w 0x136c1a543df894e 0x5a40ee8198888f 0x11f63ac826488d3 0x78c13344db845e)) (q (w 0x91406b84468af3 0x9fc13e83a90bce 0x1dc437544478712 0xe2422385ff0846) (w 0x16d60fb828104fe 0xb2a2f4c1f7083d 0x17be25382cb84aa 0x17da1e2c1530789))) (q (q (w 0x14c1a940038006 0xabc1a845f3869e 0x1a4625386e6855f 0x76622181d90889) (w 0x17da221c0a10401 0x119427e469d8f26 0x21407b44658842 0x1e5a375c27b04fe)) (q (w 0xa06140827f03ee 0x17da37fc2370401 0x6241eb4227844e 0x17cc11347598556) (w 0x16d42d9422786c2 0x16d606e82a906a2 0x9ec05086d50bc5 0x20c2a485b50bce)))) (q (q (q (w 0x7fc23482628ed7 0x128424f86c5095a 0x7dc117867d0426 0x1442d9824504be) (w 0x179c3b580fd01ee 0x152403f805f0b6a 0x3c2fb85fb0106 0xc34e85eb044e)) (q (w 0x10843a3809288d3 0x16d606180dd0bce 0x3fa375c6eb0bc5 0x16d437580ff80ba) (w 0x20c2a4800f00fe 0x17ec11384690bbe 0x1a742f580030bee 0x37404985e680ff))) (q (q (w 0x7dc37f40838186 0x1a7c19e85e28127 0x3f404180a109ae 0xf9c2cd821101f6) (w 0x56413d827f01fe 0xf0c18f85128107 0x4a07fc44b0cba 0xd941bf81250632)) (q (w 0x17d4225879b01fe 0x108c14040ff82b2 0x177c2d980ff0bfe 0x3da07fc5e30106) (w 0x37409141258182 0x3fc2b28377024a 0x20c2ef805f0bc6 0x20e003800f02b2)))))))) (q (q (q (q (q (q (q (w 0xddc05681290af9 0x15942f180c304f6 0x1fc2e480830a92 0x17dc2fd869d0bd6) (w 0x1ab43ce40ff8006 0x152400780ff020a 0x17ec03f85c90106 0xc2fb869d0bd6)) (q (w 0x954347865281ff 0x1ac41a885ff0712 0x15243c085e70552 0xc7c1e041058106) (w 0xc7c14782be8247 0xd940478013024b 0x108427f869f0672 0x178c13d827f0bea))) (q (q (w 0xd842f9408f82a6 0x14c04180df011e 0x172407f8105008e 0x1a742f585fb00fe) (w 0x722001c0030bee 0x20e076807f88f2 0xe2fb80030f3d 0x914047c13304c9)) (q (w 0x1a24356801281bf 0x416009819081ff 0x4fc0c8c54b04d1 0x4162fa8104827f) (w 0x3fa0e4c0dd055d 0x17c06e82a9024a 0x4960e183fa81ff 0x212113c31f0589)))) (q (q (q (w 0x2162f1827b04fe 0xd0c08283a30bcd 0xf241c482f10606 0xabe13f827d0786) (w 0xf9e29781e709a1 0x179c1d183a70209 0x1e8c1e083890686 0x41613f827d07ce)) (q (w 0x79c2ff824704c5 0x1dc1e0852f088e 0x43c110810505e2 0x2d42b2814d021a) (w 0x198c3ae833d06ca 0x13f42a484b70d3e 0x10843c1850709fe 0x16cc001827b04fe))) (q (q (w 0xaba082c0850bc6 0x13f42ff86630896 0x17ec14084210846 0x2142d98003021a) (w 0xe0d081050b92 0x9ec13f80b50da5 0x15940a98002810b 0x178c08285c9010a)) (q (w 0xe941b140038b66 0x41603782c2810b 0x822087c2310df9 0xfc20d0c1f7048e) (w 0xc2fb42818846 0xe2fd85f70d66 0x3ea157c3930769 0x6f40bb42f180be))))) (q (q (q (q (w 0x6f6117826482ef 0x4c00680170979 0x2fc25e43638c3a 0x74c20843e7817a) (w 0x111e0f486b687e3 0x1af2234c32d0dbd 0x1162126c24d04a6 0x4a268c0a9016e)) (q (w 0xd12297c319063e 0x152619680cb0efe 0x8d40ff81b5086d 0x8fa2a5c66b0d8a) (w 0xd1a2b2c1a3034e 0x129c331820b0086 0x15f606c850709fa 0x35c25285230cad))) (q (q (w 0xdb426a45b58cfa 0x17261c9813b065a 0xf2a23bc47701d1 0x1ca407745df850e) (w 0x1fc07445eb8842 0x17d6348850680ff 0x195a2fdc6690689 0x58438a45ff8726)) (q (w 0x163a334c78902c6 0x128c21e46898842 0x58c0b086e68d1f 0x58e1f0858e82c3) (w 0xaba2fac5f50841 0x7cc0ce42af826a 0xdae1b585f08d23 0x3da2f8c6bf03fd)))) (q (q (q (w 0x13f4344469d80de 0xf220b0c161093e 0xa5416043038606 0x1ab625780de8d13) (w 0xb02358c36d08a9 0x1a9a359c29100ca 0x37435346b781b6 0xa9c35986b702ba)) (q (w 0x162a0aec1610b0a 0x5762c7815d07b2 0x5760ae81630afd 0x57429f86690b1d) (w 0x49617a812482bb 0xb7a0b0c2370935 0x1b429c416386ea 0x57422742df8b56))) (q (q (w 0x3a4339865685eb 0x10d43558730889f 0x3aa24dc41b083a 0x74c3ad453f819e) (w 0xb341b4833883a7 0x15fe0ae845905ea 0x57422884710171 0xd609280348173)) (q (w 0xf0a2c2c3970e35 0x1b6c21043038606 0x11c02583508b17 0x12e1538734808f) (w 0x1c92150c4bf0541 0xb841da44bf8196 0x57422842e18772 0x130e0ae84c288a3)))))) (q (q (q (q (q (w 0x114a22cc15d08b1 0x574002445382ba 0x12460ae8490800b 0x1232249c15d0925) (w 0x574236448d82ba 0x163e0ae86bc88db 0x1342126c15d0499 0x92c047415d82ba)) (q (w 0x2f405f85f8811f 0x14244818489a3 0x19a600284908913 0x119a0aec15d0599) (w 0x120a02dc05b08a2 0x113a233c16f000a 0x4c277444f819e 0x13be31a8017001a))) (q (q (w 0x19f231ac4590599 0x1a3c37646738482 0x6060c0840704a6 0x7060e181c10225) (w 0x3da0e1c1670a29 0xde2023c0dd008e 0x119a1bcc46f09c2 0x101e0ff82010046)) (q (w 0x1840d480730115 0x5d60ba83ca8353 0x163c3bd81cf0dd9 0x8a41ba8369049a) (w 0x25c05c424d846a 0xddc05a871e8173 0x712233c66b0d8a 0xa2431a41c5845a)))) (q (q (q (w 0x7dc067820888df 0x90426984a709c3 0x118c34f84988a2b 0x183224cc50709fe) (w 0x5e41e9460d87c2 0x3ec04d80fc8c6b 0x19f60bf86ec8137 0x3aa337c4230cdd)) (q (w 0xfe42c7468f8166 0x1a9e1ec864687f3 0xa822efc1690bbd 0x10743be42a188b2) (w 0x34c1a2441d8416 0x1ace028873c8d57 0x3dc05f80bd0509 0x1c3c10346bd8292))) (q (q (w 0x141c27e84a70d02 0x88c11584928da7 0x1a9635282628db7 0x7d236fc06b0585) (w 0xda421841f5831a 0x108c21946eb884a 0x1bfe0f0858e8dfb 0x8041048097080d)) (q (w 0x43c0c181f70cfa 0x129c211822f0de6 0x147c335852508c6 0x162204bc2470cde) (w 0x19e4285410f8166 0x19be251866e8a17 0x114a379c3250781 0x1d5a229c48d02fa))))) (q (q (q (q (w 0x784131471b826a 0xa1c36a42318462 0xf401d841c8e3f 0x129c28e441d819e) (w 0x1e6430e47258a0e 0x18f41e882950c8e 0x183230ec3f30d4e 0x18f430e862b0ea6)) (q (w 0xfce32383f30d4e 0x1422306c2fb0b1d 0x198c1c980d70cf2 0x142628384fd094e) (w 0xdee24584e306f5 0xf5a245c4250b15 0x91c21e44e382f2 0x8415a82f48c3b))) (q (q (w 0x8415a86ee8c57 0xd6c1a380eb05fa 0xcec19e82e50cae 0xd6e06582b5865a) (w 0x13da25fc03d097d 0x93a27bc3ef07da 0x5ac0af424f8856 0x924246415f83ee)) (q (w 0x45410d416b8486 0xb9417a41158232 0x5da10dc33b067a 0x12a424140318062) (w 0x7f606981fc82ef 0x1cea12cc3f304b1 0xfcc006442b87e6 0x4e1f98012801b)))) (q (q (q (w 0x144a00bc3f3002d 0xfcc36c44a987e6 0x3fe1f980fe8a27 0x14ba223c3f3088d) (w 0xfcc0d4452f87e6 0x70e1f981c28353 0x13ca1f9c1530785 0x7dc2be463d801a)) (q (w 0x5c009863c8c8f 0x9dc0f682588c7b 0x5c16d46a784e2 0x111c13a46d9801a) (w 0x8bc21b473184b2 0x1cee20d81fe8e6b 0x7fc20381ad04c5 0x88c1158490835b))) (q (q (w 0x1cf6119855e8447 0x1d1e2a980b30b79 0xd1a39dc73b0869 0x1cc2344c0c30d12) (w 0x112c353823b047a 0x8f61c985bc8477 0xd7210dc0270435 0x86c101435d884a)) (q (w 0x55c293421b867a 0x4c36c4527829a 0x1b660e681848d4f 0x11ec34f866306b5) (w 0x1cc628384ff09fa 0x1bba237c28b08dd 0x100c21e46ef84f6 0x1d6e0da81fe8807))))))) (q (q (q (q (q (q (w 0xf2a3aec1b302dd 0x13a4157476b806a 0xabe1b6833b0d3e 0x13ea3b8c37d09f5) (w 0x17fa3c0c31d0646 0x4ec26a45ff81ae 0xad23c1c0d70726 0x129434f84790a46)) (q (w 0x35c2e442b58942 0x12960a7826e88f3 0xfe2291c0430541 0xdfc00b43f987ee) (w 0x26c27945c986fa 0x73c21e47898e8a 0x1e3601d8488839f 0x13ea3b8c37f0ee1))) (q (q (w 0x14c21d5c3a50756 0x3a23c9c0fd0142 0x15c07547978266 0x33c15a84e080af) (w 0x5cc14883ca8f37 0x1e7e18f84fa8f3b 0x6b233cc6790401 0x1e720d6c4b708c6)) (q (w 0xd60b98291006a 0x148a3d0c0270b11 0xd1c32b820b05fa 0x9e426e4347865a) (w 0x148e12285b484f3 0x163a01ac0670069 0xaba2dac37506d2 0x5aa157c0b3065a)))) (q (q (q (w 0x1a841d9416b844a 0x46c1ef42258676 0xcec39c871309a6 0x1a121efc0b3065a) (w 0x54c11d427984f2 0x52c21582768477 0x1b1434f821a84ef 0x51c0f382668437)) (q (w 0x1a1e343864a828f 0x804101822b02dd 0x60c14f84ba8d43 0x12ee1108112853f) (w 0x57a3cbc0cb0f2d 0x36414f415f82da 0xa7e059879a82db 0x82a237c27b08dd))) (q (q (w 0x80a15ac1f7056a 0x1441eb415f82be 0x1e6e1f1859e80a3 0x6723d1c3e30abd) (w 0x16ba223c19b088e 0xf8c2b947a587c6 0x1604037819a8ae7 0x1e9e1f185428337)) (q (w 0x66a2cbc3e30b2d 0x169a0cdc5410422 0x16143bc47a987c6 0x111a2c2c77f0682) (w 0x7dc2e041c38386 0x1bc0e1441f883e 0x3c0c541c38422 0x3400984b8888f))))) (q (q (q (q (w 0x1d7432f47ab802e 0xfb420f475d8d72 0x198c1ad83ed87de 0x13fc27e847b0d3e) (w 0x16fa1adc4210a0e 0x128c1ff441f87b2 0x7dc0e243ff8cfa 0x110612584408b7f)) (q (w 0x1c32111c1df0445 0xd84083467d817e 0x1b143878200820f 0x98c25684af0d02) (w 0x91c352820086c3 0xeb41ab46a583ee 0x9fe13f84c286af 0x2e213dc27b05e9))) (q (q (w 0x9f415040b98006 0xbd613e862a8543 0x6a224dc3770935 0xfa41fc41a98016) (w 0x3ce079868887f3 0xd1a261c27f0afd 0xf417a4347885a 0x6a60aa81a885eb)) (q (w 0x1a82216c23708cd 0x4cc2ac446788fe 0x18ae1d2852e8aff 0x15b2344c3dd0c7d) (w 0x77c24946a1816a 0xf843cd41e183c2 0x30c14a84688927 0x1c3e39480e88e1b)))) (q (q (q (w 0x1082284c5090841 0x30c0d047258e4a 0x18261ec86088e53 0x99a275c4eb01d1) (w 0x11b2111c2650446 0x1224243833509ee 0x10740d98217030a 0x14fc3c581cd003e)) (q (w 0x118c33184e10416 0x141c27e84a708f6 0xc0fb86c10842 0x10c1a44185819e) (w 0x64206cc0d90416 0x40400b41b383ce 0x10760fb875e8203 0x2ea199c3330689))) (q (q (w 0x2ee001845108e2 0xf0219ac3350d55 0xc14009446d8652 0x1c243c542eb85d6) (w 0x1444074447181d2 0x1b143318678890f 0x13de074847508e6 0x16629c80590c1d)) (q (w 0x9760d181a504b9 0x197227bc0cb09ed 0xf842a6451182b2 0x18261f086088a7f) (w 0x35c33b850b0cb5 0x4bc3b0450b84aa 0xafe03582be8cb7 0x1a9a285c39f0a15)))))) (q (q (q (q (q (w 0x166218dc3210636 0x28c22c432187c6 0xf843094677815e 0x17561ec85d48cf3) (w 0x15b2355c3d90aa9 0xf842b3470987b2 0x1e6e1ec87a88ebf 0x181a379c1510de5)) (q (w 0xea41a747a987c2 0x146425b808e8f5b 0x3a23d7c76d045e 0xe541db47b18166) (w 0x5ee0bd84528f67 0x1db2229c3f50ed9 0x1a0428c843d082a 0x804352849508c6))) (q (q (w 0x382352c42303ee 0xca2070c0b50d92 0x1812364c2d305ae 0xf8430147b587c2) (w 0x1ee6151834e8f6f 0x1c3e21081310e1d 0xe1a3dcc3a70f71 0xe9c1644387874e)) (q (w 0x1eee1f085b68593 0xab41e847bd8b86 0x7407447bf8812 0xf842e6401d81da) (w 0x14b403585b68f83 0xe4010827e8f87 0x3a4077833f0676 0x10843c386d68043)))) (q (q (q (w 0xec33440398e9e 0x83400e80ed03f6 0x167423d80390412 0xe62108507094e) (w 0x12b2077c28f0925 0x10941fc41fb887e 0x8bc131427f884e 0x54c2158270887f)) (q (w 0x106c22983ca84e3 0x8bc102820102d2 0x167611785f088a7 0x4400583e10971) (w 0xba41bc44b9802a 0x77421f84f285d3 0x542b9806f0332 0x59c0b280110016))) (q (q (w 0x9142108507096e 0x4400580150982 0x15042c885930972 0x48e1bf812282cb) (w 0xf1a0ccc25507fd 0x1c121bcc44b0752 0x108427f869f0cd6 0x79c0a1826887ff)) (q (w 0x163434b85808287 0x17e40b383d907c2 0x59e00880150016 0x12dc2c9822f01bd) (w 0x13cc26084210a0e 0x59400a800b0bf2 0x2cc0c240df8022 0xf841f185730336))))) (q (q (q (q (w 0x17e406f858307b2 0x54005801109e6 0x37c0b384c881bf 0x2e00880150016) (w 0x10ca008c5ef0a0d 0x561fa81250976 0x17e206fc3690869 0x7dc26d41658842)) (q (w 0x137a0cdc0c302cf 0x2c14283d907ae 0xf440ea84108973 0xf6426f84bb87ae) (w 0x10e400582d5050a 0xafc00c44c18bf2 0xc3c18a83170f56 0xb54142828305b2))) (q (q (w 0x131200cc00b05a2 0x141435183b306da 0xea427780190712 0xb4416a84c1098e) (w 0x17e4210800b05b2 0x1d5c2624019897a 0x12f40b285050d46 0x13bc00c84e5026a)) (q (w 0xb6416a83890752 0x1304263800b05a2 0x660058285069e 0x12e40bc81f70be9) (w 0xb6400c86590bf2 0x13cc00582d505a2 0x5961d185f28033 0x192a141c1590d31)))) (q (q (q (w 0x2cc27b42858a16 0x1b14335873a857f 0x78c09b826885a3 0x38611b80e083c7) (w 0x53c04a83070115 0xb5611786f8829f 0x62a16cc1e5087d 0xab4399405180a2)) (q (w 0x5ee114817a8973 0x44a25ec1f70b39 0x114a086c10d043a 0x13fc14384630cd6) (w 0x108410ec6d50a0e 0xb1418f81be8983 0x15e20dfc2910f3a 0x13b41dd42c5826e))) (q (q (w 0x58e1b68163098b 0xa8e28982a30019 0x131e191831d0c79 0x1e6169837f00f1) (w 0x202169c0bf01ed 0xe8c26344c983b6 0x18f2263c3c30792 0x131c1be82c906fe)) (q (w 0x15ec13b42c982a2 0x1b341bc42778296 0xeea263c25f0b7a 0xe5c22044db8272) (w 0xc3618684c88883 0x1312264c3250f75 0x13162de8365061e 0x16f426281350a89))))))))) (q (q (q (q (q (q (q (q (w 0x9402080b8898b 0x116a020c3430cae 0x2e62de85c506ca 0xc9c3b282a7083d) (w 0x171c176838105ae 0x10ac10f43438172 0x5c40c381c304b2 0x7cc108819f033a)) (q (w 0x1e0c2d841c380da 0xcac2cb841f0386 0xd0c2dd832d064e 0xd7c26280b90b8e) (w 0x16f41c0838305ae 0x16e417683650aea 0x4fe294813e8173 0x18f41be81e70ac2))) (q (q (w 0x132429682ed0632 0x70e3dd85c50172 0x15842a287690e5d 0x26c0608722843f) (w 0x87c03786bb037e 0x18f42cb837d07c6 0x16ec0e187bb0632 0xef42dc85c505da)) (q (w 0x12c31e41c38172 0x70c3dd821f8632 0x2e617680b9083e 0x10da0e1c3010cc1) (w 0x2e42e143018ee6 0xc9e2bb85608173 0xd421a1c0250ddd 0x7541eb435f8546)))) (q (q (q (w 0x7562068411054e 0xe0632e862b0505 0x112c1e380b90785 0xf842e140b98752) (w 0x75e0eb80808707 0x53400480bf00f1 0xcc17982928013 0x2bc00f86c08067)) (q (w 0x140437840798e3a 0x2d424d42938842 0x11842b542f388c2 0xef630a85bb0c5e) (w 0x180c30884610acd 0x116e1f2860e881b 0xd72230c4930b56 0x10f21aec32f06d2))) (q (q (w 0x141c25b8263082a 0x108c3b684fd0d02 0x98e27f866b045e 0x10dc0e382e30b1d) (w 0x6c4388826904ca 0x71e00582588363 0x99610486d90415 0x19f20d4c1a50351)) (q (w 0x5641bc41498292 0x25e287809686f3 0xbca10fc31f043d 0x19c0df42f3846e) (w 0x6c625581b0837f 0x25404681d10101 0x14c38f82c083a3 0x3f40df80a10032))))) (q (q (q (q (w 0x1bc10880fb0136 0xf8c2d641bf82b2 0xae43c883c0882b 0x2f42e4870d01ee) (w 0xa5415282ab0032 0x3843d1879b02b2 0x165c20a832d03ee 0x1b8c3d242a5837e)) (q (w 0x126e223879a8573 0x14bc1be83810571 0x126c00c805f0586 0x3843d18159054a) (w 0x165c20a832d03ee 0x1c3416042a5837e 0x19405f829101ee 0x7dc07087a3054a))) (q (q (w 0xcb40df8597082a 0xf6432041bf82b2 0x3ac17a8468854b 0xcec172850708f6) (w 0xcb421084ff0d3e 0x100c24842b98daa 0x47419a42f5891e 0x198c069845703fa)) (q (w 0x13fc27e84a70436 0x7dc210857d0a0e 0xd6a069c32d0a8a 0x28400180d3065a) (w 0x156a069c2b3037e 0x1bba08ec0030e62 0xae432b800105fa 0x108427e866308d2)))) (q (q (q (w 0xb9415980018196 0x108408e8369067a 0x1a7c19d81bf07da 0x541e541fd865a) (w 0x1b043c58169085e 0x7f429e854502a6 0xd94210811d0e5a 0x6fc19e833b050e)) (q (w 0x19ac34f86c501a6 0xd1a00ac32d07da 0x2a405b81f701ae 0x141c25383d90a8a) (w 0x20a069c4fd0cc6 0x10c01e820d0236 0x15243be82fd0542 0x34c05880a5019e))) (q (q (w 0x141c25383d9065a 0x20e21084fd0cc6 0x34e2ad80b30b89 0x6fc15980830029) (w 0x2cc10e40158ece 0xc8420a85970842 0x1cd422f82d08107 0x8bc3358287066e)) (q (w 0x4340dd8112823b 0x70408640318062 0x1ec0864125824a 0xadc02880f680f7) (w 0x5c00c41bb8576 0x11343c284a9074a 0xa440dd83c90782 0xc409283cb01de)))))) (q (q (q (q (q (w 0x28408e833906ca 0x5843d1814d0982 0xc8404187a70b2e 0x1a7c196879b082a) (w 0xc600a842109fe 0x1d6412e840f0891 0xd40d181010032 0xc941e1807b089a)) (q (w 0x41436183650632 0xa1c14a83890672 0x30c07984690cae 0x1a7c19687230d3a) (w 0x108427e866309fe 0xd6018806f002a 0x175420f84c10549 0x6414382c10556))) (q (q (w 0x28405e80bf0daa 0xc40378015006a 0xa940b0841e806b 0x1ee01a832d0e12) (w 0x1c8c34e828701e5 0x1cb41bb80a10672 0x198c27f869f065a 0x1714018842109fa)) (q (w 0x1e2a041c0350ac2 0x15c427c80ef816a 0x7dc1a340f38bb6 0x2a405b869d0186) (w 0x10b42b184c10142 0x13fc159808301e6 0x198c2838463094e 0xc400a842109fa)))) (q (q (q (w 0xd603d83cd006a 0xa1c16082950d05 0x1a7c19683770672 0x108427e866309fe) (w 0x6ca018c03100de 0x158c2b0852709f2 0x171203dc14d024e 0x53403d803101e6)) (q (w 0x10842838463006a 0x34c3cb4031802a 0x141c23d855b0bb6 0x42a340358842) (w 0x130417283690bae 0x1a7c19686d50676 0x151a000c42109fe 0xacc00080b30a3a))) (q (q (w 0xd42108507094e 0x130a000c0150062 0x2c40528375097e 0x11ec19686d50672) (w 0x9f427f869f0a0e 0x13f4331865705fa 0x162a03dc4690842 0x106c10680ed04c2)) (q (w 0xa841a38043007a 0x1cc405880a5066e 0x141c23d84a700f6 0x198c32b82fd04fa) (w 0x11a41e6842109fa 0xc401a82b30b62 0x420f80150002 0xc42a240158196))))) (q (q (q (q (w 0x170400a40318002 0x1e62000c0010062 0x12ac1a14015852a 0x1de2018c3390676) (w 0x1c1c27f40358efe 0x1ee1f08610807b 0x62041c44b0789 0x7dc3dd400d801a)) (q (w 0x541eb81790dce 0x18242108507094e 0x6d428d40158002 0x141c23182350dfa) (w 0x10d2052c4ff0cd6 0x1742058c42506b2 0x34e2ec85cf002a 0x822079c2370d15))) (q (q (w 0xf02082c219042e 0x1c620b0c31d074e 0xbe415e41b383f6 0x29421041bb85f6) (w 0x6dc1fb8238814b 0x41621a8431020a 0xb4a0dfc1f70df5 0x48c15141c180ca)) (q (w 0x7ee00a86488247 0xd20fec0a101e9 0x7ec31c80358726 0x5fc15a41fb8c92) (w 0x63c35c417f819e 0x137423d846301d6 0x33c05986570bf6 0x11ba0c7c1f7065a)))) (q (q (q (w 0xcfc19d832f0662 0x85e06e82f0841b 0x136a10cc0db0e99 0x85c3c4421b862e) (w 0x4bc2a285610f86 0x4be09385b7026a 0x7260b281c90c79 0x1d1404d80530031)) (q (w 0xbbc1e5405381f6 0xaa403586bc843b 0xdb419683388473 0x8cc0d883ba84bb) (w 0xb8c21841b186e6 0xc2119c3710766 0xc637584310832 0x170a130c5970b85))) (q (q (w 0x9413d427d8f2a 0x1bdc19d8339053a 0x1a7c1f085b9065a 0xcd416383b309d2) (w 0xe442e1827d0cc6 0x16e2012c5bd0622 0x1714012827d86da 0x9f42de40258b7a)) (q (w 0x105c018427d8b8a 0x19ac27383b30626 0x1de426b86630d3e 0x942de85c50b72) (w 0x9611e838304fa 0x4ec09c86bb025d 0x16ec130818d0b7a 0x141435183b5004a))))))) (q (q (q (q (q (q (w 0x16f42e2836d0566 0x1ef42e184210b72 0x1a8c38d85c48063 0x16f42dc84210a0a) (w 0xc62e180310a8a 0x107a097c1790d2d 0x16ec2e187bb0da2 0x960188389004a)) (q (w 0x16e2018c0cd00ad 0x170c02bc5bb002a 0x15dc2d8423d804a 0x4cc118803884c3) (w 0x108428384b7048a 0x170c2d985c10073 0x9410f87ba8463 0x170c20f85c3047a))) (q (q (w 0x9f616b81d8843f 0xb240ad82610ac1 0x8f41d485c3078e 0x56e10f80250b8e) (w 0x1982130c3270b85 0x18f427986c70612 0x9841bf837d0392 0xea410c81570782)) (q (w 0x16c42e3823d004a 0x55c01c854482af 0x17040ad844b0b62 0x170c01285c70b66) (w 0x4bc35a4039843e 0x4be12287bb083e 0x20c2d881e7026e 0x942e3823d0752)))) (q (q (q (w 0xe4296821f0b86 0x170c0f3812e8107 0xefa095c5610256 0x171c11e83a90896) (w 0x4fa097c21f004a 0x158409785b103ce 0xe429685c30106 0x14b4095823c8107)) (q (w 0xbc279412b8072 0xdfc1be81c90546 0xea42ba82190256 0x94041821f0b8e) (w 0x8c42a287bb047a 0x54c05c40838b86 0x9411e80830b62 0x4f407440b98b8e))) (q (q (w 0x11ec05c85610e02 0x151421085b90a0e 0x14b404185b1098e 0xec42e1821f0072) (w 0x171411e85c7004a 0x8f43a680248073 0xe601c80c30b8e 0x542dd87b90975)) (q (w 0x942e187bb0b72 0x170c20f80390872 0x1eec15380568073 0x107c01c80250b86) (w 0x6bc30640258b86 0x7ac12782e10772 0x1a8c38c84410396 0x13f428284b70d02))))) (q (q (q (q (w 0x92c09d874f0a0e 0x34406a80ba8073 0xb5437d847d0046 0x84a011c24503ee) (w 0x15e07b80f900d2 0x642041c6bf0cbd 0xbfc17a40b9828a 0x1e3205dc653087a)) (q (w 0x7ec31040e984a2 0xeb413e412b8c5e 0x4f61b6833a825f 0x108209fc0b30d61) (w 0x8a43c540118022 0x12241c980d882af 0xb2c251865481b3 0x9c01b827a82b7))) (q (q (w 0xcfc00c833105ce 0x2fc360813d07fe 0x1a7c1b680a1017a 0x6201bc42109fe) (w 0x17e0e080f700be 0x620c8c3ad06a5 0xe5401041af842e 0x2cc1b6875702c6)) (q (w 0x1a7c283847b026a 0x141435184ff0cd6 0x153c00085508043 0x58e05984988003) (w 0x70631880150c45 0x15a20e4c3f50bbd 0xd8a0e5c56b002a 0x18620f5c659002a)))) (q (q (q (w 0x1eba10bc627002a 0x474383421f8846 0x8c620d876c823b 0x80211ec3230791) (w 0x1b1435642018462 0x6c2118c22f0f16 0xe2c19940b18162 0x986117878a8363)) (q (w 0x8e117813b0045 0xe641ce829b02b9 0xc29182790a62 0x47422a415d83ee) (w 0x6208ec36d045e 0x102403e427981ba 0xdd4144878e80fb 0xcb428e815d0942))) (q (q (w 0x9e613c835282bb 0x5ee001823502f5 0x9e613c80db06a5 0x5ee05480b702f5) (w 0x24213dc0490e95 0x76e1f8841103b6 0x12615580490581 0xa262cc873d0b59)) (q (w 0xdf4006c0130019 0x32009c37f0b92 0x54411e400d802e 0x8f60288350802f) (w 0x32106c69f0419 0x13ac300429b863e 0xa861228166853b 0x32151c1450192)))))) (q (q (q (q (q (w 0x5c1e18303074a 0x8d43ad8432802f 0xad614384528553 0xefc1e3814d0709) (w 0x3ca15bc2d7059e 0x3ce1bb82370d36 0xae616582550cdd 0x7620bac1b902e9)) (q (w 0x16920dcc5e50752 0x120c3ae41d98726 0x15f42034005800a 0x162c3c58419014e) (w 0x118c0fb82370a96 0xeca053c4ff0a0e 0x29a15dc3110722 0x92053c42106e6))) (q (q (w 0xb1e2d085ad05e6 0x1c52164c36f0cb5 0x16c082803b0836 0x8406283670436) (w 0x13fc33584a706da 0x7407685050d46 0x1084283847b026a 0xf842d5401d8192)) (q (w 0x180417c801c8043 0x4d401085a10eae 0x1a8c12f85a90b36 0x16ac2d684210a0a) (w 0xc34045401d858e 0x1c4222844904da 0x36c33d82db0482 0x11c07e86dd0186)))) (q (q (q (w 0x124c159806b006e 0x86c2958507094e 0xdb421085050d46 0x16b42d5814b0b42) (w 0xdc02f4021804a 0x744012800f01ba 0x14ac2cf807700d6 0xecc10d830f062a)) (q (w 0x1414351814b06da 0x1a9c2d085ab0842 0x841c483af075a 0x157c2d6801d0a86) (w 0x1682007c5af058e 0x108427e86630bfe 0x3e00785a30b56 0x1e6c00ec2a70479))) (q (q (w 0x542d183a908c2 0x3c2d285af0b56 0xd742c7400f8b42 0x6dc12b81170376) (w 0x162c1da83b30466 0xdb421186f10ca6 0x141435184ff0cd6 0x108427e8681049e)) (q (w 0xc2c00e4021872e 0x16ac3cd875303aa 0xe200ec00f0872 0x8bc22a4039872e) (w 0x16e0e18378808f 0x17e26985190e05 0x31631680c900fd 0x18b2082c0d70541))))) (q (q (q (q (w 0x2b406241b78d0e 0x18540ac85510252 0x1ed2056c1530396 0x118c3c580a10e46) (w 0xaf2062c4210a0e 0x18a412684010742 0x1a0428384a70bce 0xe6c05d412989fa)) (q (w 0x1bc41fb865504aa 0x179c06282290252 0x1a0427f866b015a 0x294211842109fa) (w 0xef4108823b0382 0x1854095802503ee 0x154205dc6290b0e 0x108428380bb0bde))) (q (q (w 0x14dc064870e818b 0x112c085827303e6 0x2cc11080c50382 0x129c05681f70106) (w 0x154430a84210a0e 0x168a056c0250176 0x2b605680bb87c6 0x13fc05b87a10409)) (q (w 0x29a062c50708c6 0xc6414d40a78006 0x42c025827c8217 0xf22094c3a9078e) (w 0xe1c3b887430f3e 0x70e1bb861e8377 0x806362866b0401 0x1d4a119c3d90c31)))) (q (q (q (w 0xc6415b423b83aa 0x93e0e5856e849b 0x69429c85950bd9 0xde4176828284af) (w 0x8b423e426d8752 0x2b4312422d83ee 0x38c015427386da 0x5e4348853681c7)) (q (w 0x3e406187170436 0x141401b84a70d46 0x108413986250a0e 0x7dc30a80ad077a) (w 0xf84302806f004a 0x18b405d862d0c5e 0xe601c8420806f 0x157c1da83910161))) (q (q (w 0x2c62d185a50512 0x117205dc0d70e2d 0xc02139c23706e6 0xe4c316427d8cd6) (w 0x19ac35180b08513 0x141c27f8505096e 0x166c2d685ab0842 0x16942cc855f0282)) (q (w 0xec408485ad06e6 0x91406b822c8163 0x8b61ec85aa8283 0xa6e2c785b50915) (w 0x8bc05982b5021d 0x8bc041410f8cd6 0x16ac0a287608107 0x10ea150c5a106da)))))))) (q (q (q (q (q (q (q (w 0x13f414986810826 0x542d2842106da 0x16b4211801d0b46 0x3e2d085ab001e) (w 0x198c12e80410279 0x13fc27e869f023a 0x169421080b10542 0x168c0fd832d002a)) (q (w 0x762cc85a10b56 0x12c085827b0315 0x8741954041854e 0xb0418d8305005a) (w 0x9ea016c291005e 0xb416d804905d6 0x1041538753088e 0x169c230800f003a))) (q (q (w 0x1441ab402d845a 0x169401680390b5e 0x166400e82a70082 0x169c2d58461001e) (w 0x3e2cd85a9045a 0x3c15383890479 0xb608e8766803b 0x19ea00ec01d08c1)) (q (w 0x1e6a020c0c3048a 0x76200ec5ab003a 0x742d1800f002a 0x19ea007c5ab0b42) (w 0x18b200ec6ed007e 0xa64316403f850a 0x84400740518c1e 0x4761d184fa8163)))) (q (q (q (w 0x1bb2096c12d0281 0x94c24f8681039e 0x48e0918350827b 0xffa06fc42501bd) (w 0x91c131414186da 0x334228418b8842 0xec13240c7818e 0x121406387170d1e)) (q (w 0x1c5201dc75d08fe 0xdb430f40cd82f2 0xea0ecc649039f 0x141c253847b08c6) (w 0xa9c3d6403b8842 0x13fc231810e8423 0x7dc01d410f8a0e 0x87605984868077))) (q (q (w 0x3a01ec03d0841 0xf6431b419f833e 0x36c06e85f8845b 0xd0400a81b6847b) (w 0x94e1ce8344836f 0x20202ec05d001d 0x7c40d48095060e 0x55603081550346)) (q (w 0x68e31f83db0c1d 0x13ba0d4c6b70031 0x3440af41f18d86 0x5429a415f82f6) (w 0x1d8a12ec5370a72 0x8ac36d858f071a 0x1340eb422b8276 0x75e1d786d0809b))))) (q (q (q (q (w 0x552131c72b03f5 0x54400b4155800e 0x5461178200802f 0x1a92100c2590889) (w 0x5740fd4265845e 0x7b60f6800e82bb 0x3a0f7c1ef001d 0x7cc00741e983d2)) (q (w 0x64e0c9800e83e7 0x3a0cac195001d 0x1b4007406980d2 0x1be037800e80db) (w 0x3a031c063001d 0x6240074187830e 0x5c60b8800e8313 0x3a0b9c173001d))) (q (q (w 0x65c007406780ce 0x3e0ce800e832f 0xb020c6c18d0425 0x2c413b419d80de) (w 0x3ac00f82028427 0xd7c3074203815e 0xa1616b82cf0b22 0x1daa149c3110f65)) (q (w 0x47214cc1730522 0x7cc04a411d874e 0x25402280908543 0x112c2858678808b) (w 0xfe225803f0f6a 0xc1413d802f0031 0xbe153875303aa 0xa9c0eb876503e1)))) (q (q (q (w 0xf8c1ec806f0c66 0x6fe12281be8123 0x552017c6b7005d 0x11a430b407380e6) (w 0x35c31b83d7052a 0x5540bc80ba82ab 0x942108507094e 0x8b431940bb8c6e)) (q (w 0x92437f40bb8176 0x7e423b850306ea 0x2cc023839d0732 0x8bc06582bf043a) (w 0x4bc136800c808f 0xca4039820082ab 0x16c1bc826d04f2 0x552039c3a90016))) (q (q (w 0x18c00c405b80b6 0x2ec312406380ba 0x7560f082cc82ab 0x58c0a081c9067d) (w 0xdb427f869f0166 0x65e0bc81968283 0x9c20e4c14b0dc1 0x9dc0f681e9038e)) (q (w 0x6ba0f0c0b10896 0xa920d7c7450136 0x182404885d5005a 0x7c618887628123) (w 0x90c11581d504d1 0x7c424782230492 0xc28384b706d6 0x75628286a306ce)))))) (q (q (q (q (q (w 0x1e43d880c708cd 0x7dc35581450166 0x141c231847b0006 0x154a063c5d50842) (w 0x129c06385d3083a 0x24604884210a0e 0x6438480bf0531 0x1bc15280ff05e6)) (q (w 0x24630480910432 0x6d4146817702dd 0x314102858906ea 0x13fc11784cf02a2) (w 0x31e059850708c6 0x24435580830549 0x752041c2330baa 0x54631480918276))) (q (q (w 0xf64319802d0c81 0x5de0a681ca82df 0x85a063c0c70841 0x1754041816f07b2) (w 0x6d6392861482df 0x94041816f0b9e 0x13fc143827c8107 0x6ba01ec421007a)) (q (w 0x5be058806f0296 0x1a842b682730c81 0x189a0b7c63302de 0x13f4331816f0bfe) (w 0xf64319842109fe 0x2b20b7c0830c12 0x5bc225801500b6 0x9c266405b8106)))) (q (q (q (w 0x2cc01d816309fe 0x1554013c36d0842 0xc1ec86410c66 0x6e4056405b80b6) (w 0x182402d844b002a 0x7cc252405b8106 0x58e00a80ac8107 0x920b7c06d033d)) (q (w 0x9c202dc23300b6 0x6e60a9827503d2 0xf8430580910b99 0x542048c7a90842) (w 0x1d320a8c02d03f6 0x7420341d58082 0x141c25381d4803b 0x7563e080910842))) (q (q (w 0x4340d5816b0039 0xd9409283cb0066 0x110c01e80a9029a 0x9842a88169018a) (w 0x4ac08784bd045e 0x7dc00a86290006 0x118c2df81cb094e 0x24406984210a0e)) (q (w 0xa440d4401d83aa 0x1a5c0c482a7033a 0x154c016855a8067 0x51400f85ea805b) (w 0xc31c86c10076 0xcc01680c70166 0x3200fc2b3079a 0x1bc3b281d70d86))))) (q (q (q (q (w 0x5042ed402d854e 0x174c01684210a8e 0x7e02d801d003e 0x7c210815102a9) (w 0x174c01a85d0807b 0x7aa00fc01f007a 0xf2c04f828f010a 0xa6409280f70032)) (q (w 0x2840b48013029a 0x71413081ff0396 0x4ac11781f700de 0x7400f82110f0a) (w 0x1af412e403580b6 0x193c0df81cb026e 0x4ac117806f0016 0xf602d82ab0422))) (q (q (w 0x28405a817701ed 0x1bc02d8211007a 0x1b1424f84af0082 0xf5c1558035092a) (w 0xf600e805b003e 0x5e40c484970069 0x4aa01ac05b007a 0x16c10882b3018e)) (q (w 0x7410880350aa2 0x34c00f801500b6 0x16c00e801f0422 0x11241a680fa803b) (w 0x10ac058826f032a 0x52c1e983d1030e 0x7b40b88196803f 0x1c2c2e5803a806b)))) (q (q (q (w 0x71c01a86ec8077 0x2cc01d40358482 0x86c299403b8a9a 0x7c205842b0106) (w 0x129c05880350162 0x108428286a30a0e 0xdb41f0840d0076 0x16c1e6800b00f6)) (q (w 0x118c00181f7003a 0x108427f869f0a0e 0x1c542ad401f8f52 0x7c016869702f2) (w 0x141c25381f700b6 0x4843b040358842 0x5e410582070232 0x129c0fb836d0d2e))) (q (q (w 0x7c01a84210a0e 0x33434b403580b6 0x141c25381f70077 0xb401a85530842) (w 0x4ac00fc05b003e 0x8940fe84d4806b 0xe4c19683170272 0xdc0a583bc807b)) (q (w 0x2c40aa85ff03ee 0xde21084fd0cc6 0x17fc00180270aa1 0x9e21084fd0cc6) (w 0x154c3a381850c49 0x7c01a8037004e 0x7e00e805b079a 0x9e225802d00e5))))))) (q (q (q (q (q (q (w 0x90433d80c90a7d 0x108428384a7088a 0x58c1d480270422 0x16c00e801f0896) (w 0x7e310801d804a 0x50c0ee816f0a69 0xb42a782150172 0x5a425b83e10c06)) (q (w 0x8bc21084bd0a0e 0x173c30b805b003e 0x142430a401f803a 0x7400f85cf0c2e) (w 0x16c01687b6803f 0xf9c07a4027803a 0xb60bc81890e2e 0x1bc016805307ad))) (q (q (w 0x15a40a583e10c06 0x129c0138615014e 0x2c431084210a0e 0x7c00e861700b6) (w 0x9e05180e8803f 0x16c1f0803b0c05 0x141c25381f70a9e 0xb600e801f0842)) (q (w 0x28c38b81cd01b1 0x61406784e1015e 0x129c331802d0c2a 0x7dc210850709fa) (w 0x16c1e6801f0a9e 0x7e00e86170bc6 0x7402d82110f6d 0x1bc07e402d803e)))) (q (q (q (w 0x24c05083e10c06 0x1b3c05881e1049e 0x2c01681b50b9e 0x141c231801f0762) (w 0xd600e86210842 0xde0fb816b0b39 0xdc2e7844b0889 0x10641a482a90712)) (q (w 0x73424486470086 0x90405780a30e2e 0x18542708185019e 0x188401a854f005a) (w 0x129c231866b0cc6 0x108428384ff09fa 0x186c02d83cd03ee 0x7600e801f0bc6))) (q (q (w 0x26c07e80e30181 0x7600e8024803f 0x4041ab82b10031 0x4a4039400d801a) (w 0x72016c44b02b2 0x644091401d87c6 0x102c37440358752 0xa3c3a986970092)) (q (w 0xee114866c806f 0x1060338173033d 0xa82021c1ef0115 0xfac30e404980ee) (w 0x7433c407387de 0xff431a86d28117 0x1a041cb85e104aa 0x22c210860909fa))))) (q (q (q (q (w 0xa8c01186488117 0x8e324836d06e6 0x62048c22f037d 0x1bc0d740938136) (w 0x15fc04886488137 0x2462ac861f0166 0x5341b080a100ad 0x8f4325824b0712)) (q (w 0xea412f811d0012 0x79404880230c6e 0x69c0fa804480af 0x27408384d1034a) (w 0x15c11081110226 0xd94048814d04be 0x47403b83a30f02 0x68a022c0230c6e))) (q (q (w 0x64c02786df07aa 0x3ec04a808d03a2 0x1dc0ed804500d2 0xe8c1d3814d0f02) (w 0x474004823d0752 0x11604880230c6e 0x1abc214865506f5 0x12c425684010d02)) (q (w 0x14e409b81e704ce 0x192c16e824b008a 0x19141c483a9023a 0x8c31b81090bee) (w 0x6343bb8278808b 0xaa027c14d04be 0x127c13c818d0e52 0x13c29c82c5095a)))) (q (q (q (w 0x534022825f0496 0xae01186370122 0x9e4268818d0ee9 0x5341e0878102ca) (w 0xa43648670809f 0x28407e827900ca 0x12bc362818d04c2 0x8bc027853903c6)) (q (w 0xac32582190c92 0x53402283c104be 0xd9401186370122 0x97c21c844c8053) (w 0x5341b280450786 0xae04880230c6e 0x159411f80810085 0x40c13c814900e2))) (q (q (w 0x5843c0808502ca 0x864031814d0782 0x2840cd80f68087 0x10c29c8137037e) (w 0x8640318649045e 0xa401582450c96 0xd94048814d008a 0x8e011863704be)) (q (w 0xa62b781c30c91 0x8d42c740238046 0x18da015c78b02ae 0x9442c7404583b2) (w 0x19dc23886670452 0x11c202bc0c9059a 0xb3402b8677046a 0x12043ae40578192)))))) (q (q (q (q (q (w 0x1494201802a80cb 0xe8425084a70d8a 0x108c0ad82cb04aa 0xda405985f70c8a) (w 0x1924325861f06ea 0xfcc014402b8ab2 0xd9401583a90896 0xa602280230bb2)) (q (w 0x116a015c3970331 0x36c0314069805e 0x8c34a80fd01f2 0x17407d40718052) (w 0x15bc05f84d1047a 0x1a54038861f06ee 0xa4022864902b2 0x1a2402ec0230bb2))) (q (q (w 0xb4034805c80e3 0x1764014804500e2 0xc4c2c740238046 0xa74128832f072a) (w 0x32424e87130ca2 0x2cc09f8229046a 0x17dc32280230c3e 0x19242ac81350ab2)) (q (w 0x1a6c3c540298c6e 0x8a411a848c808b 0x1924179856e80bb 0xa2c03240698c3e) (w 0x1a7c09e833f00ba 0x11423a84730d8a 0x1282022c4230166 0x56c16583a1041a)))) (q (q (q (w 0x2cc32280450062 0x183c2ac861f0c92 0x32018c64b0046 0x1dc4040812f000e) (w 0x53c3c08323009a 0x3ac02a809504ae 0x4c429c80750cca 0x96c0f680c9093a)) (q (w 0x7dc222824104b2 0x2cc01883a90896 0x54c2ac80230c3e 0x2c01485d900d2) (w 0x5d41fd400788b6 0xa62006c0410796 0x2c11c403180ce 0x11600581b88083))) (q (q (w 0xd2026c00b0425 0xea43a8400b8016 0x108c28c864b0e6e 0x3bc07984a108c6) (w 0x15640118237085a 0xd60fb80290c92 0x192c15c86d10c7d 0x15bc0a981bb0896)) (q (w 0x19242ac861f006a 0xe240ad40558052 0x6ec225864b00aa 0x156401a856f02a6) (w 0x1c014861f0c92 0x133c30f40078bb2 0x156400380230c92 0x13ea014c02f000f))))) (q (q (q (q (w 0xa40eb8765006e 0xbe1d782848053 0x3ec07c80bd00c5 0x8f403181c8806b) (w 0x394354803501b6 0x1c03485d90296 0xae325802b006f 0x192c01580970c91)) (q (w 0x6c22c402b8c6e 0xe3c0448087059a 0xedc0c180d1023e 0x1a8c39082090526) (w 0x12cc25a849f08d6 0x79c0a38317095a 0x6e122813b03ee 0x6c29c804106a9))) (q (q (w 0xbc0c884fb05ba 0xacc32285f70046 0x6e0038069006e 0x6c06181670c91) (w 0xf7401b813b048a 0x18fc31b81a30056 0x18fc1ee80368037 0x97c22681ba8057)) (q (w 0x1a400d81a3029a 0xc2015c02b000e 0xac005823d01e2 0x6c0d1814d0136) (w 0x2e344800700d2 0x13c425b81bd0c91 0xdc09d82450776 0x18dc3078023062a)))) (q (q (w 0x354104401b88b6 0x1bd428c84a7035a 0xae117824503ee 0x1dc4004804308d9) (w 0x192c1d487bf04f2 0x17dc011802b005f 0x1a40a6800b04be 0xae054801b000e)) (q (w 0x92c37a869305b1 0x57c21a4031845e 0x118c33582090076 0x149428f817d094e) (w 0x7dc21186550dca 0x3b84aa 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8301998714000675643416),(1,67),(2,6247192627680624563893411040509956),(3,118207701516341),(4,1013422626637553797),(5,126458266583093),(6,61662633274270412191080488),(7,828759099600601128),(8,69827108970521),(9,123709890871453),(10,123703179010133),(11,9445881507354093265041),(12,9798992004),(13,1008924527453732917),(14,2089081),(15,7896035213850524721288),(16,38388007003776739223183426),(17,118205553811509),(18,52),(19,16948995741287983082754509038550065156),(20,69823399088028914752593961),(21,4361213278584182757635176689631253),(22,1148541614467588249),(23,314458295933541889834249856854192924065832),(24,4686035995257544810537),(25,1040449724912705576),(26,6789122481387425939496),(27,968339894877724712),(28,4686017988557764313153),(29,2576175536713586110961455611682857),(30,3732359554130909231241624115912721),(31,1157548813655277761),(34,77379554359468630515884072),(35,2535563670042060123995713290108953),(36,515045020912137318816900251688),(37,1040455223679312073),(38,77380661164105354695614504),(39,37389040621141373728882170702261583913),(40,103371053684300245210218518),(41,60755865068526755334267016),(43,20771337592410081520240224394729955334),(44,900799098364567561),(45,140203168571432),(47,15938549880221713530900),(49,84122438541352),(52,10469965877),(54,110510650499112),(55,110511187370024),(57,210015244607553),(60,10330721645971466559493),(61,13422788729),(62,9445881510652964102334),(63,544953148775776276),(65,58337681405931762861875240),(69,13422764129),(71,1441221704109490201),(73,6789122479187261702276),(76,130869245464505973024653331),(82,572025880273395757),(86,1013427576855535702),(88,106115288473640),(93,15033172055),(111,1711436583985127484),(112,4612068869479248314397),(127,1013428127148482695),(130,562997786539630624),(133,123709689569481),(138,124826092151012864009969687),(149,1753212),(150,47833118318621),(164,8117414155484079988869),(170,15034138720),(174,32039744336102603455168565),(177,1013427576855535701),(182,463918595878305799),(185,11074052136),(189,309517049491786097645614063637),(191,2150190459932442673652468245798932),(192,572024229797994543),(197,572025880273494069),(198,12886417449),(199,3468379745757778223129),(208,1396185707835727894),(216,1540284404982276118),(217,38387896201692564689485856),(219,139653076934741),(222,11806479192865823432736),(224,1144038014772559993),(227,140200686117036),(228,7121271961105254645893),(231,68727530594397),(233,139654017458353),(236,8053858397),(246,106114751766568),(253,8322211925),(257,93097618525725993520513029),(271,4686036004053637832729),(275,1013422629590696072),(280,562985691106189332),(285,1144041313375207625),(294,9445746397715132653721),(297,1540278906820091926),(305,549486988999696413),(306,4686035980413936508948),(316,122060220342404),(319,4612240021110173220910),(320,572025877857476637),(321,9408852909568585900185),(324,117655798030431),(333,170161290184051369954878238237849739968556),(335,32039744336098754963087385),(343,4612122915425703338009),(349,1585320401323089999),(356,544988887534706717),(367,905298849701363728),(372,2211045119104011747347490360803356),(469,1148541615004549240),(495,3394592769462939885590),(508,37782953658532082238308398),(543,11806479192865823432752),(551,3468379745756368805908),(561,3547445),(562,69827377963105),(572,563003285574426689),(573,3547417),(591,3383607),(593,3137847),(595,3547447),(603,3547457),(604,127008694264015),(616,707149264137011320),(620,3449175),(625,15503769639),(634,37782953658532082641051652),(637,119860593524856),(645,1040471),(646,69827377684533),(648,9408852908468268966041),(650,1535832482132697113),(654,170430141308981),(703,83570937307169),(706,1143980832315859029),(709,563017031751532604),(746,126456723087424),(752,210015244632161),(756,1878068121400131637),(765,3468379744108309430294),(766,170428463464473),(767,188022998622293),(772,15436677241),(811,1540282755446382614),(817,3383639),(821,3416445),(825,170437120811061),(826,1265563178176757782),(828,139651399532665),(831,1531274456680013844),(834,188022327517254),(838,3137913),(842,833250051756654632),(843,127008023060646),(844,9408852909568585900192),(853,126454038732824),(857,828754151395762311),(868,120410550632592),(869,3514709),(886,170428463489062),(889,8302034753246343700625),(890,1711437685778513980),(899,15385147558010427047996),(905,27808430166941764950343700),(906,170427658059801),(915,1720444885033214017),(922,14020088505352482988085),(924,3468402264857574031380),(927,31133234447846165530722324),(928,210015244755031),(932,1540298698834763798),(937,130857387614409),(938,1040449725382860936),(943,109961632751644),(951,1585320401457348681),(952,1013431426018943096),(957,572025880273862718),(969,455610297135120750267429519413)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2516497,get4 s2516497 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2516497 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0x524030826b0391 0xf0c1e080090652 0x1dc401d838904f2 0x1924325861f0972) (w 0x8c2ec8037005a 0x53400586450bee 0xb600380690036 0x99201bc6c90781)) (q (w 0x1924122861f0056 0x534005802f005a 0xb412f800700d2 0xab41a7402b8036) (w 0x13c01b402f8752 0x24017877109f6 0xc432583a904f2 0xb412f802b0c92))) (q (q (w 0x6c0a6800b0046 0x1a004c00700d2 0x1e00580090066 0x2c00482a70051) (w 0xbdc13f4007800e 0x1c285862c8013 0x19d4073400b8c96 0x1641c480cb0262)) (q (w 0x54c00b83c30a72 0xddc31b856f0896 0x187c0ec80b3065a 0x156400385d90c5a) (w 0x5e1b2800b0c92 0x1c4a00dc0070511 0xcb414f87390236 0x17dc067861f0166)))) (q (q (q (w 0x1564003862d0c8a 0xabc30f4017802e 0x8e003862d0c92 0x15bc0a986990015) (w 0xcb40fb864901c2 0x1764003862d0c3e 0xcec28a807c8053 0x15bc01483650026)) (q (w 0x187c059832d01c2 0x7dc003862d0c92 0x1764005844b0ab2 0x14e416f80488053) (w 0x113c2b781270262 0x2cc196818f01c2 0xe941d5810b0c3e 0x8c31b80290712))) (q (q (w 0x1764005855903ee 0x18b431f8649002e 0x46c02b4017800e 0x80c0024023873a) (w 0x137404c847b08c6 0x8c2278657022e 0x19142fb829f02fe 0xcb40b680b3019e)) (q (w 0xda4003862d03ee 0x5c324861f06ea 0xf7c30f40058ab2 0x18b42ac80cf000a) (w 0x15fc0234005800e 0x17dc002861f03f6 0x1564003862d0c8a 0x1bd41748432800b))))) (q (q (q (q (w 0x1d2421a40178846 0x13a4273866b0cc6 0x6c30f836d0ede 0x1c31686490c1e) (w 0x10dc15d84f48047 0x19ac38384e701be 0x1ce405b84d70cc6 0x18b41c9836d0bfe)) (q (w 0x8c159861f000e 0x35c31640238c92 0x83a011c023000e 0xa61fc825109c6) (w 0x106414a82970862 0x6c41a283490c7e 0x129c335866300a2 0x1dbc27884e909ce))) (q (q (w 0x17dc0fb80d7039e 0x8c32482290c1e 0xae003862d0726 0x14e425386730105) (w 0x8842ff803d09ba 0x187c1b680070c5a 0x52c015869500de 0x176401182370ade)) (q (w 0x17ea015c649000a 0xcb41b6873902f6 0x19140fb80d70c3e 0x6c01180070c5a) (w 0x7ea00dc02b0c92 0x18b400d861f08f2 0xa431f401b800e 0x1a1439f8253052a)))) (q (q (q (w 0x129c3318517086e 0x109421384cb0d96 0x17dc131867f00be 0x2d4196823703ee) (w 0x1c31680d706ee 0x183c037801e8047 0x1c2b7861f0046 0x192400281590d2a)) (q (w 0x7e00d86370bb2 0x13402281ed038d 0xa60db803f0047 0xf5416181d3001d) (w 0x83c1a583cf0c7e 0x148425385e909b2 0x9541cf85250a3e 0x7dc32584230e82))) (q (q (w 0x14c06b832d0c92 0x1bc07e84d10d66 0x1a54316861f0052 0x17640ac8007003e) (w 0x3e002801b0c6e 0x7c007844b0045 0x1a542ec801b0c6e 0x4b42b7400f800a)) (q (w 0x7e003800f0c5a 0x187c0fd822f02b9 0x3c31686450c1e 0x2421a4023800e) (w 0x1bcc1b280130e6a 0x192c04a80770756 0x1c9c19281dd03be 0x12b42928539087e)))))) (q (q (q (q (q (w 0x127c25381370cd6 0x147412281050942 0x1bc30f81fb045e 0x17dc00f814d0046) (w 0x18dc00280070c5a 0x32004c00f0036 0x361488173044e 0x3e30783e50011)) (q (w 0x112c141824d0025 0xc7c1bf85108027 0x412009c0130756 0x1c3168539026e) (w 0x192400580130bb2 0x1400d863700d2 0x6343c9401f801e 0x8bc00480070c5a))) (q (q (w 0x192400580130bb2 0x6c31b8069029a 0x3c002801f00d6 0x12003c3e1000b) (w 0x7432140098022 0x3e00e864c8017 0x18ea008c01d0bb9 0x240074013803a)) (q (w 0xf8c002400f800a 0x7e1ec80048037 0x184a011c01d0c45 0x9c0764029803a) (w 0x1c542fe807900fe 0x129c23d81350192 0x140fb84210a0e 0x12013c01f0006)))) (q (q (q (w 0x1b43aa402b8046 0x12c098810b0a76 0x2cc00e816300fe 0x9c00980c90056) (w 0x4400280070052 0x7c0054011800a 0x2600280090022 0x19ac1cd83a1002d)) (q (w 0x92c25783e90366 0x8bc099808f043e 0x3c21180ab0166 0x2cc2f18009004e) (w 0x8c405980050046 0x1742004c00f0012 0xf8c004400f815a 0x12e411d4009800a))) (q (q (w 0x1c2a68005003a 0x1435580090aa2 0x128c37640118012 0x1a5c1fe81790bc2) (w 0x1c2a682550ea6 0x742ae80110aa6 0x1aac00480050aa2 0x2008c009000a)) (q (w 0x153400280110682 0x242a980070012 0x153c010855c8003 0x242ab8003003a) (w 0x242ad80050002 0x1e0c580048003 0x740e0818b001d 0x260aa862f000a))))) (q (q (q (q (w 0x7433c80070c21 0x141f080010066 0x18c0e480188023 0x4e01a80db01ba) (w 0x56405882810ebe 0x180c00885cd00f6 0x7401986790c0e 0x400283e10012)) (q (w 0x2c00386408013 0x24a003c009000a 0x17540ac80b1001a 0x182403780ff000e) (w 0x1400486330c4e 0x2c400940078002 0x143431040098002 0x2ec00a801d0c46))) (q (q (w 0x1194005c005000e 0x22006c005079a 0xcc04540098296 0x188c2ff86308023) (w 0x108427e8663003a 0x341e6800b000a 0x2c00080110256 0x552005c005079a)) (q (w 0x16c31181c10b0a 0x3628580050016 0xa6c0de81150341 0xdd420284b7094e) (w 0x162c3bd850709fa 0x7dc0018421014a 0x8bc00284230302 0x18c43138629048e)))) (q (q (q (w 0x1854002800b00b6 0x840aa4011801a 0x18540018011001e 0x16c00686310c52) (w 0x3609580050016 0xe4210868d00e5 0x1a001c0050006 0xd04001800787b2)) (q (w 0x2c2ea8005001a 0xf643214003800a 0x740058003001f 0x240004003800a) (w 0xb2430c4001801a 0x2c1cb801f0ada 0x3c0018001000a 0x6002801d0016))) (w 0x341a080070009 0x12801b0002 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H4 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h27 h28 h44 h52 h56 h58 h59 h64 h91 h108 h114 h120 h122
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u114 Z2974 114) 121) 122)
  have u126 := (R u122 (R u121 (R u114 Z2977 114) 121) 122)
  have u106 := (R u122 (R u121 (R u114 Z2980 114) 121) 122)
  have u90 := (R u122 (R u121 (R u114 Z2981 114) 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2516497 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z1311 u28 28) u58 58),(R u56 Z2814 56),Z4102⟩,⟨(R (R Z352 u69 69) u79 79),(R u37 (R u1 Z1678 1) 37),Z3491,(R (R Z352 u69 69) u79 79)⟩,⟨Z651,(R u101 Z1985 101),Z3860,Z651⟩,⟨(R u27 Z954 27),(R (R Z2376 u106 106) u126 126),Z3994,(R u27 Z954 27)⟩⟩,⟨⟨(R u1 Z39 1),Z1500,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R (R Z4122 u106 106) u126 126)⟩,⟨Z459,Z1788,Z3574,Z459⟩,⟨(R u15 Z743 15),Z2050,Z3883,(R u15 Z743 15)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u15 Z2402 15),(R Z4023 u106 106),(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u1 Z103 1),Z1553,(R (R Z3236 u59 59) u64 64),(R Z4152 u126 126)⟩,⟨(R (R Z510 u90 90) u106 106),(R (R Z1868 u108 108) u116 116),Z3661,(R (R Z510 u90 90) u106 106)⟩,⟨Z793,Z2170,Z3921,Z793⟩,⟨(R u85 Z1111 85),(R Z2483 u108 108),(R Z4044 u90 90),(R u85 Z1111 85)⟩⟩,⟨⟨Z178,Z1609,Z3337,Z178⟩,⟨(R (R Z563 u79 79) u91 91),(R u37 Z1907 37),Z3742,(R (R Z563 u79 79) u91 91)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z2317 101),(R Z3944 u90 90),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u56 Z1197 56),(R u56 (R u52 Z2664 52) 56),Z4080,(R u56 Z1197 56)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R (R (R u27 Z1364 27) u28 28) u59 59),Z2849,Z4107⟩,⟨Z378,Z1723,Z3505,Z378⟩,⟨Z671,(R u101 Z1997 101),Z3866,Z671⟩,⟨Z972,Z2382,Z4000,Z972⟩⟩,⟨⟨(R u65 Z62 65),Z1507,(R u57 Z3117 57),Z4127⟩,⟨Z469,Z1800,Z3589,Z469⟩,⟨(R u15 Z778 15),(R Z2060 u120 120),Z3899,(R u15 Z778 15)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2414,Z4028,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u65 Z117 65),(R u15 Z1561 15),(R (R Z3263 u123 123) u125 125),(R (R Z4165 u124 124) u126 126)⟩,⟨(R u27 (R u15 Z518 15) 27),(R u37 Z1878 37),Z3670,(R u27 (R u15 Z518 15) 27)⟩,⟨Z814,(R (R Z2195 u44 44) u59 59),Z3926,Z814⟩,⟨(R u21 Z1132 21),(R Z2487 u108 108),Z4065,(R u21 Z1132 21)⟩⟩,⟨⟨Z184,(R (R Z1632 u28 28) u64 64),Z3384,Z184⟩,⟨(R (R Z588 u28 28) u44 44),(R u37 Z1913 37),Z3759,(R (R Z588 u28 28) u44 44)⟩,⟨Z883,Z2335,(R Z3950 u106 106),Z883⟩,⟨Z1213,(R u37 (R u21 Z2710 21) 37),Z4084,Z1213⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1437,(R Z2856 u120 120),(R Z4112 u126 126)⟩,⟨Z403,(R u114 Z1754 114),Z3524,Z403⟩,⟨Z721,(R u56 Z2019 56),Z3874,Z721⟩,⟨(R u52 Z996 52),Z2387,(R Z4012 u124 124),(R u52 Z996 52)⟩⟩,⟨⟨(R u65 Z67 65),Z1515,(R (R Z3179 u58 58) u64 64),Z4132⟩,⟨Z474,Z1811,Z3616,Z474⟩,⟨(R u15 Z782 15),(R u57 Z2074 57),Z3905,(R u15 Z782 15)⟩,⟨(R u21 Z1080 21),Z2435,(R Z4035 u90 90),(R u21 Z1080 21)⟩⟩,⟨⟨(R u65 Z128 65),(R u27 (R u15 Z1570 15) 27),Z3318,(R u65 Z128 65)⟩,⟨(R u27 (R u15 Z524 15) 27),(R u101 Z1890 101),Z3713,(R u27 (R u15 Z524 15) 27)⟩,⟨Z818,(R (R Z2218 u105 105) u108 108),Z3930,Z818⟩,⟨(R u85 Z1158 85),(R (R (R Z2641 u113 113) u116 116) u123 123),Z4069,(R u85 Z1158 85)⟩⟩,⟨⟨Z284,Z1655,Z3412,Z284⟩,⟨Z594,(R u101 Z1935 101),Z3764,Z594⟩,⟨(R u114 Z922 114),Z2343,(R Z3959 u126 126),(R u114 Z922 114)⟩,⟨Z1222,(R u101 (R u85 Z2736 85) 101),Z4090,Z1222⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u21 Z1452 21),(R u57 Z2924 57),(R Z4117 u106 106)⟩,⟨Z429,Z1773,Z3566,Z429⟩,⟨(R u15 Z730 15),Z2042,Z3879,(R u15 Z730 15)⟩,⟨(R Z1038 u116 116),(R u15 Z2395 15),Z4019,(R Z1038 u116 116)⟩⟩,⟨⟨(R u1 Z90 1),Z1521,Z3211,(R Z4139 u126 126)⟩,⟨Z480,Z1851,Z3620,Z480⟩,⟨(R u15 Z786 15),(R (R Z2138 u44 44) u58 58),(R Z3915 u124 124),(R u15 Z786 15)⟩,⟨(R u85 Z1106 85),(R (R Z2460 u44 44) u64 64),(R (R Z4039 u90 90) u106 106),(R u85 Z1106 85)⟩⟩,⟨⟨Z159,Z1583,Z3327,Z159⟩,⟨(R u27 Z532 27),(R u101 Z1898 101),Z3719,(R u27 Z532 27)⟩,⟨Z822,(R u37 Z2278 37),(R Z3937 u124 124),Z822⟩,⟨(R u85 Z1170 85),(R u56 (R u52 Z2652 52) 56),(R Z4076 u124 124),(R u85 Z1170 85)⟩⟩,⟨⟨Z291,Z1659,Z3437,Z291⟩,⟨(R Z614 u108 108),(R u37 Z1960 37),Z3835,(R Z614 u108 108)⟩,⟨Z936,Z2351,Z3989,Z936⟩,⟨(R u57 Z1242 57),(R u56 Z2768 56),(R Z4098 u124 124),(R u57 Z1242 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z1312 u28 28) u58 58),(R u56 Z2815 56),(R Z4103 u106 106)⟩,⟨Z359,(R u101 (R u65 Z1692 65) 101),Z3495,Z359⟩,⟨Z654,(R u101 Z1986 101),Z3861,Z654⟩,⟨(R u27 Z956 27),(R (R Z2378 u106 106) u126 126),(R Z3996 u106 106),(R u27 Z956 27)⟩⟩,⟨⟨(R u1 Z43 1),Z1501,(R u57 Z3106 57),(R Z4123 u106 106)⟩,⟨Z462,Z1796,Z3575,Z462⟩,⟨(R u15 Z745 15),Z2052,Z3885,(R u15 Z745 15)⟩,⟨(R u85 Z1060 85),Z2409,Z4024,(R u85 Z1060 85)⟩⟩,⟨⟨(R u1 Z104 1),(R u15 Z1556 15),(R (R Z3258 u123 123) u125 125),Z4153⟩,⟨Z512,(R (R Z1869 u108 108) u116 116),Z3665,Z512⟩,⟨Z794,(R (R Z2191 u44 44) u59 59),Z3922,Z794⟩,⟨(R u85 Z1112 85),(R Z2484 u108 108),(R (R Z4047 u90 90) u124 124),(R u85 Z1112 85)⟩⟩,⟨⟨Z181,(R (R Z1628 u28 28) u64 64),Z3339,Z181⟩,⟨(R (R Z564 u79 79) u91 91),(R u37 Z1908 37),Z3746,(R (R Z564 u79 79) u91 91)⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R Z2325 u105 105) u125 125),Z3946,(R u21 (R u1 Z847 1) 21)⟩,⟨Z1199,(R u56 (R u52 Z2665 52) 56),(R Z4081 u106 106),Z1199⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R (R u27 Z1365 27) u28 28) u59 59),Z2850,Z4108⟩,⟨Z400,Z1727,Z3519,Z400⟩,⟨Z699,(R u101 Z1998 101),Z3868,Z699⟩,⟨(R Z983 u91 91),Z2383,Z4003,(R Z983 u91 91)⟩⟩,⟨⟨(R u65 Z63 65),Z1511,(R u57 Z3118 57),Z4128⟩,⟨Z471,Z1801,Z3598,Z471⟩,⟨(R u15 Z779 15),(R Z2061 u120 120),Z3900,(R u15 Z779 15)⟩,⟨Z1076,Z2416,(R Z4031 u124 124),Z1076⟩⟩,⟨⟨(R u65 Z118 65),(R u15 Z1563 15),Z3300,(R Z4166 u124 124)⟩,⟨(R u15 Z519 15),(R u37 Z1882 37),Z3707,(R u15 Z519 15)⟩,⟨Z815,(R Z2196 u59 59),Z3927,Z815⟩,⟨(R u21 Z1133 21),(R (R u114 (R Z2590 u113 113) 114) u116 116),Z4066,(R u21 Z1133 21)⟩⟩,⟨⟨Z185,Z1645,Z3395,Z185⟩,⟨(R (R Z589 u28 28) u44 44),(R u101 Z1932 101),Z3760,(R (R Z589 u28 28) u44 44)⟩,⟨Z894,Z2340,Z3951,Z894⟩,⟨Z1216,(R u37 (R u21 Z2716 21) 37),Z4085,Z1216⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z1442 u90 90) u91 91) u124 124),(R u56 (R u52 Z2860 52) 56),Z4113⟩,⟨Z404,(R Z1760 u106 106),Z3525,Z404⟩,⟨Z723,(R u56 Z2025 56),Z3875,Z723⟩,⟨Z1020,(R u15 Z2389 15),(R Z4014 u126 126),Z1020⟩⟩,⟨⟨(R u65 Z68 65),Z1516,(R (R Z3180 u58 58) u64 64),Z4134⟩,⟨Z475,Z1818,Z3617,Z475⟩,⟨(R u15 Z783 15),(R u57 Z2076 57),Z3906,(R u15 Z783 15)⟩,⟨(R u21 Z1081 21),(R (R Z2456 u44 44) u64 64),(R Z4036 u90 90),(R u21 Z1081 21)⟩⟩,⟨⟨(R u65 Z129 65),(R u27 Z1571 27),Z3321,(R u65 Z129 65)⟩,⟨(R u27 Z528 27),(R u101 Z1891 101),Z3715,(R u27 Z528 27)⟩,⟨Z819,(R (R (R Z2219 u105 105) u108 108) u123 123),Z3931,Z819⟩,⟨(R u85 Z1159 85),(R (R (R Z2642 u113 113) u116 116) u123 123),Z4070,(R u85 Z1159 85)⟩⟩,⟨⟨Z285,Z1656,Z3432,Z285⟩,⟨Z599,(R u101 Z1938 101),Z3823,Z599⟩,⟨(R u114 Z925 114),Z2345,Z3982,(R u114 Z925 114)⟩,⟨Z1225,(R u101 (R u85 Z2742 85) 101),Z4091,Z1225⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1470,(R u57 Z2925 57),(R Z4118 u106 106)⟩,⟨(R u65 Z434 65),Z1774,Z3569,(R u65 Z434 65)⟩,⟨(R u15 Z734 15),Z2044,Z3880,(R u15 Z734 15)⟩,⟨(R Z1039 u116 116),(R u15 Z2398 15),Z4020,(R Z1039 u116 116)⟩⟩,⟨⟨(R u1 Z91 1),Z1529,(R (R Z3232 u59 59) u64 64),Z4140⟩,⟨Z481,Z1857,Z3632,Z481⟩,⟨(R u15 Z787 15),(R (R Z2140 u44 44) u58 58),Z3917,(R u15 Z787 15)⟩,⟨(R u85 Z1107 85),(R (R Z2461 u44 44) u64 64),(R Z4040 u90 90),(R u85 Z1107 85)⟩⟩,⟨⟨Z164,Z1588,Z3328,Z164⟩,⟨Z542,(R u101 (R Z1904 u69 69) 101),Z3722,Z542⟩,⟨Z823,(R u37 Z2287 37),(R Z3938 u126 126),Z823⟩,⟨(R u85 Z1171 85),(R u56 (R u52 Z2653 52) 56),(R Z4077 u126 126),(R u85 Z1171 85)⟩⟩,⟨⟨(R Z296 u69 69),(R u37 (R u1 Z1666 1) 37),Z3439,(R Z296 u69 69)⟩,⟨(R Z616 u108 108),(R u37 Z1961 37),Z3854,(R Z616 u108 108)⟩,⟨(R u27 Z941 27),Z2353,Z3990,(R u27 Z941 27)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R (R Z2803 u120 120) u126 126),(R Z4099 u126 126),(R u57 (R u27 Z1248 27) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z1314 u28 28) u58 58),Z2823,Z4104⟩,⟨Z363,(R u101 (R u65 Z1698 65) 101),Z3498,Z363⟩,⟨(R (R Z666 u69 69) u79 79),(R u101 Z1987 101),Z3863,(R (R Z666 u69 69) u79 79)⟩,⟨Z959,(R (R Z2380 u106 106) u126 126),Z3997,Z959⟩⟩,⟨⟨(R u1 Z44 1),Z1503,(R u57 Z3111 57),Z4124⟩,⟨Z463,Z1797,Z3578,Z463⟩,⟨(R u15 Z748 15),Z2055,Z3886,(R u15 Z748 15)⟩,⟨(R u85 Z1062 85),Z2411,Z4025,(R u85 Z1062 85)⟩⟩,⟨⟨(R u65 Z115 65),(R u27 (R u15 Z1559 15) 27),(R (R Z3260 u123 123) u125 125),(R Z4156 u124 124)⟩,⟨(R u15 Z513 15),(R (R Z1870 u108 108) u116 116),Z3666,(R u15 Z513 15)⟩,⟨Z796,(R (R Z2193 u44 44) u59 59),(R Z3923 u90 90),Z796⟩,⟨(R u21 Z1130 21),Z2485,(R (R Z4048 u90 90) u126 126),(R u21 Z1130 21)⟩⟩,⟨⟨Z182,(R (R Z1629 u28 28) u64 64),Z3341,Z182⟩,⟨Z565,(R u37 Z1910 37),Z3756,Z565⟩,⟨(R u85 (R u65 Z862 65) 85),Z2329,Z3947,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u56 Z1200 56),(R u56 (R u52 Z2666 52) 56),(R Z4082 u106 106),(R u56 Z1200 56)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R (R u27 Z1366 27) u28 28) u59 59),(R Z2853 u120 120),Z4109⟩,⟨Z401,(R Z1735 u50 50),Z3521,Z401⟩,⟨Z719,(R u101 Z2000 101),Z3870,Z719⟩,⟨Z989,Z2385,Z4004,Z989⟩⟩,⟨⟨(R u65 Z64 65),Z1512,Z3129,(R Z4130 u124 124)⟩,⟨Z472,Z1808,Z3614,Z472⟩,⟨(R u15 Z780 15),(R u57 Z2067 57),(R Z3901 u90 90),(R u15 Z780 15)⟩,⟨(R u21 Z1077 21),Z2420,(R Z4032 u126 126),(R u21 Z1077 21)⟩⟩,⟨⟨(R u65 Z125 65),(R u27 Z1566 27),(R (R (R Z3312 u120 120) u124 124) u126 126),(R Z4167 u126 126)⟩,⟨(R u27 Z520 27),(R u37 (R Z1888 u5 5) 37),Z3708,(R u27 Z520 27)⟩,⟨Z816,Z2214,Z3928,Z816⟩,⟨(R u21 Z1140 21),Z2594,Z4067,(R u21 Z1140 21)⟩⟩,⟨⟨Z186,Z1650,Z3401,Z186⟩,⟨(R (R Z590 u28 28) u44 44),(R u101 Z1933 101),Z3762,(R (R Z590 u28 28) u44 44)⟩,⟨Z897,Z2341,Z3954,Z897⟩,⟨Z1219,(R u37 (R u21 Z2719 21) 37),Z4086,Z1219⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z1443 u90 90) u91 91) u124 124),(R u56 Z2863 56),(R Z4114 u106 106)⟩,⟨Z405,Z1765,Z3563,Z405⟩,⟨(R u15 Z725 15),(R u56 Z2028 56),Z3876,(R u15 Z725 15)⟩,⟨Z1021,(R u15 Z2391 15),Z4016,Z1021⟩⟩,⟨⟨Z87,Z1518,(R (R Z3181 u58 58) u64 64),Z4136⟩,⟨Z478,Z1822,Z3618,Z478⟩,⟨(R u15 Z784 15),(R u57 Z2080 57),(R Z3907 u106 106),(R u15 Z784 15)⟩,⟨(R u21 Z1083 21),(R (R Z2458 u44 44) u64 64),(R Z4037 u90 90),(R u21 Z1083 21)⟩⟩,⟨⟨Z141,(R u27 (R u15 Z1572 15) 27),Z3322,Z141⟩,⟨(R u27 (R u15 Z529 15) 27),(R u101 Z1894 101),Z3716,(R u27 (R u15 Z529 15) 27)⟩,⟨Z820,(R (R (R Z2220 u105 105) u108 108) u123 123),Z3933,Z820⟩,⟨(R u85 Z1168 85),(R (R Z2643 u113 113) u116 116),Z4072,(R u85 Z1168 85)⟩⟩,⟨⟨Z287,Z1657,Z3433,Z287⟩,⟨Z612,(R u101 Z1941 101),Z3830,Z612⟩,⟨(R u114 Z928 114),Z2346,(R Z3984 u90 90),(R u114 Z928 114)⟩,⟨(R Z1230 u120 120),Z2753,Z4092,(R Z1230 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1481 85),(R u57 Z2928 57),(R Z4119 u106 106)⟩,⟨(R u65 Z437 65),Z1783,Z3570,(R u65 Z437 65)⟩,⟨(R u15 Z740 15),Z2046,Z3881,(R u15 Z740 15)⟩,⟨(R Z1040 u116 116),(R u15 Z2400 15),Z4021,(R Z1040 u116 116)⟩⟩,⟨⟨(R u1 Z92 1),Z1540,(R (R Z3233 u59 59) u64 64),Z4149⟩,⟨Z486,(R (R Z1865 u108 108) u116 116),Z3639,Z486⟩,⟨Z788,(R (R Z2141 u44 44) u58 58),Z3918,Z788⟩,⟨(R u85 Z1108 85),Z2476,(R Z4041 u90 90),(R u85 Z1108 85)⟩⟩,⟨⟨Z175,(R (R Z1600 u79 79) u91 91),Z3331,Z175⟩,⟨Z547,Z1905,Z3724,Z547⟩,⟨Z830,Z2299,Z3939,Z830⟩,⟨Z1182,(R u56 (R u52 Z2654 52) 56),Z4078,Z1182⟩⟩,⟨⟨Z300,(R u37 (R u1 Z1672 1) 37),Z3467,Z300⟩,⟨(R Z617 u108 108),(R u37 Z1969 37),Z3858,(R Z617 u108 108)⟩,⟨(R u27 Z944 27),Z2359,Z3991,(R u27 Z944 27)⟩,⟨(R u57 (R u27 Z1251 27) 57),Z2806,(R Z4100 u126 126),(R u57 (R u27 Z1251 27) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R u27 Z1363 27) u28 28) u59 59),Z2824,Z4105⟩,⟨Z377,Z1712,Z3500,Z377⟩,⟨(R (R Z670 u69 69) u79 79),(R u101 Z1988 101),Z3864,(R (R Z670 u69 69) u79 79)⟩,⟨Z969,(R (R Z2381 u106 106) u126 126),Z3998,Z969⟩⟩,⟨⟨(R u1 Z45 1),Z1504,(R u57 Z3112 57),Z4126⟩,⟨Z465,Z1799,Z3579,Z465⟩,⟨Z777,(R Z2058 u120 120),Z3896,Z777⟩,⟨(R u85 Z1066 85),Z2413,Z4027,(R u85 Z1066 85)⟩⟩,⟨⟨(R u65 Z116 65),(R u27 Z1560 27),(R Z3261 u125 125),(R Z4157 u124 124)⟩,⟨(R u27 Z515 27),(R u37 Z1873 37),Z3668,(R u27 Z515 27)⟩,⟨Z797,(R (R Z2194 u44 44) u59 59),Z3925,Z797⟩,⟨(R u21 Z1131 21),(R Z2486 u108 108),(R Z4049 u90 90),(R u21 Z1131 21)⟩⟩,⟨⟨Z183,(R (R Z1631 u28 28) u64 64),Z3351,Z183⟩,⟨(R Z587 u44 44),(R u37 Z1911 37),Z3758,(R Z587 u44 44)⟩,⟨(R u85 (R u65 Z868 65) 85),Z2330,Z3949,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u56 Z1202 56),(R u52 Z2667 52),Z4083,(R u56 Z1202 56)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R u27 Z1367 27) u59 59),(R Z2855 u120 120),(R Z4111 u124 124)⟩,⟨Z402,(R u114 Z1750 114),Z3522,Z402⟩,⟨Z720,Z2011,Z3873,Z720⟩,⟨Z992,(R u15 Z2386 15),(R Z4011 u124 124),Z992⟩⟩,⟨⟨(R u65 Z65 65),Z1513,Z3168,(R Z4131 u126 126)⟩,⟨Z473,Z1809,Z3615,Z473⟩,⟨(R u15 Z781 15),(R u57 Z2070 57),Z3904,(R u15 Z781 15)⟩,⟨(R u21 Z1078 21),Z2425,Z4033,(R u21 Z1078 21)⟩⟩,⟨⟨(R u65 Z127 65),(R u15 Z1569 15),Z3317,(R u65 Z127 65)⟩,⟨(R u27 Z522 27),(R u101 Z1889 101),Z3710,(R u27 Z522 27)⟩,⟨Z817,(R (R (R Z2217 u105 105) u108 108) u123 123),(R Z3929 u106 106),Z817⟩,⟨(R u21 Z1142 21),Z2610,(R Z4068 u106 106),(R u21 Z1142 21)⟩⟩,⟨⟨Z187,Z1653,Z3410,Z187⟩,⟨(R (R Z591 u28 28) u44 44),(R u101 Z1934 101),Z3763,(R (R Z591 u28 28) u44 44)⟩,⟨(R Z906 u50 50),Z2342,(R Z3958 u124 124),(R Z906 u50 50)⟩,⟨Z1220,(R u37 (R u21 Z2720 21) 37),Z4089,Z1220⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u21 Z1449 21),(R u56 (R u52 Z2871 52) 56),(R Z4115 u106 106)⟩,⟨(R u1 Z408 1),Z1770,Z3564,(R u1 Z408 1)⟩,⟨(R u15 Z727 15),(R u56 Z2031 56),Z3878,(R u15 Z727 15)⟩,⟨(R Z1037 u116 116),(R u15 Z2392 15),(R Z4017 u90 90),(R Z1037 u116 116)⟩⟩,⟨⟨Z88,Z1519,(R (R Z3184 u58 58) u64 64),(R Z4138 u124 124)⟩,⟨Z479,Z1845,Z3619,Z479⟩,⟨(R u15 Z785 15),Z2135,Z3908,(R u15 Z785 15)⟩,⟨(R u21 Z1085 21),(R Z2459 u64 64),(R Z4038 u90 90),(R u21 Z1085 21)⟩⟩,⟨⟨Z150,(R u15 Z1573 15),Z3325,Z150⟩,⟨(R u27 (R u15 Z531 15) 27),(R u101 Z1895 101),Z3718,(R u27 (R u15 Z531 15) 27)⟩,⟨Z821,(R (R Z2222 u105 105) u123 123),Z3934,Z821⟩,⟨(R u85 Z1169 85),(R (R (R Z2644 u113 113) u116 116) u123 123),Z4073,(R u85 Z1169 85)⟩⟩,⟨⟨Z288,Z1658,Z3434,Z288⟩,⟨(R Z613 u108 108),Z1958,Z3833,(R Z613 u108 108)⟩,⟨(R Z930 u90 90),Z2348,Z3988,(R Z930 u90 90)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R u56 Z2767 56),(R Z4097 u124 124),(R u57 (R u27 Z1239 27) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z1496 u89 89) u125 125),(R (R (R u57 Z2929 57) u58 58) u59 59),(R (R Z4121 u106 106) u124 124)⟩,⟨(R u65 Z443 65),Z1785,Z3572,(R u65 Z443 65)⟩,⟨(R u15 Z742 15),Z2048,Z3882,(R u15 Z742 15)⟩,⟨(R Z1041 u116 116),(R u15 Z2401 15),Z4022,(R Z1041 u116 116)⟩⟩,⟨⟨(R u1 Z102 1),(R (R Z1548 u90 90) u126 126),(R (R Z3234 u59 59) u64 64),(R Z4151 u124 124)⟩,⟨Z496,(R Z1866 u108 108),Z3651,Z496⟩,⟨Z791,(R (R Z2143 u44 44) u58 58),Z3920,Z791⟩,⟨(R u85 Z1109 85),(R Z2482 u108 108),(R Z4043 u90 90),(R u85 Z1109 85)⟩⟩,⟨⟨Z176,Z1606,Z3333,Z176⟩,⟨(R (R Z561 u79 79) u91 91),(R u37 Z1906 37),Z3735,(R (R Z561 u79 79) u91 91)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z2311 101),Z3943,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u56 Z1191 56),(R u52 Z2656 52),Z4079,(R u56 Z1191 56)⟩⟩,⟨⟨(R Z323 u5 5),(R u37 (R u1 Z1677 1) 37),Z3488,(R Z323 u5 5)⟩,⟨Z618,(R u37 Z1972 37),Z3859,Z618⟩,⟨(R u27 Z945 27),Z2370,Z3993,(R u27 Z945 27)⟩,⟨(R (R Z1310 u28 28) u58 58),(R u56 Z2811 56),Z4101,(R (R Z1310 u28 28) u58 58)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
