import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s2719864 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375457) (lf 57349) (lf 57349)) (lf 92919941079177) (lf 7315529805) (lf 66528037642343)) (node (node (lf 110511187370117) (lf 131951059927056) (lf 110511187370117) (lf 110511187370117)) (lf 97318524493969) (lf 132506252353681) (lf 62129856946257)) (node (node (lf 46732801187861) (lf 15033172003) (lf 46732801187861) (lf 46732801187861)) (lf 139100905971885) (lf 123709622395033) (lf 141304224768237)) (node (node (lf 85837127663781805736230924) (lf 123158724870216) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 8412670170696942895236) (lf 69825364353055) (lf 3277083))) (node (node (node (lf 4630585349) (lf 3457383) (lf 4630585349) (lf 4630585349)) (lf 483375) (lf 1695823) (lf 136904835670185)) (node (node (lf 112711552868493) (lf 10201382936) (lf 112711552868493) (lf 112711552868493)) (lf 11289668610479358230546) (lf 14698602707) (lf 9445818464107209818288)) (node (node (lf 117110136348821) (lf 15302197348) (lf 117110136348821) (lf 117110136348821)) (lf 17114325151) (lf 14832853203) (lf 141304358756543)) (node (node (lf 34636696870935) (lf 136353669906516) (lf 34636696870935) (lf 34636696870935)) (lf 927851487757353094) (lf 9371954918371161194702) (lf 3309875))) (node (node (node (lf 1543577607) (lf 3391859) (lf 1543577607) (lf 1543577607)) (lf 12685025453) (lf 13893165199) (lf 62129722662957)) (node (node (lf 96217938911367) (lf 123155772080156) (lf 96217938911367) (lf 96217938911367)) (lf 1098977826827436180) (lf 9003002018649834291348) (lf 1859795)) (node (node (lf 18143619768341) (lf 12080472116) (lf 18143619768341) (lf 18143619768341)) (lf 17181409456) (lf 123709890978005) (lf 17249050873)) (node (node (lf 53328528793625) (lf 131956428636256) (lf 53328528793625) (lf 53328528793625)) (lf 128107668906181) (lf 1153045214564942040) (lf 3375433))) (node (node (node (lf 13745036271621) (lf 3441023) (lf 13745036271621) (lf 13745036271621)) (lf 4228243471) (lf 101553901283135817486237712) (lf 69826572574823)) (node (node (lf 1543675923) (lf 123155906297886) (lf 1543675923) (lf 1543675923)) (lf 9224227824150620029082) (lf 119311441764553) (lf 141303956283625)) (node (node (lf 10404369013426501148690) (lf 835651) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 55531042086981) (lf 1826911) (lf 3326211)) (node (node (lf 99517145063557) (lf 17046683750) (lf 99517145063557) (lf 99517145063557)) (lf 745539) (lf 9003074085041039229124) (lf 3391829)))) (node (node (node (node (lf 548871) (lf 3490145) (lf 548871) (lf 548871)) (lf 128104447402121) (lf 7315496973) (lf 62129454227529)) (node (node (lf 110512261177481) (lf 85772107743256) (lf 110512261177481) (lf 110512261177481)) (lf 132503030849681) (lf 8855446076609906966672) (lf 13577312605488510795824)) (node (node (lf 117108257235091) (lf 1925155) (lf 117108257235091) (lf 117108257235091)) (lf 1564735) (lf 8265118743802991411352) (lf 139104127525053)) (node (node (lf 121508719730843) (lf 15772221512) (lf 121508719730843) (lf 121508719730843)) (lf 56630151028807) (lf 123710025195679) (lf 3522847))) (node (node (node (lf 9463472261) (lf 3309933) (lf 9463472261) (lf 9463472261)) (lf 1532077) (lf 6375989319) (lf 1117024664621220008)) (node (node (lf 918820095555379332) (lf 136349643374616) (lf 918820095555379332) (lf 918820095555379332)) (lf 1532083) (lf 1531274456545771588) (lf 1007699)) (node (node (lf 7822230218758660702340) (lf 16107503728) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 17114325167) (lf 14967070875) (lf 1153061708313116862)) (node (node (lf 86441664369572614550765582) (lf 125358687682646) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 57729796874311) (lf 1843297) (lf 3277117))) (node (node (node (lf 4764917767) (lf 3424633) (lf 4764917767) (lf 4764917767)) (lf 11611185293) (lf 8781650092566125265038) (lf 132507057823949)) (node (node (lf 927837190414786694) (lf 15771861020) (lf 927837190414786694) (lf 927837190414786694)) (lf 1458342) (lf 1540282755446358038) (lf 16980582645)) (node (node (lf 10330320810210796666888) (lf 16912908340) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 680003) (lf 139103053766813) (lf 141303956250849)) (node (node (lf 53328528777233) (lf 15301656676) (lf 53328528777233) (lf 53328528777233)) (lf 8560262142083443769540) (lf 1859683) (lf 3490121))) (node (node (node (lf 9739988966106397196292) (lf 85771570872336) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 16040468655) (lf 132506252353743) (lf 69826572574767)) (node (node (lf 12013707411) (lf 15771877406) (lf 12013707411) (lf 12013707411)) (lf 1423171021246398492) (lf 136904298930391) (lf 140754200461528)) (node (node (lf 102814874558611) (lf 1597547) (lf 102814874558611) (lf 102814874558611)) (lf 97926681115943859833552900) (lf 53332690001999) (lf 3547567)) (node (node (lf 125906229436549) (lf 16644923512) (lf 125906229436549) (lf 125906229436549)) (lf 1679555) (lf 9003074083391570215076) (lf 3359063)))) (node (node (node (node (lf 1204357) (lf 3342691) (lf 1204357) (lf 1204357)) (lf 128104984289417) (lf 14027432077) (lf 132506789388489)) (node (node (lf 1155085) (lf 98966247473176) (lf 1155085) (lf 1155085)) (lf 11879686289) (lf 5839167571) (lf 141303419363565)) (node (node (lf 86321931657349) (lf 17046683683) (lf 86321931657349) (lf 86321931657349)) (lf 1564859) (lf 9150593986187708924056) (lf 9445872513899808129212)) (node (node (lf 846763051944411276) (lf 139651399532616) (lf 846763051944411276) (lf 846763051944411276)) (lf 56630687948871) (lf 140202833862815) (lf 3326247))) (node (node (node (lf 10000375941) (lf 3285391) (lf 10000375941) (lf 10000375941)) (lf 1925307) (lf 7449731087) (lf 876643)) (node (node (lf 17043571204103) (lf 10469269532) (lf 17043571204103) (lf 17043571204103)) (lf 29140480991253) (lf 121510599237781) (lf 1666398938913718322)) (node (node (lf 47830433718291) (lf 12080144436) (lf 47830433718291) (lf 47830433718291)) (lf 17248542909) (lf 53332555817045) (lf 17249067261)) (node (node (lf 122058542669978) (lf 131955757547606) (lf 122058542669978) (lf 122058542669978)) (lf 12101532530700077023240) (lf 1585320401457348688) (lf 3350935))) (node (node (node (lf 13355786375) (lf 3539321) (lf 13355786375) (lf 13355786375)) (lf 15906218125) (lf 62128917192783) (lf 132507057627309)) (node (node (lf 97316510998665) (lf 139648446742556) (lf 97316510998665) (lf 97316510998665)) (lf 20938948632) (lf 119311441748167) (lf 16980549861)) (node (node (lf 14496768148) (lf 14227767363) (lf 14496768148) (lf 14496768148)) (lf 1728707) (lf 139103322218701) (lf 9482770506747171700960)) (node (node (lf 417827) (lf 136354743648356) (lf 417827) (lf 417827)) (lf 8560262142083443769480) (lf 1876069) (lf 3244363))) (node (node (node (lf 110510650499207) (lf 13087408144) (lf 110510650499207) (lf 110510650499207)) (lf 12819226767) (lf 132505178579145) (lf 110621361578709332567638062)) (node (node (lf 46730922074131) (lf 139648580960286) (lf 46730922074131) (lf 46730922074131)) (lf 139100906021045) (lf 136903762043033) (lf 8523833435)) (node (node (lf 120409073901723) (lf 16643981379) (lf 120409073901723) (lf 120409073901723)) (lf 125908377215173) (lf 53332689936415) (lf 3178765)) (node (node (lf 1368103) (lf 17047576702) (lf 1368103) (lf 1368103)) (lf 1794255) (lf 13208364209916567371814) (lf 3490135)))) (node (node (node (node (lf 1597587) (lf 3539301) (lf 1597587) (lf 1597587)) (lf 1044928033423917192) (lf 15906611405) (lf 128108474212521)) (node (node (lf 86321394720901) (lf 116558433779736) (lf 86321394720901) (lf 86321394720901)) (lf 132503030800529) (lf 5839151123) (lf 141303419314385)) (node (node (lf 117108257235077) (lf 13423149128) (lf 117108257235077) (lf 117108257235077)) (lf 1564831) (lf 8255168603) (lf 1720444884832075870)) (node (node (lf 8117414155484147122316) (lf 14227914836) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 118211393167559) (lf 140202699579599) (lf 3326251))) (node (node (node (lf 13221666949) (lf 3457393) (lf 13221666949) (lf 13221666949)) (lf 7315267629) (lf 16040730831) (lf 1925347)) (node (node (lf 113809185431687) (lf 13087506460) (lf 113809185431687) (lf 113809185431687)) (lf 134702322458773) (lf 8117540287063797563540) (lf 2007219)) (node (node (lf 47830836371475) (lf 117659824472116) (lf 47830836371475) (lf 47830836371475)) (lf 140750240579760) (lf 53332555767837) (lf 17249067249)) (node (node (lf 18144022470681) (lf 125359358771296) (lf 18144022470681) (lf 18144022470681)) (lf 119311039013063) (lf 1585320401323032608) (lf 3260741))) (node (node (node (lf 1122313) (lf 3416479) (lf 1122313) (lf 1122313)) (lf 4228259887) (lf 62128917192777) (lf 8855504637150434525356)) (node (node (lf 936845489248256140) (lf 13087522846) (lf 936845489248256140) (lf 936845489248256140)) (lf 8254873627) (lf 118761685926086) (lf 16443547829)) (node (node (lf 1269787) (lf 15033172035) (lf 1269787) (lf 1269787)) (lf 55530505183301) (lf 139103053717661) (lf 3227907)) (node (node (lf 55528894275589) (lf 1925222) (lf 55528894275589) (lf 55528894275589)) (lf 876621) (lf 13134568226422339960868) (lf 3359055))) (node (node (node (lf 84122371432581) (lf 123154966773776) (lf 84122371432581) (lf 84122371432581)) (lf 1450033) (lf 132505178579089) (lf 1144046262788374702)) (node (node (lf 29138736029701) (lf 1597475) (lf 29138736029701) (lf 29138736029701)) (lf 16980091061) (lf 136903762026697) (lf 16980599003)) (node (node (lf 1286173) (lf 17046683715) (lf 1286173) (lf 1286173)) (lf 117111747289221) (lf 69825364451359) (lf 3375385)) (node (node (lf 11342766215) (lf 16913465464) (lf 11342766215) (lf 11342766215)) (lf 1053962173398220994) (lf 1908841) (lf 3178845))))) (node (node (node (node (node (lf 286725) (lf 3408225) (lf 286725) (lf 286725)) (lf 128104447402149) (lf 6241755205) (lf 62129454243913)) (node (node (lf 110512261111941) (lf 136349106503696) (lf 110512261111941) (lf 110512261111941)) (lf 132503030849705) (lf 8855446076609906966728) (lf 62129856913489)) (node (node (lf 46732801122309) (lf 15301640227) (lf 46732801122309) (lf 46732801122309)) (lf 139100905971869) (lf 136904298930329) (lf 141304224653533)) (node (node (lf 86322065875085) (lf 125357748158536) (lf 86322065875085) (lf 86322065875085)) (lf 8412670172895966150788) (lf 105785658228184424664121374) (lf 3326235))) (node (node (node (lf 2483134469) (lf 3506535) (lf 2483134469) (lf 2483134469)) (lf 483363) (lf 5436465223) (lf 1117024664621449416)) (node (node (lf 95118293049477) (lf 10201423896) (lf 95118293049477) (lf 95118293049477)) (lf 1482931) (lf 14430134419) (lf 9445818464106941382832)) (node (node (lf 117110136283269) (lf 1376358) (lf 117110136283269) (lf 117110136283269)) (lf 12819325087) (lf 14832853147) (lf 1153061709118554334)) (node (node (lf 86441664234464075638292494) (lf 16913170516) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 963883583311200390) (lf 8265145767599913156766) (lf 3375413))) (node (node (node (lf 2617319431) (lf 3252619) (lf 2617319431) (lf 2617319431)) (lf 11879686285) (lf 16040845519) (lf 13429734148749316948012)) (node (node (lf 113810124955783) (lf 125354795368476) (lf 113810124955783) (lf 113810124955783)) (lf 1098981675319459988) (lf 1761367) (lf 1859763)) (node (node (lf 1677910037) (lf 15772057652) (lf 1677910037) (lf 1677910037)) (lf 1597507) (lf 139103322218715) (lf 141304224686305)) (node (node (lf 53328528793617) (lf 136354475212896) (lf 53328528793617) (lf 53328528793617)) (lf 119310502109321) (lf 1153045214564942032) (lf 3408201))) (node (node (node (lf 40133315338245) (lf 3473791) (lf 40133315338245) (lf 40133315338245)) (lf 7449600047) (lf 123709085573321) (lf 62129856897103)) (node (node (lf 3422724115) (lf 125354929586206) (lf 3422724115) (lf 3422724115)) (lf 1548349) (lf 136903762043093) (lf 136905641238745)) (node (node (lf 87421711769747) (lf 1597542) (lf 87421711769747) (lf 87421711769747)) (lf 55531042021381) (lf 53332690034775) (lf 3350935)) (node (node (lf 125906229469349) (lf 16107044971) (lf 125906229469349) (lf 125906229469349)) (lf 876635) (lf 9003074085041039229092) (lf 3424597)))) (node (node (node (node (lf 548883) (lf 3514795) (lf 548883) (lf 548883)) (lf 97318121808009) (lf 14027432133) (lf 66527500738633)) (node (node (lf 110512261243017) (lf 86871619387416) (lf 110512261243017) (lf 110512261243017)) (lf 11879686313) (lf 8855446076609906933904) (lf 13577312605488242360368)) (node (node (lf 99516339626131) (lf 16107044899) (lf 99516339626131) (lf 99516339626131)) (lf 69823216705567) (lf 9150593986187843240088) (lf 9445872513900345131228)) (node (node (lf 103914386137229) (lf 131954818023496) (lf 103914386137229) (lf 103914386137229)) (lf 56630687899719) (lf 123710025162959) (lf 3211559))) (node (node (node (lf 10000343173) (lf 3342701) (lf 10000343173) (lf 10000343173)) (lf 1925293) (lf 7449731143) (lf 1925227)) (node (node (lf 918828891648401540) (lf 16912678936) (lf 918828891648401540) (lf 918828891648401540)) (lf 1466515) (lf 1531274456545771540) (lf 1007667)) (node (node (lf 7822230220957683957892) (lf 16644374648) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 17114325151) (lf 16846119067) (lf 1148555359906676926)) (node (node (lf 105014032031887) (lf 14362132566) (lf 105014032031887) (lf 105014032031887)) (lf 44535120453641) (lf 53332690051153) (lf 3211583))) (node (node (node (lf 4765048839) (lf 3449251) (lf 4765048839) (lf 4765048839)) (lf 15906218149) (lf 1712209) (lf 132507057823917)) (node (node (lf 927837191354310790) (lf 131951865233436) (lf 927837191354310790) (lf 927837191354310790)) (lf 1556646) (lf 1540278906820018198) (lf 16712114405)) (node (node (lf 119307280490633) (lf 139650057355316) (lf 119307280490633) (lf 119307280490633)) (lf 811075) (lf 123709890928845) (lf 17249018097)) (node (node (lf 53328528744465) (lf 15301697636) (lf 53328528744465) (lf 53328528744465)) (lf 7969930299079227113608) (lf 6913040483) (lf 3539273))) (node (node (node (lf 9740205138888510980100) (lf 86871082516496) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 12819226791) (lf 123709085573265) (lf 69826438291535)) (node (node (lf 14161191059) (lf 131951999451166) (lf 14161191059) (lf 14161191059)) (lf 12685107381) (lf 123709622509721) (lf 136905574121688)) (node (node (lf 120409073885339) (lf 1925315) (lf 120409073885339) (lf 120409073885339)) (lf 117111747322053) (lf 69825498701911) (lf 3383707)) (node (node (lf 810742502202318980) (lf 2064491) (lf 810742502202318980) (lf 810742502202318980)) (lf 1794253) (lf 9003074085041038983332) (lf 3408215)))) (node (node (node (node (lf 1597573) (lf 3375461) (lf 1597573) (lf 1597573)) (lf 792726454291169416) (lf 14832738501) (lf 132506789388457)) (node (node (lf 24740957921293) (lf 10201096216) (lf 24740957921293) (lf 24740957921293)) (lf 16174686381) (lf 6107603027) (lf 132507192107185)) (node (node (lf 99516339658901) (lf 12080971828) (lf 99516339658901) (lf 99516339658901)) (lf 12819325087) (lf 1794139) (lf 9335178535360133824700)) (node (node (lf 990878240020267148) (lf 117661971955796) (lf 990878240020267148) (lf 990878240020267148)) (lf 56630687883271) (lf 140202699612375) (lf 3195179))) (node (node (node (lf 11074117765) (lf 3375473) (lf 11074117765) (lf 11074117765)) (lf 128655344124076) (lf 100949364644900102929432590) (lf 1007723)) (node (node (lf 9961593105863934074886) (lf 11275567132) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 4094074917) (lf 121510330671253) (lf 2056437)) (node (node (lf 17044108140551) (lf 13087703092) (lf 17044108140551) (lf 17044108140551)) (lf 17248542897) (lf 53332555816989) (lf 141304358969585)) (node (node (lf 999903581552459918) (lf 136353804124246) (lf 999903581552459918) (lf 999903581552459918)) (lf 12101532530700077006856) (lf 12986944728738600452128) (lf 3547567))) (node (node (node (lf 11208351879) (lf 3162491) (lf 11208351879) (lf 11208351879)) (lf 8707709976289488437388) (lf 53331750395977) (lf 139104127590605)) (node (node (lf 792713258540826760) (lf 11275583518) (lf 792713258540826760) (lf 792713258540826760)) (lf 4094124059) (lf 122610110881991) (lf 16980549845)) (node (node (lf 118757524668552) (lf 14228676692) (lf 118757524668552) (lf 118757524668552)) (lf 1859779) (lf 139103322218653) (lf 3162371)) (node (node (lf 811043) (lf 16913301604) (lf 811043) (lf 811043)) (lf 8560262142083443753096) (lf 13134568226422340206660) (lf 3260747))) (node (node (node (lf 92919001325703) (lf 109960827043856) (lf 92919001325703) (lf 92919001325703)) (lf 16040583343) (lf 114912724066449) (lf 140203907735759)) (node (node (lf 46732801122323) (lf 1376291) (lf 46732801122323) (lf 46732801122323)) (lf 139100906021021) (lf 123709622493385) (lf 8523833403)) (node (node (lf 981886983952629915) (lf 16644595832) (lf 981886983952629915) (lf 981886983952629915)) (lf 117111478853765) (lf 69825498701855) (lf 3293455)) (node (node (lf 1324083581831888902) (lf 136355548954736) (lf 1324083581831888902) (lf 1324083581831888902)) (lf 1925327) (lf 13208337187768711561254) (lf 3539287)))) (node (node (node (node (lf 106662426886276) (lf 3359079) (lf 106662426886276) (lf 106662426886276)) (lf 1044931881915957384) (lf 14832738445) (lf 136905372803273)) (node (node (lf 95117487743109) (lf 117657945423896) (lf 95117487743109) (lf 95117487743109)) (lf 16174686353) (lf 14430150867) (lf 9445818464107210014928)) (node (node (lf 117110136316053) (lf 14228455508) (lf 117110136316053) (lf 117110136316053)) (lf 2089151) (lf 8255135771) (lf 1720444884832075838)) (node (node (lf 990895282651824268) (lf 14227955796) (lf 990895282651824268) (lf 990895282651824268)) (lf 113812943986823) (lf 122609976598687) (lf 3211569))) (node (node (node (lf 13221798021) (lf 3482023) (lf 13221798021) (lf 13221798021)) (lf 7315234853) (lf 14027448463) (lf 2056427)) (node (node (lf 96217938927759) (lf 109961632350236) (lf 96217938927759) (lf 96217938927759)) (lf 846776247694688404) (lf 9003002018649834406036) (lf 2056419)) (node (node (lf 47830836371463) (lf 123157382692916) (lf 47830836371463) (lf 47830836371463)) (lf 17181425852) (lf 53332555702301) (lf 17249067233)) (node (node (lf 18144022470673) (lf 15033221216) (lf 18144022470673) (lf 18144022470673)) (lf 114912455614601) (lf 123709890961617) (lf 3211591))) (node (node (node (lf 13745036271623) (lf 3359103) (lf 13745036271623) (lf 13745036271623)) (lf 7449485359) (lf 53331750363153) (lf 9298240007368015970476)) (node (node (lf 936845489248256136) (lf 109961766567966) (lf 936845489248256136) (lf 936845489248256136)) (lf 12819341499) (lf 122060287959238) (lf 16443416757)) (node (node (lf 32437673631771) (lf 15033983072) (lf 32437673631771) (lf 32437673631771)) (lf 55531042054213) (lf 139103053652125) (lf 3252619)) (node (node (lf 99517413531813) (lf 16107044966) (lf 99517413531813) (lf 99517413531813)) (lf 647235) (lf 130307766132933) (lf 3211601))) (node (node (node (lf 92918464454789) (lf 9664512016) (lf 92918464454789) (lf 92918464454789)) (lf 62125695672337) (lf 132506252353737) (lf 1080995317913600174)) (node (node (lf 46730922074117) (lf 13422362659) (lf 46730922074117) (lf 46730922074117)) (lf 12684992669) (lf 119311307448473) (lf 16980598971)) (node (node (lf 85835946946058649289785356) (lf 17047249022) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 125908377182341) (lf 69825364418639) (lf 3424537)) (node (node (lf 11745419399) (lf 139654620758136) (lf 11745419399) (lf 11745419399)) (lf 1679437) (lf 62129454243941) (lf 3277149))))) (node (node (node (node (node (lf 548869) (lf 3440993) (lf 548869) (lf 548869)) (lf 97318121824393) (lf 7315497029) (lf 66527500755017)) (node (node (lf 92919001391241) (lf 16912613392) (lf 92919001391241) (lf 92919001391241)) (lf 11879702673) (lf 8265082710607389065360) (lf 13577312605488510992464)) (node (node (lf 86321931657363) (lf 835619) (lf 86321931657363) (lf 86321931657363)) (lf 139100905906333) (lf 136903761928345) (lf 141304224653501)) (node (node (lf 103914386186389) (lf 13422608456) (lf 103914386186389) (lf 103914386186389)) (lf 1630279) (lf 105785658223678075989245982) (lf 3391773))) (node (node (node (lf 4630683653) (lf 3178861) (lf 4630683653) (lf 4630683653)) (lf 10994736881380318609442) (lf 6376005711) (lf 1117024664621449384)) (node (node (lf 112711552966797) (lf 15771828248) (lf 112711552966797) (lf 112711552966797)) (lf 12550840499) (lf 1744981) (lf 9445818463007429755056)) (node (node (lf 6641530511650192507012) (lf 1376363) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 140200551866527) (lf 14967070931) (lf 1153061709118554302)) (node (node (lf 86441664369572614550798358) (lf 139652204838996) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1646665) (lf 9371954918371161129118) (lf 3522869))) (node (node (node (lf 4764803079) (lf 3375481) (lf 4764803079) (lf 4764803079)) (lf 15906250925) (lf 14966972559) (lf 13429720636300764741676)) (node (node (lf 113811198828687) (lf 10469818396) (lf 113811198828687) (lf 113811198828687)) (lf 12752142502) (lf 52232641470487) (lf 1728691)) (node (node (lf 1677910025) (lf 131953475846196) (lf 1677910025) (lf 1677910025)) (lf 565315) (lf 139103053766869) (lf 17249050865)) (node (node (lf 18143888220177) (lf 16913268832) (lf 18143888220177) (lf 18143888220177)) (lf 119311039013001) (lf 1153045214564909264) (lf 3424585))) (node (node (node (lf 40133852209157) (lf 3506559) (lf 40133852209157) (lf 40133852209157)) (lf 11879702695) (lf 132505178595529) (lf 62129856897071)) (node (node (lf 1812127763) (lf 10604036126) (lf 1812127763) (lf 1812127763)) (lf 33539064504349) (lf 119311441764505) (lf 1153058410180968664)) (node (node (lf 102815008792731) (lf 876611) (lf 102815008792731) (lf 102815008792731)) (lf 97926090784102505085681668) (lf 69825498701915) (lf 3391749)) (node (node (lf 125905424130181) (lf 16108052592) (lf 125905424130181) (lf 125905424130181)) (lf 12175328519692063703106) (lf 8707908163813707907236) (lf 3473749)))) (node (node (node (node (lf 9518817198302440767492) (lf 3539297) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 128104984289445) (lf 14832771277) (lf 66528037642313)) (node (node (lf 7379382255801213173892) (lf 10200834072) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 97318390276241) (lf 8855446076609772716176) (lf 13577312604388730732592)) (node (node (lf 117108525670547) (lf 16643981347) (lf 117108525670547) (lf 117108525670547)) (lf 69823216607263) (lf 9150562459341049888920) (lf 9445872513900345131196)) (node (node (lf 121506572181645) (lf 136352864600136) (lf 121506572181645) (lf 121506572181645)) (lf 47833655336967) (lf 140202833862871) (lf 3227943))) (node (node (node (lf 11074084997) (lf 3211631) (lf 11074084997) (lf 11074084997)) (lf 1532079) (lf 5302181903) (lf 893035)) (node (node (lf 918828892453707908) (lf 139648178307096) (lf 918828892453707908) (lf 918828892453707908)) (lf 12550824083) (lf 1531270608053633044) (lf 811091)) (node (node (lf 7822230220957885309060) (lf 2064552) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 140200551768223) (lf 9224371956933029675162) (lf 141304359002361)) (node (node (lf 104464276209806) (lf 14362173526) (lf 104464276209806) (lf 104464276209806)) (lf 12101532530700077023300) (lf 53332690051105) (lf 3244351))) (node (node (node (lf 9597689991) (lf 3473785) (lf 9597689991) (lf 9597689991)) (lf 12684992653) (lf 53331750412361) (lf 139104396091597)) (node (node (lf 1187857) (lf 136349911810076) (lf 1187857) (lf 1187857)) (lf 12752142502) (lf 1540282755446259734) (lf 16712114389)) (node (node (lf 10268868744) (lf 13422362691) (lf 10268868744) (lf 10268868744)) (lf 1614019) (lf 139103322218709) (lf 17249018081)) (node (node (lf 303139) (lf 15772450916) (lf 303139) (lf 303139)) (lf 8560226109437932765320) (lf 106993846205060452603936802) (lf 3162443))) (node (node (node (lf 84122371432583) (lf 11275468816) (lf 84122371432583) (lf 84122371432583)) (lf 11745419407) (lf 132505178595473) (lf 69826438291503)) (node (node (lf 945853788618653843) (lf 136350046027806) (lf 945853788618653843) (lf 945853788618653843)) (lf 12685107357) (lf 136903762043081) (lf 140754200363224)) (node (node (lf 102815008776339) (lf 16107044931) (lf 102815008776339) (lf 102815008776339)) (lf 125907840344261) (lf 53332690001951) (lf 3227913)) (node (node (lf 1026915284316102788) (lf 2064619) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 1925325) (lf 61029942616135) (lf 3424599)))) (node (node (node (node (lf 1204359) (lf 3391845) (lf 1204359) (lf 1204359)) (lf 1044931881915957412) (lf 15906480325) (lf 136904835899593)) (node (node (lf 42333143965709) (lf 13087473688) (lf 42333143965709) (lf 42333143965709)) (lf 11879653521) (lf 5704933395) (lf 132507057856689)) (node (node (lf 117108525703317) (lf 1376323) (lf 117108525703317) (lf 117108525703317)) (lf 17114325179) (lf 6376104027) (lf 9445872510601273245884)) (node (node (lf 990895282651873428) (lf 123159530176596) (lf 990895282651873428) (lf 990895282651873428)) (lf 98530627489893313900199942) (lf 122610245099679) (lf 3244331))) (node (node (node (lf 13221601413) (lf 3408241) (lf 13221601413) (lf 13221601413)) (lf 1417261) (lf 14027448519) (lf 1941739)) (node (node (lf 87420906365063) (lf 98966515908636) (lf 87420906365063) (lf 87420906365063)) (lf 3557072917) (lf 134705007206549) (lf 2007267)) (node (node (lf 47830836387863) (lf 109963242962996) (lf 47830836387863) (lf 47830836387863)) (lf 17248526513) (lf 51133398294557) (lf 141304358969569)) (node (node (lf 122058542669966) (lf 16913186902) (lf 122058542669966) (lf 122058542669966)) (lf 119310502125765) (lf 1585320401457348640) (lf 3178821))) (node (node (node (lf 13355835527) (lf 3187075) (lf 13355835527) (lf 13355835527)) (lf 1433647) (lf 62127843418185) (lf 139104127590573)) (node (node (lf 936828446616682632) (lf 98966650126366) (lf 936828446616682632) (lf 936828446616682632)) (lf 4228341811) (lf 999917878962176198) (lf 16980549813)) (node (node (lf 14496768136) (lf 14362001475) (lf 14496768136) (lf 14496768136)) (lf 1613893) (lf 139103053717709) (lf 3187075)) (node (node (lf 1351717) (lf 139653278580836) (lf 1351717) (lf 1351717)) (lf 647245) (lf 13134568226422340206628) (lf 3293515))) (node (node (node (lf 110511187370119) (lf 116557896908816) (lf 110511187370119) (lf 110511187370119)) (lf 16040452239) (lf 132506252353741) (lf 140203907735727)) (node (node (lf 29139004497941) (lf 12080021539) (lf 29139004497941) (lf 29139004497941)) (lf 12685058221) (lf 136904298930389) (lf 13946306040904549089338)) (node (node (lf 981886983818403986) (lf 2064451) (lf 981886983818403986) (lf 981886983818403986)) (lf 125907571875973) (lf 69825364451415) (lf 3211543)) (node (node (lf 11745435815) (lf 16913399920) (lf 11745435815) (lf 11745435815)) (lf 1794243) (lf 13208364209916567142438) (lf 3359067)))) (node (node (node (node (lf 1089541) (lf 3408231) (lf 1089541) (lf 1089541)) (lf 1044931881915941000) (lf 15906480269) (lf 136905372803241)) (node (node (lf 95118293082253) (lf 123155503644696) (lf 95118293082253) (lf 95118293082253)) (lf 8855234388183685070992) (lf 14698586323) (lf 9445818464107210014896)) (node (node (lf 99516339626117) (lf 14362673238) (lf 99516339626117) (lf 99516339626117)) (lf 12819226783) (lf 104576584825608357357961242) (lf 1720444884831944766)) (node (node (lf 1302559) (lf 15772319828) (lf 1302559) (lf 1302559)) (lf 118210990497927) (lf 140202699579551) (lf 3326257))) (node (node (node (lf 7231862348606289805445) (lf 3506545) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7315234829) (lf 14966972615) (lf 1941613)) (node (node (lf 113810124972175) (lf 116558702215196) (lf 113810124972175) (lf 113810124972175)) (lf 1098981675319574692) (lf 9002984002601856041108) (lf 2056403)) (node (node (lf 10256524826167014998022) (lf 125356405981236) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 140750240579760) (lf 12839366271999406604316) (lf 141304224751857)) (node (node (lf 53328528793629) (lf 15033262176) (lf 53328528793629) (lf 53328528793629)) (lf 128107668906183) (lf 9445746397716005191888) (lf 3227975))) (node (node (node (lf 40133315338247) (lf 3383707) (lf 40133315338247) (lf 40133315338247)) (lf 4228243495) (lf 62127843385361) (lf 9298226494919463764140)) (node (node (lf 936845489248239752) (lf 116558836432926) (lf 936845489248239752) (lf 936845489248239752)) (lf 12685107355) (lf 122060220809414) (lf 2039929)) (node (node (lf 50029859676187) (lf 15301640259) (lf 50029859676187) (lf 50029859676187)) (lf 46734143692805) (lf 8265136760400524181660) (lf 3260675)) (node (node (lf 95119098552453) (lf 16643981414) (lf 95119098552453) (lf 95119098552453)) (lf 745551) (lf 130307766132901) (lf 3342673))) (node (node (node (lf 110510650499205) (lf 9664552976) (lf 110510650499205) (lf 110510650499205)) (lf 1369121227842879504) (lf 123709085524113) (lf 1144045712696787118)) (node (node (lf 46732801155093) (lf 14227767331) (lf 46732801155093) (lf 46732801155093)) (lf 16980091053) (lf 136903762026649) (lf 17114816731)) (node (node (lf 85837127537679366701088780) (lf 116561655005256) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 7822338331541218279556) (lf 52232641437727) (lf 3473689)) (node (node (lf 95668787273862) (lf 17047715966) (lf 95668787273862) (lf 95668787273862)) (lf 5436448837) (lf 66527500755045) (lf 3211615))))) (node (node (node (node (node (lf 155655) (lf 3473761) (lf 155655) (lf 155655)) (lf 128104984289447) (lf 7315628109) (lf 66528037642341)) (node (node (lf 110511187435657) (lf 139647641436176) (lf 110511187435657) (lf 110511187435657)) (lf 16174686383) (lf 8855378520966094717072) (lf 13577312605488510992432)) (node (node (lf 99516071190675) (lf 876579) (lf 99516071190675) (lf 99516071190675)) (lf 9298010295745849426076) (lf 9150593986187843240136) (lf 141304224522429)) (node (node (lf 121506572230797) (lf 13422649416) (lf 121506572230797) (lf 121506572230797)) (lf 47834058006599) (lf 123710025195735) (lf 3522845))) (node (node (node (lf 78582687194285503361908741) (lf 3244397) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1433773) (lf 7449747535) (lf 1080992018976014504)) (node (node (lf 774704907479523460) (lf 131951596797976) (lf 774704907479523460) (lf 774704907479523460)) (lf 12148170899) (lf 51132995510293) (lf 1007715)) (node (node (lf 7822230220957885309074) (lf 1925288) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 12819226783) (lf 16846151899) (lf 1153061709118423230)) (node (node (lf 86441664369572614550798350) (lf 123159664394326) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 44535120453701) (lf 9371950412022486253726) (lf 3211577))) (node (node (node (lf 2617434119) (lf 3408249) (lf 2617434119) (lf 2617434119)) (lf 12684992677) (lf 16040714383) (lf 139104396091621)) (node (node (lf 927828394321764486) (lf 10469859356) (lf 927828394321764486) (lf 927828394321764486)) (lf 1556658) (lf 1540282755446358086) (lf 1126034062429536434)) (node (node (lf 2214797321) (lf 136351522422836) (lf 2214797321) (lf 2214797321)) (lf 581699) (lf 121510733455517) (lf 17249050849)) (node (node (lf 53328528777241) (lf 139653010145376) (lf 53328528777241) (lf 53328528777241)) (lf 128107668906121) (lf 1153045214430691536) (lf 3457353))) (node (node (node (lf 40133852274697) (lf 83572547584016) (lf 40133852274697) (lf 40133852274697)) (lf 12819243183) (lf 114912858284177) (lf 69826572574799)) (node (node (lf 10403094675) (lf 10604077086) (lf 10403094675) (lf 10403094675)) (lf 33538661785629) (lf 123709622509769) (lf 140754200461544)) (node (node (lf 120407194837147) (lf 1925187) (lf 120407194837147) (lf 120407194837147)) (lf 97926681079912863791333380) (lf 53332690034719) (lf 3416479)) (node (node (lf 125906229502117) (lf 16643981419) (lf 125906229502117) (lf 125906229502117)) (lf 1695949) (lf 9003056068993060733092) (lf 3539285)))) (node (node (node (node (lf 1106053) (lf 3309923) (lf 1106053) (lf 1106053)) (lf 128104447385737) (lf 15906513101) (lf 136905372803301)) (node (node (lf 7379454313395251101828) (lf 11275534360) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 132503030833321) (lf 1728595) (lf 132507192107241)) (node (node (lf 117110136283283) (lf 2064419) (lf 117110136283283) (lf 117110136283283)) (lf 1432179320012783646) (lf 9150593986187843141784) (lf 9445872513900345000124)) (node (node (lf 121508719730829) (lf 16913072200) (lf 121508719730829) (lf 121508719730829)) (lf 56629748359175) (lf 123710025097375) (lf 3309863))) (node (node (node (lf 13221568645) (lf 3260783) (lf 13221568645) (lf 13221568645)) (lf 1925295) (lf 7449862223) (lf 909419)) (node (node (lf 1171471) (lf 86871887822876) (lf 1171471) (lf 1171471)) (lf 1482805) (lf 1531274456545656852) (lf 679987)) (node (node (lf 17044108140563) (lf 17047027838) (lf 17044108140563) (lf 17044108140563)) (lf 12819341489) (lf 1810525) (lf 141304359002353)) (node (node (lf 122056462254222) (lf 15772336214) (lf 122056462254222) (lf 122056462254222)) (lf 12101532526851584983048) (lf 53332689952801) (lf 3309887))) (node (node (node (lf 11208302727) (lf 3506553) (lf 11208302727) (lf 11208302727)) (lf 15906349229) (lf 62127843434569) (lf 139104396091565)) (node (node (lf 114908697059465) (lf 16912711708) (lf 114908697059465) (lf 114908697059465)) (lf 8120606745) (lf 122610110882003) (lf 16712114357)) (node (node (lf 118757524668552) (lf 13423370312) (lf 118757524668552) (lf 118757524668552)) (lf 1630403) (lf 123709890928797) (lf 17248952545)) (node (node (lf 319523) (lf 131956697071716) (lf 319523) (lf 319523)) (lf 8560262138234951729288) (lf 128658163130562) (lf 3195211))) (node (node (node (lf 92918464454791) (lf 98965710602256) (lf 92918464454791) (lf 92918464454791)) (lf 16040452263) (lf 123709085556937) (lf 110620845065368920025317422)) (node (node (lf 1220629) (lf 16912728094) (lf 1220629) (lf 1220629)) (lf 16980091067) (lf 119311441666201) (lf 2056315)) (node (node (lf 120407194820755) (lf 16107724912) (lf 120407194820755) (lf 120407194820755)) (lf 112713432342661) (lf 69825498701903) (lf 3293449)) (node (node (lf 1026919682631049348) (lf 17046683755) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 1695939) (lf 13208364209916567371846) (lf 3473751)))) (node (node (node (node (lf 1597575) (lf 3457381) (lf 1597575) (lf 1597575)) (lf 8560081976655523119240) (lf 13758931085) (lf 136904835899561)) (node (node (lf 9887797121270329483268) (lf 109961363914776) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 16174686377) (lf 6107619411) (lf 132507057660081)) (node (node (lf 99516071190661) (lf 1597608) (lf 99516071190661) (lf 99516071190661)) (lf 1564847) (lf 8255152219) (lf 2089087)) (node (node (lf 990895282651873420) (lf 125358553464916) (lf 990895282651873420) (lf 990895282651873420)) (lf 98531217785703672605851654) (lf 140202699612319) (lf 3309867))) (node (node (node (lf 11074183301) (lf 3441009) (lf 11074183301) (lf 11074183301)) (lf 3288703013) (lf 14966989007) (lf 1958123)) (node (node (lf 96216999387271) (lf 10469531676) (lf 96216999387271) (lf 96216999387271)) (lf 11363464594523139899412) (lf 9003002018649834406084) (lf 2007251)) (node (node (lf 47830433718279) (lf 116560312827956) (lf 47830433718279) (lf 47830433718279)) (lf 12752224432) (lf 53332555767885) (lf 17249067257)) (node (node (lf 999903581552459918) (lf 139652339056726) (lf 999903581552459918) (lf 999903581552459918)) (lf 110514274869385) (lf 1585320401457250336) (lf 3227973))) (node (node (node (lf 13356032135) (lf 3219847) (lf 13356032135) (lf 13356032135)) (lf 3288719399) (lf 62128917192781) (lf 139104127393965)) (node (node (lf 7674638247921714299016) (lf 10603749406) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 8254906427) (lf 122060287959250) (lf 16443547861)) (node (node (lf 118757524668552) (lf 14362894422) (lf 118757524668552) (lf 118757524668552)) (lf 46734412161093) (lf 121510330736797) (lf 3195139)) (node (node (lf 55528894341157) (lf 876646) (lf 55528894341157) (lf 55528894341157)) (lf 745549) (lf 13134550210374361710628) (lf 3342667))) (node (node (node (lf 110512261111943) (lf 117657408552976) (lf 110512261111943) (lf 110512261111943)) (lf 8781505959783715618958) (lf 123709085556881) (lf 132507191861423)) (node (node (lf 46731190542357) (lf 548899) (lf 46731190542357) (lf 46731190542357)) (lf 12685058205) (lf 123709622493337) (lf 17114833147)) (node (node (lf 981886983952621714) (lf 2064579) (lf 981886983952621714) (lf 981886983952621714)) (lf 125908377247941) (lf 52232909938719) (lf 3277079)) (node (node (lf 96218610196615) (lf 139654083887216) (lf 96218610196615) (lf 96218610196615)) (lf 1925339) (lf 13208364209366475784230) (lf 3440987)))) (node (node (node (node (lf 1409359877) (lf 3424615) (lf 1409359877) (lf 1409359877)) (lf 368675) (lf 8707854109071898083468) (lf 132506789159081)) (node (node (lf 112710479126669) (lf 125354526933016) (lf 112710479126669) (lf 112710479126669)) (lf 1466419) (lf 14295916691) (lf 8892402629997261095088)) (node (node (lf 117108525670533) (lf 15033761888) (lf 117108525670533) (lf 117108525670533)) (lf 17114325167) (lf 14967087323) (lf 1720444884026638398)) (node (node (lf 34636831121431) (lf 131955623329876) (lf 34636831121431) (lf 34636831121431)) (lf 118211393151111) (lf 140202699514015) (lf 3195187))) (node (node (node (lf 1105927) (lf 3359091) (lf 1105927) (lf 1105927)) (lf 11879686309) (lf 16040714439) (lf 62129722662989)) (node (node (lf 113811198713999) (lf 117658213859356) (lf 113811198713999) (lf 113811198713999)) (lf 1098981675319574676) (lf 9003002017000365523092) (lf 2056371)) (node (node (lf 1253401) (lf 12080431156) (lf 1253401) (lf 1253401)) (lf 17181425840) (lf 12839352759550854397980) (lf 141304224751841)) (node (node (lf 18144022437905) (lf 15772418144) (lf 18144022437905) (lf 18144022437905)) (lf 128106595147913) (lf 1013431976714764496) (lf 3342663))) (node (node (node (lf 40133852209159) (lf 3408255) (lf 40133852209159) (lf 40133852209159)) (lf 7449468967) (lf 62128917192721) (lf 1957999)) (node (node (lf 1204243) (lf 117658348077086) (lf 1204243) (lf 1204243)) (lf 16845889723) (lf 123709622509781) (lf 25233924200)) (node (node (lf 10404369013426366930962) (lf 15302418532) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 55530236715013) (lf 9298167940976811278492) (lf 3293443)) (node (node (lf 125905692598437) (lf 2064486) (lf 125905692598437) (lf 125905692598437)) (lf 876623) (lf 130307497435301) (lf 3375445))) (node (node (node (lf 92919001325701) (lf 15771762704) (lf 92919001325701) (lf 92919001325701)) (lf 11879702697) (lf 132505178546321) (lf 1974385)) (node (node (lf 29139004465157) (lf 14362001443) (lf 29139004465157) (lf 29139004465157)) (lf 16980091037) (lf 136904298930377) (lf 17114816699)) (node (node (lf 85837127663781805736280084) (lf 117661166649416) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 8412634141899923931268) (lf 69825364418591) (lf 3522841)) (node (lf 97318121824421) (lf 6241787981) (lf 57731273498697) (lf 3318163))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x131a37ac6330de9 0x15a426349ff8716 0x212c4024a018722 0x1ae4161477b8ef6) (w 0xa8c16342bb8576 0x4740f082ba9407 0x281e24884c8940b 0x282612382490321)) (q (w 0xc5618a831f0465 0x2052505c6a90e39 0x20d641a8a0d90b2 0x1c4638a86b30e21) (w 0xafa38ac56d0999 0x21743f44a0f85ee 0xb32509c7c11423 0x1ad42f54a1584de))) (q (q (w 0x81419b45e58bca 0x285e13a80c88bd7 0x1c8a50cc6610e35 0xe41bf4a1b8d7a) (w 0x1c2c25b84bb0c8e 0x287624e86d30df2 0x64c0cd82dd02ed 0x130435b84b885bb)) (q (w 0x1c2c35e84ba8973 0x1bdc38544c18da6 0x12aa510c6d3143f 0x217442d4a238922) (w 0x162c1cc84da944b 0x48c1b984bc944f 0xaac15481749453 0x1c5609a87149457)))) (q (q (q (w 0x24f250fc72d143d 0x28b64a289490c8e 0x28be36786d513f1 0x28c63a0874d1389) (w 0x28ce189831d0465 0x25f251ac5cb0bdd 0x268251bc4fd0a0a 0x28de51b898d09f6)) (q (w 0x22a444b84f91131 0x21643c24a39946e 0x217442247859006 0x1cc43874a3b90b6) (w 0x21743ef4a3d8dee 0x20fc3584a3f8fd2 0x1d044fe483f8ed6 0x215c3e74a418e6e))) (q (q (w 0x246c27b891e9487 0xbe436a8a3c948b 0x292642e8800948f 0x29362db8a4b90b6) (w 0x131c527ca3f0959 0x1b243724a518922 0x294e39d85c08dcb 0x27ea52ac6010d15)) (q (w 0x295e52089f90e62 0x2966410883b0fdd 0x1bb252dc32b0595 0x1ab42eb4a5d8c42) (w 0x298619582c694bf 0x200c531c8590fc1 0x299e32385e094cb 0x1fa2534c6190bc1))))) (q (q (q (q (w 0x200c2dc4a499492 0x131a535c7e10ece 0x131a536c76b0fd2 0x202c4044a6f9492) (w 0x146c16c81609013 0x146e36486e885b3 0x1c623f1c84b0fc5 0x29ce2638a718d52)) (q (w 0x271a53ac36b096d 0x1c3253bc9910a02 0xe7426d4a798dee 0x78c4e6823294f7) (w 0x1bec1704a7d83b6 0x2a062fe89b894ff 0x22f23bac7750279 0x8ca541c8b50236))) (q (q (w 0xdac25c4a858516 0x2a2614b8340950f 0x20ca545c47b0b8d 0x1b244a44a8d90ba) (w 0x18843754a8f8d9e 0x2a4e32387109523 0x2a5636486d31341 0x2a5e36a86d3126d)) (q (w 0xf943cb87ff0fa9 0x1b244a34a99844a 0x7e41644a9b8daa 0x43c15382be953b) (w 0x10b42188a72953f 0x10c614b8338885b 0x1a72539c6ab056d 0x1c3a550c6470cea)))) (q (q (q (w 0x2a9636a8aa385f2 0x1e62553c321067d 0x13623ccc2250ec6 0xc6c1634aa98d6e) (w 0x2ab60fc82ca9557 0xaac1634aaf8632 0x2ace37d82329563 0x2a0c0898115126d)) (q (w 0x2ad6330871e9507 0x2ade2ac86d30975 0x8ca55cc2a3057d 0x25cc00d4abb847e) (w 0x156c326871092e7 0x13bc28289b2957b 0x2634278897e957f 0x20ec3f24abf957e))) (q (q (w 0x175c2568ac1902e 0x2b161ce84d89587 0x2b1e4538607113d 0xb2a564c303057d) (w 0x29ac2574acb83ea 0x2b3639686e694d7 0x1c42567c2970439 0x212c4244ad18c7a)) (q (w 0x2b56531884695a7 0x204c40dc85d1035 0x2b66378871c95af 0x14b256dc6c50591) (w 0x191c34e4add8df2 0x1e5e3cb822495bf 0x1c7c52a8a8d10b5 0x104c1fc485b8cc2)))))) (q (q (q (q (q (w 0x17142e3843d0a3e 0x2b8656a86de951b 0xa3c10e4ae3895a 0x2b9e14b833e95cb) (w 0x2ba6327828f0d49 0x1a7246cc8d90035 0x2bae30f821d0496 0x2b2615186d51591)) (q (w 0x2bb630f82970435 0x1baa577c2ff0681 0x21c0a74af18d9a 0x2bd6043815495e7) (w 0x2bde1358265066d 0x54a57cc7371349 0x4440ab4afb81de 0x2bfe0c180d295fb))) (q (q (w 0x179a580c5290b41 0x13e43754b0386e2 0x212c3f64b058d9a 0x2c1e26388610fdb) (w 0x2c26402884b0f89 0x2c362db8b0b8762 0x1d62587c6f70e45 0x92c32d4b119086)) (q (w 0x872589c5e10bce 0x2c5632d82450496 0x12fa58bc3010465 0xbc458b4b198a5e) (w 0x3458887d085e3 0x210c3e84b1187ca 0x2c6e15182c0962f 0x1f0a58ec56b098d)))) (q (q (q (w 0xeb458fc7e110b2 0x59c2a4852c9643 0x2c9632985e09647 0xbce17983050465) (w 0x1d82593ca4b0e39 0xa9c07647618ec6 0x1dc442a87cc8ec7 0x1ab42e9477187ca)) (q (w 0x1d9c3f088150952 0x205640485b08ecf 0x8ca3f8c80b0fe1 0x4745644b298552) (w 0x14e408084aa9593 0x2cb636786e69657 0x1b9a597c3110675 0x29bc2da4b318d92))) (q (q (w 0x2cce53285b494df 0x8ca59ac4590b71 0x202c3e44b378dfe 0x1dfe3b4877e8f93) (w 0xd0419f82fb1465 0x2ce622f85b69017 0x22d259dc35b0951 0x1d640064b3d81ee)) (q (w 0x28fc58e47598eb6 0xce23adc4910956 0x1a6a59fc26b04ca 0x1b2c3734485890a) (w 0x1a8c207865c9683 0x5940d84b438d3a 0x24d41ad893c968b 0x2d2615182bc968f))))) (q (q (q (q (w 0x65a5a5c2df0d8d 0x1da43d24b4d82ca 0x1e9614a80dc8ed3 0xeb25a7c1e71691) (w 0x1e541124b5188b2 0x2d4e35385d28f2b 0x8ca3e8c7d107c9 0x20ec41c4b5585d6)) (q (w 0xeb25abc8071073 0x2d6e2dc8b599612 0x2d7622c835b0c12 0x2d7e1ad86090759) (w 0x1f0a296c1670a59 0xdc15f4b61941a 0x2d9612382be96c7 0x1b9a5b3c73d0dcd))) (q (q (w 0x1f1a5b4c6c90e82 0x1df63be87c79076 0x12b259ec0fd1679 0x117c4394b6b963e) (w 0x19542f14b6d88b2 0x2dc6355871c96df 0x1d4e3aa87530019 0x12aa3aac319066d)) (q (w 0x14e42da4b738a72 0x2dde18d872496eb 0x132a59bc63b166d 0x12ac3ef876b0fd2) (w 0x1fa615482e08ed7 0x2c725bcc6f70e49 0xdec2f34b7b8922 0x2dfe195872a96fb)))) (q (q (q (w 0x6525c0c6b9058d 0x27406c4b8382c6 0x133452485b6970b 0x2e2618c81b4970f) (w 0x2e2e48e856b125d 0x2e3624f82ab0d8d 0xaac086816301d9 0x138c3754b8f893e)) (q (w 0x2e4e22c8b869723 0x1d6e08085390eb5 0x2bc25cac07901a9 0x10442414af189fa) (w 0x36a208c0db01a6 0x156425d4b97810a 0x2e6e0b181ac9733 0x6ba5cec5050dd9))) (q (q (w 0x2b042554b9f81ce 0x126c26b4ba18baa 0x292652485b09747 0x1ff25d2c6cb0dd5) (w 0x16162c283e51486 0x322521c0991729 0x22c0ab4b9584da 0x2ea635b84d6974f)) (q (w 0x2d525d5c6cf0dd5 0xa645cb4b5585ea 0x2eb628186ec972f 0x32a5c8c6cd1721) (w 0x135449c4baf84da 0xe2c2bf84cc9763 0x132c35685ee9767 0xd041488314976b))))))) (q (q (q (q (q (q (w 0x13a43744bb78676 0x50e0a184ca9773 0x1c3435f823f0579 0x2ec06d4bbb848a) (w 0x2efe3308718977b 0x56e0ad815d1531 0x1ba25e0c84b10c1 0x1d345e1c6cd09ea)) (q (w 0x2f1e35c82c4978b 0x2ee25e4cb1f0765 0xbb41194bcb8e9a 0x2f3619f833b0482) (w 0xa8c5b1cb631691 0x2f4625184d8979f 0x297e1ad8a5f0959 0x2f4e1a0823f0575))) (q (q (w 0x2f5618d858d0e4d 0x2f5e5038a3f0955 0x2f6617c89ed16a9 0x2f6e17682fb0465) (w 0x8a415281ed0579 0x1df63be814897bb 0x216440e4bdf8762 0x2f8e02b82c897c3)) (q (w 0x2a625f2c2490335 0x17ca5f3c66b0cda 0x212c41b4be98d5a 0x2fae13581fc906f) (w 0x13c0aa4bed858e 0xb1c5f18bea97df 0x7f25f5c4d90592 0xb24163826b17de)))) (q (q (q (w 0x12441c5876a97df 0xd0418b8bda8ed7 0x2f6c5974bf1867e 0x2fc414982870466) (w 0x2fd635385ee97e7 0x15445fbc46f0b8d 0x2fee56085d297f3 0x207a5fec63d0e19)) (q (w 0xa4c5194bc19782 0x20825ffc33b0682 0x2f843f048219076 0x12445a384ac8fc3) (w 0x20457e4be1874a 0x28fe51f84a895fb 0x26d44fe857f11dd 0x300e0f882c89803))) (q (q (w 0x54240bc83b102d 0x1f1241dc1550056 0x99419f47c5906e 0xd041488a32980b) (w 0x1afc15f4c078676 0x14bc0778c098e1e 0x1762605c4a9095a 0xafc0ea86bf17fa)) (q (w 0xa4c11945d98586 0xcec1a08311062e 0x3036508884497fb 0x303e24886df0992) (w 0xb82608c3110465 0xc6c1624c1382ca 0x305e26f8ba2982b 0x3066015802d0575))))) (q (q (q (q (w 0x6525eac73b17a9 0x2b542554c1b82ca 0x191c3864ad58dbe 0x18d438689ec983b) (w 0xd0411f82330c76 0x266260fcbd91692 0x2aea610c99f0cc2 0xb0c1528abb84ce)) (q (w 0x1b7a161c341057e 0x46c25e4c23981a 0x309e2bf8c0e984b 0x30a635a86c30579) (w 0x2b2615c45d0765 0x1d840064c2d883a 0x604049815a8ec3 0x17a2049c1bb02fe))) (q (q (w 0xa1c5aa415b848a 0xc5c60282c48377 0x30c63598b76985f 0xd0419f831716a9) (w 0x30d61c585f49867 0x36a61bc0bb0369 0x9ac1644c39816a 0x8cc61dc2a31406)) (q (w 0x1f141d84c3d8df6 0x1f1622e86610d16 0xb0261fc5cb0be1 0x20dc4244b6596ca) (w 0x1b7a41bc6df0d16 0x2dac1d74849908e 0x310618482ca96d7 0x311638f8c4383e2)))) (q (q (q (w 0x6d2623c6610d0d 0xc9c1658c4984da 0x312e13282ca864f 0xe2c626c5cb0be5) (w 0x18f43778712989f 0x314e18d8a0298a3 0x34a62ac74d0dd1 0x1b1a62bc04f00a6)) (q (w 0x2f0438f4c5981d6 0x207e425881e98b7 0x8ca425c269166d 0x235262ec2fd05de) (w 0x8b41834c5f8afe 0x9a45bc4c61844e 0x312c19f4c6398ba 0x12445eb4c4b862e))) (q (q (w 0x319618c82ca97af 0x1c2a3c4c7b30f11 0x19d459b45db8bb6 0x1eda633c7290e4e) (w 0x2c5e1b383e5162e 0x2ff2634c2a314c1 0x17a20ddcc330376 0x18d43864c6b8d76)) (q (w 0xcec15f82c30d7e 0xd6c4e942c385f2 0x111c50b4c6d931e 0x2ebe0298bae942f) (w 0x19f25cac0531729 0xd3c1d1467d8c6e 0x19ee31b867a8747 0xe8233cc6370cf1)))))) (q (q (q (q (q (w 0xd4c2e743a1869e 0xe0e1a683828b9f 0xdfa1bec34d06f9 0xd341c0437f869a) (w 0x289e2738a268703 0x196a32cc6350cb1 0x18d432e465b8c6a 0x31be3678b488cbb)) (q (w 0x283a58dc6cf1635 0x18b43224a0f8226 0x190e31686428c8b 0xa820f9c1cf03e5) (w 0xd141b442a183a2 0xd9e1a2836686d3 0xe5a1cac3470729 0x18bc3384397868e))) (q (q (w 0xd961a283648ce3 0x1732337c62f0cdd 0x1b5c58145cd8c62 0x2dbe3688b6e9607) (w 0x30925bec6d716f9 0x17fc6274c258db6 0x2ece09a8bb2989f 0x2baa5ddc3011775)) (q (w 0xd345464aeb851e 0x2c5631a8b14951b 0x10b250ec3f51439 0xcd4631442d8af6) (w 0x2f9e3178be698c7 0x302a3e2c6030f89 0x1b542ec4c0b8daa 0x1d7e3af800c8bb3)))) (q (q (q (w 0x323abc7570019 0x1d94013400d8eba 0x8963c98224804f 0xa823aec79f0541) (w 0x1f341f242a18f42 0x1e4e3e783e48ecb 0xf923cfc7d307c9 0x1f5c1f247a18faa)) (q (w 0x10ce3ec843287cb 0x14723e6c7f50a39 0x20442e6451d8fee 0x173640785cc8f9f) (w 0x1bd2358c8410d61 0x217421946f590a6 0x1f3642e87cc8867 0x1ac2013c859004d))) (q (q (w 0x1ecc3c346b190b2 0x1d9642a87648f0f 0x1d5a37ac8550de9 0x215c112475790ae) (w 0x1d7642b875c844b 0x1db23c9c8570f25 0x210c3c6476d9086 0x1ece42187b68f1b)) (q (w 0x20ba3dbc8430f79 0x20c43dc47bd9062 0x36418800c8f73 0x1dba3cfc8310f3d) (w 0x1ffc3b9476f8ffe 0x1d7e3ff875e8ee7 0x1e0a3d0c7ff0f41 0x1ec43c847838f62))))) (q (q (q (q (w 0x1e763d8879c8f23 0x6a3d8c96b0035 0xd4400d43ef87de 0xd361a6801a86a3) (w 0x6a3e9c8f90035 0xd0c00d47d592d2 0xd3e1a7801a8687 0x6a1a9c3530035)) (q (w 0xfd400d43e987d2 0x1f5e48b801a87eb 0x6a3ecc95f0035 0x254c00d47f5929e) (w 0x1ffe4bb801a8fef 0x6a407c97b0035 0x255c00d481192de 0x20c64b1801a905f))) (q (q (w 0x6a420c8950035 0x24cc00d484392b6 0x2156438801a90a7 0xfe200dc8b90035) (w 0x4c1fc40198032 0x5e00b83f88027 0x1f3a1fcc6cf179d 0x74c2e647cf83a6)) (q (w 0x215e36a8bba8b9b 0x318a42cc3eb1439 0xb40f6485d865e 0x25ca438c2c116ca) (w 0x27a400980170032 0x22e650685d4912b 0x23e63308c45187d 0x196448bc24f0e1d)))) (q (q (q (w 0x12e420a86bd1267 0x153426086d30976 0x78c15382c08983 0x254e18a82c6929f) (w 0x255e08481190fad 0x256e23d861f07a1 0x257e49a838b127d 0x133424c838d0eb1)) (q (w 0x198449f49638992 0xd6c4c84969928a 0x784160496b93aa 0x182c2fe898492df) (w 0x274c30389f492ef 0x17f430389da92f7 0x2b6c0fc8350943b 0x24ce499870a9777))) (q (q (w 0x212a5e7c4b7082a 0xcec39387290482 0x1674425c321067e 0x217418f833e988b) (w 0xa44608485d98ba 0x318e1a0833b050a 0xa14638c317067d 0x12fa639cc6318ba)) (q (w 0x217419d4c7586aa 0xa9401b82bc90bb 0x99c1198bdd97ba 0xb0c1a0833b10ae) (w 0x12542498b1098ef 0x31e607b84ae9623 0x29aa63dc4590765 0x137263ec53901ee)))))))) (q (q (q (q (q (q (q (w 0x9145594c7f8ac2 0x1ba2559c7110e1e 0x1c9a640c6cd09c6 0x1b5463b4c838dee) (w 0x92c0f64c7785f2 0x1afc15e82bf006e 0xafa642c7110e1e 0x8ca5eec2a517ba)) (q (w 0xcda643c291050a 0x159456c4c898612 0x114422b83e49917 0x323e31f8684991b) (w 0x16d2648c6bd09b1 0x15843914c938ace 0x2c8a64bc65f192b 0x2c8e37c85950942))) (q (q (w 0x32664f48c871105 0x20a63d088290c89 0xa8c64dc319058d 0x327e29884a8993b) (w 0x14c4650c5650b69 0xc6418d88f09947 0x324e2988c92994b 0x298c5128a0b0955)) (q (w 0x329e2da88031002 0x1c3a654c5931129 0x2d40da4cab8df6 0x32be1908c82995b) (w 0x3282658c7310b3a 0xa440564ca18a66 0x105c0564cb3882e 0x32de20c870e996b)))) (q (q (q (w 0x225253ac55514e9 0x17ba65cc59b0b2a 0x1c6265dc5cb0cc2 0x2a62628c68518a2) (w 0x16c433386f30a6e 0x32f6645871f0e3a 0x32fe04c807d01b9 0x30e2660c7311905)) (q (w 0x18f43424c3980e2 0x331604e80d29987 0x1c72663c4570b71 0x17544814cc98616) (w 0x3232665c1cd03a6 0xc6c3a84ccd8f32 0x1caa667c341066e 0xd41bf4cd18636))) (q (q (w 0x138425d4cd3882e 0x32fc61c897299ab 0x28a636d8a289873 0x335e12c825b0e35) (w 0x33661a483450951 0x336e12c825b0e3d 0xc5266ec73114f1 0x20943214cdf8c9e)) (q (w 0x135a670c62d0eca 0x2c3a671c49b09c2 0x18c42ea4ce58e5e 0xce417a8c6699cf) (w 0x17ca674c7390636 0x10bc2f74ceb8092 0xbdc4674ced8852 0xbe455c4cef85f2))))) (q (q (q (q (w 0x11c6754cf18daa 0x27f42ce88ee99d7 0x33d62e585d299e7 0x33de36a82f91691) (w 0xf5e1ee83d708c1 0x335267cc31b0671 0x18bc38c4cd58936 0x1bcc38e4cfb8c66)) (q (w 0x1cc43a289f699fb 0x27d439c89fc99ff 0x33bc15d4cff99fe 0x340e20385d29a03) (w 0x23ba682c47f0d3d 0x126c25f4d078656 0x342e31e870a9a13 0x15bc2db84270e31))) (q (q (w 0x339e3168ce69a1b 0xeca687c03b0699 0x5c3ec4d1188b6 0x1ffa689c0130032) (w 0x1f244274d158246 0x1c7268cc3b31a2f 0x158426d4d1b8612 0xff420087669a3b)) (q (w 0x12f4209855e8803 0x347e410884c8ecf 0xc04690c64f14f1 0x7c41664d238daa) (w 0x349600c834e859b 0xc6c674829318cd 0x5c4174ce98e72 0x349e4d780190026)))) (q (q (q (w 0xeca694c3170671 0x16e2584c5b71612 0x1bec3894b0b9616 0x1ce418a8c669a57) (w 0x34b61af83ae98cf 0xce250dca1b09a9 0x138c26b4d2f8612 0x104c1bf4d318936)) (q (w 0x4408784bb097a 0x34d637d870c9a67 0x34de477857313f9 0x343a69cc4a309b9) (w 0x4c1bf4d3b802e 0x15bc2b287a09a7b 0x15bc2b287d09a7f 0x14e407b8ca69a83))) (q (q (w 0x327e2498c9e9a87 0x351624d84e30975 0x8ca6a3c72d14f1 0x27c26a4c293050e) (w 0x352e31b863b0e46 0xce2691cd230629 0x48c00d4d4d9a92 0x19a465e4d4f8242)) (q (w 0xe641ce8d24997b 0x3546125865c9a4b 0x28a26a9c10f069d 0xdbc1e94a298936) (w 0x353e0878d4e9aab 0x173a6abca65095d 0xbc1e445cf8c72 0xe0c1e44d5987a2)))))) (q (q (q (q (q (w 0x357608784bc9ab7 0x357e2da8a650955 0x19ea6b0c24b0e25 0x320c5878d6384e6) (w 0x32de65b8d469acb 0xf2a6b3c8090b69 0x35a603e836f08e6 0x1c626b5c66111c9)) (q (w 0x2882525c5b51496 0x34a6b6c64d0aaa 0x2f746a64d6f816a 0x34460338d1097bb) (w 0xe52676cced0b6d 0x108c2f743958096 0x33b66768d4d884e 0x25326b8c38f03e5))) (q (q (w 0x35ce1a38345075a 0x35d606d802901b1 0xb126bbc5710b6d 0x3ec2574d7983ea) (w 0x2b4c36f4d7b86c6 0x35fe2da8d7d900a 0x1ba26c0c43f0741 0x20244274d8389e2)) (q (w 0x361e3a586ec9b0b 0x116c2db4d898c36 0xa40564d8b8396 0xb2a6c6c0d901b6) (w 0x118c2e24d8f83e2 0x1cfc28d4d918b1e 0x364e39a86e88a37 0x2fba6cac50102a9)))) (q (q (q (w 0x20403a87d70556 0x2b25f7c5011b2a 0x90c018841b031a 0xe8a6cac0d501b6) (w 0x124456a4d97887a 0x41403a87d69b33 0x2bf657e815102aa 0x1cec18a82f517a5)) (q (w 0x1d1c36a82c297a7 0x366e30089228587 0xcec6cecc4b18b9 0x368630286de9b3f) (w 0x36626d1c04f0fad 0xa8c1644da58a5e 0x318c42b829c9b4f 0xbe40dd8c331896))) (q (q (w 0x146a619c9270e8e 0x191c3854da98a06 0x4ac00a808e9b57 0x36b641d815102aa) (w 0xc5c6d7c2450539 0x154c19d8bfd0e22 0x1d1c6398aef05fe 0xc646cf4db1924e)) (q (w 0x217618d885c9b3f 0x255a6d6c4a51b59 0x5440aa84d900a2 0x21642434db38936) (w 0x10dc6d985a707d6 0x246c2a685c70b82 0x36bc3884dad9b5a 0x31cc6258c5d0682))))) (q (q (q (q (w 0x35246384daf924e 0x36d65fe82ef18ba 0x24a46d7860d1b49 0x291448e81011b6a) (w 0x367c42e8dad09d6 0x1d1c6398db11166 0x30cc4898da91256 0x2fbc48c85a9124e)) (q (w 0x2fbe41c8684948b 0x248a619c8650e3d 0xe2c4914dad8c0a 0x140c3a686ec9b5f) (w 0x212650688489b63 0x1cec18d8c4b1799 0x2916522892c979b 0x131a3e2c38b0f89))) (q (q (w 0xe826dbca111b5e 0x13642c58db980a2 0xaac6d14dbb89ae 0x368e41d82c70596) (w 0x286a6dec6490d49 0x1ba250dc4350872 0x36bc5864dbf8e6e 0xc6c4974daf8ad6)) (q (w 0x21b40e4845b1b5e 0x13c03689190596 0x24740aa805900ea 0x255c522891f1b66) (w 0x17e46d7c1151166 0x36b4578892a9b67 0x55403a89191b5e 0x255e0a889571b66)))) (q (q (q (w 0x16d44008a110991 0x36ce3a086e89b5f 0x16da6e0c63d0ba5 0x1b141634dc39afa) (w 0xce43498cdc9b8b 0x1a4e5bc867518ba 0x5526d6cdad1231 0x3bc0a84da39b46)) (q (w 0x2176398885c9b8f 0x372602b826f03f9 0x24a26e5c73116f1 0x183436f4dcd9b36) (w 0x37463a28db49b9f 0x11646e14dd39252 0x14e45eb4dc38c1a 0x375e03c81569bab))) (q (q (w 0x24b46d9c6c91b65 0x1b408287d69bb3 0x6f40e188b310da 0x24646e18dd29bb7) (w 0x329c29c88b315fa 0x54441d80ef1bb6 0x2bf62b9892702aa 0x24b26e9c539194d)) (q (w 0x234c6ec892b15fa 0xc2418d8319125e 0x246c522891f1b46 0x36dc400495792ae) (w 0x1b2439e86e895fb 0x36de33089229b47 0x1bb26eccadb09b1 0x1d41a84ddb8e66))))))) (q (q (q (q (q (q (w 0x377e30a8ba49bbb 0x135c6f0c43d0741 0x379625184d91bc7 0x17ba036c06d02a9) (w 0x16e2331c6630712 0x24ba6f3c68b16ae 0x35f45ba4de98cc2 0x37b662989129bd7)) (q (w 0x5526f7c10702a1 0x35f42dc4df180a2 0x1b6c08d8ab89be7 0x27fc64b85ee9beb) (w 0x2040a64c978716 0x37e603a814c9bef 0x35250bca170e55 0xf3405a80db1966))) (q (q (w 0x6f4225886d11a6 0x16d42d883850392 0x24a2659c8b3098e 0x9b40fe4dfb88be) (w 0x234c52d81b500a6 0x15ac5c5856d194a 0x13bc48e891f0ac2 0x6f464d88d29bfb)) (q (w 0x1f5c08280e91166 0x18046a489289bff 0x2f6c4918165066e 0xb2c02981fb035a) (w 0x37320fdc9270632 0x372700c0db0536 0x8cc6438e03813a 0x14c05b82cb0622)))) (q (q (q (w 0x234c0e1886d1c02 0xe46ff8cb303f6 0x16c41c2844b079a 0x284440184c70b6a) (w 0x12ac2fc87df14c6 0x249c077814b1b32 0x247427d891b0922 0x7ee282892b09de)) (q (w 0x2fb63eb82ab17d9 0x2b4c38f85ed0dbd 0x29bc4008805144a 0x24bc46981c30b6a) (w 0xb2c60a83090632 0x21c436892317da 0x12443eb814d0556 0x13bc48e81fb1bf2))) (q (q (w 0x13ec48d85051256 0x29be22080ca8bdb 0x7ee0fd8df70bd9 0x7ea2f6ca631655) (w 0x1c4a0fdc91f1bfa 0x366c36f4bed8caa 0x366e15482c69967 0x37de19b8927190e)) (q (w 0x1afc14e82450e25 0xb2c1638af7053b 0x2e0419d8745066e 0x2a626fcc2ff1bee) (w 0x1c7421586690de6 0x284451284c70e3e 0x37f44228cb29bfb 0x1244492891511e6))))) (q (q (q (q (w 0x2e2c6e88929046a 0xc4418d8233125e 0x22cc6fc8309062e 0x14dc29c8531125a) (w 0x24ac48e81fb0a5e 0x13ec28284ef1236 0x255c522891f124e 0x202465e871e83f7)) (q (w 0x1b7c422884f144a 0x21b40e18dc29967 0x246c08a819b013a 0x2454479860d1966) (w 0xc2417f8459124a 0x249c1888233046a 0xc644698573062e 0x2fc265ec31b125e))) (q (q (w 0x24ac3a086c91566 0xbfc4938317197a 0x37dc14e82c6997b 0xb2a14ec2ff066e) (w 0x2e0417f829d15ee 0x19fc48c891f197a 0x2bde06481b4853b 0x213441c8db70d15)) (q (w 0x24bc495860d0dbe 0xcdc398874104f2 0x247c48c84590676 0x18346594cbd85fe) (w 0x33f41124cb388b2 0x19a465982d10f4e 0x16c44008a250e3e 0x8cc4978573046a)))) (q (q (q (w 0xc5c188831b11a6 0x246c65e83090632 0x249c14e852f0ab2 0x4fc492891511e6) (w 0x247c0fd891908b2 0x1d0460f429d948a 0x2cac49589131536 0x249448a88f31966)) (q (w 0x249c1888233046a 0x282c4018a63062e 0x6f42db8801144a 0xc64469857308b2) (w 0xb4618d892f0612 0x246c27e8dcf1255 0x16dc4028ad305a2 0x234c4978573037a))) (q (q (w 0xb4622c83190636 0x1984422881b0be9 0x183449186df0716 0x24ba3d3c2cb03e2) (w 0x21b463987a70e62 0x1e9e4938dc30392 0x1e9c2b08cc11715 0x13f4272892b123a)) (q (w 0xa4419b47a785a2 0x110462e82330192 0x15cc46981b504da 0x15c6e48dcb125e) (w 0x9b6493856109ba 0x9b454dcd7d0b61 0xb2c16386c50552 0x116436e860d0a0e)))))) (q (q (q (q (q (w 0x1e9c48d853905a2 0x2e2a136c91f1232 0x200c2d885611906 0x280c4898b2b14c6) (w 0x13c43a0891d0922 0x246c29c826d1256 0xa7445982d10f4e 0x7ec48c845912ae)) (q (w 0x370a0fdca45123e 0x285a136c1bd0ae6 0x7ec496429d8d7e 0xd6c51f89fe83f7) (w 0x1e9e6e8892c85a3 0x7ee0fd8929124e 0x27fa4abc2fb066d 0x1afc1634a1797d2))) (q (q (w 0x21b40e188d2947f 0x249c19d8bb70642 0x12b415a85d6948b 0x19843f88c32856b) (w 0x283415a4be993fe 0x9bc16542b594c6 0x30ce42286de983f 0x532659c60f0dcd)) (q (w 0x285265ec11100f2 0x126c26c4a1584e6 0x36de0fe82c899fb 0x19ea659c73d1965) (w 0x9bc33d4dc98886 0x31e61ad8c789bef 0x35fa6fcc6b91555 0xb3c6f64dfd8382)))) (q (q (q (w 0x321c4054ded9256 0x21b44598dff85da 0x72c0e38a4511a6 0x7ec44789270382) (w 0xbfc2ac8a3c948b 0xc5460f8dca9c03 0x381649382fd18ba 0xce432f82790d0d)) (q (w 0x24a418d87311b96 0x1a4a703c63d0bf2 0x201c41c8e0719be 0x351c51e852f0b6a) (w 0x249c36486e71c0a 0x37b44968731148a 0x16d2522c1fb111e 0x337e3778b27964e))) (q (q (w 0x92c388870d0a5e 0xc4446982330382 0x249c1848319062e 0x33dc522892f058e) (w 0xb3c48982a30daa 0x33326f6c1fb111e 0x1c742db86690de6 0x2894404871f1916)) (q (w 0x181c36f8845109e 0x70411a81e71242 0xc5c18888d30466 0x24a450183090632) (w 0x249c67b8ded0e8a 0x24bc492891511e6 0x223c1678913148a 0x79e495892d03f6))))) (q (q (q (q (w 0x79c666c2f91259 0x223c49582cf1226 0x32cc49441e783f6 0x12aa6f6c6c90cc2) (w 0xa8c48d891301fa 0xe2c48e82c51902 0x17c42f7891903e2 0x1aa437385f90c2a)) (q (w 0x1c7c38c83090d4e 0x1d040fd888f1bda 0x313a702c9230d92 0x246c27c89191b1e) (w 0x381e50584910612 0x246430d88f91251 0x17e40f38e0713fe 0x244a47cca45125e))) (q (q (w 0xbfc18480fd17ba 0xd6c4598a0b095e 0x24643138c791676 0x247464084ed1236) (w 0x7ec447892711f2 0x381449086c90e82 0x248c522892f03ce 0x1d043648db30dce)) (q (w 0x284440d8a25125a 0x16d4401880114c6 0x199c38c4bdd83ce 0x381e18b82329c0b) (w 0x284440d8a2511f1 0x382611d8ce091f3 0x1e9c3134e0b8bae 0x1e9e2e883a5124e)))) (q (q (q (w 0x258c09881370ec1 0xce2706c7d107ca 0x10b42194e0f848a 0x28945088667070e) (w 0x1bb43668508885b 0x1d0449644338dce 0x296652c85ee9c23 0x2da44964e13899a)) (q (w 0x2fba3d3c1e70f4e 0x16dc38888070c7a 0x22cc6f6845905fe 0x14e44918929125a) (w 0x1b9c48d85f90c1e 0x2fbe365852f1902 0x20045128bbf1245 0x2fba6f6c4590b6e))) (q (q (w 0x37b44974bef9c22 0x1b2c6594ded948a 0x16dc3548afc9c2b 0x385449484591bda) (w 0x24845f7891d125a 0x79c522892f0f4e 0x321c1a047a797ba 0x186c6fd886c948b)) (q (w 0x16dc38786fb148a 0x23e4459880105fe 0x247449089230a72 0x13e427686151236) (w 0x249c36486e90dce 0x24645ee852f03ce 0x13e437447a78f4e 0x1e9c49648f98d9a))))))))) (q (q (q (q (q (q (q (q (w 0x13323d3c1e71c22 0x1f243f883b1028a 0x2bf624d84b6948b 0x18545eec4ed0dd5) (w 0x79e70881e697df 0x79c6f6cdff180d 0x72c43681c71166 0x223c3d381c111a6)) (q (w 0x2cda0f3c92703f6 0xc543948727142a 0x17fc1ad8ac28f4f 0x32744694b378b96) (w 0x1c9a6fdc92f0ae6 0x13745c58dff8e6e 0xb2c35f86c500ae 0x234a5c5c561058e))) (q (q (w 0xc6c18c892f0ae6 0x28540fe8c149c23 0x1cdc39387290d7e 0xb2c62481fc9c2f) (w 0x385c497857311a6 0x79c2b08e111716 0x244c6298dfa9717 0x79c5c5892b059e)) (q (w 0x24b20f3c1fb111e 0xdc425b4b8b8daa 0x19c6154c4989e6 0x384661d8b549bf7) (w 0x2ed6508881b1769 0x280c1888abb0681 0x2e2c6668b49124e 0x309e09a8c269717)))) (q (q (q (w 0x24b2666c3111405 0x79c48f8b8b0e8e 0x385e3e083b09717 0x15343884e19976a) (w 0x387623d86a49c37 0x2f5c2978ab30681 0x3174274891d026a 0x3f4493851b0d92)) (q (w 0x247c3a68bc31236 0xc5c167892b03ce 0x2e2c489831911a6 0x387e49681fb111e) (w 0x24742748ba91771 0x1d3470f85610afe 0xb3c49581e7123e 0xc64469831b125e))) (q (q (w 0x7ec4478b8b1226 0x2fee5fd84ac91a7 0x5142654e1f86b6 0x1f0c3f58145875e) (w 0xd6c2e5838b056a 0x17e430789211246 0x247424884ff1232 0x1d345e1891b09d2)) (q (w 0xb3c49581e7123e 0x7ec4478b8b1226 0x38845c086e69c43 0x79c48f874d11a6) (w 0x2e2c48982cf1256 0x5125c0c1fb111e 0x1f7c3f28a110f8e 0x37a20a2c491095a))))) (q (q (q (q (w 0x7c435f85f50e4e 0x131c2b082cb058e 0xe2c70b8a111036 0x21b4033845d1246) (w 0x24a42fc849118e6 0x2e043738919123a 0x146c36484ff09d2 0x2f0c48d88d3125a)) (q (w 0x244c167892b0e9a 0x7ec44789271716 0x12ba0f3c1e7123e 0x17ec2ea41fb86b6) (w 0x17f44b0486d8b96 0xce46948c1091a7 0x12dc01c84ba9703 0xe82608c6cd1717))) (q (q (w 0xa9c6874de98c42 0x343e25f82bb057e 0x385e07b8539095d 0x2ce2710c2750369) (w 0xdcc25c4e238386 0x18345a84e25823e 0xaea713c345068e 0x22c48a4e2983c6)) (q (w 0x345e68b83ae9c57 0x38b600c80130685 0x7aa717c6d9129d 0xbfc3884e318496) (w 0x38d614b8aee9c67 0x12f271bc2ff0e1d 0x31344b04e3986e2 0x1b4c2ac87129c77)))) (q (q (q (w 0x356e6ac8d5a9c7b 0x1b4437b82fd0e19 0x2a4448a4e3f8caa 0x135c21e84d89c83) (w 0x391628181509c87 0x320a723c0850299 0x104c25e4e498e5a 0x1d9c25d4e4b8976)) (q (w 0x39360e085b48ecf 0x2452727ce2b02a5 0xd1c5a84e518c2e 0x20d43424e53868a) (w 0x3f425648358ba6 0x1c2a72ac3450692 0x1c9a72bc37f082a 0x25726b1c7231ac6))) (q (q (w 0x17e42ff86e70d96 0x2c163108b049cb3 0x1b7a72dc5051521 0x397e3e48e5d909e) (w 0x86a713ce270c1a 0x1b5c71c4e6180e6 0x398e3698a749c73 0x2ce2732c49b09c2)) (q (w 0x14ac0ba4e678396 0x4545cc41758df6 0x126c272852b8da6 0x39a651983369733) (w 0x36aa735c4fb174d 0x1af426b4dab8da2 0x39be3a385c09cdb 0x12e2738c2970d49)))))) (q (q (q (q (q (w 0x17f436f4e7386e2 0x39de24f84ba9ceb 0xcfa716c0171c59 0x34d273cc21504d6) (w 0x259c7164d358c8e 0x39ee30c89149c5b 0x38e232dc2510cb5 0x1d1c5514e7d893e)) (q (w 0xd1c68b86de9547 0x1b4460e4d17868a 0x38063698e00983b 0x103c25b86bd0e15) (w 0x32ea73fc6d30816 0x128426b4e819042 0x3a1608483429d07 0x3a1e3a4861d0dd9))) (q (q (w 0x17bc41187c91ae5 0x13b43744e898c06 0x180c5098d729d17 0xd244a6845913fe) (w 0xd1c3308e889427 0x1c7a744c94d0696 0x4647424e8d949a 0x3a3e2b084d69d0b)) (q (w 0x119430883710791 0x19dc34e4e918732 0x3a5621b83ca9d27 0x3a5e039807f0685) (w 0x1b7a74ccae10951 0xdc457e4e9b8c16 0x3a76715815495fb 0x178274fc60512c1)))) (q (q (q (w 0x2bec2564ea18d82 0x183468b4afb94c6 0x77c48a4ea380b2 0xc44119864b0bca) (w 0xd0a752c967062e 0xaac02785e7005a 0xb1c16586b90d86 0x3a8e751896d1d4a)) (q (w 0x253e36c8107129d 0x36ea752c2ab0591 0x3a8c0aa4ea78946 0x2e944b88e9d129a) (w 0x179c71885e09d47 0xf4a718c6b70d82 0x42473e4ea988f6 0x3ab603a81549d57))) (q (q (w 0x25644bc856b1425 0x33f2757cda90e5a 0x371c2564eb19be2 0x1ba475789749b8f) (w 0x3ace7288ea29d5f 0x345c423805915f5 0x2bee1a283490dbe 0x2eea73dce7b1d45)) (q (w 0x12f40a9849f00fe 0x42474b81549d6b 0x253457d89511d6a 0x3a8c4b885f9122a) (w 0x245257dceb31cf6 0xb2473dc1550412 0x2bee7518afb0d72 0x1e3a533c6d114cd))))) (q (q (q (q (w 0x532034c0690ede 0x298c256876f81de 0x345c42380591d2f 0xd141a48ea38dbe) (w 0x19c275ac6051d67 0x206c2f985ef04be 0x389c36f87bd108a 0x131c2b6813d0eee)) (q (w 0xf6c1a38c230996 0xd2c00580090692 0x2c72005c605027e 0x25644aa800b1846) (w 0x3ad44a884f709ca 0x2e1a483470c0a 0x1bdc395832b11ad 0x25e42b0856d0cbe))) (q (q (w 0x2c7426385ef12ea 0x21141edca111036 0xd2c1a483470dbe 0x1cac34885e08ce3) (w 0x1afc35c86c30e4e 0x15b446b832b14c2 0x2c7426389790ac2 0x1faa348c349068e)) (q (w 0x245404586911d2e 0x19c42fc860112da 0x13ec4ac895512a2 0x2c4a6850109de) (w 0x258457d83450692 0x180c3a5896c8d23 0x32cc4ba47bd9cb2 0x7c42f94c238d96)))) (q (q (q (w 0x25e446b881b14b6 0x394c2b5856d0f82 0x1ef4611896d1426 0x14144ac8955129a) (w 0x1a444b8850309e2 0xd2c1a38afb12c2 0x18f450f89788d23 0x2cec2e98b1d0a5e)) (q (w 0x298c5068a110d92 0x394c3e187c112ea 0xd141a483470c12 0x1ba250fc95d0696) (w 0x1fba57dc6c90e5a 0x25e458e89611d02 0xd241a3897515f6 0x17ec4b04c2392ba))) (q (q (w 0x287c4a685051846 0x1b346df4a1f92ba 0x1b347208a129c4f 0x13f471389790ad6) (w 0x25843488a1f12a2 0x296c0f88e3a9427 0x131c4bc856d11ae 0x2114508881b163a)) (q (w 0x284c4b886070dbe 0x1a444ae8349068e 0x7c452d88d69427 0x131c62689790ada) (w 0xd1c508881b163a 0x17f461985fd0692 0x13f43744a1f92c2 0x14bc6854e278d9a))))))) (q (q (q (q (q (q (w 0x1b2437b8cd90ba6 0x1ccc713895112ea 0x204c3ef834b068a 0x1bbc15886b09a17) (w 0x2c6c364870b1262 0x3bc4ba863d03aa 0x12b42e985d70a5e 0xd24713895119b2)) (q (w 0x25d2158c34b068a 0x2c743f582b10e7a 0x1f7c4098d0b12f2 0xd1c1ed8349068e) (w 0x2972158c34b0692 0x253448a85050e96 0x2d9a158c2b10bfe 0xac44b043db8d92))) (q (q (w 0x25b450f897116cf 0x284e348895d1426 0x284c4aa84e502a1 0x342c6f88e849a17) (w 0x2554272849b09b2 0xc6c1654d0b9426 0x234c5708dc69be3 0x371e4a883450692)) (q (w 0x313471dcd1f0dbd 0x7c4305834712c2 0x1b7c15a88469cb3 0x396416482a31262) (w 0x25441a583450692 0x371c277894d0c16 0x257450989551a16 0x37a448a4d0b8d22)))) (q (q (q (w 0x135c26c843d00ae 0xb1c35c86c50dd6 0x1baa6f4c4f10596 0x342c4b884f11cf6) (w 0x25d272cca1312aa 0x396468589710d92 0x25b422c8e889cb3 0x253448a861d12c2)) (q (w 0x1bac39089791c82 0x2b6c35c84d70dd2 0x13c46f48e590592 0x284c4aa8d0b12e2) (w 0x284e7588e848e43 0x25d262ac50318a9 0x1c844ac8d0b9b52 0x11ec04583d29bd3))) (q (q (w 0x182c4b6894d122a 0x2564348895d0c0e 0x39066f489710e42 0x253272cc05902a9) (w 0x55402c8e2b1a2e 0x38ae6f489711c82 0x25444a6860b1d45 0xd141a484f70a02)) (q (w 0x37a44b8872112b2 0x345a348c69112ba 0x17e46f489711cb2 0x3a72390c6911c56) (w 0x1c844a646918d22 0x1b4c25b46918d22 0xe40a947218a9a 0x1446ec4de9805e))))) (q (q (q (q (w 0xfac2d24dd9809e 0x2f441db81549c57 0x390608d8cf0876f 0x392c21e85451c59) (w 0x126c26b84d90976 0x38b64ba86d309ca 0x256446b87471b3d 0xd1c2638b1d0afe)) (q (w 0x55246bc34912ce 0x284c7164d9f9bb2 0x284446b895509ca 0x235e4ba86df108a) (w 0x8cc509ce0f14f1 0xb2c154826f18ba 0xc6c6e58731058e 0x1b4c4b388d712f2))) (q (q (w 0x13f46d948d792ea 0x25d446b89711c1f 0xdc4469895c91af 0x2bc44b88e9f129a) (w 0x234e46b85f90d22 0x25843078eaf12d9 0x37a41c086cb174a 0x257246bc8d30d22)) (q (w 0x25b43648cb316ce 0x140c4ac8e5312ea 0x25343e48b6791ae 0x1bdc64b89609967) (w 0x2c744bc89750e5a 0x25341a58349068e 0x235a659ccb31046 0x235e65989590a06)))) (q (q (q (w 0x235c3f787c716cd 0x39445d248d7929a 0x25542788de90702 0x235e469869111ae) (w 0x37a41db8ead0685 0x235c1dbc6910a0a 0x308c158896c96cf 0x255446b850512ba)) (q (w 0x2d9e685895916ce 0x2582611c5051bbd 0x235e46b8c2316ce 0x25641db82b112a9) (w 0x17fc4b6894d0e92 0x2e944ae89610bf6 0xac646b85f90dda 0x14144a687bd12c1))) (q (q (w 0x2542158c8d70562 0x253474f88d31d66 0xb021dbc2b112e2 0x25323dec2a30db2) (w 0x5440a6800b0786 0x2e15889710d22 0x25e42b58a5101de 0xa5c10e81df12a6)) (q (w 0x2bb40fc83430556 0xd1c338860112da 0x234c4a8834512ce 0xedc045869106ea) (w 0x258448a82b112e2 0x235e27781548ce3 0xedc045867112aa 0x22c0aa43b7922a)))))) (q (q (q (q (q (w 0x25345b3c5010ce3 0xac44b886df1d3e 0x12b453188471967 0x25441a2834901de) (w 0x24541db895911a6 0x1a2005c9610016 0x35cc33281f308ba 0x206c3e485ef0be6)) (q (w 0x1b7c68b8845109e 0x18644b6894d12c2 0x2400283470c26 0xac44b8813f0696) (w 0x1648a800b0bf2 0x25c446984ef1b8d 0x26002895d0562 0x25c40048a1f12a9))) (q (q (w 0x26002895d0562 0x244ac85011c9d 0x211c65989148017 0x2c07784ad14c6) (w 0xd141a4800912b2 0x532004c8d312a2 0x241c08039005e 0x1634888d3000a)) (q (w 0xb82004c24903d5 0x78c3de400b82da 0x5b617b88b680d3 0xe0a158c07d0795) (w 0xe061e48d59082a 0x5c00980190fed 0xa9415e43b7933a 0x9fc542466583c6)))) (q (q (q (w 0x10fc02883a28d23 0xe0a3dec3c907a6 0x2cca45bc0390966 0x234e29c8b2b037a) (w 0x2456203851507c9 0x7ca01dc03b03d5 0x25362f785f304be 0x1c42331c6030cc5)) (q (w 0x34aa4aac2ff0e8a 0x1d824aec23305e6 0x210250fc0f30206 0x229400980170032) (w 0x127c0878762950b 0x118c23780168ec7 0x181430689da9967 0x345e18a8b789a17))) (q (q (w 0x93c695c2db0465 0xb2a6b9c70f0e16 0xac1094b95972a 0x1b5c57e4dc7806e) (w 0x377e38b8cfe95fb 0x37a622d81c30b6d 0x1ad435d82ff0e19 0x9d4223867a9c5b)) (q (w 0x111e211839684eb 0x1f4c2e782df18b1 0x24240ed81f90466 0x241216fc6cf0546) (w 0xc5c6bc4c598cc2 0x38464848e109c97 0x16d216fc1e305bd 0xb7c4794e4f8ae6))))) (q (q (q (q (w 0x38441fc82bf057a 0xa8c5018c3b0592 0xe2c2f942df8d9e 0x364a1fcc1d3039e) (w 0x19842f84e118a06 0x25ba729c9051ca3 0x28a24b7c6db0246 0xd6c2eb4a2989c2)) (q (w 0x3a060e981cd1cf7 0x394a742cb550579 0x73c36f88451036 0x24442fc8e5383a6) (w 0x243c67b8203182a 0x80e16f890d0546 0x80c48587451701 0xbe467b81db041a))) (q (q (w 0x80e479890f1212 0x2d2a106cd1f0be1 0x76c0f182330b9e 0x243a15cc9090572) (w 0xae474282df8daa 0x280c61d890901d6 0xb7c5b142b98546 0x87418882330482)) (q (w 0xae43e981e10056 0xb2461d8a0303f2 0x80e10182a31212 0x836330820d0dbd) (w 0x85215cc3171595 0x333411942df84ce 0x24245aa82bb03b6 0x80e1518e4b0406)))) (q (q (q (w 0x23ca5a5c47b0d3d 0x29c426442038406 0x2e0671d83f894e3 0x30ee2a886590e19) (w 0x333624d84e11c71 0x1d04485820d1219 0x8360e981cf0e8a 0x1b9a62dcc5b0be1)) (q (w 0xdf2399c61d0e66 0x1af426e4e85882a 0x3a7639a86e69d2f 0x39460e981cf1ca1) (w 0x199274fc1c71161 0x16c2751c6d905d6 0xc6c57343a7874e 0x3ac6039814c9d5f))) (q (q (w 0x24145c0c6051701 0x1b5c1b884be9d67 0x3ade167888c9d6b 0x1fc75cc1dd0439) (w 0x7d434887d30466 0xb2c15582a903f2 0x3aee18d8909058e 0x3af648586011209)) (q (w 0x1b9a56bcad71d01 0xb3c47a4ebf8e9a 0x2cbc3484ec18406 0x3b0e4848aef165f) (w 0xb8c597cb2f0681 0x14045454ec59212 0x182c4248e809517 0x36ac545890311f6)))))))) (q (q (q (q (q (q (q (w 0x40445848498e86 0x23d429785530956 0x36743874ec78406 0x243c48489030da2) (w 0xb8c5684d9d8dde 0x1da450682b71996 0x181c36f8851108e 0x242c0e88d9d0ba2)) (q (w 0x243c377888d1092 0x80c47a81cd0202 0x74c0e8883f0e8e 0x243c2488ec71d82) (w 0x1d1c17f833a95a3 0x199c2bd871f0612 0x14f43fc86f50eca 0x12ac25685170806))) (q (q (w 0x289448388f70446 0x3b1c424890b0b52 0x20fc3778ec1111a 0x243c24881d303a2) (w 0x3b0a28bcad11162 0x196237ac8f305fe 0x2e9a424c41d04a2 0x3acc47d48f78a02)) (q (w 0x145c07788f311ee 0x53228bcec1111a 0x3acc47d89078116 0x534045850695a3) (w 0x2b444864ccb82a2 0x14dc6634ad191e6 0x3b04568888c998f 0x316438f4ad1921a)))) (q (q (q (w 0x2444165856b0612 0x1bd4479873103f2 0x4143e98dd11216 0x2cac4588ad10222) (w 0x3b0444685171202 0x12444878909144a 0x145e486820311ea 0xba41b387b90f51)) (q (w 0x242c595860d0c0e 0x3b143a387451202 0x12ac25682b70806 0x87c0e6800303a2) (w 0x23d4479890f0446 0x1d1475e40038406 0x40445886f5043f 0x124448786df0006))) (q (q (w 0x1e8c422820311ea 0x2cba001c90d0a2e 0xada111c8f31212 0x88c45882e30202) (w 0x211c36f821f0dea 0xc3f38a630ed2 0x243c0e681d1121a 0x240a001c20311ea)) (q (w 0xfe20e8c8fb1d02 0x241448188fb15ae 0x1b9c2fc86170c42 0x243c00186c911e6) (w 0xe48780030e82 0xc47e86d30dcd 0x87e4878741121e 0x243c0018e0f11f9))))) (q (q (q (q (w 0x329472489108447 0x291438a85610ad6 0xe2c62788230fe2 0x242c482890108b2) (w 0x18745e188fb1206 0x23cc3a086210c2e 0x243c0e78223111a 0x87c2fc800311fa)) (q (w 0x88e33a8c5c843f 0x171a140c2811779 0xffc29f42e9886e 0x108c3548b1c87f3) (w 0xaa460945179a1a 0x2eec2a284b68deb 0x10d41d1800f002e 0x3aac30c83cf07a6))) (q (q (w 0x23ec27d808b06e2 0x1b4c26189091702 0x23cc487800311fa 0x87c48682cf111a) (w 0x29d23d1c20311ea 0x23ec27d86191d42 0x1e8c5c083770ca6 0xc47e86d3120a)) (q (w 0xb3c44688f3121e 0x80c47a821f121a 0x1e8e18d8dca8007 0x17c4728865f1222) (w 0x24143d4c1d3039e 0x1ee636f88451036 0x243c00189030c0e 0x242a001c21f121a)))) (q (q (q (w 0x242448780031ba2 0x18741ed890e8007 0x17e45c8421f91e6 0x23fa3e9c00311fe) (w 0x3202458c0031722 0xc47f8a458e6e 0x240474f8b3494eb 0x12dc390852f0ab2)) (q (w 0x20242eb890f06aa 0x17c440e8823141a 0x241453a89110cc2 0x185c310890311f6) (w 0x73c47987d31162 0x87c48581d3039a 0x23fc27186cd0936 0x1d046c141cd8006))) (q (q (w 0x223400188ff0d9a 0x7420e6c90f039a 0x23f42fc86170c42 0x1d0448741cd839a) (w 0x7463648d82839f 0x241440d87a9121d 0x17e447981cd1026 0x1b9a0e6c21f1216)) (q (w 0x243a0e6c1cd039e 0x1c420e6c1cd0d92 0x19c447941cf8a5e 0x3aec729891083a7) (w 0x74c47d860d11e6 0x74e0e6890d1216 0x1a9410fc4390cf9 0x8cc32787d38d3a)))))) (q (q (q (q (q (w 0x223648483170622 0xce416581f518b9 0x23cc75d8297111a 0x20245ba488d9212) (w 0x74e44681d29163 0x23ec485860d0f71 0x243400188ff09de 0x3adc44681d3039a)) (q (w 0x80c47a81cd121a 0x17e471d87a88007 0x242c0e6890d0006 0x128c5dd4003920a) (w 0xc4848db483a7 0x80e17f8abc8007 0x171a001c003121d 0x180410647a988ea))) (q (q (w 0x243c3a2890b120a 0x7360e6890d0006 0x243a106cbc1177d 0x73448880030e62) (w 0x7362b08dc28007 0x1732002c0051125 0xd2c3e745cd8696 0x196e20e865a8f73)) (q (w 0x351a3e7c413116d 0x1b346a2488d8d92 0x22de72a80049127 0x2bf2479c7311c7d) (w 0x13ec75548f589c2 0x80e3a2820291f7 0x30fa47ec5fd1899 0xb3c00248ff8bfa)))) (q (q (q (w 0x240e36b8c489203 0x34d2482c40d1cfd 0x1b5455149098da2 0x24362708e909217) (w 0x1992487c62d1229 0x151442c46658db2 0x24462fd8cba90b3 0x379248ac6db1a65)) (q (w 0x1bdc65b4a75802a 0x20a631688289547 0x348a568c6d51909 0x1b6c6874ad78e72) (w 0x2cbe13f8e7895fb 0x31f25c0c74718e5 0x15ec2164bbd838e 0x2f060e38d42885b))) (q (q (w 0x122a349c7310d25 0x4b2245c48d07ce 0x2452093c1270022 0x1cb4551412d893e) (w 0x10061ff8400891b 0x10b248ac56b17d1 0x224441442d889e 0x1dc4b9444f9256)) (q (w 0x2eec26c4aa39256 0x76c67b4bbb97a2 0x14c429b83e497d3 0x313600c8d3a9893) (w 0x20743f586b3192d 0x31ce424819a98b3 0x18741ed4c7d8e22 0x32de3f08c4e990b))))) (q (q (q (q (w 0xdfc65dc4150e21 0x126409884ca9a1b 0x18743734d0f8716 0x170c23d850c9a47) (w 0x1cc1a84d338b82 0x21c6362802d10e2 0x172c69ac38b0bdd 0xeb42478c749a77)) (q (w 0x1f244228a11098e 0x27346894c75909e 0x132c02385f49a27 0x1d842e6838d0cc2) (w 0x1ab421683e50f42 0x1736001881b1422 0x2b523d0c7311c65 0x31a44774d438d5a))) (q (q (w 0x351e09884c89a8b 0x367603981f90431 0x350c2b083a70be5 0x1b741d2850709ba) (w 0x213c40488451036 0x1b7c4238a63095e 0x54007812a874f 0x1e4c3fe85829b6b)) (q (w 0x1ff61c584ca8b07 0xd646f2c63f0ba5 0x48c6a94e3b8d5a 0x12fc1da84ba9aa7) (w 0x128426e43b59aa6 0x375e08b8dd69c7f 0x25ba724c4f702ad 0x157c25f496f8546)))) (q (q (q (w 0xfa41fa834d1ca3 0x39561bf84be9ca7 0x39e62b9856d136d 0x39e446f856b11e1) (w 0x39fe30289c89cf3 0x1b14740ceb11ca5 0x1b6c4a781e30582 0xbdc17c896f0236)) (q (w 0x1b141538e809d23 0x25bc08d86db0582 0x532740c2f705f2 0x157c25f849f10e2) (w 0x1b6c1f683f706fe 0xbdc17c84fb0236 0xfac2918e549d3f 0x5ce24f876302e6))) (q (q (w 0x5ca72ac11b0299 0x21c472941738db6 0x3942438c11b0db6 0x116c4404e5186fe) (w 0x263c6858df308b2 0x7244424ea193f2 0xbe475082f919de 0x1a7c2d08e209d43)) (q (w 0x10347508e218e72 0xf9c19f852f0832 0x116468c86de9d43 0x377c4fc897b131e) (w 0x10542058e210ea2 0xf9c75084bf06aa 0x5bc519833f1ca2 0x21c424f876302e6))))))) (q (q (q (q (q (q (w 0x164107808500e6 0x3a7c5aa86911caa 0xbac17b8e911d02 0x46c36d82f505f2) (w 0x13f427284fb12de 0x5be08d86db1572 0x2d520b9c1f70425 0x5bc4df8df50572)) (q (w 0x1d8e107815282df 0x21c24bdc16f0236 0xbe44b7821b1cc2 0x55a438c1e305ee) (w 0x22c0964b558416 0x2d540f1821b10e2 0x54a096c11b02de 0x46c4bd812d0402))) (q (q (w 0x8ca096c16f1bea 0xfdc039869102e6 0x1b1415387671ca6 0xbac17b812d0582) (w 0x1b6c6fa82f505f2 0x4b60b7896f0236 0x5be43581c9115d 0x5bc0de81c310d1)) (q (w 0x2624643887282df 0x262a0b9c45908be 0x190a160c45f08b6 0x1ab42eb85d30476) (w 0x4c00c88548477 0x1702175c87f002e 0x97c34542e985d2 0x1aa4702425f84ae)))) (q (q (q (w 0x1d9e26f87208c87 0x1a1434582391051 0x25ee5268bbe90e3 0x654138824d1a55) (w 0x29360d881af0326 0x2a625aac58b09ad 0x175c2ea84050c82 0xdcc1584d198006)) (q (w 0x1bc42ba87188563 0x4d42bf8a709a57 0x4d42bb84c89bbf 0x381633881e69beb) (w 0x1b0425f4e218a02 0xffc2da46b58d6a 0x1cf43724e518b6e 0x24e00180928dcb))) (q (q (w 0x1d4a5f3c00317cd 0xc00647538006 0x1d5e0018756801b 0x1d82588c0031621) (w 0xc3ac47618006 0x1d7e001875e8eb3 0x1e623cbc0030f2d 0xc3ca47998006)) (q (w 0x89600182248f2b 0x2a624b1c00312c5 0xc7064a998006 0xe0018a1e9c1b) (w 0x26ca50fc44b0d49 0x226a729c8a909ca 0x394e72984e309fa 0x86a72ac10512e5))))) (q (q (q (q (w 0x3a060398e6183f2 0x3a46450808510f5 0x3a7e4c984f11131 0x3a86082811112e5) (w 0xfe4755c79f0ff5 0x3ace28f85a487f3 0x13221edc3db1155 0x394c74f4eb78276)) (q (w 0x116c4424e9f8dba 0xc1f24ebb931e 0x257435f8e4a9d7b 0x7d41194ec18e26) (w 0x3b0e35f86fb0592 0x172c33085fb18b5 0x1e543c681f298b7 0x3b1e3108bdc9d8b))) (q (q (w 0x1a2a764c4e90a35 0x185c5d24ecb88b2 0xd6c15a881c974b 0x357a766c5cb1a76) (w 0x1c7a767c5630a62 0x5c4214ed18ad6 0x3b4e4df80190026 0x1a6e32684710d35)) (q (w 0x2a1276ac76107c9 0xeb276bc55b0a92 0xd0276cc44d070e 0x110c5424edb97b6) (w 0x1cc46e58c830a3e 0x1b5466e8a470832 0x6f46bf4a4785f2 0x291e18d8a4699bb)))) (q (q (q (w 0x1a9276ec4a309ad 0x32ea76fc47b0c8e 0x88c6e544138826 0x86c01682148447) (w 0x3f407a88bc9977 0x944127819a9dc3 0x3b961d084da9dc7 0x1e4643809b01a5)) (q (w 0x15ec1c384c69dcf 0xe3400187b89dd3 0x1d5c3ba47b98716 0x2bce2778af28eeb) (w 0x3bae2b485630fa1 0xb1c594c1f51651 0x2ca44a94eed8596 0xc5439549538596))) (q (q (w 0x3bbe1ab8ed49653 0x464778c4fb0971 0xac1e54ef386e6 0x249a77ac3730972) (w 0x27c277bc9e5052e 0x1b443864ef98636 0x27b277dc6350c76 0x3bf631a852f0e22)) (q (w 0x18d431d86d30e19 0x3c0607587b09dff 0x18ec5b182bf0d8e 0x1edc1cb4f038c72) (w 0x1b543864f058fa2 0x168a783c6350c76 0xfcc4f88d4b0642 0x3c1c4f64d4b87ee)))))) (q (q (q (q (q (w 0x249a784c333065e 0x26ba785c15500e6 0xe845dd87c58f8a 0x55402c808b1312) (w 0xbac4f2831b13e2 0xfb413c8295052e 0x3c2c4ec83f707e6 0x1c32785c83b124e)) (q (w 0x24546a54f0d8d92 0x262476989af0922 0x141428184f1133a 0xfdc1f983ed09fa) (w 0x198441b49158612 0x27a422e831b13e2 0x3bfc4f64837922a 0x322c1c98ebc9dff))) (q (q (w 0x344c1b08d4b16f6 0x289477d84a91402 0x21144f68a631422 0x18ac36f8d99108e) (w 0x1244261830912ce 0xfb41f98ed31dfa 0xc64474462b87ee 0x211450884c70afe)) (q (w 0xe2c18d89f10dbe 0x124431585011312 0x12124b3ceff133a 0xfcc1f686370536) (w 0x32544f844858c6a 0x20e476586610b62 0x1b7c427884d1012 0x27940b986370c76)))) (q (q (q (w 0x3b4c4c48efd090a 0x259c69384eb09de 0xfcc1f6823104f2 0x2764197833307ee) (w 0x5ce7858f091286 0x140c48a848513c9 0x3c2c4ec83330a0a 0x259e3008ef6890b)) (q (w 0x276424289e902e6 0x13bc31589ae82e7 0x121677f899d0a02 0x262414a883705d5) (w 0x24544f48485124e 0x3c2c0b985f91dee 0xfb413c8f091286 0xcbc19983f707e6))) (q (q (w 0xb3c4a1417393b2 0xcbc1998f07090b 0xfcc1fb8173150a 0x17820b9c9ed07da) (w 0x18e431a83710dae 0x18d431d8f0c8c57 0x5cc4f489ed106f 0x37ca0b9c333065e)) (q (w 0x2fba197c1c90a72 0x205441e49158d96 0x1c9240acecb08b2 0x4243d8483d8e6e) (w 0x32563a0883697df 0x8bc4f68bd9106d 0x392608c8e489a27 0x53275ec08b11ad))))) (q (q (q (q (w 0x372c4f64ef7822a 0x12120b9c1730c6e 0x8bc31d870d17b2 0x121277dc9ed0c6a) (w 0x72c6f944858daa 0x1c4c769852f08be 0x121477d83350e8e 0xa5417586350c76)) (q (w 0x27b41f683f707e6 0x249c14b89e512ce 0x26fc5b38988866b 0x20e452a845f08ba) (w 0xbac13c86df109a 0xfb41fb83f3052a 0xa5c4f289670cc2 0x22940b989f1124e))) (q (q (w 0x15ac40a4335866a 0x153452e8ed31312 0xfdc1f983ed09fa 0x18ec31a870b0a5e) (w 0x12163648d83135e 0x36c4281821102a9 0x1c2c1fb83ed0aba 0x325417f863b0c6a)) (q (w 0xcd44f486c90e82 0x9e4242892713da 0x27940b989f10cc2 0xcd44f48741052e) (w 0x2622242c92713da 0x17e430186ed0a0a 0x249c14b89e5090a 0x27b419a89e90e82)))) (q (q (q (w 0x13fc315855c890b 0x180c37689cd1312 0xfdc1f685f90bf6 0x13fc27c855c902b) (w 0xec24b3c3f707da 0x26bc1c58a23163e 0xfb44ce855d1772 0x1f1277dc52f07ee)) (q (w 0x11740338efb1902 0x232407a89671312 0x12145428db3102a 0x1c2c68982ff1286) (w 0x27a43648741192a 0x18ec13c89ed066a 0xfcc14a82eb0c6a 0x5cc4f883ed07ee))) (q (q (w 0x5ce493829713ca 0x373a175c38b0759 0x14140aa433595a6 0x5cc4ec44858116) (w 0x18ec364870a82e7 0x2f6478347c58c6a 0x178240ac9ed045e 0x53201dc5e30076)) (q (w 0x2ac43d849678222 0x373e2978df2992b 0x3bee08381170f61 0x1c4a77ec10902a1) (w 0x20543a386d50aba 0xfdc1f6863b13da 0xd6c4e64eff8c6a 0x1cac19588e89e0f)))))))))) (q (q (q (q (w 0x18dc31d85610ada 0xe4073834e9e13 0x18ec369870a9e17 0x126c3b34f0d8c6a) (w 0x2fbe08c8bee8ecf 0x2622787c2a30589 0x17f430289cd0c56 0x2b363648acc8c57)) (q (w 0x28445128a0b13fd 0x1f163e289ec9e23 0x3c4e277808707a1 0x1f1250bc38b142d) (w 0x4143d847c58a5e 0x3c5e09a8a069e2b 0x7f256dcadb09b9 0x136278cc04f040a))) (q (q (w 0x206c50b4f1b8742 0x15c1d04f1d9422 0x26bc1c589889e3f 0x332a790c4eb0a02) (w 0x2cc44f64f238226 0xd6c1c581449663 0x3c9e3a089ec9e4b 0x206c69a4b319662)) (q (w 0x16dc4bd88010d4e 0x15ac33084590c06 0x3c0e54e8f029e53 0x3cae4a6875f0f1d) (w 0x37bc6eb806d0f61 0x325c5bd89f080db 0x2cec3ef8a111036 0x26241c587c50922)))) (q (q (q (w 0x389c28289af133a 0x2cc42fc863b1b06 0x20f23e2c6e90b96 0x18dc31d89f11a96) (w 0x279430e8926992f 0x7044bd4d4b9662 0x1b243e24dd78ae6 0x2cc430b89cd13b2)) (q (w 0x3ca464b47c593da 0x15740e38c81135e 0x20dc38582ff1192 0xfb431d89ed0d92) (w 0x352c4ec863507ee 0x26243e288a50b52 0x3b323e2cb310c42 0x26bc4ce86610922))) (q (q (w 0x250c6c1854d13e2 0x344c364870b15f6 0x17e431a863b13da 0x185c4e68d4b13b2) (w 0x140c59886211312 0x3c9264bc7c5137e 0x23244d7899d01ea 0xbfc4a18bb90a9a)) (q (w 0x344c36488370e16 0x17e431a863b13da 0x262430b89cd13b2 0x1f144df8b310c42) (w 0x3c9c4938c97114a 0xf8b 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,15089819494550180372486),(2,548888),(4,810740302977540228),(5,75564874335441879278280851),(6,1805979735667294212),(9,1053962173398220933),(11,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(19,126033025614159698469126149),(29,604186074354943536044875022504),(52,125906229469332),(54,1058464671835824273),(73,3166850113202627131669033295454382120826470417),(147,954862087519273109),(150,1008923426667438233),(161,12617964804669589102613),(162,257517825444211009154460098580),(173,73752924623199418436657316),(182,103915996078108),(183,711654512695975969),(185,1925297),(186,1139548704904274066),(221,140753663508661),(230,8227792854558288977952),(231,1153060608666992733),(232,1153060609539629209),(233,118211661340804),(243,168),(249,161631296610310),(253,12544240884268099248148),(257,139104395829405),(262,13245334269153927553118),(271,139654017458350),(273,9408979020804452237501),(274,1769972931565568044),(285,901327947130241644526205239364),(303,13577312602188096593959),(310,38387859393790403114426397),(314,16108085391),(320,7674633757517367353480),(334,77077212210583682084364422),(336,1819486138784964626),(344,65289853509024612403519621),(346,1032473428562000832011971362869),(348,1433769),(349,103366241058964),(352,1080973868241920017),(353,139103321890964),(358,12752142375),(360,255046176938135870873455444041),(364,1270082716897075218),(366,66498963570875804693971084),(367,8560149533948669903012),(372,1153045214430691535),(373,99135754595085519656919108),(376,1139539361270243502),(377,1139539361270186141),(394,140203437580460),(403,14899601567),(407,36573843403005762589663249),(410,231455318745161),(417,80273342496835),(422,108311694327940),(423,109411205955716),(424,116008275722372),(425,124804368744580),(434,11953868503918762827780),(435,11953940561512800755716),(436,11953940565911115702276),(446,954875284611965060),(447,1026932878649892996),(448,586853704731496090487578239174),(449,1026937276964839556),(458,12027664488512367419431),(459,12027736546106405347334),(464,113263121064070),(465,117661570228358),(467,167636523762327755387079309643575449905147119130689556),(474,604181237950603220591672991878),(475,981901280825409620),(491,12396716470724299653136),(493,1121528813936902168),(498,15053020595190753755202),(500,112709740839044),(503,113809252466820),(506,120406322233476),(508,2150165702038314504837535380291612),(512,15385052987366054699085),(520,594278926303840326245927731336),(521,1153060606586691772),(534,15237582624165011775561),(536,1153054008510218409),(537,77380439978843247753101464),(547,12027736547755672788998),(551,1117003217701371920),(578,136902687924377),(581,1080987069898621072),(582,9408979025203169960124),(604,990910679573102740),(608,633901773527669425848832401556),(651,7748752081750438496603893685411872),(653,139104932864216),(654,126941712488478997090025498),(661,9335025395928627650713),(662,75566055071195379098968221),(705,2555846082366163931527589801771038),(706,2555846082063747991168796903096350),(742,309054892152826122236138738444093915253309514558095364),(743,1868003),(748,7221171720671603667255883295662148),(749,633901773896676369315980345541),(754,1062977070777794724),(757,855787294636171401),(758,15385021453372368527389),(789,8671014666863148605543),(801,14093884491595489370191),(802,1639370194458083372),(812,1080994217999302828),(813,138554573168781),(814,1135037413527748780),(817,13208377720165357969481),(818,1031427681311695017),(823,13503521126143398363182),(824,118760746066073),(828,139654084812974),(829,131957436039342),(830,139654017433774),(840,128655344148649),(841,9408979022454189801662),(845,77380587593335931865243849),(856,1878068121400131634),(858,1022438075987951764),(882,1139547611097530584),(890,9224227824150619873437),(904,1153060608667254972),(906,12618009843414641926169),(912,9335065929974743187652),(921,1148554810553671849),(937,1751936540138848260),(938,12617908383),(939,1769950938648330244),(940,1787965337157812228),(941,38386973832974677473402909),(942,1769946542883889170),(943,1823994134176776196),(944,1842008532686258180),(945,8597155608787969843348),(946,14352044320389790793794),(947,1139534415213011140),(948,3547445),(949,31133234447846165530722324),(950,3252489),(951,10268770325),(952,9924825742699498405954),(953,3318031),(954,19948382936384840604368900),(957,2892057),(958,12138101729434332725256),(959,3547417),(961,3350811),(962,2892061),(963,3547421),(964,3547423),(966,3252519),(968,3350823),(969,14499618272979467206722),(970,1783483730447679532),(971,1819512527466643500),(972,1842030525603495980),(974,3350833),(975,14794766178158820032578),(976,1148557009039884445),(977,17114833134),(978,936841640957542536),(979,9445881512302029979820),(980,9445818456959310561485),(984,129202415255684),(985,3252549),(987,3252551),(988,2028486098790218399601680219283477),(990,72241877984119475637133508),(994,2040043),(995,3481929),(996,3514697),(998,124826092304153396034289690),(999,125359158239381),(1000,14610298737421724516418),(1001,77380624486822979772481710),(1002,80273342496875),(1003,92368775725188),(1004,1026900988382969956),(1008,2941269),(1009,3449173),(1012,1126004373065261210),(1014,3449175),(1016,3514711),(1018,900800198816596040),(1019,954843394345042004),(1022,12618036865013211799574),(1023,138548264091780),(1028,3514721),(1029,1153050159279759517),(1031,1143994578694602878),(1032,1080944183911415920),(1034,17181794485),(1035,3481957),(1037,3383655),(1039,3449191),(1040,3481959),(1044,32946918338680239438708780),(1047,963850593599782998),(1048,80273342496870),(1050,279807698323500494243930701892),(1052,3481969),(1053,14496768133),(1054,1148555360645005502),(1055,1860053722890649650),(1056,684627416702812184),(1057,1008886589873487968),(1060,131957302001805),(1061,140754602934431),(1065,810728206269186100),(1066,657604719426961424),(1067,1153060604975915181),(1068,77380587593325485431103688),(1069,314473344153958015459305963568),(1070,17114833130),(1078,13134590746619634556964),(1080,61146779990769587196180854342714753090),(1094,1148557009912430780),(1097,1121517267924459668),(1098,1117012568181407864),(1112,15827743316089401245725),(1115,186922681524277),(1116,15385071003414905503780),(1129,29319919496391666742583325),(1131,118210990121096),(1132,711649014467035166),(1145,140204712960173),(1146,1031445275377049801),(1147,1013420428419604628),(1148,140754200207561),(1149,1031441426146336915),(1150,13208413748962578186278),(1151,13208413752811003355174),(1152,8120721461),(1153,8449622216635707965641),(1154,9445872495206566863053),(1155,110512261243028),(1156,9445872508951535780027),(1157,1139548159779504309),(1158,8892362086054467592393),(1159,15053034108739421585474),(1160,13208440776058035019846),(1162,136904567349449),(1163,77380587633871627382128813),(1177,633901773896676373164203933900),(1190,108209708009455645025157126),(1191,1031423831812808851),(1193,1148546560592019625),(1194,1139543212715376797),(1195,104465417216157),(1197,72846082639502610793832584),(1198,626471413061316077540284399773),(1199,900818887359651892),(1201,983027757818548728225922727940),(1203,86321931550853),(1204,1080962875139153972),(1205,9371972920119111884869),(1207,117110136447109),(1209,1116972980930379896),(1211,109959283810405),(1213,314473646385412920766806753312),(1279,12618036868861838114889),(1280,12618036870511105556559),(1281,1556661),(1282,846776247090651269),(1283,1540282755446382614),(1284,779213455781740692),(1285,1720444882952806462),(1286,3416421),(1287,1098977826827378841),(1288,3383639),(1289,77380661434358717948068013),(1290,16040476847),(1291,886468435123296017398301794342),(1292,14093884496544566927422),(1293,77380661294731738014687439),(1294,131949516365925),(1295,9445818463007429492817),(1296,9445881522748330311893),(1297,1531274456680013844),(1298,3383679),(1299,123709488226505),(1300,968391031363379333),(1301,119858781192347),(1302,1067452075250319412),(1303,16443154552),(1304,17249017952),(1305,128655679651999),(1306,13208364209916567396422),(1307,977365239832674376),(1308,977347095474798616),(1309,3137913),(1310,1148557009576755388),(1311,2056382),(1312,17249017982),(1313,7674552683927042113669),(1314,140204444410069),(1315,1148557005348339736),(1316,1544788004811014224),(1317,38387896273767753061204000),(1318,70730351792703873494499476),(1319,1544781406935744532),(1320,3468379745758919294996),(1321,1148541614937571544),(1322,111225640025578959729721392),(1323,17248010360),(1324,12654961887705280823366),(1325,17114120351),(1326,1153058408301666473),(1327,881516070503235676836121051156),(1328,17114218655),(1329,3416405),(1330,2892117),(1331,9335137996365948010692),(1332,73753182891143743537709225),(1333,29319845709414273399390228),(1334,1860038328989663302),(1335,896311993962717318),(1336,115465033918161135642271766),(1337,11363748325148156264468),(1338,118761685844115),(1339,9371923354684687646792),(1340,9445881522748867313852),(1341,999917878962102407),(1342,6863004042621361627236),(1343,9334908288592877338778),(1344,8412724170455587283040),(1345,689132662241525788),(1346,981897982155882520),(1347,8117540287063462060180),(1348,140753663131817),(1349,9445818456959310438553),(1350,77379886544991440625787077),(1351,16712114228),(1352,1121530462131003561),(1353,9445872508951536042172),(1354,139104663568468),(1355,139104663273524),(1356,262470492037476332793191841836),(1357,4464580493531580956752),(1358,11946762375),(1359,1098995419684708499),(1360,633902378470253129724186722479),(1361,9150490364358582894712),(1362,1153060609606779061),(1363,140754602557599),(1364,134704671678662),(1365,2089138),(1366,12752068743),(1367,11342700679),(1368,1556627),(1369,633901773675270397285614624942),(1370,14093884491596093440062),(1371,9335025395928627650708),(1372,134153036538004),(1373,1053947328648847525),(1374,9445872508949925167261),(1375,977365239832690760),(1376,2924885),(1377,257522057164249056065618214932),(1378,972895731106521223),(1379,8855464059666629992472),(1380,139100368904325),(1381,12752117929),(1382,140204713124072),(1383,1085495064887853192),(1384,77380587534779238151790760),(1385,3449209),(1386,4464580490782197825556),(1387,9408979020804452245685),(1388,1720444882952871998),(1389,122060220711078),(1390,9335052421375286984858),(1391,77380587593335931865440432),(1392,22885113960),(1393,4464580486933705687060),(1394,8892375573760652378248),(1395,140753663148201),(1396,77380587593332631719485609),(1397,77380144857947019029061768),(1398,1085478022457639048),(1399,140754468339869),(1400,136904768659609),(1401,968384431072116881),(1402,118760745934993),(1403,67102983902949884914958470),(1404,1157562007659987028),(1405,140204713124056),(1406,66498779337639292866560134),(1407,53198529038822694076924040),(1408,9371954918370892693659),(1409,8560320698775009566884),(1410,136903493492905),(1411,1724930340168548422),(1412,257520848090832965900827885576),(1413,257520848017045989606123896840),(1414,257520848090832965900962103304),(1415,1153061709319880926),(1416,262468981064678267941168398340),(1417,5111771407403575510474127448834244),(1418,76171182140357687318487176),(1419,2150183033198643116711202311913476),(1420,9002970490152766570589),(1421,136901345706132),(1422,12618144956902162448454),(1423,2793801),(1424,12581147876616525365316),(1425,1139531116677685405),(1426,76473561146694288360972484),(1427,38387896215219308503482400),(1428,9408965508356302946476),(1429,12544222866021097578525),(1430,140754200363189),(1431,1153049059701104804),(1433,1535780805556273184),(1434,12987016787981905764384),(1435,31133566480230643780583444),(1436,12987016787982039646225),(1437,12544240884268099321929),(1438,810733700538114069),(1439,140750106255527),(1440,140754200363237),(1441,5192920853161189796119410466226348),(1442,999903583431549085),(1443,8412616116498780954676),(1444,134153036538020),(1445,72846562344937564032016560),(1446,8117414171977157157004),(1447,1099004215777730733),(1448,99136086640987943144570948),(1449,13134635782615975370820),(1450,1013428677844287695),(1451,3023201),(1452,13023869734385554604100),(1453,257520848017045989606124191776),(1454,279804977834523939713378205728),(1455,99136086627470547662479430),(1456,2924873),(1457,1098981675319574661),(1458,1098977826827509908),(1459,123708548391065),(1460,16980582632),(1461,257517220870620737397615394824),(1462,900799097895395409),(1463,9335097462319832473764),(1464,1720444882952634419),(1465,12544222866021097381908),(1466,12986944728738130296861),(1467,140754603163886),(1468,1153061709319880894),(1469,12618144956902162473030),(1470,8560320698775009263749),(1471,1148555359906676895),(1472,139103926231185),(1473,8117414156583860076691),(1474,7674638263315883761806),(1475,29319919505397767626555414),(1476,14899470478),(1477,9003002018649834406021),(1478,1126034062429560979),(1479,117108659953811),(1480,136904768676053),(1481,279803768798001336046537932822),(1482,113262449524879),(1483,8892267485169498333326),(1484,1139528917520195737),(1485,855771350912098446),(1486,1153058409375408281),(1487,999886538451083406),(1488,2190757759251544686369216355663892),(1489,122060287959253),(1490,136904567357609),(1491,972888031773270164),(1492,134705074340055),(1493,136904768684213),(1494,1153058409375604889),(1495,113260906135695),(1496,67103352927916547201744948),(1497,103367843513964111937658905),(1498,124825649627337670324174870),(1499,1153061708044402833),(1500,1153058410180911319),(1501,972895730300952708),(1502,3579051200253008257049),(1503,14093884496544566927454),(1504,38386973864499874327928857),(1505,140754200305877),(1506,16711950549),(1507,16443228326),(1508,12581147876616525348872),(1509,136905574064343),(1510,140203437858973),(1511,348491185633614272747359012979740235178194),(1512,118761685827731),(1513,9408893443612553420948),(1514,140204511600855),(1515,3468402264857574031380),(1516,12685058222),(1517,128655545450653),(1518,1121530463204860105),(1519,2109568691251538281200733216997384),(1520,841868142126996347231526092820),(1521,13356122247),(1522,8117414164280978415764),(1523,314470321470415540720478142508),(1524,139100369035433),(1525,972895731106332840),(1526,76473782561666368001245357),(1527,1058463020689301638),(1528,140753193271453),(1529,140753663508637),(1530,13208422760010325221446),(1531,9445746396616225038537),(1532,9445872500154570481865),(1533,267426484283635822124312592404),(1534,140753663508668),(1535,1153054011463008415),(1536,1144052858179797087),(1537,1458215),(1538,140750240473255),(1539,1153050160085065873),(1540,77380587606836832189718676),(1541,841876607301413200737071677508),(1542,3088727),(1543,4464580491881843695638),(1544,9187469459386929922181),(1545,75564874335441879278280861),(1546,17114218662),(1547,123709958054101),(1548,103366240837765),(1549,8117414171977157157012),(1550,9445872513900143747260),(1551,16040575151),(1552,1080980467325198420),(1553,136904567234713),(1554,7969952822025031950489),(1555,38387859353252509715259417),(1556,124807187701924),(1557,99136086640974748669059080),(1558,1067447680156934276),(1559,17181327535),(1560,140754603122926),(1561,27649843304),(1562,108202919607636519171989542),(1563,999903582626242705),(1564,5030552625516973389041000359534712),(1565,42540427933790804778689814218281549996),(1566,1139548710138978476),(1567,13208364209916567396390),(1568,1359935),(1569,516135),(1570,140754602877087),(1571,111225861386506744800010288),(1572,123314344747336099095494722),(1573,2097327),(1574,8634058124478226407589),(1575,13208332683068834390054),(1576,4259943270605241460843237250735488508193652816),(1577,2089141),(1578,136905574064281),(1579,792725353370058887),(1580,69125048709097630798008525841526046793),(1581,38387564200851427920691238),(1582,139103925936302),(1583,6641539505101927538740),(1584,1135011022027219100),(1585,140753193369745),(1586,1360031),(1587,1148550411835916460),(1588,17114243231),(1589,9261364533069014925476),(1590,1135032463845400645),(1591,136901815607460),(1592,17181311151),(1593,72544293960510362747117716),(1594,513186355233304162831088211282757472034886),(1595,9445872505103177916584),(1596,102762421323924269040902169),(1597,99136086640987943144554504),(1598,633901773527669423098173825172),(1599,118211594469471),(1600,140754200223957),(1601,1153061709319749822),(1602,139104932995241),(1603,128655344148625),(1604,12617908287),(1605,1720444883154198590),(1606,123314603042287727034376258),(1607,111225344864159682825683021),(1608,138003206561990),(1609,12986944727088862855199),(1610,129205368045700),(1612,1116994974048518160),(1613,1458335),(1614,1482911),(1615,1531277205727518788),(1616,12987079838376621506589),(1617,12987079838376621940768),(1618,12818825246),(1619,314466089898014508338383159316),(1620,77078171589914098054824056),(1621,9445872510600199241915),(1622,999903581552386183),(1623,1153061709319749791),(1624,140204712845471),(1625,8634089656273023344775),(1626,887303695062114436),(1627,12581143384562709635110),(1628,9150589481488032718968),(1629,1044931881915957381),(1630,86321931624581),(1631,7674750854955835465861),(1632,140204712902846),(1633,13577871053491706593360),(1634,6494033123002691993736),(1635,12987016787981436035104),(1636,14093884496543291498527),(1637,74961665921338910543388820),(1638,1031442526463664276),(1639,9298276037813631156400),(1640,140204511707358),(1641,125357748953229),(1642,9003002018100078518420),(1643,1720444884831576111),(1644,186923151433795),(1645,1720444882952527919),(1646,36573843403010711197311005),(1647,75864781090713550014890016),(1648,33853944744784538091667500),(1649,122060220833993),(1650,1148557009375576286),(1651,1603340298196131876),(1652,140203907596469),(1653,13208337187768711176199),(1654,886471457437845056170932953120),(1655,12685058076),(1656,16980025492),(1657,1135029716073299998),(1658,13134568226422474448964),(1659,16980025508),(1660,140754602655920),(1661,210015244607582),(1662,118761685950662),(1663,17248010352),(1664,99516809379868),(1665,107598235323386772811522116),(1666,72846562344937562421198993),(1667,140204645539870),(1668,9003002018100078477460),(1669,131949516365897),(1670,633901773084911525537613578372),(1671,12618036865012607426579),(1672,99135754568056224505602065),(1674,9298118379386046660742),(1675,9445881522748464644268),(1676,3969686470582679748221268326546125840978395172),(1677,1720480069539807326),(1678,118761685827679),(1679,3088743),(1680,77380661434358721370620077),(1681,1153058410181042345),(1682,70730204196258027646017668),(1683,981902380337037398),(1684,140750106263727),(1685,1720444884026613847),(1686,99135754586070623149162501),(1687,140750106263615),(1688,136904097587413),(1689,5192910949640395843681501287448728),(1690,108202919607636519910301769),(1691,1144052854421200991),(1692,122060220711059),(1693,108202919607636520111628361),(1694,70730573144651400432124101),(1695,122408425186410819356295234),(1696,119688342092277903713206338),(1697,4464580494630958309396),(1698,140204645457950),(1699,12617996332616565071891),(1700,132506856145073),(1702,13208337187768711651407),(1703,959366236432547868),(1704,1135037413527748773),(1705,959376134184804486),(1706,70125667467949770584162437),(1707,1589821251701473300),(1708,8560262142083443769477),(1709,574473094970082798742581878982),(1710,73752444949314404689027219),(1711,29319919527918515347783700),(1712,76473782561661418051313829),(1713,9445881521099331322062),(1714,9445881522748598763726),(1715,1932097572764876832),(1716,7969916788280344584325),(1717,711638567697113118),(1718,9445881522748665798861),(1719,6493970066010503446663),(1720,10847149426239775031335),(1721,633901773896676369865131942062),(1722,936845489248256133),(1723,12986944721041146249247),(1724,104465551450281),(1725,12544240884268098854917),(1726,23690420328),(1727,4464580493531580956704),(1728,131405062922374),(1730,3088737),(1731,136905372795096),(1732,136905372664009),(1733,12986944728737324933137),(1734,62871669684270893469147278),(1735,1556519),(1736,9445746394416597770399),(1737,1148554810553540824),(1738,8154397711225463095432),(1739,122609909424262),(1740,4464580490782332067860),(1741,1556667),(1742,1044928033289609351),(1743,118761685459079),(1744,206716307038281),(1745,139104932995288),(1746,8154005873314977456148),(1747,1482918),(1748,139104932864153),(1749,9445872513900143747292),(1750,109962438058089),(1751,29319919527919614859411478),(1752,136904768757913),(1753,16980582616),(1754,954862087519248519),(1755,97868213190790),(1756,113263121064073),(1757,8302007728900404740233),(1758,77380144830940816776732848),(1759,140204444647640),(1760,13135149190774271000644),(1761,4464621025928227135520),(1762,1728702),(1763,792726454291046533),(1764,131957436178606),(1765,140204713033918),(1766,131952670613609),(1767,8154005873315648503840),(1768,16980517098),(1769,314466089897982970494594555924),(1770,29319919505400513654079508),(1771,314473646385412920765866827801),(1772,118761685328007),(1773,1148554810352271576),(1774,7785431306752970793092),(1775,115465033918161135172050969),(1776,122608969900166),(1777,7969961829224555274374),(1778,107598567378292548068548676),(1779,279807698175895011507852148768),(1780,12986944728737324982289),(1781,36573843403010710727557149),(1782,1153050158138892433),(1783,118759403757715),(1784,2089126),(1785,4464580493531446640672),(1786,12617982821817683009561),(1787,131957436039335),(1788,2089205),(1789,99136086640974748669124625),(1790,36573843403010711197311001),(1791,1148555360644874430),(1792,140204712829085),(1793,7674638263315883761800),(1794,14497161369),(1795,128655679766700),(1796,33853944744784538091667493),(1797,484580701898397529649262442063797517058114),(1798,465523892125557326400555437718122614956036),(1799,139104932765849),(1800,1148554810553540761),(1801,272378244514564324466885181462),(1802,139104932995301),(1803,12544222866020157857817),(1804,2231322579062905054605010431819784),(1805,9445872506202488479932),(1806,77380144848956865694474416),(1807,267426484283635822124312633364),(1808,15101141145),(1809,12987016787982039638033),(1810,8117540287063193264261),(1811,140754200207513),(1812,1031427680908943508),(1813,9371954918370355814558),(1814,1153060608667312285),(1815,1031423831812767891),(1816,70126147096801536703266948),(1817,1153060608667254941),(1818,1153060609002381469),(1819,9445872513900345000093),(1820,8449581680390569533588),(1821,107598567378292547061915721),(1822,9335178530960543547549),(1823,122060489285830),(1824,139102516584601),(1825,118761685926095),(1826,136904298406036),(1827,92919001415825),(1828,1013427024415490181),(1829,11946811561),(1830,12986944728738600050713),(1831,12987079838376688615455),(1832,1585320401457225760),(1833,977398225181523992),(1834,74959193782878819228614776),(1835,5192923331761572794913563709317252),(1836,14496768009),(1837,1121530461124108441),(1838,28723585128),(1839,22079807592),(1840,1044931881915711623),(1841,9335025395928628043977),(1842,1139528917520589001),(1843,12987016787982039588881),(1844,1053945678710276255),(1845,959377232891158676),(1846,138003609223383),(1847,1139534415682830552),(1848,9445818463007429755049),(1849,8449599696438547783828),(1850,206716307038309),(1851,9003002018649833898131),(1852,1144031963700273247),(1853,107598235323386772274618404),(1854,8449581680389965119635),(1855,1026887242541203529),(1856,1044931881915850887),(1857,122060489294039),(1858,1067469673342738564),(1859,1121528813467664553),(1860,7379269648765816537155),(1861,1153058410180829385),(1862,38387453493361538668937248),(1863,118761685925983),(1864,761183660417417232),(1865,77380144848956864486310063),(1866,67405584369311056089612424),(1867,138003609215174),(1868,4464580490782197825604),(1869,206716307021897),(1870,1148554810553598177),(1871,1121515609998917656),(1872,9150292209824074612856),(1873,125906632220841),(1874,1360019),(1875,8302007728899733217417),(1876,72846340934460285912645768),(1877,12876304794493026664514),(1878,118760745934983),(1879,140754603090089),(1880,92919001415815),(1881,9371954918371362455710),(1882,8449599694789079015572),(1883,12617996332616565121031),(1884,8560081978854747472005),(1885,1135017066924613713),(1886,118210990252185),(1887,136905574121697),(1888,5132053815798301307217706384433309),(1889,1139548710138904745),(1890,3910970977696532979718),(1891,1121530462063894697),(1892,139104932864215),(1893,111225344864159682557190192),(1895,29319808824936074953621524),(1896,14093884489946423287870),(1897,1008926177124515936),(1898,262470492037476332790507159556),(1899,9335047910074916995096),(1900,99135754568063921825587268),(1901,1153050159279882397),(1902,122060287959187),(1903,633901773564580930594388123824),(1904,954848886466486293),(1905,1067474069576982676),(1906,8191327264457878995078),(1907,70729023415458084580081797),(1908,12618144951404268740681),(1909,119687567288493311217205314),(1910,128655612543145),(1911,17614096571487847391846150224063021060),(1912,8117526769666905809044),(1913,990909029500002437),(1914,66498890031625530464845957),(1915,117108525703304),(1916,15772147838),(1917,1058445428503257222),(1918,118761551241363),(1919,1058462473282560156),(1920,1058461920909115524),(1921,9003069557248934428841),(1922,2150187984958800258232302042628102),(1923,1058471262462484549),(1924,1148547104106078295),(1925,896324638145159302),(1926,1153060608600146133),(1927,12752167078),(1928,124826276812127629019258942),(1929,70125630574459423940616337),(1930,8670676863907626270852),(1931,12617996332616766447641),(1932,97318457368713),(1933,7969961829224957935750),(1934,124825428261900238379884582),(1935,113263121064103),(1936,8670983143866927734855),(1937,614085967227608361769584795801),(1940,38387564200849228427763744),(1941,7261360160768925103073702306693124)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2719864,get4 s2719864 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2719864 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x116441bc56b0b61 0x174c5b083ac9663 0x2c1e5838bbe96c3 0x2184356881f1a69) (w 0xe2c3308bbf160e 0x325e24784aa960f 0x12b2689c0550741 0x360e07e8d4b86b6)) (q (w 0x2dde31b863b16ed 0x2794766c74513d9 0x15bc33587189e4b 0x33563698cd48cd7) (w 0x100631f84010d19 0x3c9e2118643098d 0x3cb646482ff0e25 0x3cbe09881370ec1))) (q (q (w 0x2dda786c54d1e19 0x8e43424f318e76 0x2f6419b4f338d16 0x190e3218a989e6b) (w 0x3c0a5bbc73116ed 0x27c2781c6d50546 0x16e2784c56b1e12 0x2f647814f378a6e)) (q (w 0x27a411782cf1286 0x27b449388a50f8a 0x1a361ff868c914b 0x3342781c319067d) (w 0x2052668c6370c76 0x36ea40ac9ed0e8e 0x20ec0a88dd91e02 0x3c0645284eb02aa)))) (q (q (q (w 0x3ce63a385531c65 0x5440aa80731df5 0x14bc3854f3b914a 0x298c4e68a230da2) (w 0x131c52887eb06b6 0x288e24886350c76 0x29464528f2113b1 0x23a4080857f1445)) (q (w 0x1d1c79c8f031192 0x14044c481730c6a 0x294445284f7133a 0x39ba511c94313da) (w 0x26742d381011b4a 0x3ce47868f031192 0x18d41fb83f30e8e 0x288c261871702e6))) (q (q (w 0x20543e289e91286 0x3884780481593da 0x26fc4528815135e 0x27c479889be902b) (w 0x2d2c4c44815902a 0x18dc300860513ca 0x1f144f481730c6a 0x276440a85f9137e)) (q (w 0x39045078efe902b 0xa8c45286d505f2 0x283e35385f0937f 0x2764511c661177e) (w 0x20542b582cb03e2 0x2762528ca251036 0x15ac5288309156a 0x2762528ca25102a))))) (q (q (q (q (w 0x284416581f1142e 0x363443f4a179036 0x6f42db8b390896 0xbfc16588c9175e) (w 0x19fc19b833f0ea2 0x5cc1f983ed0456 0x23a43e288150b52 0x187c3a2869c9697)) (q (w 0x2ad44ff89e51312 0x369650589ed13b2 0x27c436f8a511089 0x3412528c7c513d2) (w 0x6d44c48b950c3e 0x1b7c4938845142e 0x16840b986350c6e 0x130c1fb83f30b52))) (q (q (w 0x27c42b587c513d2 0xc6452889e5102a 0x26fe4df89ec942f 0x202450b856b1695) (w 0x20544f886df109e 0xcfa50bc7c513d2 0x285c4f281731d9a 0x27941848da493cb)) (q (w 0x249c4228a11144a 0x5cc31a86370dbe 0x27c42b587c513d2 0x1fc4b34637902a) (w 0x249c5578c9513cb 0x168c6348337060e 0x8ac668831b16ee 0x5cc1fb83f30462)))) (q (q (q (w 0x205426185a9114a 0x98c2f846378c6e 0x2e6c4644a1784ba 0x3243d88a5191d2) (w 0x1d404081c30392 0x13bc579814f10fe 0x205445283f3045e 0x5cc1178f3495e7)) (q (w 0x37a45284b4b8612 0x21fc06487b10202 0x1fc0428073133a 0x5440a6898909ca) (w 0x22941f9822f15e6 0x2e9a064c0ef102a 0x391c43f4a5189de 0x29444c4845b15e7))) (q (q (w 0x229440a80c90b6e 0xe1447e40c981de 0x13bc30c84d9139a 0x23f645287c513d2) (w 0x14bc29c8f2d13d9 0x1364272899d074e 0x87447e89891e3e 0x202406482b703aa)) (q (w 0x211442787691036 0xfcc31d86df10a2 0x20542d481730c6a 0x1ae414f81f11b8a) (w 0x7e464a807f058e 0x18dc4d782cb13b2 0x2d2c4a188a50612 0xe9e3e289e9124e)))))) (q (q (q (q (q (w 0x2d2e45284ef02a1 0x267446481c916e9 0x21fc5a5811b0226 0x229440a84ef00da) (w 0x14e40fd8a7c80db 0x44c0a588c90426 0x5cc118822f01de 0xeca0a5c815114a)) (q (w 0x1ec422d894f1e0e 0x1fc042807310fe 0x8be40a88a500b2 0x2dd462b81c910fd) (w 0x3bec0a588c9015a 0x8bc0a681170226 0x8ac03689891e76 0x18dc4d7817307da))) (q (q (w 0x20542d4812d133a 0x1b444e6406d914a 0x2dc477c82c68227 0x37a4579414b853e) (w 0xc644c4822b91d2 0x205407780c914a2 0x7ec4c440c9914a 0x267447e89cd0a72)) (q (w 0x46410e85e91192 0x276403f80390222 0x7c40fc86b9192a 0x18d416582c71b8a) (w 0x229440a81730c72 0x211440d884714c6 0x8c675e88a4845f 0x34c26e803103a5)))) (q (q (q (w 0x2141098baf1e3e 0x8c44c48de910fe 0xc6c18c85a511d2 0x5cc1fb83f3045e) (w 0x202445288150b52 0x1fc0a641d3909e 0x229416581f9192a 0x8bc18c822a845f)) (q (w 0x7540e98a511312 0x229440a80c9056e 0x213c40488510ed2 0x26bc4228a250296) (w 0x26fc4a183a70c6e 0x1b7c4f4414b924e 0x52e0a581d38f8a 0x298c3e4880900d9))) (q (q (w 0x1b7c4938847109e 0x1692036c7c513d2 0x2e8c165831b0632 0x20542d483f707e6) (w 0x2292115c8a509ca 0x44c389422f97de 0x12b44c4852f06b6 0x282c11889ed0956)) (q (w 0xcdc184831b13e2 0x298c51288090192 0x74c4238845109e 0x26bc0b986350c76) (w 0x250c0a582e30c6e 0xe82036c92700da 0x13640fc822f14a2 0x139424d83f30456))))) (q (q (q (q (w 0x26bc036899d114a 0x27c2036c9270c6e 0x44478a40c98ae6 0x3244744113914a) (w 0x205464e8c530193 0x2abc064414b80da 0x3262b0881519a2 0x1372115c06d0226)) (q (w 0x1ec4251822f8742 0x8ac0a6807f00e6 0x18dc4d783f31d7a 0x249c452806d0ac2) (w 0x137475e83a08457 0x211c5318b2b091e 0x18dc4d783f303a6 0x229440a806d0ac2))) (q (q (w 0x250c11588c9124e 0x249c03680c90296 0x52e2728ba28193 0x26bc45280c9133a) (w 0x1b603685610c6e 0x44a064c1030eb1 0x1b42fc81731d02 0x12942d48ccb114a)) (q (w 0x229449388150f8a 0x23a47928f028227 0x3c244ec88d30c02 0x27a44a1806d02e6) (w 0x205424888c90f8a 0x44e4d78113137e 0x5ce4528ebd124d 0x5cc4c4860513b1)))) (q (q (q (w 0x1f144f4806d0226 0x267431589d88227 0x17e43e289e90226 0x1094345406d80da) (w 0xe4c2654113885e 0x12a20b9cf2f0ec2 0x14f20e9c3611a06 0x14f2115c79f0ff6)) (q (w 0x3274477423187ba 0x7540b682ba874f 0x12b42eb80ef01ee 0x283453183450696) (w 0x154c6998c7c82db 0x1bbc38c434b8e8e 0x1d1c47043dd8e26 0xfb617c87550682))) (q (q (w 0x278a1f9cc6511dd 0x5940d643f78d0a 0xa863af82a0884b 0x23821a5c2ff0695) (w 0xe1c76a442f98d2 0x1d1c1a0438786ba 0x291c456453d85f2 0x2ad2315c8911156)) (q (w 0x312231aca231886 0x1b461e46378ec2 0x1bbc68d82c68c73 0xb1c1888e068c77) (w 0x10ac34247b180da 0x1bcc66447c58846 0x10ac37883e48ff7 0x20fa40ac71f0e3a))))))) (q (q (q (q (q (q (w 0xd5c1c387b90de2 0x1ee6079849106b6 0x140423d86110791 0x1b45fe89ce90ff) (w 0x1c3c35f87b0914b 0x1c4445286d10caa 0x37444e748a58e8e 0x21fc46548c980da)) (q (w 0x154c452487f9176 0x21fe464887f05fe 0x16da452ccf11121 0x312440a8423033e) (w 0x345a0cfccfb0a6e 0x1b418a48e980da 0x26042a988ba862b 0x8c61ea823091fb))) (q (q (w 0xf564778553115d 0x249e4de8553118d 0xe1e1ab838d070d 0x1a3611584070d19) (w 0x1a32004c0330011 0x3302346c1130a2a 0x1d1c4e349438636 0x27145e688ce9313)) (q (w 0x26224cec06d13fa 0xc6c39349898e62 0x15f409e84ca935f 0x341f287770852) (w 0x40c00284910006 0x33dc49d413d81e6 0x1d0c4a24777938a 0x1bdc4d749bf9276)))) (q (q (q (w 0x1aec2f049cd9296 0x252c39889cc93b3 0x1b45e9833a939b 0x27b632a81ea93d3) (w 0x2a32119c06d0465 0x1b451949f180da 0x202e036880a9467 0xbca523c06d1685)) (q (w 0x1b458942f380da 0x2a360368bda94fb 0x2ffa579c06d17e1 0x1b40dd4b1380da) (w 0x2aee0368aba8377 0x31725a1c06d180d 0x1b41784b4b80da 0x4e036801285e3))) (q (q (w 0x318a5b8c06d18ed 0x1b45db4b7780da 0x2ace0368ab2972b 0x5a5cdc06d190d) (w 0x1b400c401780da 0x2e9e0368c668033 0x2f4a5dbc06d1a79 0x1b43494bcd80da)) (q (w 0x2f4e0368d488d27 0x374256bc06d15ad 0x1b442e4bdb80da 0x2fbe0368bf290bb) (w 0x1e9a5f8c06d1a49 0x1b46f647a780da 0x2e060368b8097e7 0x1a425fec06d1ae5))))) (q (q (q (q (w 0x1b4659469180da 0x2576036895c97ff 0x39a2526c06d1499 0x1b46264c0780da) (w 0x31360368eec987b 0x3b0262bc06d1db5 0x1b45944c5d80da 0x318e0368ee69653)) (q (w 0x254a111c06d0445 0x1b4761495380da 0x14070877480db 0xcfc1348bd881c3) (w 0x27a6394873b13d2 0x271a0ddc74f0375 0xcda217c93b085e 0x4c4294c6784f2))) (q (q (w 0x31de4e6894898d3 0xf9263ec0190ffd 0x3364078836102e6 0x12446bd84ab0952) (w 0x298c50889e102e7 0x22b436f8847108a 0x158e2b1856918a6 0xa8c6178bd90675)) (q (w 0x222c217873b0642 0x50a217c2af115a 0x12a41b085830852 0x298c0b68a110956) (w 0x124436f8847108a 0x1e3c11081f28287 0x17c41c9875f0542 0x206c41f85cb146a)))) (q (q (q (w 0xa5c781416d8b96 0x1ca439d89c48443 0x38c0b6865f194a 0x298c3588d7b0956) (w 0x172c2488847108a 0x14644ef82af0dbe 0x27f42b0814307c2 0x2d220a1c563085e)) (q (w 0x26bc0ed82f50d66 0x5b639d82a30f4e 0x5ca150c89d03ce 0x211c4228a631422) (w 0xa840b686df1376 0x15f42b6856103ce 0x50e4fe81430aee 0x25220b6c2cf1291))) (q (q (w 0x5b4455417381fa 0x22b20a1c14302db 0x2a32150c94b059e 0x1cec4f443e184fe) (w 0x3bc6cc4429979a 0x2cec483898e885f 0x79c36f884714c6 0x366407781430922)) (q (w 0x146618a833a8287 0xcfc1a082fb0629 0x1bfc14583068ac7 0x22c30f8ea8860f) (w 0x38a407b8cee8aef 0x79c07789d31156 0x50e0a1849115aa 0x22aa2bec1f517b1)))))) (q (q (q (q (q (w 0x5c634417382e6 0xa2c18a45838032 0x5ca37fc33b0682 0x192c2f141438286) (w 0x3662394c61303be 0x16a466541438286 0x3bc36e84c3094a 0x15840778429138a)) (q (w 0xcdc5a286908853 0x1ce4757478f8642 0x4043c788ce8f4f 0xc844a9478f91de) (w 0x1e3c47788cf05f6 0x15842b689490202 0x1e3e0a181e70852 0x1e3c4a481011339))) (q (q (w 0x50e0a181e70852 0x184c0ef864b0bc9 0x36640a189fc8853 0x1a607780688287) (w 0x192e1be807f0439 0x2984723829d0369 0x250a14eceb10656 0x20fe0a1878f8ac2)) (q (w 0x28cc483c691066d 0xafc0ed82a513d3 0x39e46cc80ef0576 0xd2c4684ad58986) (w 0x22b425280ef01ee 0xbe456a89c71b32 0x174441f82a10daa 0x50c2b086dd0986)))) (q (q (q (w 0x78c67b4ad583ce 0x2b5441f89d50542 0x1a42150c14303ce 0x2b5c2184ad585de) (w 0x4c00c87d695af 0xc54348833e979b 0x1cc437f82fd05de 0xbe43988ad6985f)) (q (w 0x1016202868495af 0x1294217c42f1995 0x24bc634c6dd0986 0x77c10e4c878b52) (w 0x1bec61d4c95980e 0x215c3488ab31d46 0xbe429e8a8904fe 0xc44348453d8daa))) (q (q (w 0x31c242bc3410676 0x215c1778b4b0d22 0x321c638c9891877 0x50c150883f125e) (w 0xa8619682328287 0xcb644580fd11a9 0x31f241fcceb1299 0x24ea4a6c013002e)) (q (w 0x256a63ec89d01fa 0x17924adc5010116 0x22ea643c6130c8e 0x14042bb4cb391ee) (w 0x33062e585d68aef 0x2512664c1f70431 0x2242668c8a701fa 0x2cf659e88890202))))) (q (q (q (q (w 0x196266cc0fd113d 0x66c389809d013e 0x34163f08d3a9a07 0x254a68bc61f1c39) (w 0xc546bc4d1b862a 0x34ce05d80d29a4b 0x31da69eca6318b1 0x22726a4c56118a6)) (q (w 0xa3c1194d73859e 0x1cc4657428f8506 0x158416788ab1116 0x35246b98d490ada) (w 0x24b414e88ee995f 0x2abc3ff429d90ba 0x21746bcc92d11de 0xa7614e81050222))) (q (q (w 0xa744598c2f119d 0x6d413a872a853b 0x50c29c829c9af7 0xa762b08caf0ada) (w 0xa7614e878f1389 0x215c4d78307067d 0x2672183c73b0636 0xa742d485611286)) (q (w 0x32be4a1892c933b 0x15846578943060d 0x35240bc829d055e 0x78c5a4429d933a) (w 0x76c3d843078db2 0x29dc3388990933b 0x32be17f885694ef 0x241a6a4cad51e05)))) (q (q (q (w 0x6c417f890782ca 0x39e429c8ca511a2 0x31c42b084c30ada 0x2c8659084ac98e3) (w 0x27f44978c710285 0x4d46074143853a 0x31c66178d45053b 0x18ac6388c2f1291)) (q (w 0x255a315c14303ce 0xc6c4a989578516 0xb3c61788aa92a7 0x18ae3158c7183ce) (w 0x304a6a2c10301c1 0x3bc6654c138d72 0x37462d48c689b4b 0x320c5bc84430b45))) (q (q (w 0x381e6e881e69bdb 0x233a720c85d1259 0x254e7208c2f12a6 0x254a720c61f079d) (w 0x18ae3158e070a72 0x4c00c80170035 0x381e123871092a7 0xc6c19f828b1a35)) (q (w 0x58c5264e698e76 0x3aa61518a9c949b 0x3abe4c7838b13bd 0x1b7c422895f14d9) (w 0x187c351495f8922 0x30342634a6d88f6 0xbf419c4c0d8dbe 0x346c14589c50e62)))))))) (q (q (q (q (q (q (q (w 0x18ae315891f0636 0x18ac734ce6903cd 0x253623b894c8c57 0x263a5e6c0171799) (w 0xc441194ec196ce 0x17ac10383ce9d87 0x329450145eb866e 0x22b44a58c0f026a)) (q (w 0x81c0ff85e69d9b 0x22b41678ecc9db7 0x2342766c62b0286 0xd8c76a4ee78a72) (w 0x27844ea8a011dab 0x4e42838e810c32 0x2ab447881550666 0x203c0248aaf00e6))) (q (q (w 0x41425684c710ae 0x298c50882ff0222 0x14dc423884511a2 0x366436f85310a72) (w 0x3bc4fe89790922 0x50c4e38c0f1996 0x1b74766862b125e 0x2782776c4a50986)) (q (w 0x12446068ef98716 0x3bb42d4814314ee 0x50e315892f1d9a 0x18ae1798c1b0465) (w 0xf92452c8a51155 0x328c7288f2f0846 0x15ac0a080fb0b6e 0x303c07788a5068e)))) (q (q (q (w 0x2c7442788090ad6 0x50c36f88451422 0x33c41d341418922 0x1752452c8a5026a) (w 0x172c53bc1d50c7a 0x1b5467b8be918ba 0x22ac44488a1113e 0xf2a606ccef060e)) (q (w 0x19642078381041e 0x2fa455287130e8a 0x4d41d386d519ee 0xa8c183863b181a) (w 0x303c0a184a519de 0x21145128847141a 0x1fd2107c3550dbe 0x2b2408588db155e))) (q (q (w 0x225c45d898f026a 0x16a428588a5041e 0xe1425286dd0986 0x303c4228a11163a) (w 0x14e429784ad0ad6 0x298c24881410956 0x79c0a186df108e 0xd747068c0c841f)) (q (w 0x28342b5820f1dd2 0x21145088b1d068e 0x14c429784ad0806 0x12440a084ab0a72) (w 0x50c36f884714c6 0x17ac49a420f83ce 0x23541c3831918ca 0x22d409a813105fe))))) (q (q (q (q (w 0x79c10788911292 0x1b7426185a90a16 0xd1c2b58c0f094a 0x21145088b1d070a) (w 0x14e429884ad06aa 0x298c24881410956 0x5060a186df108e 0xaec0ed82a30f61)) (q (w 0xe060fa8c64841f 0x6c2285c16513d1 0x229628585eb9466 0xa2c4f4c50b0329) (w 0xa540554ac9866e 0x27a40c883370836 0x300220dc50b1466 0x158420d88e10696))) (q (q (w 0x230416188ce8697 0xaec0ed81e10696 0x22aa1a5ccef1c52 0xd2c07b889d0586) (w 0x14f2161c0ef094a 0x2274455834b8e8e 0xc5c0fa8f0e8837 0x83e107853d97b2)) (q (w 0x319417081f50465 0x1ef453642e19466 0x29fa3dec2970c3e 0x784421869101ce) (w 0xc6415183ed05f2 0x23844e28777155e 0x198416688fe87db 0x524265805b1e0a)))) (q (q (q (w 0xd8c1f281c51e5e 0x12b4200868d06b6 0x298c508881b1072 0x211442688850efe) (w 0x9e414a8851108e 0xc643aa86df1b32 0x25d447789d313ea 0x15fc248834b0376)) (q (w 0x106c0a1857b0aea 0xfca02dc3070546 0xd2c02d8bd903ea 0x1c5c161820f07da) (w 0x50c2bf84c30dba 0xbc202dc1e70282 0xb0e36a8ab90702 0x215a166c0e70361))) (q (q (w 0x10063a383f39a92 0x106e49d894911aa 0x15fc0a081e700b6 0x3bc107405b8286) (w 0xe9a4f4c1e70d1b 0x50410783ed0696 0xbe460443a783ce 0x18f45d04a7f8daa)) (q (w 0x242c38685cb0a5e 0x75444f806d1142 0x1d1c67b8be9060e 0x227445586d505f2) (w 0x79c24883a7053a 0x16e02d89e90282 0x32ba14eced5113d 0x309c46a43a78e8e)))))) (q (q (q (q (q (w 0x24ec44889490802 0x79c0a1814100b6 0xfb41a58d7880b7 0x1864348821c8283) (w 0x5021f6c1e31d46 0x79c1078107022e 0x50c2bf856b00b6 0x5340fa8f188283)) (q (w 0x27a618c82cb066e 0xcec1a0828b1465 0x15fc0a0841a963b 0x5060f381430ad6) (w 0x2ab420dc3171d85 0x45c00d8ba197d2 0x3c8c66588cf020e 0x12942d48dd10a72))) (q (q (w 0x79a600c6dd0986 0x2e84421420f841e 0x2e8660089c51802 0x1cc0aa85011d5d) (w 0x211450884c70ffe 0x2e841a584910dbe 0x79c1078107022e 0x3742107c14100b6)) (q (w 0x12946654ba18a72 0x302636e8c018986 0x50460488f712bd 0x257e10781e700b6) (w 0x84c10d861303dd 0xc2455a893e9813 0x214c5ed8aad128a 0x21140888105144a)))) (q (q (q (w 0x24ec5d086df116a 0x25240a181e700b6 0x16e107814112be 0x16c0a0c7471875) (w 0x16e0f3820f1292 0x3bba107c5531499 0x3ec3b0495f86ba 0x29343fa40f181e2)) (q (w 0xecc02c814c81f7 0x132c02083ae9743 0x1f244228a11071a 0x28cc1654041909e) (w 0x303676089c4871b 0x283453185cb03a5 0x2efc378822a9837 0x163c2c14c278722))) (q (q (w 0xffc5d04caf8b12 0x1f2425680ef027a 0x213c0208a631422 0x124436f8847108a) (w 0x4fc0a1857500b6 0x4f646489d28083 0x2702464c40113bd 0x22aa5d0c9c517b6)) (q (w 0x3f463e85c10e8e 0x1b7c4238a63095a 0x158402d82af0922 0x143429781430ad6) (w 0x12941d286dd0986 0xe2c46440418082 0x12440208e988a1b 0x53403f80fa8083))))) (q (q (q (q (w 0x3ac447b8cb311b6 0x2b8c07dc0ef0202 0x15fc2b0805b0922 0x32ce0a180410a5e) (w 0x2604045876f15c5 0x50c2b584911966 0x1062488e990082 0xc645648acb1519)) (q (w 0x12b40778b3d065a 0x124436f884714c6 0x50c2bf805b055e 0x22aa020c52f0082) (w 0x10474c432d8802 0x2fba020c1e70922 0x2d141194ac98e9e 0x1d3c5734ae39466))) (q (q (w 0x2a344834ae78632 0x2d161848aac920f 0x5346da8a3315ed 0x11a424083b100b2) (w 0x10a43a785c30896 0x10044fa4469864e 0x4f6286813d08d2 0x11c0f9825d0e35)) (q (w 0x198469a85f50d4e 0x11e28684cb1192 0x4f62b08e5f0279 0x284440d8a25008d) (w 0x5e409e86df108a 0x1244252835b0456 0xd542b5805b055e 0x100c3c9878b0a5e)))) (q (q (q (w 0xd140a1857b0aea 0x100460640478082 0x11e0a1856b008e 0x50c2bf814111dd) (w 0x1d0c3ff4047808e 0x17aa09eca4d0b86 0x31b43ff842902c6 0x2d9c1aa813d0aa6)) (q (w 0x83c408413d9d62 0x4f6758813d13ea 0x10a464382010719 0x4f446788c31196) (w 0x3a4209ec07f06aa 0x4f42e6845d19d6 0x16426583b10896 0x284440d87c9070e))) (q (q (w 0x3cc080876f0006 0x3664422884f01de 0x16c0a184910dbe 0xd5c1ae813f068a) (w 0x15841ab83e506b6 0x15ec0208047068a 0x3ea09ec1430aea 0x30346cc810111fa)) (q (w 0x158402d8b67027a 0x11c0a1857f0ad6 0x170c3a188ea81f7 0xec4435844b08ba) (w 0xe1c1ea8059010a 0x3cc080876f0f92 0x16c36f8d99109e 0x23dc46d88ef068a))))))) (q (q (q (q (q (q (w 0x11c07d8d9901de 0x50c2ba857f0ac2 0xb3409540478082 0x5540a8831900fe) (w 0x130c25283a50a0e 0x158402d82af0dba 0x50c2b5857f11c2 0x741b340fb82f2)) (q (w 0x26ec421866111fe 0x31940d881f101ce 0x211440d8ba10632 0x1d943da81430dbe) (w 0x23846658db5068a 0x12940bc84c30dba 0x8ac07d805b055e 0x15ec2ba85610806))) (q (q (w 0x50c2b5857f068a 0x130c2528047085e 0x16a020c0410dba 0xb3c4204047859e) (w 0x4f6196889c81f7 0x11c44e832d1115 0x1040a1857f0ad6 0xe9c4ef404183ce)) (q (w 0x366c1194047918a 0x2b2c3ca8235041f 0x21fa166c309061a 0xecc1cb8ec10cc2) (w 0xfec1ff81d306fa 0x1c7c38e88150d4e 0x53402c807f059a 0x1fec3dd87f90462)))) (q (q (q (w 0x1d5c3a987590ec2 0xe1402488f701c2 0x3bc07981010206 0x28943e484ad098e) (w 0x213c5318a0d1422 0x1b7c6078847108a 0x16c0a18491094a 0x16a409f80050082)) (q (w 0x8c661d8ec081c3 0x211c5318da50959 0x124426184a50dbe 0x22aa070c0e10dba) (w 0xb3607e8b3d074e 0x1b7c4238a63095a 0x38402d82af0922 0xb3615782cc865b))) (q (q (w 0x1243ba8761033d 0x131c07e80f30206 0x28445128809095a 0x211c422884f14c6) (w 0x124436f8901181e 0x67e020805b0286 0x3840cf832d1ae5 0x5044ef40e180b6)) (q (w 0x1d1c118419f8716 0x2844263819f1d82 0x10424886df108a 0x2f6c1d388ca8463) (w 0x191c36889d8865b 0x131a1b3cdab0c26 0x27d20cfc491033e 0xcb619688cf1592))))) (q (q (q (q (w 0x50c1968c27008d 0x28942d48403068a 0x1b7c4228a11098e 0xe4414e40478922) (w 0x387445081390c8e 0x1d1c14b861f1116 0x22ac4538897027a 0x4f602485a9068a)) (q (w 0xa764fa8ae711dd 0x124426382cf0279 0xc3c09a88a0827b 0x8e437982250f56) (w 0x1a2c38c871f19b6 0x3c14211842b0f8a 0x11c29a813d0c6a 0x20e42638049033e))) (q (q (w 0x2134508881b144a 0x124436f8c0f108a 0xd14020805b0286 0x11e11880e10806) (w 0x4f665d81ef0429 0x20ec0aa80731061 0x4e409f877501be 0x141c4dd8531070e)) (q (w 0x12941d2835d0716 0x3841a286dd0986 0x28442638049008e 0x303c24886df108a) (w 0x2f6c4ed40df8082 0x1d1471a419f93be 0xcb64c7898b1176 0x367474083231575)))) (q (q (q (w 0x4143ff4323955a 0x332c5ed8037119e 0xa5c30f821d1d02 0x8d45f343878116) (w 0xc5c3fd871f0466 0x2ab447583090622 0x4440828811155e 0xe1e1c388cb1996)) (q (w 0xcb41c385311741 0x1b7426184a5033e 0x2e820cfc403068a 0x67e248819f1656) (w 0x41438f8b451061 0x3c14665842b0222 0x12944dd88c50a62 0xe1c59589ba870f))) (q (q (w 0x12406f819f0c6a 0x284440d8a25098e 0x303c423884514c6 0x1b7424884c30dbe) (w 0xd14020805b0286 0x37e02380e10806 0x26ec2988e0d1141 0x12442638ee90716)) (q (w 0x67e201834506ba 0xd7614b87450671 0x2b2c31a8b4b1382 0x4d447083191376) (w 0x229a1c3c89d138a 0xe5e455838d97b6 0xe9e02d80df059e 0xcfc19b8b4b0ea1)))))) (q (q (q (q (q (w 0x1a2c18482791596 0x3c14211842b0e3e 0x14c41d3867f0c6a 0xd1438b86dd070e) (w 0x20e4512881b0806 0x12442638049109a 0x2114508819f140e 0x38402380df0dbe)) (q (w 0x1f42023c1430082 0x3860f980df8f1a 0x205435581a10f99 0xd5c77487b912be) (w 0xc51280f30952 0x12ac50884c70092 0x119433e419f8922 0x11c1188c688343))) (q (q (w 0x111c31a84608463 0x16c40e1842307fa 0x67c166889d0b6a 0xc6a287bf0fba) (w 0x202425484c70092 0x298c508881b144a 0x36644238845109e 0x1040a186df181e)) (q (w 0x16c02382cf000a 0xe0f382310922 0x275a020cbd30679 0x18c431781f10be2) (w 0x211440d82c9008f 0x272a02dc0030dbe 0x50e0ea81e319ce 0x16a0cfc2cf1145)))) (q (q (q (w 0x1b7c42386b1053e 0xc31884910c66 0x215c1f08af28007 0x188427f86ea80b7) (w 0xa7e27f8a5c8463 0xb3630b86cb1d39 0x2cea1c3cb570d15 0x2d943d843a79a7a)) (q (w 0x1d0461d43d58546 0x1a344a3894907c3 0x100c11543fd8006 0x108e3a48d228457) (w 0xb12215c95f0959 0x106c565442f8836 0x28bc4ce8b48888f 0x118615180030a7a))) (q (q (w 0x11a649e8cb717c1 0x12b2240c2351531 0x24f45a389351a0a 0x1b9c4b486170c42) (w 0x24fc4a48741190a 0x2a3c00189470922 0x11a2265c003128e 0x188449f89351b1e)) (q (w 0x1cdc6fc86e70c2e 0x251c265894b0636 0xff600183fd08c2 0x2dba234c3a30799) (w 0xa5444144cb83be 0xa0c0fb821a8a1b 0xa0e2c7889483ef 0x220a29ac07312e5))))) (q (q (q (q (w 0x1d0c6d5455381b6 0x17363308bf48b87 0x8ca2f5c6550465 0xbc43328c2916de) (w 0x99610c821d04ca 0x1a360f1808b0c32 0xd341198aa31991 0x179c5b782a70072)) (q (w 0x199415d8c29057a 0x1ffa153c61903c6 0x171a332c07f00e6 0x1aae499870b081e) (w 0x302a3a9c6810759 0x2cc22ecc5d91582 0x78c132475794ca 0x1dbe11b868684cb))) (q (q (w 0x179c2f180391d09 0xa940ed82328eeb 0x2e1a3c5c2bf0576 0x15a62b484510722) (w 0x34623cac6cf0461 0xbfc45a47ab8d4e 0x1ee65f9886e8f6b 0xe9a3dfc45f1105)) (q (w 0x3a1a1d3c5cb0922 0xfa432c47cd8a06 0x205630b8b2c8fbb 0x27c243fc29713e5) (w 0x15de2bb895b08f6 0x1926324836d0bc9 0x1dd67148c290ee9 0x2972464c6210a11)))) (q (q (q (w 0xbe437f48f78a0a 0xbec33a8a4691fb 0x15442c1495b951a 0x3bc5fd45518a86) (w 0xf4c21a83a2933b 0xe2c48849f1879e 0x15ec1c88e129583 0x7941ba85e495ef)) (q (w 0x28cc6264b318c32 0x2d1e5f1834e968b 0x2c82168c49105a1 0x12441ad84590716) (w 0x2d965df89dc9643 0x2e86330838b1c31 0x255e18c89571689 0x2d160018a3113f1))) (q (q (w 0x27fa5f0c00313f1 0x2962524c4591492 0x2c1c1c589ff0d4e 0x263a52cc6610ad6) (w 0x27d44ef8a59090a 0x124452b88ab0e96 0x12165f08b450006 0x2f8e0e5845f0b71)) (q (w 0x1fc441088650c69 0x71c5994bf58fde 0x3c5a599cb2b0a72 0x255c4ef88ef17ea) (w 0x15ac59988cf13ea 0x1214248800314ae 0xff45a28be10e96 0x16462c8884a890b))))))))) (q (q (q (q (q (q (q (q (w 0x3c0a5a2c4710d49 0x185c5a04c0b852a 0x303e0b38192981b 0xe2c69d875317f5) (w 0x206c3e389df0b96 0x263c25687df0fca 0x303414f89d318da 0x2a3437f47538922)) (q (w 0x3bc02c8b6a97f7 0x140c5b5ce4502aa 0x30a60eb8a98984f 0xcfa50fc63d143d) (w 0xc7e5fd831f04fe 0x1a8c52383c515d5 0x30c40fa8dc8948f 0x1ae43598c15135e))) (q (q (w 0x852575c6e7135f 0x11940f886a51aa2 0x19f42e585f107ce 0xa5c2e88aab13c2) (w 0x1f7c40d8a150cbe 0x291c24880fd0956 0x309a523c5d1052e 0x185c4ef8c6d0716)) (q (w 0x2fee4c784911b62 0x1d6c613c05b119d 0x23dc4c789df0716 0x22ac47b8bfb138a) (w 0x2fee5f0848507fa 0x1d4c4ef8bb30539 0x1f7c508829f131e 0x30346364bb381fa)))) (q (q (q (w 0xa7c5d98c4d895a 0x3f45f084850922 0x274a5d9c3fd17f6 0x185c4fa89df1642) (w 0xe9428486ed0c3a 0x31a64e284c3094a 0x15ac2488b33184d 0xff45fd8bb3138a)) (q (w 0xad462c4bb3890a 0x274c63689df0b96 0x263c24882cd1c22 0x348c4fa42b591ee) (w 0x40429c8b21074e 0x263c4ef805b119e 0xad615a89c511ee 0x277c14e81350ff9))) (q (q (w 0xa7c4c784910ea6 0x31b425687df1422 0x22ac07e8491053e 0x27f460689d3056a) (w 0xff42428be11766 0x14e454688ce853b 0xa5c5238a150672 0x22ac18d8aeb1862)) (q (w 0x297460689d3056a 0x27f431086e70d72 0x15b46838dfe859b 0xb344c743a78ac2) (w 0x3f414e89c518d2 0x30344e982b51156 0x12141fe8bb313fa 0x1d1c4e1429d97c2))))) (q (q (q (q (w 0x233215ac003053a 0x2fd426342cd8bda 0x27ec4ee84858716 0x2ad44ee45ed93e6) (w 0x12443a285ec8ea7 0x1d1c4e1856b0e2e 0x295c001898d0006 0xa722f6c29d0006)) (q (w 0xc8c4b94a158e8e 0xb3466589e5020a 0xcdc2f88207103a 0x7c45a585cb0cc2) (w 0xc646328acb13ba 0x270c24884c3094a 0x382166c00313e6 0x2bdc695839304ba))) (q (q (w 0x306c4888ab51446 0x1fac24885cb0cc2 0x1fc443287ef1042 0xc8e4ee80e1940e) (w 0x2b0c25583630c6d 0x84c42f81d514c6 0x7e41848333156a 0x3adc5008139155a)) (q (w 0x172c5fa80e112e6 0x332c4ee80ef020a 0x23b446988cd13ca 0x124426184a5059a) (w 0x15ac045897107fa 0x1d144f98a151386 0x132a070c003053a 0x1b443898c5d0d76)))) (q (q (q (w 0x2ab41998e80859b 0x332c4f28e5486c7 0x206c51286348c6f 0x233459587df103b) (w 0x12944ee83630c6e 0x270c2b584910986 0x2d9c3a2800313e6 0xff407089d10c32)) (q (w 0xc52b8003053a 0x38600188a90bda 0x270a2f6c0bb0465 0x285652b87470ad6) (w 0x8ae256822b0955 0x291e0018a150539 0x1d144f989710645 0xc523829d14ae))) (q (q (w 0x241c03687e88647 0xcdc565828b0d22 0x4d4476806d8632 0x233414e82ff0646) (w 0x291c07082b51666 0xc8e001849107fa 0x23b43aac2950ea9 0x241e0e581c11106)) (q (w 0x8422c8451162d 0x12b448381490b6e 0x28443bf8a631002 0x14dc29887f30fd6) (w 0xbfc5eb89f3140e 0x233407e89710e8a 0x1b23f9c4911666 0x1fcc09a88ed05fe)))))) (q (q (q (q (q (w 0xad459988cd0646 0xff424880e1148e 0xa72036c003053a 0x3692036c06d1876) (w 0x9fc55940e1894a 0x1c2a15acaef05fe 0x1b44329836d13b2 0x27664a189fa8647)) (q (w 0x193c523c41b0671 0x22410e4ac3852e 0x10b445b842a9643 0x16dc401880114c6) (w 0x10ae2488ecf08b2 0xa7603687410539 0x16da216cc85114d 0x19ea45bc68516ae))) (q (q (w 0x1bdc39284431596 0xa7461d4b579286 0x1a8c1398b4a9767 0x16c42258341067e) (w 0x1b9c46486e897c3 0x1b2409f85a91193 0x26425fac4a50986 0x2ecc0f34bfb985e)) (q (w 0x30c61338ab29767 0x1d5e24887570955 0x1c9c62cc8f30629 0x31a617f8a3c98bb) (w 0x189c461869515dd 0x321c4798518990f 0x146636486e714f2 0x147c391868f1ac5)))) (q (q (q (w 0x123451e855d07e2 0x123637b86c914f2 0x146434a85d10c4d 0x29e4246817915de) (w 0x12366d486c90dce 0x1bdc39284431905 0x17661ad85d88a33 0x12946d985050919)) (q (w 0x40429c8756891b 0x1a3e1138db68c4f 0x2e6a34ac74116e1 0xc645bb833f05de) (w 0x1d5e1a2895e8e47 0x33ea31dc6bf0c75 0x15ac50387f110ca 0xcec122831492bf))) (q (q (w 0x29e617f8aef14f2 0x261c080876b13ad 0x29e44638db30a0a 0x1dae5d986c90e82) (w 0x250417c88fd0919 0x231c29c876b091b 0x1b244af89ef14f2 0x24923b5cbb30e82)) (q (w 0x1dac47ec8a317ea 0x24923b5cbb30e82 0x231c577814d0422 0x278a108c0ef0202) (w 0x257e70a89d714b2 0x8444af8e1f1395 0x36cc3738505130e 0x18c431686c90922))))) (q (q (q (q (w 0x2ecc3a088fd0e82 0x17641ad899c8423 0x18b4248895f1396 0x185434a45d98c62) (w 0x2cb42ec89870c42 0x1d04108894105f2 0x30340f342119766 0x1a5670f89cb0bb3)) (q (w 0x29e44c388c70202 0x1b242488db30a0a 0x2ecc3a086310c5a 0x23f63498df68a0b) (w 0x329452d87250a32 0x1d04364813511ce 0x12324afc9ef0dee 0x27bc4af88a30a0a))) (q (q (w 0x2ecc3a0876b0422 0x13fc34a89868423 0x18c431684911b66 0x36a445180fd0e82) (w 0x3dc4938a7e891b 0x205449240f781de 0x261c07b8e1f1396 0x18b42488db309fe)) (q (w 0x36a445187410c62 0x12344a040f7937a 0x2ecc10889bd01ee 0x846310892481ef) (w 0x3de07b85f916d1 0xce4246c64f1465 0x2cf45b945058e1a 0x91c0f54695916a)))) (q (q (q (w 0x1dae060823283d7 0x1c7433486670f55 0x24aa3d5c7fb0e3e 0x34ac782481580da) (w 0x16c422b8f270d06 0x17844f685e68d07 0x28944018682924f 0x1f7c53180491422)) (q (w 0x404595875b17ae 0x249a024c56b0922 0x14e402446838da2 0x274430489f28093) (w 0x249e07b89dc8eb7 0xdb461e84650d49 0x178c2f086f917a6 0x2676348821a92bf))) (q (q (w 0x307448486bb12bd 0x248a4afc6470da2 0x30bc4fb49ed9876 0x29e60828cca94b7) (w 0xd8c53c89e51061 0xfb449f8049118a 0x26ec4f0808b1392 0x22844c289db143a)) (q (w 0x17e400284c3094a 0x249c5d980f703ce 0x27b439887470e8a 0x249c4f687451a16) (w 0x2052024c9d71766 0x9a433d481593ce 0x3dc61d892a93db 0x206c5128a2294ff))))))) (q (q (q (q (q (q (w 0x7242868c949447 0x14e44698d5f11da 0xd8c0708637119a 0x2744045868d128e) (w 0x20542fc85fb1256 0x1d1c50a89f31386 0x22a44c68a7f0e8a 0x3dc24884c3094a)) (q (w 0x257c49040e18092 0x17e461d89191252 0x366c348450d8006 0x18de0458319192a) (w 0x29e45b8c9e51021 0x18dc47588d31196 0x1a342b5894506c6 0x24a445389cf1382))) (q (q (w 0x1d143a38cff1316 0x17e430085fd0a1a 0x130c25280e10006 0x38602480f70922) (w 0x26721b1c0f71029 0x18de045850d83ea 0xbbc1b185f91256 0x3845a5898d1152)) (q (w 0x9bc34e436381ee 0x2d2c323868d933a 0xcb446186910116 0xbfc17788b31196) (w 0x2cac5328be0865b 0x17e4248856b0a72 0x3b7c48f48158006 0x26e2459c9191242)))) (q (q (q (w 0x9bc536869d0c8e 0x22ca461c08b133a 0x17e45e988151876 0x18dc49448158006) (w 0x2d2c40a86379316 0xcb400185f905de 0x18042fc80e1071a 0x1241b180030bfa)) (q (w 0x2d2c3488aa0871b 0x223c45388ad113e 0x2a84497481585de 0x25404948b39242) (w 0x21cc4c388db0302 0x1434042808b02de 0x1f7c3c38a111402 0x124429c8b2b0fce))) (q (q (w 0x95408080030bf2 0x24c4618bfa8127 0x17e45e988b307e6 0x2d2c31b80030bfa) (w 0x17e417f82ef05c6 0x205419680030c02 0x17e40708005071a 0xd8c00185fd0c02)) (q (w 0x1a4434640938092 0x2514516808b1696 0x24c49a88911226 0x17e407082f905de) (w 0xd8c00185fd0c02 0x14345a540938092 0x24a4453808b012b 0x180404987451316))))) (q (q (q (q (w 0xbbc1b180030bf2 0x21fa049c04901c2 0x24ac03683410c06 0x3dc4f380930092) (w 0x27cc1398ade81c3 0x17fc301833f13a2 0x24ac03686910bf2 0x12407082ef1696)) (q (w 0x38607b89e70126 0x27cc4e1860314b1 0x3843a2874714ae 0x24c02480f70922) (w 0x384302800281c3 0x23b2024c0490126 0x2fa421740938632 0xcb6308895e81c3))) (q (q (w 0xce41b1cbe90835 0xaa4170438d852e 0x1954565850b0466 0x23b416683190e02) (w 0x357c46681350a5e 0x3f459989070fe6 0x274436882a7128e 0x24ac03685f90bf6)) (q (w 0x1d1c50a89f31386 0x1242488a7f0e8a 0x249c07b898d13ce 0xbf4223892a854f) (w 0xa9e07b82a71696 0x2512166ca330081 0xb8616789131512 0x6400980170fe9)))) (q (q (q (w 0xe361c681e68a1b 0x24a41838a1d139d 0xb861708003071a 0x180431bc2cf127d) (w 0xc1c4e4468d8006 0x181c300868d1246 0x238a170c2e10006 0xa9a346c9b90802)) (q (w 0x4f2170c04905c2 0x111c0f3413d83ea 0x1c0617e8b4b088f 0x180449f42e185c2) (w 0x21fe1678815928a 0x1d1415380490006 0x287400148b385c2 0x230e1708745054e))) (q (q (w 0x24664e786011391 0x22cc4618dcd060e 0xb843a282a70006 0x2772153c8b305f2) (w 0x181431b42e18bfe 0x12453f86378006 0x241c21548b3854e 0x18243f981370262)) (q (w 0x233417f892b00da 0x27cc4e180fd0c4e 0x3dc4f38947142a 0x1d1c3a282a70092) (w 0x342c001442b9166 0xa9c45987450856 0x189e4848bd28857 0x27423bac1e30ee9)))))) (q (q (q (q (q (w 0x1b42fc877505c2 0xa9c1d284a51256 0x279c21582f90daa 0x1dd44e442e181ee) (w 0x1b541d284a51b5a 0x18142fc860b05f2 0xa9c21582e10006 0x277430189f285c3)) (q (w 0x1b437f831b0446 0x295c4fd89e71256 0x1b617082a701ee 0x12602482a70c6e) (w 0x1dd44ea8ad7139d 0x36b402486d505f2 0xc306860b0bf2 0xa9c1d282e100da))) (q (q (w 0xdb45924049894a 0x3de327823280db 0x23a2153c6f50465 0xb8617983050cea) (w 0xee01d823f0bc5 0x10ae37c85490e25 0x642150c3250541 0x19ec5bc432584a2)) (q (w 0x17ae37d85ea8c6f 0x1c4c32a8a33054d 0x19d631e8688854f 0x15442e08bf9195d) (w 0x103c49946f59b22 0x1c3c2f587108eeb 0x146431b45eb85e6 0x1dd63ba870a8c6f)))) (q (q (q (w 0x1fce32a8e0716dd 0x107a107ca33041d 0xdb42ad8473013e 0x14a40bb48b38ca6) (w 0x230e01a8cb48a53 0x38ea324c6110c91 0xd2458849078c12 0x242624b8df48693)) (q (w 0x2baa490c601188d 0x14042bb49238e6e 0x15de2b98e228a03 0x17aa170c72f05c1) (w 0x1b6c1da45eb8da2 0xd161a28b16876b 0x2b0a1a3c3471e09 0x180c58349278e8a))) (q (q (w 0x12163018484925f 0x256a37fc7310dfd 0x1b44153495b8e72 0xf040fb8658854f) (w 0x12ec20a837f0786 0x92c0f682a50466 0x12fc2ef8afd001e 0xafc35f87130d8a)) (q (w 0x48415d86d50ab2 0x1cfc5e141218606 0x7de2ff8d3a83db 0x256a152c1051499) (w 0xbcc15342bf85fe 0xbce30d8b9c854f 0x1c3c38886fb01ed 0x119433b86a281ef))))) (q (q (q (q (w 0x1bec26582328607 0x1b9a4adc2a70d76 0x1aaa39fc6c90e7e 0xa0a4afc6f90a86) (w 0x30dc57142838b12 0x59c0d845899466 0x6160c281ac942b 0x24d2144c28901b5)) (q (w 0x2d82516c8bb0202 0x1b0c1634a4d86b6 0x24f42fe893e94cb 0x29e654089ba94db) (w 0x8ca53fc08b15c9 0x2a0636a82f11956 0x25de4bb8e7f1305 0xb1248cca1d1231))) (q (q (w 0x1c2454081f505be 0xa8c0f185e50e0a 0x262a16fc3070602 0x2612382c8a70116) (w 0x1c2a50ec98b0c02 0x11ac2df4a818df2 0xe1e1c385b688d7 0x22b22dfc31b0a31)) (q (w 0x2a262b0856b1286 0x219c17f81c91111 0x2a8618c87230676 0x222443382ff16ed) (w 0x2a8444581bd0386 0x2b0e2ac8e329543 0x23b45fc82830b81 0x2aca56bc9c30e8e)))) (q (q (q (w 0x220a559c33d050a 0x2b5c2e381bf08fa 0x270c3a3854d09e6 0x1bdc48b8a20837f) (w 0x145c2db447d8da6 0x245e5cd80d88a2f 0x2b5e04c811f0335 0x36a56fc0bd0369)) (q (w 0x2b9605e81b5086e 0x2e345c581250975 0x2bae36986f9093a 0x2bf619d8c310681) (w 0x2c1e2a285551129 0x1a12133c2670465 0x1aec5fe4b1188aa 0x2c961238232962f))) (q (q (w 0x34ac1f2863f1621 0xb9417387969623 0x127c71b812485cb 0x153448184b90d7a) (w 0xb9e1b8874709e6 0x2e0a599c10d10a5 0x4344b94b61821a 0x2ce3b980b296df)) (q (w 0x39ca3b9c60d0d09 0x641a64b8389e6 0xdde1bd8377002e 0x2edc00c8351097d) (w 0x23525c6c0170026 0x12742964b9d8382 0x2bf2296c5590df2 0xb8455e4bb38e8e)))))))) (q (q (q (q (q (q (q (w 0xf9c1f585a285c3 0x15142aa85828b47 0xd401780d4957b 0x1d6409d8962976f) (w 0x42408c88428277 0x2f8605a80d49787 0x1c8229ac07f0a69 0x4c00c8351069a)) (q (w 0xba442c8475002e 0x13dc2a68a8b0b8e 0x193c16647438e86 0xb3638787110df6) (w 0x24ca349c31b0d25 0xc6c2d18ded0a8a 0x216637b86d31286 0x1b4c2a2849d096d))) (q (q (w 0x2d5e1908b569517 0x346a349c6d30d25 0x15641664bf588fa 0xc6c6c742cd8da6) (w 0x6b458081b497f3 0xaf2572c0bb15ca 0x28cc35f8b0183b6 0xbe414b84310a0a)) (q (w 0x220c033898c8863 0xbf418a82228a0b 0xd4409284be8447 0xddc00c8013002e) (w 0xdda5fdc6d30ca6 0xd9e6d583670df2 0x12da5fec6f91b55 0x2d2c07b4c318d7a)))) (q (q (q (w 0x313a61ec2b901ef 0x3b4a601c81b1806 0x8ca623c5450aaa 0x1bec265828f1d26) (w 0xd9c30986470d76 0x321e27d8e62851f 0xc5448f83f31bd9 0x130c499847d07d6)) (q (w 0x11f64e386f70da6 0x247c64acc2f138d 0x5c1a684b6923f 0x1af408c8109120a) (w 0x1aac26085c712be 0x13062a686d309ee 0x2fd2355c4f705d1 0xb3c4e6495f8a9a))) (q (q (w 0x28766858a1c97eb 0x252c5528be90c71 0x78c35f82bc9957 0x16f2552c2f9154a) (w 0x1aac2604caf88c6 0x196470d44c18a9a 0x24cc35f82f91602 0x121a32cc6d30a9a)) (q (w 0x13f437644879702 0x1d0e3a188a09703 0x1b4c37c85db1515 0x197c2b08e128bb7) (w 0x32d61438b4a9967 0x2282166c2ff0599 0x16e265bc8c5038e 0xd1a664c4530a76))))) (q (q (q (q (w 0x127c6ee43479ca2 0x13ec77984bb029e 0x3641268d8c99d7 0x2e6c05f8d8c849b) (w 0x341617e82ef1696 0xf4a3dac2f90f69 0x3ab446c4d0b810e 0x222c27d88fb1de6)) (q (w 0xb5c1874d1991b6 0x121269dcab5177e 0x12da242c92f0d52 0x1c3a497c37109f6) (w 0x38e2618c6d31862 0x13ec6694d3d89f6 0x38f435e852b097e 0x1b4c08a8c730336))) (q (q (w 0x4ea295c2ff0ab2 0x14fa09cc9630272 0x31cc71e413b9d56 0x1cc429588d092c7) (w 0x258e2ac896298e7 0x21145128a110a2d 0x27ba28bc84f1012 0x98c3374cd399f6)) (q (w 0x98e3548a0b0e32 0x33aa337c73113dd 0x1b042f44ceb822a 0x1ab441f84cc9a8b) (w 0x3bc26a4c9ff0716 0x6f44784d5186e2 0x14cc6464d7391a2 0x34aa6bcc5b70b6a)))) (q (q (q (w 0x2d2c19b4d8f8cc2 0x3666186871e9b23 0xcfc138c2711695 0xa5404280db0682) (w 0x2145728d909b37 0x364618c8ae5852a 0x6f40e488eb1102 0x23926cec5a91196)) (q (w 0x2b9443d4dad903a 0xc6463281f11446 0x130c0de81c91b5a 0x1f426d6c7170b52) (w 0x1aa424b878d0cd6 0x206c50889ff1a92 0x22ba6dbca2519f6 0x19c2675c8db19d6))) (q (q (w 0x391c439467189f6 0x39c26e6ce6b1b93 0x2f433e4dd18e8a 0x1a7c0428b970502) (w 0x33fc2ac82b48503 0x2dc215ac6d31196 0x45417f8eb116c2 0x30ea5b8c8eb0ab2)) (q (w 0x21746ce4b978e8a 0x36dc2298c749b3b 0x4544ed88450716 0x231215ac2b50ab2) (w 0x37d64688ded890a 0x106c19b4e0790ba 0x70c43d8295013a 0x27a64f488e49c1b)))))) (q (q (q (q (q (w 0x13ec045861907a5 0x19c445d4e1586e2 0x142c05187f49c33 0x3ac40cd819516c2) (w 0x386408a82ff1aa2 0x3852285c6d319d6 0x15642d888bb0896 0x119c4a94ceb8a5e)) (q (w 0x13ec70a84731516 0x386645d886906e2 0x4640848ae510a9 0x34646e68319155e) (w 0x346642e813f0986 0x385446d8d9110e5 0x346429785b10896 0x130c0de81c910ba))) (q (q (w 0x35446e44d198b52 0x142c0e18e19022a 0x131a285cd1919d6 0x24413180270756) (w 0x35241af81d901fe 0x20b409c80dd19fe 0x21414a8d9b0f22 0x22041f287930fa2)) (q (w 0x2f6c4e7894513c6 0x4fc00285a9025a 0x112c512881b1422 0x211c299845b089a) (w 0x9e0f386df108a 0x3fe5ed852b1195 0xfcc18c873115c9 0x130c5ed888111d6)))) (q (q (q (w 0x3fc013845b0b52 0x20242db85b51ca2 0x79c36f8dc3109e 0x30ec6f68c72804f) (w 0x2f6c0de852b1196 0x239207fc1e7004e 0x21ea096c8f1090a 0xb2c0f88ae51e3a)) (q (w 0x21742d484c30632 0x3674096c85d025a 0x79c36f88450986 0x7240bc8bdb01fe) (w 0x37d46ce40ff804e 0x2f6c07f8c2f0a56 0x9e01381e70986 0x112c21c8dcf06cd))) (q (q (w 0x1d1414b8dd10d3a 0x79c07fc6470c26 0x36dc4ed4027804e 0x213c4048e5114b6) (w 0x4fc00286df108a 0x9e01381e71b86 0x4e678e8c431e21 0x3672131c2990501)) (q (w 0x1436984c3056a 0x9c36f81bd027e 0x66a140cbdb03ce 0x31d41c582ff1c1a) (w 0x11647038559022a 0x1b4c0de86df0502 0x3672140c02703ce 0x4b215acb9716e2))))) (q (q (q (q (w 0xe2c4f4412d8392 0x381c08a82ff18ea 0x11642d8852f025a 0x21144278809056a) (w 0x79c36984c30dbe 0x30f2013c281004e 0x2042096c6d30e8a 0x3bcc0a981091d5a)) (q (w 0x4fc4c5870509f6 0x264440e89848503 0x4b41408671185e 0x14bc422802703ce) (w 0x1b7c42788090b6a 0x26446d688ba825b 0x2e5c617852b1b3a 0x202428542818986))) (q (q (w 0x1b7c422884f0502 0x79c013812d0ce2 0x18b431783f6804f 0xeb40108368825b) (w 0x313c4f042818762 0x275465282cb03e2 0x1b7c422881b1286 0x9c2b6856b0ac2)) (q (w 0xa043d98eea856b 0x9a140c3ad0806 0xa046f9435f8f1e 0xa0636f884f0f92) (w 0x112c22d8263110d 0x191c4f0838b0502 0x4fc00280490c26 0x39e42b589ef0ba2)))) (q (q (q (w 0x11644fb42638986 0x1402482630502 0x3be44f785d1027e 0x79c15a835f0ad6) (w 0xd5476d4263804e 0x2d2c1d68a65066e 0xad477c8ca518ca 0x1f242d7856d0da6)) (q (w 0x158419386df109e 0x15ac1af84c31cf2 0x98e13181e7004e 0x2642140c6c100d9) (w 0x15ac131835f0ce2 0x10c2013c1e7004e 0x2ba409e42638e8a 0x1d1414b861f01ee))) (q (q (w 0x229a07fc6d301fe 0x21144508bdb103a 0x2a2442e88ad0dbe 0xdc41e64027804e) (w 0x1864132413d8c32 0xc0469282f084cb 0x207461942b58546 0xd7e167802685e3)) (q (w 0x14bc6db80ff1269 0x16dc2da8e510896 0x1b7c422884f1012 0x251207fc93103ce) (w 0xd7c4a580ff05e2 0xd7c49f40ff90ba 0x2fd401340ff81fe 0x3fe07f856b0ac2))))))) (q (q (w 0xd721afc3850be9 0x3fc1aec2f906c6 0x18f445c436983ce 0x18e436f8713108e) (w 0xc1c0ea89cf0b96 0xda417c8be919ee 0x79c36985b50a5e 0x1f721b4cd7d01fe)) (q (w 0x18e4165871303f2 0x2fa41b18307021e 0x19fc36982f919e2 0x14bc0f380ff12de) (w 0xda66be83690b6a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,66527433515093),(2,548888),(4,98967322140813),(5,75564874335441879278280851),(6,1805979735667294212),(9,119860593524869),(11,119860593524871),(12,119860593524883),(13,702641815212294172),(19,76472416948593431595900952),(29,604186074354943536044875063464),(32,1153054008510218426),(35,196823789428840),(36,16979255381),(45,17181253789),(52,125906229469205),(54,76473561146694288360972489),(73,136352260620318),(74,9335097440326915530888),(89,14942214005765513011206),(100,119989023840511190087385094),(111,10884056434532395089986),(112,1139510223473811622),(120,15089819494548301324294),(123,9445872510601608790190),(125,5608467797629438206005),(127,626462041819669757373975289888),(137,13577312602189103489072),(144,139102516584605),(147,954862087519273109),(150,1657456611449176144),(156,124826276816636176918831177),(157,262471399174598936929398964252),(158,69218862422772157221511304),(160,16980385961),(161,13134897024933561196648),(162,257517825444211009154460098580),(165,122060220833945),(173,73752924623199418436657316),(182,138550545940601),(183,711654512695975969),(185,1135006072345108501),(186,1139548704904274066),(194,7010614015760914358414),(207,83571004760117),(208,9372031488360315429038),(221,16175079605),(223,626472621138436791010299486233),(230,8227792854558288977952),(231,1153060608666992733),(232,1153060609539629209),(233,881516070503235683983752314957),(243,168),(245,851279296895164548),(246,139104932864213),(249,161631296610310),(251,13208364209366677250121),(253,12544240884268099248148),(257,139104395829405),(262,13245334269153927553118),(263,11678351519),(264,136904835670123),(271,139654017458350),(272,140753662976159),(273,140204713058493),(274,1769972931565568044),(277,56494339993988603185526910993064755220),(279,8191322758109472555142),(280,1121530462734983337),(281,12483674284),(285,901327947130241644526205239364),(294,62871669742819887648219278),(303,13577312602188096593959),(305,9335151512109410754719),(306,9335083936124767641736),(307,105015844151468),(310,38387859393790403114426397),(312,139101040255119),(314,16108085391),(320,76473561146694287354339529),(321,9150598493085333971064),(324,8892267488467496321160),(327,633901773933556344464890044585),(334,9482387620504831451221),(335,1153058408905646249),(336,140200551743647),(338,8191345248066774179987),(339,76473782494107422701117597),(344,65289853509024612403519621),(346,1148557005885448361),(348,1433769),(349,103366241058964),(351,77077913376036608451936413),(352,1080973868241920017),(353,1139510222869749908),(358,9445872508950461800605),(360,31133566520768538924982345),(364,1270082716897075218),(366,66498963570875804693971084),(367,9335097462317819273385),(368,9445881522748665733277),(370,14905446626656480772125),(371,5132053813682349049980728527487108),(372,1153045214430691535),(373,99135754595085519656919108),(376,4686017992406525075550),(377,1153058409979388057),(385,77380144830928721678827695),(387,125906699329705),(394,17114325164),(399,140754602500253),(401,77380587552798586611278025),(402,8744603462786566275220),(403,14899601567),(406,9445872508951535886524),(407,36573843403005762589663249),(410,231455318745161),(417,80273342496835),(418,262473514794756239832910438404),(419,479135186964671475044916695920839860944902),(420,32039670540121858879045636),(421,139103321890985),(422,108311694327940),(423,109411205955716),(424,116008275722372),(425,124804368744580),(430,139104395632809),(431,13208765033582005379110),(433,139101040189609),(434,11953868503918762827780),(435,633901773564567414846898421929),(436,5131977028754451619289719965933600),(443,1031444175731146949),(446,954875284611965060),(447,1026932878649892996),(448,11745435807),(449,1026937276964839556),(451,279807698175895012607363776544),(454,1153060609002537141),(458,12027664488512367419431),(459,10201464856),(464,113263121064070),(465,117661570228358),(467,77078319285482562052153431),(474,66498779337646440900370566),(475,981901280825409620),(490,16376045716),(491,12396716470724299653136),(493,1121528813936902168),(494,7748506940007999354957400151801950),(496,16980582569),(498,15053020595190753755202),(500,112709740839044),(502,1031434827734524040),(503,113809252466820),(505,140754468282527),(506,120406322233476),(508,2150165702038314504837535380291612),(510,761165517469425716),(512,139103321792671),(514,111225344864159681416372293),(520,594278926303840326245927731336),(521,1153060606586691772),(525,1564844),(529,1121530463808921769),(530,855786744209186958),(532,1085493417432424617),(533,9335151509363181977757),(534,9335173990523182383128),(535,11946786982),(537,77380439978843247753101464),(547,1433772),(551,1117003217701371920),(560,815244448266641493),(564,574468863434539216914525257862),(565,8302034753247350743185),(574,42540427909027167699371904444429762647),(576,428359293447726618612752400430),(578,4685981958111276752969),(579,76473413541205504834502856),(581,1080987069898621072),(582,1139543212782248095),(604,990910679573102740),(608,77380587588826834210037913),(613,9335097462319832473769),(640,9445818456958035107993),(642,9150485859658302169097),(646,981897982156275784),(651,113945944408574368682729504),(652,1153061709319626942),(653,139104932864216),(654,126941712488478997090025498),(660,1004404982089474194),(662,9335052420825128099997),(666,9150346253019401756792),(670,12685058217),(680,9335065932723052249140),(681,74961075454353280875823120),(689,140754602557597),(692,34155954870289456265691158),(699,12987079847173117173777),(702,103915996913831),(705,981897982156111924),(706,2555846082063747991168796903096350),(708,999893685947834513),(712,140754602959007),(721,1008928926440464542),(735,140754603188431),(737,9335178533710396661980),(742,108203546882508916916019270),(743,1868003),(748,17181909221),(749,633901773269419509667948331221),(754,1062977070777794724),(757,9445872502353861918877),(758,837764099362398351),(787,9445872508951535780017),(789,76472675441738631336927380),(794,115465624213973144286584926),(795,9445881522748598501550),(796,139105066721452),(797,210023566270558),(801,4259615215139240465412616645302272453698240556),(802,1639370194458083372),(804,1085493418036633764),(805,4706043976286440924873786215661721),(812,5192923328738667936551985162395817),(813,138554573168781),(814,1135037413527748780),(817,13208377720165357969481),(818,1135000025098764425),(821,14093884496543895789647),(823,141304223744107),(826,13577871053491706396720),(828,139654084812974),(829,131957436039342),(830,139654017433774),(833,626467786025566774630070681732),(838,9335079414927517810718),(839,97868146081926),(840,12483698857),(841,140204713058517),(842,841853634132009996717025542196),(845,77380587593335931865243849),(853,9445746396616023728281),(856,1878068121400131634),(858,1022438075987951764),(882,1139547611097530584),(890,633901772974213047245461512244),(895,140204712624297),(896,2072765),(904,1153060608667254972),(906,12618009843414641926169),(912,9335065929974743187652),(913,140754468200593),(916,9003096601389706879145),(921,1148554810553671849),(927,139104932921569),(929,9335137992516582555672),(937,115461565930280777079832638),(938,103365435711633),(939,262470492295739760873408970758),(940,1787965337157812228),(941,9150666049822886010953),(942,1769946542883889170),(943,1823994134176776196),(944,1842008532686258180),(945,8597155608787969843348),(946,14352044320389790793794),(947,1139534415213011140),(948,3547445),(949,837764099362381959),(950,3252489),(951,111225344864161882049978405),(952,9924825742699498405954),(953,111225640025578960065265737),(954,633901773896676373164203933905),(955,123156308951092),(957,2892057),(958,12138101729434332725256),(959,3547417),(961,3350811),(962,2892061),(963,3547421),(964,3547423),(965,9002857884217687482516),(966,3252519),(968,3350823),(969,14499618272979467206722),(970,1121520015763742889),(971,1819512527466643500),(972,1842030525603495980),(974,3350833),(975,14794766178158820032578),(976,1148557009039884445),(977,17114833134),(978,936841640957542536),(979,17114734761),(980,9445818456959310561485),(981,34897321296802865514502310159146617903784384561183),(984,1458348),(985,3252549),(986,139100904914972),(987,3252551),(988,9445543701093928042512),(990,5192893613643810492470414267678889),(991,9150233644884560715857),(994,13577312604388730724423),(995,3481929),(996,3514697),(998,1121528813467279513),(999,125359158239381),(1000,14610298737421724516418),(1001,77380624486822979772481710),(1002,80273342496875),(1003,92368775725188),(1004,1026900988382969956),(1008,2941269),(1009,3449173),(1012,1126004373065261210),(1014,3449175),(1016,3514711),(1017,77380587552798587014054061),(1018,900800198816596040),(1019,954843394345042004),(1021,1720444882952609823),(1022,12618036865013211799574),(1023,138548264091780),(1028,3514721),(1029,140749300818077),(1031,1143994578694602878),(1032,1080944183911415920),(1034,1080962874736451636),(1035,3481957),(1037,3383655),(1038,15237582624166152822878),(1039,3449191),(1040,3481959),(1044,32946918338680239438708780),(1047,963850593599782998),(1048,80273342496870),(1050,279807698323500494243930701892),(1051,12987079838376689066064),(1052,3481969),(1053,14496768133),(1054,1148555360645005502),(1055,108209708009455645025157143),(1056,684627416702812184),(1057,1008886589873487968),(1060,131957302001805),(1061,140754602934431),(1065,810728206269186100),(1066,657604719426961424),(1067,17181409449),(1068,5192928284428276727195245473341598),(1069,314473344153958015459305963568),(1070,2089213),(1078,13134590746619634556964),(1080,61146779990769587196180854342714753090),(1087,1080962874736451609),(1094,1148557009912430780),(1097,1121517267924459668),(1098,1117012568181407864),(1106,8191201140026329260189),(1112,15827743316089401245725),(1113,9335083938325132976273),(1115,279807698323500492044639010848),(1121,108313439338637),(1124,633900564749405743363241877656),(1129,29319919496391666742583325),(1131,118210990121096),(1132,711649014467035166),(1140,1153061709319880876),(1145,140204712960173),(1146,1031445275377049801),(1147,1153058407294771353),(1148,140754200207561),(1149,1031441426146336915),(1150,77078356151943621464539303),(1151,13208413752811003355174),(1152,8120721461),(1153,8449622216635707965641),(1154,9445872495206566863053),(1155,13134590742770001485897),(1156,1540281106178498585),(1157,1139548159779504309),(1158,8892362086054467592393),(1159,15053034108739421585474),(1160,13208440776058035019846),(1162,136904567349449),(1163,936850986806395020),(1164,131956697145449),(1167,139103254331488),(1168,111225861422538290866479152),(1169,1148554810285162665),(1171,1139543212782223529),(1175,73752924596187168736092313),(1177,633901773896676373164203933900),(1185,17114833118),(1190,9298172442926567243921),(1191,1031423831812808851),(1193,981897982155915292),(1194,1139543212715376797),(1195,11342700701),(1197,626467786025539740936940282013),(1198,76473561164703735578198173),(1199,9445881522747592057001),(1201,626473226597592426628607352980),(1203,86321931550853),(1204,1080962875139153972),(1205,9371972920119111884869),(1207,117110136447109),(1209,1116972980930379896),(1211,125357748330601),(1213,314473646385412920766806753312),(1220,141304223744096),(1230,1044937379474096264),(1239,1153061708783026345),(1247,9482765963555997745204),(1254,1139532763596046388),(1260,1139547060065779832),(1266,92919269892229),(1270,131957436039345),(1272,70125667494969168989585542),(1279,12618036868861838114889),(1280,12618036870511105556559),(1281,1556661),(1282,846776247090651269),(1283,1540282755446382614),(1284,779213455781740692),(1285,1720444882952806462),(1286,3416421),(1287,13208422760010325221414),(1288,3383639),(1289,77380661434358717948068013),(1290,999919526551478429),(1291,13208337187768711503919),(1292,14093884496544566927422),(1293,77380661294731738014687439),(1294,131954818097257),(1295,9445818460804647592017),(1296,9445881522748330311893),(1297,124826276857169123925016614),(1298,3383679),(1299,123709488226505),(1300,968391031363379333),(1301,119858781192347),(1302,7379508363184359145493),(1303,16443154552),(1304,17249017952),(1305,12819202207),(1306,13208364209916567396422),(1307,977365239832674376),(1308,977347095474798616),(1309,3137913),(1310,1148557009576755388),(1311,2056382),(1312,17249017982),(1313,7674552683927042113669),(1314,140204444410069),(1315,140750106263724),(1316,279805582297442758076450619465),(1317,38387896273767753061204000),(1318,267426484283635822124178415686),(1319,1544781406935744532),(1320,968384432145899668),(1321,1148541614937571544),(1322,111225640025578959729721392),(1323,17248010360),(1324,314470925970277394523921989705),(1326,1153058408301666473),(1327,881516070503235676836121051156),(1328,17114218655),(1329,3416405),(1330,1859774),(1331,9335137996365948010692),(1332,73753182891143743537709225),(1333,29319845709414273399390228),(1334,1026919679208005684),(1335,896311993962717318),(1336,115465033918161135642271766),(1337,11363748325148156264468),(1338,118761685844115),(1339,13135149224309576999010),(1340,1026943868463816800),(1341,999917878962102407),(1342,623995533130310267332200071364),(1343,72846340826350253208010905),(1344,9445872510601273245915),(1345,689132662241525788),(1346,981897982155882520),(1347,8117540287063462060180),(1349,1139531116745236676),(1350,12685000861),(1351,16712114228),(1352,1121530462131003561),(1353,9445872508951536042172),(1354,139104663568468),(1355,139104663273524),(1356,262470492037476332793191841836),(1357,4464580493531580956752),(1358,11946762375),(1359,1098995419684708499),(1360,9445872460014408704024),(1361,9150490364358582894712),(1362,77380587606841782139527337),(1363,140754602557599),(1364,134704671678662),(1365,2089138),(1366,12752068743),(1367,11342700679),(1368,1556627),(1369,77380587606836832323993745),(1370,14093884491596093440062),(1371,9335025395928627650708),(1372,134153036538004),(1373,105015844151461),(1374,9335047913926496256052),(1375,977365239832690760),(1376,108203546837467422882717769),(1377,1153060608667197597),(1378,972895731106521223),(1379,8855464059666629992472),(1380,16175079581),(1381,12752117929),(1382,140204713124072),(1383,1085495064887853192),(1384,77380587534779238151790760),(1385,3449209),(1386,139100905939113),(1387,8117526762517462917253),(1388,1720444882952871998),(1389,122060220711078),(1390,9335052421375286984858),(1391,999912929481711761),(1392,22885113960),(1393,999894786331893917),(1395,132506252026015),(1397,5132009245120630334746427953217688),(1398,1085478022457639048),(1399,140754468339869),(1400,136904768659609),(1401,17181311133),(1402,118760745934993),(1403,314470019275912684101796749334),(1404,1157562007659987028),(1405,140204713124056),(1406,1153060609204125884),(1407,53198529038822694076924040),(1408,9002857884217955950761),(1409,8560320698775009566884),(1410,136903493492905),(1411,9335169515514951745656),(1412,257520848090832965900827885576),(1413,257520848017045989606123896840),(1414,257520848090832965900962103304),(1415,1153061709319880926),(1416,37272551695187691657453164375678201947836954255426),(1417,140753663131807),(1418,76171182140357687318487176),(1419,77380587606840682627981486),(1420,9002970490152766570589),(1421,136901345706132),(1422,140750106206367),(1423,2793801),(1424,8560194570494699405457),(1425,1139531116677685405),(1426,103916332499109),(1427,38387896215219308503482400),(1428,1148555359906676908),(1429,12544222866021097578525),(1430,140754200363189),(1431,1153049059701104804),(1432,1062975419631083653),(1433,64381941429492603098791988),(1434,12987016787981905764384),(1435,31133566480230643780583444),(1436,12987016787982039646225),(1437,12544240884268099321929),(1438,810733705034899477),(1439,140750106255527),(1440,140754200363237),(1441,140750106124433),(1442,77380144848956864352297136),(1443,109413353537668),(1444,134153036538020),(1445,16980091054),(1446,8117414171977157157004),(1447,1099004215777730733),(1448,99136086640987943144570948),(1449,13134635782615975370820),(1450,1013428677844287695),(1451,9445881522748598329503),(1452,13023869734385554604100),(1453,257520848017045989606124191776),(1454,279804977834523939713378205728),(1455,99136086627470547662479430),(1456,8117526762517597233299),(1457,1098981675319574661),(1458,115461565930281877061378142),(1459,123708548391065),(1460,16980582632),(1461,41376785445802670391166539589908742212),(1462,900799097895395409),(1463,74961259836229473207877752),(1465,12544222866021097381908),(1466,12986944728738130296861),(1467,17181409425),(1468,1153061709319880894),(1469,12618144956902162473030),(1470,8560320698775009263749),(1471,1148555359906676895),(1472,1153058409375506585),(1473,8449622216635707891860),(1474,7674638263315883761806),(1475,29319919505397767626555414),(1476,14899470478),(1477,9003002018649834406021),(1478,4949472510447885535449209307201684),(1479,117108659953811),(1480,136904768676053),(1481,279803768798001336046537932822),(1482,140754602655889),(1483,16980517033),(1484,1139528917520195737),(1485,12483698833),(1486,6641539488606366998553),(1487,999886538451083406),(1488,2576145825548512370900123770863624),(1489,122060287959253),(1490,136904567357609),(1491,140203907596460),(1492,134705074340055),(1493,136904768684213),(1494,1153058409375604889),(1495,113260906135695),(1496,67103352927916547201744948),(1497,1139544861244620988),(1498,124825649627337670324174870),(1499,936857034120347781),(1500,1153058410180911319),(1501,972895730300952708),(1502,3579051200253008257049),(1503,14093884496544566927454),(1504,38386973864499874327928857),(1505,8265100695865148883040),(1506,16711950549),(1507,16443228326),(1508,12581147876616525348872),(1509,136905574064343),(1510,119860593524904),(1511,348491185633614272747359012979740235178194),(1512,118761685827731),(1513,16174760113),(1514,140204511600855),(1515,3468402264857574031380),(1516,12685058222),(1517,2072817),(1518,1121530463204860105),(1519,2109568691251538281200733216997384),(1520,7674561686727914750087),(1521,12987016787981905371153),(1522,8117414164280978415764),(1523,314470321470415540720478142508),(1524,139100369035433),(1525,972895731106332840),(1526,76473782561666368001245357),(1527,17181843613),(1528,8043748802220925706372),(1529,140748159950993),(1531,9445746396616225038537),(1532,2088999),(1533,42041642864817066882996140408101372056),(1534,9445872508951536042203),(1535,1013429776953188487),(1536,74961665718644490308870229),(1537,15237812302249389121609),(1538,140750240473255),(1539,103365905580191),(1540,596741507091464576815783280772),(1541,140748831056017),(1542,140754200338601),(1543,8117553768172308562060),(1544,9187469459386929922181),(1545,75566903486297736943493277),(1546,17114218662),(1547,123709958054101),(1548,103366240837765),(1549,126034354081518715711144013),(1550,9445872513900143747260),(1551,16040575151),(1552,1080980467325198420),(1553,136904567234713),(1554,7969952822025031950489),(1555,140754401173532),(1556,17614319690372888063741565640496234533),(1557,99136086640974748669059080),(1558,1067447680156934276),(1559,17114833065),(1560,77380587498748243787415740),(1561,27649843304),(1562,108202919607636519171989542),(1563,999903582626242705),(1564,5030552625516973389041000359534712),(1566,9445872510601608790185),(1567,13208364209916567396390),(1568,1359935),(1569,516135),(1570,140754602877087),(1571,9335061429123894853728),(1572,123314344747336099095494722),(1573,2097327),(1574,6896653166713196073925999063613460),(1575,13208332683068834390054),(1576,4259943270605241460843237250735488508193652816),(1577,2089141),(1578,136905574064281),(1579,140749300940957),(1580,140204712960191),(1581,38387564200851427920691238),(1582,9445881522749269909726),(1583,6641539505101927538740),(1584,1135011022027219100),(1585,6862968002277859770501),(1586,1360031),(1587,12752224305),(1588,1148557009576755357),(1589,9261364533069014925476),(1590,1135032463845400645),(1591,136901815607460),(1592,140197934080053),(1595,122057871310900),(1596,102762421323924269040902169),(1597,99136086640987943144554504),(1598,8264952076524132671509),(1599,118211594469471),(1600,140754200223957),(1601,1153061709319749822),(1602,139104932995241),(1603,9335011883480142913689),(1604,12617908287),(1605,1720444883154198590),(1606,123314603042287727034376258),(1607,111225344864159682825683021),(1608,138003206561990),(1609,12986944727088862855199),(1610,1139533862369476704),(1611,1531339877957410836),(1612,1116994974048518160),(1613,1458335),(1614,1482911),(1615,1531277205727518788),(1616,12987079838376621506589),(1617,12987079838376621940768),(1618,12818825246),(1619,314466089898014508338383159316),(1620,77078171589914098054824056),(1621,77380624540857374979637300),(1622,999903581552386183),(1623,77379554490089514531938505),(1624,140204712845471),(1625,591802740230241978953385951254),(1626,139104395698353),(1627,702645111599407137),(1628,9150589481488032718968),(1629,1044931881915957381),(1630,86321931624581),(1631,7674750854955835465861),(1632,13134550211474074664996),(1633,13577871053491706593360),(1634,6494033123002691993736),(1635,12987016787981436035104),(1636,12986944719391476154397),(1637,74961665921338910543388820),(1638,1031442526463664276),(1639,9298276037813631156400),(1640,8855247886883912065045),(1641,210023767433310),(1642,9335043411426850447508),(1643,1720444884831576111),(1644,8412399899736201928725),(1645,1720444882952527919),(1646,36573843403010711197311005),(1647,75864781090713550014890016),(1648,33853944744784538091667500),(1649,122060220833993),(1650,1148557009375576286),(1651,1603340298196131876),(1652,140203907596469),(1654,886471457437845056170932953120),(1655,12685058076),(1656,16980025492),(1657,1135029716073299998),(1658,13134568226422474448964),(1659,16980025508),(1660,140754602655920),(1661,210015244607582),(1662,118761685950662),(1663,17248010352),(1664,99516809379868),(1665,42041906573286160531337529889649754257),(1666,76472232868517244210217105),(1667,140204645539870),(1668,9003002018100078477460),(1669,70125667467947571225501841),(1670,633901773084911525537613578372),(1671,12618036865012607426579),(1672,99135754568056224505602065),(1673,113263121064079),(1674,9298118379386046660742),(1675,77380144848953015792959657),(1677,17114169513),(1678,118761685827679),(1679,3088743),(1680,77380661434358721370620077),(1681,1153058410181042345),(1683,981902380337037398),(1684,140750106263727),(1685,1720444884026613847),(1686,99135754586070623149162501),(1687,140750106263615),(1688,136904097587413),(1689,6494042131301458346120),(1690,108202919607636519910301769),(1691,1144052854421200991),(1692,122060220711059),(1693,945882304302671851153596465182),(1694,8449568167941815607444),(1695,122408425186410819356295234),(1696,119688342092277903713206338),(1697,4464580494630958309396),(1698,9003074083390563582116),(1699,12617996332616565071891),(1701,12544240880419607224340),(1702,13208337187768711651407),(1703,959366236432547868),(1705,959376134184804486),(1706,70125667467949770584162437),(1707,1589821251701473300),(1708,8560262142083443769477),(1709,574473094970082798742581878982),(1710,73752444949314404689027219),(1711,29319919527918515347783700),(1712,76473782561661418051313829),(1713,9445881521099331322062),(1714,9445881522748598763726),(1715,1932097572764876832),(1716,7969916788280344584325),(1717,711638567697113118),(1718,9445881522748665798861),(1719,6493970066010503446663),(1720,10847149426239775031335),(1721,9371657643955940237345),(1722,936845489248256133),(1723,12986944721041146249247),(1724,8276094662233603991441753449431069),(1725,9408965509455009005727),(1726,23690420328),(1727,4464580493531580956704),(1728,131405062922374),(1729,102762421292397422382063641),(1730,3088737),(1731,136905372795096),(1732,136905372664009),(1733,12986944728737324933137),(1734,62871669684270893469147278),(1735,14093884491596093415511),(1737,1148554810553540824),(1738,8154397711225463095432),(1739,122609909424262),(1740,14093884489946221633567),(1743,118761685459079),(1744,206716307038281),(1745,139104932995288),(1746,74961665921338910543388693),(1747,1482918),(1748,139104932864153),(1749,9445872513900143747292),(1751,29319919527919614859411478),(1752,136904768757913),(1753,16980582616),(1754,954862087519248519),(1756,113263121064073),(1757,8302007728900404740233),(1758,77380144830940816776732848),(1759,140204444647640),(1760,13135149190774271000644),(1761,4464621025928227135520),(1762,1728702),(1763,792726454291046533),(1765,140204713033918),(1767,8154005873315648503840),(1768,9335137998565172445353),(1769,314466089897982970494594555924),(1770,29319919505400513654079508),(1771,314473646385412920765866827801),(1772,118761685328007),(1773,1148554810352271576),(1774,7785431306752970793092),(1775,115465033918161135172050969),(1776,122608969900166),(1777,7969961829224555274374),(1778,107598567378292548068548676),(1779,279807698175895011507852148768),(1780,12986944728737324982289),(1781,36573843403010710727557149),(1783,118759403757715),(1784,2089126),(1785,4464580493531446640672),(1787,131957436039335),(1788,2089205),(1789,99136086640974748669124625),(1790,36573843403010711197311001),(1791,1148555360644874430),(1792,140204712829085),(1793,7674638263315883761800),(1794,14497161369),(1796,33853944744784538091667493),(1797,484580701898397529649262442063797517058114),(1799,139104932765849),(1800,1148554810553540761),(1801,272378244514564324466885181462),(1802,8449568166842304110745),(1803,12544222866020157857817),(1806,77380144848956865694474416),(1808,15101141145),(1809,12987016787982039638033),(1810,8117540287063193264261),(1811,140754200207513),(1813,9371954918370355814558),(1814,1153060608667312285),(1815,1031423831812767891),(1816,70126147096801536703266948),(1820,8449581680390569533588),(1823,122060489285830),(1824,72845750530553640209686664),(1825,118761685926095),(1826,136904298406036),(1828,1013427024415490181),(1829,11946811561),(1830,12986944728738600050713),(1831,12987079838376688615455),(1832,1585320401457225760),(1833,977398225181523992),(1835,5192923331761572794913563709317252),(1836,14496768009),(1837,1121530461124108441),(1838,28723585128),(1840,1044931881915711623),(1842,1139528917520589001),(1843,12987016787982039588881),(1844,2089185),(1845,959377232891158676),(1846,138003609223383),(1847,1139534415682830552),(1850,206716307038309),(1851,9003002018649833898131),(1852,1144031963700273247),(1853,107598235323386772274618404),(1854,8449581680389965119635),(1857,122060489294039),(1860,7379269648765816537155),(1861,1153058410180829385),(1862,38387453493361538668937248),(1863,118761685925983),(1866,67405584369311056089612424),(1867,138003609215174),(1869,206716307021897),(1871,1121515609998917656),(1872,9150292209824074612856),(1873,125906632220841),(1874,1360019),(1875,8302007728899733217417),(1876,12148088967),(1878,118760745934983),(1880,92919001415815),(1881,9371954918371362455710),(1882,8449599694789079015572),(1884,8560081978854747472005),(1885,1135017066924613713),(1886,118210990252185),(1887,136905574121697),(1890,3910970977696532979718),(1891,1121530462063894697),(1892,139104932864215),(1893,111225344864159682557190192),(1896,14093884489946423287870),(1897,1008926177124515936),(1899,9335047910074916995096),(1900,99135754568063921825587268),(1902,122060287959187),(1904,954848886466486293),(1905,1067474069576982676),(1906,8191327264457878995078),(1907,9371648620262064889941),(1913,990909029500002437),(1914,66498890031625530464845957),(1915,117108525703304),(1918,118761551241363),(1921,17181311135),(1925,896324638145159302),(1929,70125630574459423940616337),(1933,7969961829224957935750),(1934,124825428261900238379884582),(1935,113263121064103),(1940,38387564200849228427763744),(1941,7261360160768925103073702306693124),(1943,15089828501747556081668),(1945,13577312605488242360365),(1947,12986944723789992796192)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2719864 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb0c557810f101d 0x15844a18e7912de 0xeae30c8b028587 0xda4161c56b0585) (w 0xda626181e701fe 0x79c1b4835d13b5 0xad437f43f781fe 0x13344848346856b)) (q (w 0x145c09a8a111012 0x370c4728845109e 0x20c401f8aaf0dbe 0x275c4f08cf1021e) (w 0xad41fb896f004e 0xb0c0f380ff06d2 0x3fe07f81e70986 0x21ba15ac2cf0f69))) (q (q (w 0xad416788d50eaa 0x72c0e081c703ce 0x353a15ac02701fe 0x48455c88af155e) (w 0x71c0e082b505f2 0x79c369802701fe 0x103c20585e0804f 0x228430088a681ff)) (q (w 0x5c1408c86856b 0x2a2c1e784350746 0x1b4c27d808b1c2a 0x287415a828186e2) (w 0xd42161c5f91232 0x181449a43478026 0xb7c43f4369927e 0x246450e82c306e2)))) (q (q (q (w 0x9c2fc81e70986 0x123c390402797b6 0x15841d689ff06aa 0x13dc2e385c10896) (w 0x121a16fc38b0a9a 0x1aac27b85c7120a 0x1a9c5df43f78a9a 0x377c37a88d48863)) (q (w 0xf22243c94b12d2 0x3252285c3d300a2 0x1b7c422881b1582 0x26e453c81e71302) (w 0x2f0a28bc0271382 0x22c01381531d5a 0x22745cb851709f6 0x130228bc1e7004e))) (q (q (w 0xdac61844c18e8e 0x145a295c65905f2 0x24ea28bc1e70282 0x145c0f3835d059e) (w 0x30f40f34659804e 0x1d1432c854d0da6 0x11f42df8c468cb3 0x206c4888989138e)) (q (w 0x26041c586df108a 0x11f601389b91382 0x19c649a8ac11289 0x1bd63a3854d1955) (w 0x19c45f486391215 0x211440d82cf0dea 0x1d1c4af854d0dbe 0x15fc346463988fa))))) (q (q (q (q (w 0x273c4c189d5090a 0x11f43a3895f0c72 0x2d5c42c447d804e 0x24ec15180e08c73) (w 0x198461f81f1059e 0x79c2618639138e 0x1b7c422881b1382 0x246428b80271372)) (q (w 0x319447040e18cb2 0x30fc6ef863983e2 0x289407089890cc2 0x1b7c4228a111036) (w 0x145c01389b91382 0x14aa070c6591232 0x14ae27987470a9a 0x284451282cf090d))) (q (q (w 0x257c29586df108a 0x11f4070874709e6 0x196448c851703ce 0x11f60328d2c81c3) (w 0x121e09b83930999 0x3caa24cc4991a8d 0x170a28bc38b1a1e 0x247a147c54d051e)) (q (w 0x2b5419f452b804e 0x1b4c295854d1766 0x271a295c0271312 0x177c38545c398b2) (w 0x1be42ed8a8b165e 0x39bc5d985a71696 0x22b420084f70d56 0x14ac2e1854d12be)))) (q (q (q (w 0x9c36984c31312 0x169e30c82808a57 0x14ae0f3852b01c1 0x12142fa857f0c71) (w 0xe2c5ed89c10cc2 0x211440d80271302 0x130c44e85a70dbe 0x14ac07081e7004e)) (q (w 0xa3e3a2828e8b87 0xb7a2edc40111b5 0x207216fca110e8e 0xb7c4c585db0afe) (w 0x1b7c422884f0f92 0x38414784c30b4e 0x15fc17842df83ce 0xb7c45384011116))) (q (q (w 0x3842e1828f0a56 0xa0444e42df83ce 0xb0c302828f1302 0x79c07082df0bf2) (w 0x2a92140c4c3004e 0x1b041d542c38e8e 0x78c3bb42df9206 0x14ae01382cf1276)) (q (w 0xb7e17381e505bd 0x1b4c4af82c31295 0x14ac01389890a9a 0x79c0708281059e) (w 0x12142008c5e85cf 0x153436982c3128a 0xa3e167852b051e 0xa3c16182df1269)))))) (q (q (q (q (q (w 0x4fc36982cf05ce 0x384140852b0a9a 0x169c1fb40e183ce 0x130c3a184c10e8e) (w 0x228401389bb03ce 0x34a4119428181c2 0x1afc37d8b010d22 0xb3c49f82f91216)) (q (w 0x15340f386d30e8e 0xa0407080271376 0x38618887e8804f 0x359a140c295066d) (w 0x206c28b428f8a5e 0x17c03288011422 0xb0e1c58b0d0b6e 0x19ea16fcad90f55))) (q (q (w 0x2a3419c42e7887e 0x278c22c812c87ef 0x100639b833e825b 0x2f5221fcf1f0595) (w 0xb2a260c31b147e 0xc6c6e585bf11fa 0x27bc6fc89ef0cde 0x11040da451793d6)) (q (w 0x15cc4738f1f0a57 0x137427584ef137a 0x1b14165856109ae 0x132c4e545a7858e) (w 0x275c11988ff0b87 0x1b7c0f385f91596 0x334c4308ad3103e 0x299415481f10b4e)))) (q (q (q (w 0x1c5c31782c70596 0xe41e745a793d6 0x13bc528808b1776 0x17e43028925130e) (w 0x18bc2fb85f1070a 0x170c20d45db8c62 0x1b7c0f385f90bfa 0x176c0f882c90d86)) (q (w 0x2184569881f13ae 0x18cc2d383090e36 0x261a2d3c9eb0c5e 0x8462fc812d0422) (w 0x275c50c80471881 0x206c51285f90c66 0x1bac4f182111066 0x36a43648da3137a))) (q (q (w 0x279a023c9eb09e2 0x79a023c0470b4e 0x187c0f342118c26 0x170e64289248b4f) (w 0x2b4c36f85fd13ad 0x7fe0ff83388bb7 0x279c167834b1281 0x11c45181e71d92)) (q (w 0xd2e4f589ad0a2e 0x272c67d85db10c1 0x14f447383070ae6 0x27aa2edc925193a) (w 0x180c4eb45df8e7a 0x261c2ef89e30beb 0x17e437586e709da 0x50c49245df8d9e))))) (q (q (q (q (w 0x1c6c42f8a0d0bbe 0x18cc6378a030612 0x50e2ed89e70c5e 0x266a2edc2f913d5) (w 0x176c0a145df8a72 0x13720a1c9bd135a 0x67c4a045db891e 0xd2c28b80470286)) (q (w 0x177c5254143935a 0x137426c856109c6 0x326c46386c5038e 0x67e317863312ae) (w 0x278c4eb845912f5 0x17de319861d0bbf 0x15cc2fb8b6913d5 0x24940cf88e70382))) (q (q (w 0x17d4438419f93ce 0x2cd45ae88071072 0x18bc1f183d907be 0xf664f1845912ca) (w 0x29321efc61712b5 0xf8e318862d0c12 0x272c492838107bd 0x14bc29c88c707c6)) (q (w 0x170c4f1845907b2 0x239c698899b13d6 0xe144c385610ae6 0x18cc64285de8703) (w 0x261c1c089eb124a 0x110421a8d748703 0x15c78f87d51736 0x326c16582ab0552)))) (q (q (q (w 0x72c473887d0632 0x261c0cf83810382 0x36cc4f5405793ce 0x50c4f3805709da) (w 0x11c451834b137a 0xfda023c9ad0a2e 0x27d202bc1f5052e 0x11aa0a1c9c50e92)) (q (w 0x102404b419f8b1e 0x13642cd83a0812f 0x1b244d1434b89ae 0xb2410486eb0703) (w 0x1fc03987f70556 0xf6630e8dda8413 0x30121efc6b31825 0x150c2e043e384d6))) (q (q (w 0x11ae167889887ef 0x145e32782fd0e21 0x24e22a1c015045d 0x26ca2c7c9370092) (w 0x7ba2e1c89b059e 0x177610d82130bba 0x177e02480271235 0x17d601380490fed)) (q (w 0x13522fbc68f0f61 0x162c657462f8732 0x18ce1ad8cf48c63 0x18ba31cc2ff1a09) (w 0xd42317c58b09ce 0x18bc53d8edd1ab2 0x162c27384630732 0x19be0a081e68cb3))))))) (q (q (q (q (q (q (w 0xede6938049076d 0x79a1fbc58707ed 0x84c0f346718c32 0x3244554870a8d1b) (w 0x1aae03b81e68d1f 0x136c26c85250b49 0x15bc333871e8a4b 0xbae30182ea8deb)) (q (w 0x1bfe49c83fd1505 0x1c1616482a90d21 0x21e43780871269 0x2e37d82ef0015) (w 0xdde1bb854b096d 0x1cf625182ab01d9 0x1d0e1a7835109a9 0x19163cc882b0c89))) (q (q (w 0x2be23bbc457191d 0x15ac242478f8e2e 0x268c642891a8f57 0x1fa63e681e68fbb) (w 0xcfc40fc2a917a5 0x20b618d882b858e 0x55242cc61d1b0d 0x37da104c91b0412)) (q (w 0x1afc6ff883d0886 0x110e18d8aab0596 0x3a7c4ca87ab134a 0x1b7410485031472) (w 0x1f744cf8999027e 0x140e1c58b928413 0x1afc6ff8cb30e49 0x172c39a831b1556)))) (q (q (q (w 0x1f761c589970bfe 0x1f7409a859111b9 0x266439a82091132 0x23241ec89ae8b23) (w 0x130c1d285091236 0xf662c8878f0412 0x142448d861d0dd5 0x267c26183a50b52)) (q (w 0x8241ec89a50f56 0x268a1c0c9990702 0x302a2c8c9950e7e 0x2e8422e88750e9a) (w 0x15fe2bf88dd0bfe 0x15fc032805f0ec1 0x343c3fe890707ca 0x208c2ba88130fe2))) (q (q (w 0x2b047098af7176a 0x266c4a8899f1842 0x17fc2e582091132 0x16422bfc9990716) (w 0x15fe4ca857f0c3a 0x12143b0857b1621 0x1f24419886308fa 0x2b04411881b1042)) (q (w 0x2374573899f1842 0x15fc0988137026a 0x25444cc85ff0716 0x82444c89971336) (w 0xe044ca83d9134a 0xbc58a43819236 0x117622e887887b3 0x15fe02480271329))))) (q (q (q (q (w 0x18641b88ead13e1 0x187456745918116 0x14f4580841a8e6b 0x1e2a39fca030546) (w 0x164c2c1478b97b2 0x9c2c7478f8b32 0x183c5a0458f9272 0x1f7627585c48c1f)) (q (w 0x136241ec61f0fad 0x139424d814b1bc2 0x217e1c483ac8297 0x3cc064487d9a9a) (w 0x3cc24a84aa8193 0x22e621a83a090ff 0xbca463c54b17ed 0x15c42d848e78e96))) (q (q (w 0x1cec2c687dc91fb 0x8943cd827c8fbb 0x1e6e6ab85b0844b 0x24163958d8109b9) (w 0xe562f883950bdd 0x288a14fc74d053d 0x20c455a86031886 0x2ad441845ef944a)) (q (w 0xd441a784d89217 0x8e43318a98923f 0x1a1412e86a705ae 0x19845118a55177e) (w 0x20c4512881b0c1a 0x20e42d885370a62 0x2114427884d1012 0x1fd430684590dbe)))) (q (q (q (w 0x13bc76989730fee 0x1f5427584f109ca 0xfa41fa83ef0686 0xd3c26e891f0ac2) (w 0xb3c4b9425d86a2 0x1f563a387fe85af 0x2d22492c6d50ffd 0xa8c29e82c503fe)) (q (w 0xc243eb87d5124a 0x25cc30086de83ff 0x1164569850d09da 0x1bbc5df8dd710c2) (w 0x169436385730e86 0xd4c64e82a311b2 0x974420871706a2 0xfbc0ff8ed31062))) (q (q (w 0x7fe49283f507d2 0x7fc429825d01f5 0x1f443db839483ff 0x225436487fe858b) (w 0xfa41f783f503fe 0x254c17f87fe8fab 0x16dc13c81c7066e 0xfbc1fa84591d96)) (q (w 0x17bc419880107d2 0x1f5c76387f50c06 0x198412e88410612 0x22545e58ed31062) (w 0xfa41f787d503fe 0xd441a78c7f07ea 0x254c4ab87d683ff 0x169442087f71782)))))) (q (q (q (q (q (w 0x137427884e30ac2 0xd441a785a909b2 0xfd41f781ff0e2e 0x13a426c425d87d2) (w 0xd441a7825d1da6 0x9761f483f507de 0x20c22f7c6db096d 0x1f5612e89730c02)) (q (w 0x158436f8a3b1215 0x9744b987d509ba 0x7fe1a8834f03fe 0x2b2c33d8dcb0ffd) (w 0x203c33f81e70636 0xc1a0ffc3ef03fe 0x1f5c429825d8a7a 0x29740f347d5859e))) (q (q (w 0x242e39b87f589da 0x185630a86cb14f9 0x13e427d80fb12e5 0xfa41f783f50a1a) (w 0x12dc36987fe924b 0x254e1a8834d124a 0x12d416b8e6b1509 0xfbc1fa850d0d9a)) (q (w 0xb5e4a987d707d2 0xf241e780890911 0x157c08a80fa896b 0x12d431089730bea) (w 0x349c1a7834d0cfe 0xfbc1fa850d03fe 0x254e4a987d707d2 0x12f44a987210ffd)))) (q (q (q (w 0x249416b8351069a 0xb5c1db87fe85af 0xfbc1f483f503fe 0x19fc3ca84b485af) (w 0x1434310834f069a 0x214c1f483ef07ea 0x17ec41844b585ae 0xedc1fe86150fb2)) (q (w 0x19fc25a84f90fee 0x7fc693834d06a6 0xfa41f783f50a1a 0x17d43ff42d785ae) (w 0x349c16b84b592e6 0xfa41f783f503fe 0x17d60e38df285af 0x1f5a30ac4f9096d))) (q (q (w 0x91c5f242d785ae 0x1ffa123cee30bd2 0xfbc0ff8d270092 0x56a3cac3f507d2) (w 0x14bc524415b847e 0x358c60685611266 0x296440786f70e5a 0x1b3433f81ed1da6)) (q (w 0x1e543fb88310c06 0xfa41f781ff1a4e 0x24963ff82d707ea 0x1c8676984f50e41) (w 0x215414a83210801 0x10060e081cb11b2 0x140c35684c50585 0x358c42085610802))))) (q (q (q (q (w 0x203c37b872d1c4e 0xd0c33f84590f56 0x1ffc4188603124a 0x7fc69387950fee) (w 0xb5c1fa83e907de 0xd341fa87ff0e42 0x1fdc1a883e907de 0x34d2161c7d70f2a)) (q (w 0xb0c25a42d78cc2 0xfbc1f481ff1a4e 0x1ae454e41ff87ea 0x12a458f82ea8587) (w 0x46425e43438922 0x12d60388be08803 0x131627887631755 0x89c11f824b0fa5))) (q (q (w 0x37421d80d2847f 0x183e3a5860e8a07 0x8ca390c2851519 0x136a3b1c7b10552) (w 0x151c00947959d2a 0x1b6c6ae47d38aae 0x1ea62a587a88faf 0x1f5a418c52302ed)) (q (w 0x92446147d7893e 0x21561848bc69083 0x852461c5871d05 0xdcc2004925852e) (w 0x2de05b82888803 0xa26276861b0dc9 0xde01b80e9069d 0x1b9657d8d931389)))) (q (q (q (w 0x2d124a9ca310dd1 0xfc42af49578ca2 0xe64009495b87ce 0x10342c1495f97e2) (w 0x2eb24b2c51f086e 0x1fc0f3496f8c2e 0x2626045891280ff 0x8ca4d7c61d03cd)) (q (w 0x1bc45df49cb84e6 0x1eec3db87931a82 0x331c67682c48f6f 0x275e1f081e6858b) (w 0x3c09249e99292 0x28662748b5493e3 0x1a94351824f1395 0x163c4a446a385b6))) (q (q (w 0x27a44a384c31397 0x292614581ee947f 0x160a526c38f075d 0x8dc43646318c62) (w 0x79a11bc6411242 0xe142ed486d853e 0x179c20a83d88bb7 0x251a1ecc1e50bc6)) (q (w 0x51c2d9441593d2 0x51e3e188030766 0x24fa15fc2bf19f1 0x79a490c3851222) (w 0x27b419c4a55960a 0x207c19c49ed8e4a 0x15842b58bb0903f 0x296e0de88b494b3)))))))) (q (q (q (q (q (q (q (w 0x160a3dbc7b70729 0xa1c5464a7982ce 0x2dda53dc80b1626 0x36f2390caf30e42) (w 0x2d2c3134a8988e2 0xab40764287850e 0x1b5c1bb8582855b 0x135c29386c686ef)) (q (w 0x259426d452781d2 0x1a5c10e46278792 0x3b741fa81e51662 0x243423883bb0b06) (w 0xdc447a8627073a 0x20c76e88528777 0x189c1ce83bb07a6 0xb221ddc37111ea))) (q (q (w 0xf4c3248201006e 0xeec28f89650b06 0x24344898627073a 0xdc466688f5102a) (w 0xde53685f906d2 0xde01b84e106d1 0x1d621ddc78f09ad 0x24da313c06500be)) (q (w 0x13ac27b89390006 0x23543da8b428c93 0x72c0e081c710de 0x1a1234bc93b1122) (w 0x1b7c426883912d2 0x18f449a89450c1a 0x1af435b870d091a 0x6bc0da84dd0312)))) (q (q (q (w 0x10ec21a89650896 0x201419a89448313 0x15cc43785b108da 0x15740c488d50386) (w 0x24ec206852f0896 0x13520c4c93507e2 0x136a19ac49b09ca 0xcd40c4846d89de)) (q (w 0x62621a89650d2e 0xcd60e5846d1121 0x24ec40a886f1b9e 0x112c231846508ce) (w 0x11b621a858f12ca 0x259421c86f716fd 0x79c3aa848a891b 0x252c0c487070e8a))) (q (q (w 0x14bc2258df3091a 0x163c2d4846d06d2 0x12362dd84da8313 0x10d44b281891276) (w 0x259424641898b1e 0x2a6a246c58f086a 0xda4297844b0ae6 0x11b6246893b08da)) (q (w 0x11b44a58731161d 0x235221cc9650872 0x22e20c4c4390312 0x33c05a84dd11ae) (w 0x72446a886f035e 0x14bc2258df3037a 0x1484291858f12ca 0x10342c18549116a))))) (q (q (q (q (w 0x33e0c485511276 0x163c4b284ef09ad 0x62420685830a42 0x37ca067c0cf06d2) (w 0x71c297844b06d2 0x154449d80cf1122 0x6242c18549116a 0xee474140cf881a)) (q (w 0x160c29080cf09ba 0x10344b2858f0312 0x3bc1ab84ae819f 0x105406789488313) (w 0xee670a81e6819f 0x174c2eb86811c11 0x109c29784b706aa 0x6f42db85b51ca2))) (q (q (w 0x2e6424d8037116a 0x24f449884e50da6 0x244a213c9490b1e 0x59c45a44398c3e) (w 0x1d145a5832c88db 0x27a45368946865b 0x33c5fe8582891b 0xcb454486a50606)) (q (w 0x191c2fc8745050e 0x27a44a38815091a 0x16542cd8582891b 0xa1e3a282868a43) (w 0x2a02012c0250689 0x1a941818583019e 0xa1c3a2832d1512 0xa1e36886470c22)))) (q (q (q (w 0x6f446a8521186d 0x24ec24485391be6 0x2d2c19887b50e8e 0xfac37c87130e16) (w 0x27a44a3858f07e2 0x252a181c0cf0896 0xcc6438832d92d2 0x213445a88390f42)) (q (w 0x1b7c29b85310a72 0x21bc49d83351be6 0x108421b846708c6 0x1234498858312be) (w 0x112c14389450ba2 0x163c06788f5126e 0x1ed21a2c9e9128e 0x24ec4378713065e))) (q (q (w 0x1b423784730d76 0x1b442468303068a 0x23d449b844b050e 0x27a44a3858f019e) (w 0x20e463483308607 0x14c429c884d116a 0xcd46f986df0a6e 0x119c231886f1276)) (q (w 0x160c4af8421086e 0x1b442e8848d1262 0x24dc2258287128a 0x251c2c780cf11ea) (w 0x25a4628433193d2 0x21144268a251072 0x252c46a85730dbe 0x22d43da8c691646)))))) (q (q (q (q (q (w 0x25142c786d1091a 0xd164f48947050e 0x23543428cb10659 0x37cc42681bd1072) (w 0x2514246858f0dbe 0xd1429c89e9128e 0x163c47a8937050e 0xfda196c9e9128e)) (q (w 0xcb449d84e70e8e 0xc0c31e840f0662 0x251c2c7844b019e 0xc8c318430393d2) (w 0x163c273874707ee 0x1462198c9e9128e 0x2c5c3f943f798b2 0x1466368841b044e))) (q (q (w 0x1af452c85390b61 0x330c388870b0f6a 0x385c3da8ab28a47 0x117c43780871122) (w 0xf441aa85190a46 0x298c18183a50792 0x20e44278809108e 0x24ec4a286df109a)) (q (w 0x23d424689370662 0x163c14389690da2 0x34ba28cc9e9128e 0x1bbc37d871b1736) (w 0x20a2291c6390e1e 0x1a146638ca304f6 0x21bc22f81cb0d16 0x146427788910a46)))) (q (q (q (w 0x24c41fb894b12d2 0x211451283030ba2 0x213441c884f1012 0x24ec14389450dbe) (w 0x23d424689370662 0x1b444f489470b1e 0x328c438427b8842 0x23542908335198e)) (q (w 0x1234498845f0aee 0xa1c4b489450ba2 0x14664f489470b1e 0x148e3688e970e25) (w 0x19543438a3318cd 0x148431c85230c7a 0x1b7c42688390b1e 0x24fa2ddc9e9128e))) (q (q (w 0x15cc38c86a7058a 0x24c465185bb11aa 0x206c1d284c31282 0x21bc4b48845144a) (w 0x9ec398894b0a32 0x202442688390842 0xa1c4a286df109e 0x24dc198893b091a)) (q (w 0x27a44a3858f11ea 0x28cc0da45bb8606 0x148405e85230caa 0x16ec0e0863911aa) (w 0x14644378f131122 0x108413d87311296 0x2024181858312be 0x1b7c4268839109e))))) (q (q (q (q (w 0x123449b83311276 0x27a44a3858f11ea 0x7c4044899c84f7 0xbbc33085f1014e) (w 0x7ac0ef894b05fe 0x1cc40198713127e 0x107c35d85c90bca 0x194c036836d0646)) (q (w 0x251436f88451036 0x27a44a3848d050e 0x15cc66e40a78da2 0x93405d88d50647) (w 0x251c24687311296 0x2d2c14282ff13d2 0xa1405d824c883f 0x15cc6b2894a849b))) (q (q (w 0x6f45ba85238ac2 0x14e420f824d11aa 0x202417f8b4b0f6a 0x24dc14386df109e) (w 0x251c2c788f5091a 0xe5449f424d93d2 0x15cc38c86a7072b 0x1e4c3dd83a50986)) (q (w 0x17b220fc9311282 0x2c8c56e8d8d02e2 0x9e420f88d50a42 0xcb4343845708a2) (w 0x252c31e865512d2 0x206c1268a3d0e26 0x213441c8845144a 0x123414389450dbe)))) (q (q (q (w 0x128428983f10da2 0x1be44f489470b1e 0x117c197834482e3 0x29c13d817110de) (w 0x23d449b83311276 0x12344f489470b1e 0x29e1818287128a 0x21bc0b8c4ef15e9)) (q (w 0x37cc2fa81c91122 0x22d42c7852f091a 0x27a44a380a70a92 0x71c0b88890849b) (w 0x29c2a488b50b1e 0x12a20b8c9e9128e 0xe5213dcb73004a 0x130c0ce858512d2))) (q (q (w 0xe944f489470b1e 0x1e4c3dd8287091a 0xcb649889410a26 0x2dd2197c73118b9) (w 0x9ec0b886ad065a 0x298c40d880910de 0x213c22b845f08a2 0x93446a8847108a)) (q (w 0xcbc4a583230dbe 0x151428f88b5126e 0x250428986f90a92 0x14bc2e8848d074a) (w 0x251c1438945014e 0x1edc49f417193d2 0x21142e4881b144a 0x12942ae86df00da))))))) (q (q (q (q (q (q (w 0xe9426189411262 0x25a42d486d1091a 0x115c4f489470b1e 0x1b6143894508a2) (w 0x39941b8895f0791 0x13bc685424d89c2 0x17d40e4889110de 0x1574036836d1be6)) (q (w 0x16a4297848d02f2 0x251c2c7824d126e 0x2240f3406d93d2 0x3b2191c3d104f7) (w 0x1a0c0b18b9f0d86 0x22403881ff1c62 0x6ca076c3c300fa 0x3540c3809d1466))) (q (q (w 0x37f2076c0bd01da 0xc8c07688d50ae6 0x14644378f131122 0x156c2c1895f0842) (w 0x2024297806d116a 0x1b7c4268839109e 0x163c126848d126e 0x27a44a38287128a)) (q (w 0x12a401284aa80db 0x115c22886a90de2 0x1b42b085b10e32 0x213c5318a251012) (w 0x25a436f8847108a 0x174424683a51282 0x24dc14389450a5e 0x27a44a3858f049a)))) (q (q (q (w 0x1b60de8dea804b 0x15843c7855b116a 0x1bdc658832f11aa 0x93449b80251296) (w 0x27a44a3858f02e2 0x960538303091a 0x94053c66f1275 0x9430c8912804b)) (q (w 0x3b639883f6804b 0x5c62b981c10b6d 0x3b12126c6c509b9 0x28ec38f42878096) (w 0x138473283ba8607 0x27a44a3858f0936 0x2060408ddc8647 0x251c2c784a302aa))) (q (q (w 0x12d41a8432d93d2 0x148404f84731ad2 0x211440d892109b6 0x21bc658894b0dbe) (w 0x7040e588b511aa 0x12341968891038e 0x163c2518025127a 0x32fa196c9e9128e)) (q (w 0x340c0b281291736 0x27c2ad8473032e 0x28cc5cd8b848663 0x2f40d781b502ca) (w 0x2354198858308ce 0x70443788b50f6a 0x133c4488335038e 0x9419684ef09a2))))) (q (q (q (q (w 0x128c35b86bd0cfe 0x251c2c7849b0942 0x20446b432d93d2 0x27a44a3858f0946) (w 0x123457086948663 0x163c24d8937091e 0x2e2219ac9e9128e 0x27342b988d5017a)) (q (w 0x340c2ad85830ac2 0x21bc25585b501de 0x1af433f8df308be 0x298c17f84a1091e) (w 0x1b7c4278809108e 0x1adc1968331066a 0x126c49b8025091a 0xd164f489470b1e))) (q (q (w 0x1b142b98c9b11a9 0xd142978c691296 0xd4635b8331066a 0x4a465f8333058d) (w 0x16dc437844b1a06 0x14bc38783511672 0x1b7c4278809068a 0xcb4198833505fe)) (q (w 0x1af433f8025091a 0x126c25186c50d6e 0x29c4f489470b1e 0xcb665182c48253) (w 0xf2a198c52109b5 0x2ce4437807d176e 0x111436f884f1012 0x347426a81ff086e)))) (q (q (q (w 0x24ec2468ac517a2 0x163c2c1895f0cde 0xd164f489470252 0x72c45a87b911a9) (w 0x19bc49d81c70382 0x111426a4351868a 0xf2c5cc83831486 0x21bc04388b508ce)) (q (w 0xcc446a81c3037a 0x257c1a283511122 0x27a44a3858f0b06 0x24ec0948025074a) (w 0x13642c743318cde 0x358a1a2c9e9128e 0x19fc490894b0f1e 0x1b7c422881b068a))) (q (q (w 0x4a449e848d0b1e 0x9419886f907e2 0x16d2198c9e9128e 0x1c44297855b14b6) (w 0xc542b082fd0cae 0x32c45bc8d6511aa 0x248451a894b0cbe 0x2114427881b1012)) (q (w 0x12341c2893f0dbe 0xf9c33f8025127a 0x251c337893b0b1e 0x70459c434593d2) (w 0x22c044889110de 0x103c1e483cb0c4a 0x1ed42ad84130e22 0x19fc291806d116a)))))) (q (q (q (q (q (w 0x213c404834507ce 0x24dc012848d0dbe 0x24ec2c783311cca 0x1b64f489470cde) (w 0x14bc29c87b50e21 0x15bc3e285b10c7a 0x24444b487b708a2 0x1b446a8cb11296)) (q (w 0x2504498893f0b96 0xfec33f83a50986 0x20244228a251036 0x1b7c4268839109e) (w 0x24dc012893d091a 0x24ec2c783311cca 0x1b64f489470cde 0x211440d892109b1))) (q (q (w 0x24f4246858f0dbe 0x27a44a38129004a 0x1b603687311296 0x1a2c12f86f30449) (w 0xcb4228866b0396 0x8dc2f887770f6e 0x24c4658894b12d2 0x19fc1d284c31282)) (q (w 0x13bc44884e1126e 0x211c50685cb0b1e 0x20244228a251036 0x1b7c4268839109e) (w 0x1234337893b127e 0x27a44a38025127a 0x73c2da412980da 0x15843c782fd0cae)))) (q (q (q (w 0x1cc46e58b0f062a 0xb1432f89691296 0x4a446a81c11926 0x2114427881b1012) (w 0x24c449f85cb0dbe 0x12341d284c31282 0x24ec33f8025127a 0x224427089370cde)) (q (w 0x251c2c7806d09de 0xf9c715406d93d2 0x139c2a885bc8253 0x163c49d89bf08f6) (w 0x1b44a289e9128e 0x257c7858adc839f 0x2a5c24d8e65096e 0x251c2c7839d126e))) (q (q (w 0x8840f3423793d2 0x1b44a282218e8a 0x138411b8cd4858b 0x2dd42da89370a5e) (w 0x24dc2138aea846f 0x27a44a388b516ea 0x24f449f85cb0b9e 0x57c0d143318a26)) (q (w 0x7cc41f80070162 0x1e3419881790be6 0x19b43cf87d10f02 0x28d467687fb1ca2) (w 0x283440d8a251012 0x211c422884f0f12 0x1b7c289851f10a2 0x24c42d481c30b4a))))) (q (q (q (q (w 0xe641c2848d1282 0x9449e893f0b96 0x158416288d510de 0x27a44a3858f09a6) (w 0x208a003c0a70e2e 0x1a6c32f8a351162 0x9449e848d0c3e 0x1b44a2893f070a)) (q (w 0x25144a5872f1226 0xb8445a40b180da 0x24ec49b81c30162 0x1cbc2c6878f0646) (w 0x163c2b080071296 0x1b44a289e9128e 0x1e16288d510de 0x197c0f8841b04ed))) (q (q (w 0x211440d8a350be6 0x193c5e982330dbe 0x152456e871102d6 0x1ed4101895f0942) (w 0x172c1c2848d02f2 0x31c012893d127e 0xe64003839d058a 0x1d144f489470b1e)) (q (w 0x8da058c06d128a 0x197c672894b0ae6 0x213c40d8809146a 0x24f424686df108a) (w 0xe140368945004a 0x1c0e781c3127e 0x27a44a3858f0732 0x22d443782c511aa)))) (q (q (q (w 0x187c6e840078162 0x29dc10b40b19226 0x187c14c80890d3e 0x17cc32f81f11226) (w 0x2114506881b146a 0xe1424686df108e 0x27a44a3893f0b96 0x1c23f8025127a)) (q (w 0x2512003c06d128a 0x11c4326806d0162 0x163c4a589cd0f1e 0x1b44a289e9128e) (w 0x31e2778d1c8163 0xf341aa823b0959 0x3c601f807701e2 0x1c720b5c59509b5))) (q (q (w 0x10e46ac41cf96a6 0x163c0ce8524842f 0x29c38b85a9000e 0x2c64f489470162) (w 0x136c347864d0a41 0x25144f489470b1e 0xf2c3e7800700da 0x7244488087029e)) (q (w 0x24dc45a8b75038e 0x160c2388e650406 0x163c05888d502d6 0x25143a28007074a) (w 0x1b7c427880900da 0x251c012848d014e 0x80c2c1408793d2 0x71c46a88b51646))))))))) (q (q (q (q (q (q (q (q (w 0x27a44a3858f0382 0x2c6053806d128a 0x244a0a7c29b0679 0x22d43da8955124e) (w 0x16d45ba852f02d7 0x13bc49b88910162 0x25142c7808709c2 0x1b7c427880900da)) (q (w 0x27a44a3848d014e 0x21c2b08e3e810f 0x27a44a3858f000e 0x80c19a84dc8163) (w 0x158406380b10b06 0x27a44a3858f010e 0x29c003806d128a 0x2c63398ce4810f))) (q (q (w 0x251c2c7800709b9 0x2dd40b540c793d2 0x1b44a284e1126e 0x213c40485b50a5e) (w 0x23540e0848d0dbe 0x1584043858f0b36 0x5ae05389e9128e 0x2f44562821710a5)) (q (w 0x2514232800702d6 0x21c2c780c700da 0x390a063c9e9128e 0x163c063889109de) (w 0x31e04389e9128e 0xd5410bce0b19e9 0x3c44298083079a 0x24c43b283e5104a)))) (q (q (q (w 0xf5a078c5cb1282 0xb54071875d0fb6 0x1ac42d884ab0396 0x14c42b28c8b1946) (w 0x244a071ca630de2 0x289440480e301e2 0x213c5318a0d1836 0x252c36f8847108a)) (q (w 0xe946ad816b0162 0x10841f38007091a 0x24dc251848f08ca 0x251c053858f0936) (w 0x251449f85cb13d2 0x24f4063808700da 0x251421c8891004a 0x327c10b40b180da))) (q (q (w 0x13bc04083cb06aa 0x298c5068c1b0162 0x24fc2e586df108e 0x123c251849b126e) (w 0x21c2108465018e 0x1b44a28007014e 0x24c42468025127a 0x1e4f489470b1e)) (q (w 0x39ec3198c1b1c11 0x182c6bf4025941a 0x15bc22685b080db 0x15cc22f885a810f) (w 0x2354184894510de 0x252c13c8297052a 0xc7c62b8b1d0676 0x2522053c415151a))))) (q (q (q (q (w 0x29e053827f15de 0x1b7c4b485730605 0xcdc4a583090163 0x10544a487b50e62) (w 0x3040c28c06818f 0x31c46a8eb1063a 0x9fc4ce8c090bf2 0x1cc0078227045a)) (q (w 0x22d449f80a703f2 0x194c2ad895c818f 0x1bfc2ce85210ea2 0x1b7475888a507be) (w 0x1a441458297082a 0x38e45a8a8d066e 0x15cc4a587311291 0x23540e184151b86))) (q (q (w 0xa544a2886f01c6 0x29c2d48337052e 0x22d40638a8d127e 0x31e20a8369126a) (w 0x28cc4a580b111a9 0x84c30981df062a 0x31c18483330436 0x24fc05381f900e6)) (q (w 0x29e20a8369116a 0x2c610d8a490431 0x75473d8a831d61 0x2c431182970426) (w 0x172c36f8847141a 0x24d41b480a7127a 0x7e4039800f0dba 0x39aa053c93f082a)))) (q (q (q (w 0x24e2063c9371506 0x205406383fd1d7a 0x1cc20a80a715da 0x19240aa40a783f2) (w 0x86c14b8814818f 0x24ec06380e38bf2 0x7e40398415014e 0x31e0718414814f)) (q (w 0x4aa071c9cb0829 0x540a6815509ca 0x33c2e040f1801e 0x3c4071416b8b8a) (w 0x29e053817900e6 0x1054063807706d1 0x143c03b8aec818f 0x16a405384150dba))) (q (q (w 0x14bc05b80f681e3 0x1d142db85b50896 0x88c69040b78da6 0x84a0c2c745174e) (w 0x6d40698a330492 0xa5c0378561016a 0x15cc6f8894a842f 0x395a10bc21711aa)) (q (w 0x342433b817506ce 0xc740928277036e 0x15cc46a82cd0182 0x14bc0c280f71296) (w 0x116c6c585b90ac2 0x29c448800f002a 0x1c49a8745052e 0x85c05b40c18da6)))))) (q (q (q (q (q (w 0x3c4060886f00de 0x29c4a480070a22 0x35f420a86dd0b52 0x2352053c415018e) (w 0x3062b980b7955e 0x1c49a89451b86 0xc8465640c7882a 0x72c46a886f0b3a)) (q (w 0x11b40d740f18382 0x16dc2c18521038e 0x21bc06d844b08f2 0x112c06d41759b16) (w 0x21bc46a81c10b6e 0xa5c0608d8b02ea 0x1560288055073e 0x251422c8171016d))) (q (q (w 0x29a02ac91300aa 0x1540f38bbb03f2 0x11644a281c1001e 0x2f6c4a4405582e2) (w 0x127c08684be814f 0x1ec205bc6d706e2 0x15cc63b40c18556 0x138456241758ac2)) (q (w 0x262449a42178936 0x8dc1d2814a846f 0x9de04281e6846f 0x8dc272805119f9) (w 0x163439d816a846f 0xa6e14d80dc82d7 0x8de272823702a9 0x35fa162c11f1665)))) (q (q (q (w 0x14bc2ab88b5038e 0x14846fe88d4859b 0xdc11b8891059a 0x14bc2b089e9128e) (w 0x162c2a58582859b 0xb3628f82cd1276 0xb3425d86d31291 0x3932166cba30936)) (q (w 0x3a3c2da42d58ae6 0x71c36f884f1012 0x152c2ab893b116a 0x8dc448849b0a5e) (w 0xb864f48947006e 0x235467e805117c1 0x8dc44882c500aa 0x29c4a24055859a))) (q (q (w 0x3b942b08dc3014f 0x22d409281c7002a 0x2024688886f00aa 0x105c36f884f0f92) (w 0x12dc5c583550816 0x252400386d3126a 0x8dc448849b1276 0xb344f48947006e)) (q (w 0x2f4202ac2e107ce 0xb863e483af070a 0x244c03387a510dd 0x105c09282e100b2) (w 0x5e41aa80390816 0x1d9c4a442e19122 0x251c01b823705c2 0xb8602a82cd13d2))))) (q (q (q (q (w 0x3972181c0071291 0xdc181893505c2 0x1ea2170c9e9128e 0x36ec058431d8e9e) (w 0x79c18e81f90c46 0x22d4162811f042e 0x126c02a837705c2 0xfac1f382cd13d2)) (q (w 0x1b0c78f82c880ab 0x13642c18abd15d6 0x5e44a480071c86 0x2c611b80550936) (w 0x25245ed81c1018d 0x22d41628aaf11aa 0x224416681e70162 0x544f840b1846e))) (q (q (w 0x161c2c58582818f 0x154058893b182e 0x2c62a38c0e80ab 0x5c2053c459014d) (w 0x138449a80a71afa 0x251c26f893b006e 0x8dc448805509c6 0x251c01b8d7c842f)) (q (w 0x5c2166c05509c6 0x85c46a42e1814e 0x2abc29583a0842f 0x85c26e831d8632) (w 0x154270849b03ce 0x6c405e8a78842f 0x33c06c4323836a 0xbec0c8819b0356)))) (q (q (q (w 0xc4c5198b9b013a 0x71c46a88b50646 0x2a3419b40cf8382 0x2b2c5a582808357) (w 0xc6417088d48663 0x21bc0f389490662 0x2d32170c8911b16 0xcc61428b9b151a)) (q (w 0x85c2b082cd05c1 0x138426f89351276 0x244a02ac23700aa 0x2ec42980d300f6) (w 0x66c0c98a8d02c6 0x137c0b54193858a 0x64a0b5c0551296 0x1544a580f10662))) (q (q (w 0x5ac49d81c111aa 0x33a0c9c2371122 0x23542ce8193013e 0x24ec07882c50382) (w 0x252c11b889102d6 0x21bc0e388b500aa 0x22440b5893b0396 0x73464140cf846e)) (q (w 0x88c17e8945062a 0x1b4c51e8731126a 0x1544a58949000e 0x3c629780cf082a) (w 0x34220c9c6fd1ac5 0x24ea0e6c6d706f6 0x1852078c16b01e2 0x1cbc6b6416b8d9a))))))) (q (q (q (q (q (q (w 0xb162268d76842f 0xdf2166ce530975 0x265a01ac035082e 0x90413342e19cea) (w 0xefc6dc424185b6 0x12d2133ce4309b2 0xc4c212431588e6 0x841b243359736)) (q (w 0x131c356883e8043 0xd1640d8a11099a 0x4be09781330eb1 0xd462f38b7d0699) (w 0x7a41b2c1ff1021 0x2d3a1a8c6d906a2 0xd9e36c841b17b2 0xdb6085811d06c9))) (q (q (w 0xdde44c80491135 0xdee4d080491365 0xe0e2a0854b1799 0x16821cac2a91575) (w 0x3c6a1d7c3e707d6 0x5044a443bb953a 0x22520a0c93b03ce 0x6ca1dfc5410a96)) (q (w 0x1cc42df43c382ca 0x7463a081d087a3 0x2a7a04bc23d012d 0x8a4631423d8db6) (w 0xbd617a8b0087af 0x24ba1f5c74f0a01 0xc4c00543f78dae 0xc4e3668c548017)))) (q (q (q (w 0xd9a205c5991435 0x1d1407b4367862e 0x104e30386de81ef 0xb5a20fc62d0c89) (w 0x90435142d78c06 0x109618c81b08483 0x16421fcc3ff07f1 0x182458843ff89f6)) (q (w 0xb7e67382de884f 0x10e64c7860513bd 0x11164ef85fd13a5 0x1f5222bc0491155) (w 0xaec15e8c1901d2 0x874027857d0db2 0x17e47518691042a 0x13e00181e703c6))) (q (q (w 0x13c00180490889 0xb3c455404f88ae 0x13c0248a3f01d3 0x79c1f58918809f) (w 0x192c21442bd92ee 0x90423a841b03be 0x1d3c14b833f0682 0x287415e81e70bf2)) (q (w 0xc252804f1c42 0x27d430089de809f 0x115e0098364857b 0x1874232c74b1659) (w 0x11c62298f3688db 0x39da18ac09f0629 0x9c4cc4473821a 0x9cc33c44758092))))) (q (q (q (q (w 0x9ce1cf81b50892 0x1b0c15487290465 0x11e614a8b208893 0x215a23fca8f0dd1) (w 0x1abc3b482b705c6 0x3f46608b371032 0x19c3be8dfa856f 0x171c2c3894c891b)) (q (w 0x14bc4da85c105d2 0xba66a584af0922 0x1f441a486271499 0x12a6249849510fa) (w 0x1ff44da8a190775 0x205c319863f0952 0x1f94508881b0f8e 0x25d44f582e90fbe))) (q (q (w 0x1b8437186b90d6e 0x3f44e989df0b96 0x1b2c636861d13ea 0x268c2fc8621131e) (w 0x309a174ca8f0d9a 0xba4442848d038a 0x1b2c63686e10bf2 0x2a3c07e861d13ea)) (q (w 0x1b344d18621131e 0x124452787fc85d3 0xadc0ec82e8891b 0x18844c78c6d13be) (w 0x1b344d185f90dc2 0xade54786cb13a6 0x1ae435b8e430775 0x23ba174c6210dc6)))) (q (q (q (w 0x26d4254c1351936 0xade35c82b705d2 0x26d41c5849116d5 0x31b44c786e30bf2) (w 0x1b344d186cb0c42 0xba615b88ab13be 0x1adc174826702a9 0xade15b88ab0dc6)) (q (w 0x263c274848d1369 0x1b344d186cb18da 0x12362488d4a85d3 0x16a42748a310dd9) (w 0x1bb40b982e8896b 0x16a4518829f1b62 0x1b344d186dd145e 0xa72174c92d056e))) (q (q (w 0x274c4f581430c12 0x50e36689a30d96 0x263a174c2e913bd 0x2eb45b389b50286) (w 0x50e15b84b50b52 0x26d40a184a91155 0x1ae415b82e9096a 0xade75f8143925a)) (q (w 0xe2c45581730289 0x12320a2c92d08c2 0x27f40778ac10fc2 0x31b40a28e111c8a) (w 0x5164e9898f0286 0x1214797857b084d 0x1f24419886308fa 0x1984411881b1042)))))) (q (q (q (q (q (w 0x1b9445589fd1582 0x5144d184f50626 0x50c2d4897513d6 0x27d44c7838b13a6) (w 0x188430b861d13be 0x26d449682b70bf2 0x20840fb89d2828b 0x1ff414e87ef12de)) (q (w 0x27d424889eb0c06 0xa7c4c741f78f9a 0x27f44ef866103ee 0x24b43e68e1113ea) (w 0x7de0a289b50286 0x8c60a182311259 0xff453180fd1899 0x1ff430187eb053a))) (q (q (w 0x277c4c7849113d6 0x7dc11888ab125a 0x5164da81451346 0x24b40a2842313e9) (w 0x13d44a941458286 0x5160a185a9028a 0x16a40a28a311771 0x31b41d941438286)) (q (w 0x298c5068a5e828b 0x8c62a78e2483ef 0xa7e24e85411205 0x78c75186910429) (w 0xba60e58884856f 0x3ae2189c74b1a45 0xc2414044238106 0x399c55a8a8d110a)))) (q (q (q (w 0x14e44008865119e 0x281c5eb8a110fe2 0x27142b58e4b0952 0x1dc4ce44278286) (w 0xaa41ec87ff03f2 0x26d421386c30556 0x9744d188ab02e6 0x2c1461189150d96)) (q (w 0x180c2fd898f13a6 0x17e449189fd13ea 0x8fc0f743d993be 0xa5c60a89251976) (w 0x14e45f788ce83df 0x27f42b5842797ae 0x268c0b98143138a 0x13b44da84a90d9a))) (q (q (w 0x17fc4c788e71156 0x1ae46c389d313be 0x1d2c307846d0626 0x233a230c5f907b2) (w 0x37fc02b85611baa 0x12a40f784610636 0x13b44558173136a 0x277c2ff898f11ce)) (q (w 0x1acc35c86cd1346 0x11b41898d8713a6 0x17e41ec874b0c1e 0x27e202bc143138a) (w 0x11120f7c143009e 0xb3c0f3894904ba 0xa12ec9f90006 0x11121ecc9f9057a))))) (q (q (q (q (w 0x6f44a48d5f00d2 0x23ba034c53911a6 0x16c46780691e06 0x12441ec892d052e) (w 0x27e44fe856b0006 0xf32034c1ef138a 0xa6c10e898f1082 0x20dc042844b0752)) (q (w 0x298c0e48803110a 0x332c0778b731abe 0x12942618b7b070a 0x15ac00185f90922) (w 0x1d4414b89f913fa 0x9744558069125a 0x7bc4e288cf0a72 0x298c6d28b728753))) (q (q (w 0x130c46783a90fd6 0x24b44e28491094a 0xea612e88ab03de 0x9744558c011259) (w 0x39843ff43d983de 0xf6408881050cca 0xa5c4fc80030bf2 0x7bc034892d0ea2)) (q (w 0x1a61d4825d1156 0x3aa408b81070ffd 0x10e453f82bc820f 0x77c22241178bf2) (w 0x79410e4117822e 0x45e08b8d1a8753 0xa1eccc61167d 0x97445589f9022e)))) (q (q (q (w 0x263a034c92d00d2 0xd0a08bc9df0f56 0x30344678c6d0a72 0x11643d589fd063e) (w 0x27ac14e88f7131e 0x271449680691156 0x277a12ec9df03de 0xd0e4c7831f8c06)) (q (w 0x972230c05700d1 0x17ec4ef43438686 0xd0c72d86cb13a6 0x1a4496825d1156) (w 0x9743a589f484bb 0x3b64012434380d2 0x17fc29887c10fd6 0x172c1688c0313fe))) (q (q (w 0x274c63686b913be 0x12444ba8c0d0dce 0x27d430e81ef138a 0x15ac4c78069125a) (w 0xd0c17981ef138a 0x22ac12e89f500d2 0x943d389fc804b 0x9612e89f5125a)) (q (w 0x277c636845905d5 0x271430e861713ea 0x263c496806903de 0x15e02b829c84bb) (w 0x1232168c3e318ad 0x274c4c787c314c6 0x1a430b862104ba 0xa74376425d925a)))))))) (q (q (q (q (q (w 0xc7c496806913d6 0x129426183a50a12 0x3f412e813f03de 0xb4410d429d804a) (w 0x399c4428089052a 0x14e450888cf1002 0x3f412e8bd7140e 0x24b414e898f004a)) (q (w 0xa760f789c50ad6 0xa7446486b90951 0x1a40f784a50986 0x15c012813f125a) (w 0x1a449689f513d6 0x7bc1d389c480af 0x248c4fe429d80d2 0x974496806900ae))) (q (q (w 0x271202bc02501fa 0xc4c35c84a9084e 0x24b407e80570e96 0x9601281ef00d2) (w 0x942b5829d13f9 0x7bc4e283130d66 0x9602b892d00d2 0x24b4012846107f9)) (q (w 0x2e6c0b4819080af 0x46c1ea406981a2 0x15ac09c411b8db6 0x29420f7cc330273) (w 0x268c02b89b5020e 0x37bc332425d8236 0x253c0a2415782ae 0x16404286651d76)))) (q (q (q (w 0x268c12e898f0872 0x213c3e4814d0236 0x271412e84390dbe 0x15c4da815709d6) (w 0x27e20a2c11b1346 0x26d20abc1451636 0x46c4d18057098a 0x46e0ab814513f2)) (q (w 0x46a0a2c4591be5 0x12543ab4107820e 0x46e25784ab0926 0x24b20abc4ef1d59) (w 0xbf45094107820e 0x352c203834884bb 0xc8a14ec35b095e 0x155c437859d0642))) (q (q (w 0x70406781cb11aa 0x1544a582371122 0x16745ce85b4819f 0x33c45a42d18ac2) (w 0x33e11b8891038e 0x20244a282d10309 0x1b7c6f9884f08b2 0x224420a803701e2)) (q (w 0x33c02a894b046e 0x1c49a84a5152e 0x205436f40379292 0x33e0418d5480ab) (w 0x3c6226838916b5 0x11220c2c73303cd 0x1b445f642378d72 0xbce22685b685a3))))) (q (q (q (q (w 0x27a44a3867f00a9 0xc7e6e284dc80ab 0x1c4a14cc29903cd 0x2fe44a543238d72) (w 0x251c18183688687 0x27a44a386df13d2 0xf8e31a894a874f 0x24fc5ed885d128a)) (q (w 0x27a44a3800706d2 0x206c512894902ea 0x102003c3a7108a 0x319c76540418e8a) (w 0x1ed4020894512d2 0x10940b2894918ee 0x20e400388d50632 0x27a44a38605109a))) (q (q (w 0x2512020c8b5127e 0x14846e189490406 0x22d407180410ac2 0x1c46a89e9128e) (w 0x252401b858e8083 0x251c0208539126e 0x1ce4425404193d2 0x25142b0856b1296)) (q (w 0x2d41d0831e81c7 0x38c49c81b5017a 0x158422d845910de 0xc6402085b50b72) (w 0x213c404800711aa 0xc740fe4041874a 0xb2c19384dd00a6 0x14e18c81b51b8a)))) (q (q (q (w 0x38e45a82031291 0x14c2b080a70b61 0x213c404800711aa 0x27a44a389cb074a) (w 0x3c743d58342814f 0x27a44a38605108a 0x10405385ad127e 0x14c2ce83e282eb)) (q (w 0x1c46a81751272 0xe944228a251036 0x24fc4f489470c0a 0x10602080a70b5a) (w 0x24dc290853901c5 0x25144e5803700a6 0x251c1d280a70082 0xde00388d513d2))) (q (q (w 0x1066bd86bf1935 0xde01b83031269 0x14e15c8237058d 0x214a053c0830751) (w 0x251414b80a71562 0x368449a831900aa 0x244c5578a6d0bf2 0x251c49f80370dbe)) (w 0x1e00388d513d2 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,66527433515093),(2,548888),(3,12080390196),(4,98967322140813),(5,1139513522008613011),(6,1805979735667294212),(9,119860593524869),(11,119860593524871),(12,119860593524883),(13,702641815212294172),(16,11953868503918762827785),(18,138544304267317),(19,139102516093015),(26,116561655931021),(29,604186074354943536044875063464),(32,1148549861274534047),(35,876630),(36,16979255381),(39,123703179010133),(41,132506520633513),(43,16912146517),(45,17181253789),(52,56826044376436179616276617),(54,36573732722546268940345376),(63,10268778629),(64,950370032562618505),(67,12987079838376689000521),(73,136352260620318),(74,9335097440326915530888),(75,1207024624592855044),(83,8560320685028630929541),(88,8080633258427125235852),(89,14942214005765513011206),(91,8449599694788474675347),(96,1409171),(99,810733705035423879),(100,14647097636781151133702),(103,70125667467949770584432773),(111,10884056434532395089986),(112,137451571470490),(116,138548666638389),(118,140204712960207),(120,257522661590296898781246423072),(123,1139544862318362798),(125,5608467797629438206005),(127,9003056068993060839629),(131,16912916633),(137,13577312602189103489072),(139,9298059802901660573783),(141,841831266642862133021270769670),(144,139102516584605),(147,954862087519273109),(148,1144037465621373086),(150,13577884560991651110985),(151,14647012049144898576388),(156,124826276816636177120157769),(157,262471399174598936929398964252),(158,69218862422772157221511304),(160,12080382004),(161,16913473761),(162,36574175475930884628619296),(163,8437739915967185783375001517850649),(165,968391031296041094),(167,1153054008510218385),(171,118210990121095),(173,9003042556542897758381),(181,9187469457737461080260),(182,138550545940601),(183,711654512695975969),(184,12987079838375883300889),(185,1135006072345108501),(194,140204444647665),(196,12544457057050213064777),(201,9445881515600565199054),(207,8302025743848468373649),(208,9372031488360315429038),(213,104465417224349),(221,16175079605),(223,626472621138436791010299486233),(230,8449599695888791535749),(231,7748761920290289030617868620300350),(232,139104932782233),(233,881516070503235683983752314957),(243,168),(245,851279296895164548),(246,139104932864213),(247,38387859353261306614046793),(249,161631296610310),(251,126034354072502719557697556),(253,12544240884268099248148),(255,80273342496881),(257,139104395829405),(260,136903425990740),(262,13245334269153927553118),(263,11678351519),(264,16175145189),(267,1148557009375371469),(271,139654017458350),(272,16980517023),(273,140204713058493),(274,3910970979345934680080),(277,56494339993988603185526910993064755220),(279,8191322758109472555142),(280,8302007727800288780421),(281,12483674284),(285,901327947130241644526205239364),(286,117110606307475),(287,9445877012551364354213),(288,9445818460806795747517),(291,604183958513357732669514031252),(294,122060220711091),(302,9445881522748866937005),(303,13577312602188096593959),(305,9335151512109410754719),(306,9335083936124767641736),(307,1049457474863251593),(310,38387859393790403114426397),(312,139101040255119),(313,5152326317649697295640700327673991),(314,16108085391),(315,10268844169),(317,13490069641),(320,104466222489745),(321,9150598493085333971064),(323,3911029531088892821543),(324,1139547611097391305),(327,1932165742687141920),(332,16174686353),(333,1085481869137510536),(334,56494400865979539472231711412655800324),(335,1031448024424554697),(336,140200551743647),(338,8191345248066774179987),(339,76473782494107422701117597),(342,945858736420978835),(344,65289853509024612403519621),(346,1080947481573662744),(347,1044961019779424422),(348,1433769),(349,103366241058964),(350,138554572218473),(351,77380661380308927899893917),(352,1080973868241920017),(353,16443056263),(354,12986944720490987782175),(358,604181237950603191449312477208),(360,9335178527112722612397),(362,12987079838376688607257),(363,108203546837467422681391177),(364,1270082716897075218),(366,66498963570875804693971084),(367,520010609877152226476819235011253307211807),(368,13872978480700976848980),(370,14905446626656480772125),(371,131957435981998),(372,1134986277444395033),(373,99136086636478846428848196),(376,4686017992406525075550),(377,12986944728737727979552),(378,1098977826827509929),(387,125906699329705),(393,136905574195369),(394,7564070381167729320071),(401,9335178530961013309619),(402,8744603462786566275220),(403,14899601567),(406,2194797023792968557976298003006497447429821400384140754976),(407,1148557009979482334),(408,8117364616987958976652),(410,797224555756265614),(418,124832438029156795909070918),(419,8043730788922128744582),(420,32039670540121858879045636),(421,7969961829224554946694),(422,108311694327940),(423,109411205955716),(424,594281345004146896828609216646),(425,124804368744580),(430,139104395632809),(431,13208765033582005379110),(433,139101040189609),(434,131951194325124),(435,15369494709),(438,1080963426908545158),(443,1139528367697231896),(445,1139547059529613432),(446,954875284611965060),(447,1026932878649892996),(448,9187505485976468881481),(449,1013431426489106600),(451,279807698175895012607363776544),(454,1153060609002537141),(458,105015374389413),(459,10201464856),(464,113263121064070),(465,117661570228358),(469,8449626716386238996644),(471,1144037465621446861),(474,66498779337646440900370566),(475,9335034403677772824780),(476,1031441426616492185),(477,65289927305010855410024617),(479,9150598491986426708088),(481,8191210155471250104462),(488,17114833103),(490,16376045716),(491,779206857906569349),(492,9445867971813179711644),(493,1121528813936902168),(494,7748506940007999354957400151801950),(495,9039760383413524357277),(496,16980582569),(498,15053020595190753755202),(500,112709740839044),(501,1085491218744680601),(502,1031434827734524040),(503,113809252466820),(505,140754468282527),(506,120406322233476),(507,8449599694789079015577),(508,262471399174598938578800623644),(511,8449572673190710550681),(512,73752444949314405024342149),(514,111225344864159681416372293),(517,9445881502405955821775),(520,594278926303840326245927731336),(521,206716307120229),(525,1564844),(527,4021840609816753848364),(529,8560194570494967881861),(532,1085493417432424617),(533,9335151509363181977757),(534,9335173990523182383128),(535,11946786982),(536,14093884491596093481054),(537,77380439978843247753101464),(540,138551887863913),(543,113263121064126),(545,17114800368),(546,138553766912105),(547,1433772),(551,1117003217701371920),(555,8855419053362740609158),(558,8264789925497070559305),(562,136905372795061),(564,574468863434539216914525257862),(565,954846692007116853),(568,12986944723789791436832),(569,9003002018649833971859),(570,139096341921879),(572,1044945625811288209),(574,99135754586070623149301765),(575,140754200231988),(576,428359293447726618612752400430),(578,4685981958111276752969),(579,12618036868861837647879),(581,1080987069898621072),(588,1540282755445891091),(604,990910679573102740),(608,17114603735),(613,9335097462319832473769),(641,932341889620869256),(642,9150485859658302169097),(645,8560262142083443753095),(646,981897982156275784),(651,1153060609002799277),(653,139104932864216),(654,126941712488478997090025498),(659,604183051560720600715033223315),(660,1004404982089474194),(662,9335052420825128099997),(666,9150346253019401756792),(670,12685058217),(673,8191322758109472555155),(681,74961075454353280875823120),(689,140754602557597),(692,34155954870289456265691158),(699,12987079847173117173777),(702,103915996913831),(703,1139533859148005463),(706,2555846082063747991168796903096350),(708,999893685947834513),(721,1008928926440464542),(723,16175145161),(737,1117010365533306933),(742,108203546882508916916019270),(743,1868003),(748,17181909221),(749,122060219768903),(750,586837986777181534616590286980),(751,139099496194135),(754,1062977070777794724),(757,9445872502353861918877),(759,8117540287063797563573),(763,11946754182),(775,16712081637),(789,76472675441738631336927380),(791,1013428127752904905),(793,107598382910852910686052425),(794,115465624213973144286584926),(795,9445881522748598501550),(797,210023566270558),(801,4259615215139240465412616645302272453698240556),(812,1044958823038181577),(813,138554573168781),(814,1135037413527748780),(817,13208377720165357969481),(823,2072801),(824,15638241481),(826,13577871053491706396720),(829,131957436039342),(830,139654017433774),(833,626467786025566774630070681732),(838,96768164659336),(840,12483698857),(841,140204713058517),(853,13490004103),(858,1022438075987951764),(890,14093884491595690663998),(896,2072765),(898,11879653542),(904,1153060608667254972),(906,12618009843414641926169),(912,17181155473),(913,140754468200593),(922,1121528809709142152),(926,118207835963539),(927,16376045737),(929,8191327264453851922564),(937,115461565930280777079832638),(938,103365435711633),(939,262470492295739760873408970758),(940,1787965337157812228),(941,9150666049822886010953),(943,1823994134176776196),(944,1842008532686258180),(945,1425580),(946,14352044320389790793794),(948,3547445),(949,837764099362381959),(950,3252489),(951,111225344864161882049978405),(952,9924825742699498405954),(953,111225640025578960065265737),(954,633901773896676373164203933905),(955,111225344864159682825822285),(957,2892057),(959,3547417),(961,3350811),(962,2892061),(963,3547421),(964,3547423),(965,1098977826559041684),(968,3350823),(970,65289927291497307614773384),(971,1819512527466643500),(972,1842030525603495980),(973,29319919527918515213860884),(974,3350833),(977,17114833134),(981,4685981958111478079561),(984,1458348),(985,3252549),(990,5192893613643810492470414267678889),(991,9150233644884560715857),(995,3481929),(996,3514697),(1000,14610298737421724516418),(1001,995412629462950021),(1003,972894630655205523),(1004,1026900988382969956),(1006,1148541614467711129),(1009,3449173),(1012,136905372737689),(1014,3449175),(1016,3514711),(1018,140754200223945),(1019,954843394345042004),(1021,1720444882952609823),(1023,138548264091780),(1028,3514721),(1029,140749300818077),(1031,1143994578694602878),(1035,3481957),(1037,3383655),(1038,15237582624166152822878),(1039,1153054008510218419),(1040,3481959),(1044,32946918338680239438708780),(1045,17181843646),(1046,17181958385),(1047,963850593599782998),(1048,995397782834733202),(1050,279807698323500494243930701892),(1051,12987079838376689066064),(1052,3481969),(1053,14496768133),(1054,8892380092751898787972),(1057,1008886589873487968),(1060,131957302001805),(1066,16443031615),(1068,136905372663977),(1070,2089213),(1071,99135754595081671299113028),(1078,16711950537),(1080,61146779990769587196180854342714753090),(1086,886464203882927368394676707396),(1087,1531274456545533971),(1094,1148557009912430780),(1097,1121517267924459668),(1098,1117012568181407864),(1113,9335083938325132976273),(1115,279807698323500492044639010848),(1121,123709756735703),(1123,9445746394417000456393),(1131,118210990121096),(1132,711649014467035166),(1140,1153061709319880876),(1145,140204712960173),(1146,1031445275377049801),(1148,140754200207561),(1149,1031441426146336915),(1150,12986944727638283509791),(1151,13208413752811003355174),(1152,8120721461),(1153,8449622216635707965641),(1154,631424986090592612631042310278),(1155,13134590742770001485897),(1156,1540281106178498585),(1157,140204444410057),(1159,15053034108739421585474),(1160,13208440776058035019846),(1163,936850986806395020),(1164,131956697145449),(1167,972895726811005060),(1177,633901773896676373164203933900),(1185,17114833118),(1194,1139543212715376797),(1195,77380144830927622167199917),(1197,1135030266232430748),(1198,76473561164703735578198173),(1199,981902929958609095),(1201,626473226597592426628607352980),(1203,86321931550853),(1205,9371972920119111884869),(1209,1116972980930379896),(1211,125357748330601),(1213,314473646385412920766806753312),(1230,1044937379474096264),(1239,16712081641),(1259,2072825),(1260,1139547060065779832),(1266,92919269892229),(1270,77380661420845721116459196),(1279,12618036868861838114889),(1280,12618036870511105556559),(1281,1556661),(1282,846776247090651269),(1284,779213455781740692),(1285,1720444882952806462),(1286,3416421),(1287,13208422760010325221414),(1288,3383639),(1290,999919526551478429),(1291,13208337187768711503919),(1294,131954818097257),(1295,9445818460804647592017),(1296,9445881522748330311893),(1297,124826276857169123925016614),(1298,3383679),(1299,123709488226505),(1300,968391031363379333),(1301,119858781192347),(1302,7379508363184359145493),(1304,17249017952),(1305,12819202207),(1307,977365239832674376),(1308,977347095474798616),(1310,1148557009576755388),(1312,17249017982),(1314,140204444410069),(1315,140750106263724),(1317,38387896273767753061204000),(1321,1148541614937571544),(1322,16711852233),(1323,17248010360),(1326,1153058408301666473),(1328,17114218655),(1329,3416405),(1330,1859774),(1331,9335137996365948010692),(1332,73753182891143743537709225),(1333,29319845709414273399390228),(1335,896311993962717318),(1336,115465033918161135642271766),(1337,11363748325148156264468),(1338,118761685844115),(1341,140753662894237),(1342,623995533130310267332200071364),(1346,981897982155882520),(1347,8117540287063462060180),(1349,1139531116745236676),(1350,12685000861),(1351,16712114228),(1352,1121530462131003561),(1353,9445872508951536042172),(1354,139104663568468),(1357,4464580493531580956752),(1358,11946762375),(1360,9445872460014408704024),(1361,9150490364358582894712),(1363,140754602557599),(1365,2089138),(1366,12752068743),(1367,11342700679),(1368,1556627),(1370,14093884491596093440062),(1371,9335025395928627650708),(1375,977365239832690760),(1377,1153060608667197597),(1378,972895731106521223),(1379,8855464059666629992472),(1380,16175079581),(1382,140204713124072),(1384,77380587534779238151790760),(1385,3449209),(1387,8117526762517462917253),(1389,122060220711078),(1391,999912929481711761),(1393,999894786331893917),(1398,1085478022457639048),(1399,140754468339869),(1400,136904768659609),(1405,140204713124056),(1406,1153060609204125884),(1407,53198529038822694076924040),(1409,8560320698775009566884),(1411,9335169515514951745656),(1412,257520848090832965900827885576),(1413,257520848017045989606123896840),(1418,76171182140357687318487176),(1420,9002970490152766570589),(1425,1139531116677685405),(1426,103916332499109),(1427,38387896215219308503482400),(1428,1148555359906676908),(1429,12544222866021097578525),(1434,12987016787981905764384),(1437,12544240884268099321929),(1438,810733705034899477),(1443,109413353537668),(1444,134153036538020),(1445,16980091054),(1448,99136086640987943144570948),(1452,13023869734385554604100),(1454,279804977834523939713378205728),(1455,99136086627470547662479430),(1456,8117526762517597233299),(1457,1098981675319574661),(1458,115461565930281877061378142),(1460,16980582632),(1462,900799097895395409),(1463,74961259836229473207877752),(1466,12986944728738130296861),(1467,17181409425),(1471,1148555359906676895),(1472,1153058409375506585),(1473,8449622216635707891860),(1474,7674638263315883761806),(1475,29319919505397767626555414),(1477,9003002018649834406021),(1478,4949472510447885535449209307201684),(1479,117108659953811),(1480,136904768676053),(1482,140754602655889),(1485,12483698833),(1487,999886538451083406),(1490,136904567357609),(1491,140203907596460),(1492,134705074340055),(1495,113260906135695),(1502,3579051200253008257049),(1503,14093884496544566927454),(1506,16711950549),(1508,12581147876616525348872),(1511,348491185633614272747359012979740235178194),(1512,118761685827731),(1513,16174760113),(1516,12685058222),(1517,2072817),(1518,1121530463204860105),(1519,2109568691251538281200733216997384),(1521,12987016787981905371153),(1523,314470321470415540720478142508),(1525,972895731106332840),(1527,17181843613),(1529,140748159950993),(1533,42041642864817066882996140408101372056),(1535,1013429776953188487),(1539,103365905580191),(1544,9187469459386929922181),(1546,17114218662),(1550,9445872513900143747260),(1551,16040575151),(1552,1080980467325198420),(1554,7969952822025031950489),(1556,17614319690372888063741565640496234533),(1557,99136086640974748669059080),(1558,1067447680156934276),(1559,17114833065),(1560,77380587498748243787415740),(1561,27649843304),(1562,108202919607636519171989542),(1564,5030552625516973389041000359534712),(1567,13208364209916567396390),(1570,140754602877087),(1572,123314344747336099095494722),(1573,2097327),(1575,13208332683068834390054),(1577,2089141),(1580,140204712960191),(1581,38387564200851427920691238),(1586,1360031),(1588,1148557009576755357),(1589,9261364533069014925476),(1590,1135032463845400645),(1591,136901815607460),(1592,140197934080053),(1596,102762421323924269040902169),(1597,99136086640987943144554504),(1598,8264952076524132671509),(1600,140754200223957),(1602,139104932995241),(1604,12617908287),(1605,1720444883154198590),(1606,123314603042287727034376258),(1611,1531339877957410836),(1612,1116994974048518160),(1613,1458335),(1614,1482911),(1616,12987079838376621506589),(1617,12987079838376621940768),(1618,12818825246),(1619,314466089898014508338383159316),(1620,77078171589914098054824056),(1624,140204712845471),(1626,139104395698353),(1627,702645111599407137),(1628,9150589481488032718968),(1630,86321931624581),(1632,13134550211474074664996),(1634,6494033123002691993736),(1635,12987016787981436035104),(1636,12986944719391476154397),(1638,1031442526463664276),(1639,9298276037813631156400),(1640,8855247886883912065045),(1641,210023767433310),(1642,9335043411426850447508),(1643,1720444884831576111),(1644,8412399899736201928725),(1645,1720444882952527919),(1647,75864781090713550014890016),(1648,33853944744784538091667500),(1649,122060220833993),(1652,140203907596469),(1655,12685058076),(1656,16980025492),(1657,1135029716073299998),(1659,16980025508),(1662,118761685950662),(1663,17248010352),(1664,99516809379868),(1667,140204645539870),(1668,9003002018100078477460),(1670,633901773084911525537613578372),(1671,12618036865012607426579),(1672,99135754568056224505602065),(1673,113263121064079),(1674,9298118379386046660742),(1675,77380144848953015792959657),(1677,17114169513),(1679,3088743),(1685,1720444884026613847),(1688,136904097587413),(1689,6494042131301458346120),(1691,1144052854421200991),(1692,122060220711059),(1693,945882304302671851153596465182),(1694,8449568167941815607444),(1695,122408425186410819356295234),(1696,119688342092277903713206338),(1697,4464580494630958309396),(1698,9003074083390563582116),(1701,12544240880419607224340),(1705,959376134184804486),(1711,29319919527918515347783700),(1712,76473782561661418051313829),(1717,711638567697113118),(1719,6493970066010503446663),(1720,10847149426239775031335),(1721,9371657643955940237345),(1722,936845489248256133),(1724,8276094662233603991441753449431069),(1728,131405062922374),(1729,102762421292397422382063641),(1730,3088737),(1732,136905372664009),(1735,14093884491596093415511),(1738,8154397711225463095432),(1739,122609909424262),(1740,14093884489946221633567),(1743,118761685459079),(1747,1482918),(1749,9445872513900143747292),(1751,29319919527919614859411478),(1753,16980582616),(1754,954862087519248519),(1759,140204444647640),(1760,13135149190774271000644),(1761,4464621025928227135520),(1762,1728702),(1763,792726454291046533),(1769,314466089897982970494594555924),(1771,314473646385412920765866827801),(1772,118761685328007),(1775,115465033918161135172050969),(1777,7969961829224555274374),(1778,107598567378292548068548676),(1779,279807698175895011507852148768),(1780,12986944728737324982289),(1781,36573843403010710727557149),(1784,2089126),(1785,4464580493531446640672),(1787,131957436039335),(1789,99136086640974748669124625),(1792,140204712829085),(1793,7674638263315883761800),(1794,14497161369),(1799,139104932765849),(1801,272378244514564324466885181462),(1806,77380144848956865694474416),(1809,12987016787982039638033),(1810,8117540287063193264261),(1814,1153060608667312285),(1815,1031423831812767891),(1820,8449581680390569533588),(1824,72845750530553640209686664),(1825,118761685926095),(1828,1013427024415490181),(1829,11946811561),(1831,12987079838376688615455),(1832,1585320401457225760),(1833,977398225181523992),(1836,14496768009),(1840,1044931881915711623),(1842,1139528917520589001),(1843,12987016787982039588881),(1844,2089185),(1846,138003609223383),(1852,1144031963700273247),(1853,107598235323386772274618404),(1854,8449581680389965119635),(1857,122060489294039),(1860,7379269648765816537155),(1861,1153058410180829385),(1862,38387453493361538668937248),(1866,67405584369311056089612424),(1869,206716307021897),(1871,1121515609998917656),(1872,9150292209824074612856),(1874,1360019),(1875,8302007728899733217417),(1878,118760745934983),(1880,92919001415815),(1881,9371954918371362455710),(1882,8449599694789079015572),(1885,1135017066924613713),(1886,118210990252185),(1890,3910970977696532979718),(1892,139104932864215),(1893,111225344864159682557190192),(1896,14093884489946423287870),(1899,9335047910074916995096),(1902,122060287959187),(1904,954848886466486293),(1907,9371648620262064889941),(1913,990909029500002437),(1914,66498890031625530464845957),(1915,117108525703304),(1918,118761551241363),(1935,113263121064103),(1940,38387564200849228427763744),(1943,15089828501747556081668),(1945,13577312605488242360365)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2719864 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x50201bc41b00a5 0x7943144007800e 0x107a029c5e10bd2 0x176c6a540558472) (w 0x1f244238a6316be 0x94461640e3909e 0x5d61c28d388283 0x8920c9c3f10325)) (q (w 0x896342868b0472 0x2b4211bc4411a25 0x1d141c642399526 0x11ec3de425185f2) (w 0x1e2c11e8d148607 0x10ba18ec6db17b2 0xc7e36d82a305ea 0xc7c0fa81f90639))) (q (q (w 0x14e44d1431f804e 0x2a341988d328687 0xa842cf81b28663 0x6b651981ac8367) (w 0x2e6c1488a330785 0xda62cc8ca88543 0x6121c6c5cd177d 0x15a0c2caab0d72)) (q (w 0xaac2fb43a78092 0x26c41d3899e8753 0x26d402b89a28787 0x64e2c9819280af) (w 0xf0a1f1ca5d1251 0xf0e1f184ed09f2 0xf8e08f810d06c9 0x262c1e1874113e9)))) (q (q (q (w 0x1cd41358b248787 0xb6c12083c515da 0xa5c52e833f0682 0xf0c0f3861b0e96) (w 0x9ae5ed898e8483 0x263a120c2410786 0x68434e42db8cde 0x1aa459341a18d4a)) (q (w 0x267a1e1c56b1b5e 0x3a0a1e2c0270092 0x152c54343fd8b26 0xade2be82b6882b) (w 0x107e12082cf13e5 0xd9415584a317d5 0x13bc0ab8ebd1076 0xf161e289f482af))) (q (q (w 0x10964f981571362 0x229a213cead06c9 0x262c120841f084a 0xd8c3488cce883f) (w 0x280c494853d0622 0xd8e120841f000e 0xcc603e80990661 0xd8c20fc66f13e9)) (q (w 0x33c211865c86c7 0xa5c30f8e1d014e 0x33e23d874f03ce 0x280c16583d90ec5) (w 0x207c16343d98836 0x19bc27380ce884b 0x112614989568883 0x118648e804f1235))))) (q (q (q (q (w 0x3c30f808308d1 0x226a1b7c36f07ce 0x1182027c899009e 0xdbe220847b06de) (w 0x152c234c3a31de9 0x11ec1f3836f09e6 0x33a1b7c441001e 0x1972067c66f09e6)) (q (w 0x187c68b8423014e 0x11843a7866f052e 0xd8c220836f019e 0x19741b88302814f) (w 0x19bc15186db05ea 0x13cc3a782971a2e 0x79c1f5866f02da 0x5b60dd8006819f))) (q (q (w 0xfac067804f059e 0xf22027c36303ce 0x257c00b8019069a 0x33e27386591186) (w 0x139c5e888c312bd 0x230c51380168377 0x6ec41e42f589ce 0x13c17a847b019e)) (q (w 0xf62027c0a706c6 0x19bc30f805b0892 0x130433e40a78e9e 0x89c14986510d42) (w 0x1d3c3378ac907b2 0x1052067c3e708f6 0x33a4003429389e6 0x29e053846085eb)))) (q (q (q (w 0x33c05384f3118d 0xb6c1b1874f009e 0x29e1358362809f 0x135a067caad03cd) (w 0xbe411c42db992e 0x342211cc74506ba 0xadc18342f98dae 0xc0e64e8006856f)) (q (w 0x26d402b831f1259 0x24b415b8444863f 0x37ac4d142b78bf2 0xa8c54e8e4b063a) (w 0xade0e3892d056e 0x42c3b181db1a01 0x2a747258a050ffe 0xadc4678cef125a))) (q (q (w 0x1c1518c9d1a6e 0x41c45542b78e2e 0x271400382b7063b 0x314c4fe404f809e) (w 0x1c1288007009e 0x187c0d0404f86c6 0x106c5e9864f03ce 0xc441b18745014e)) (q (w 0xd8c3a28425062e 0xade23a89aa8343 0xd8a1aec57f134d 0x93c192436f97b6) (w 0x2262127ca090bc6 0x2e940f343258412 0x7960f281e687b3 0x25f21f5c1431389)))))) (q (q (q (q (q (w 0x2d840ff43818702 0x11cc0ff441595ae 0xc6c12e44239c4a 0x1106418819084bb) (w 0x12da1c0c3811325 0x1126366849b09c6 0xd1a01dc2450075 0x1186237846317fe)) (q (w 0xf3c20680710911 0x90c056446d8792 0x115a056c0db01aa 0x2202121c019002e) (w 0x5c1a342c18582 0x15c276898e868f 0x115c27c898e88af 0x11d6483834888af))) (q (q (w 0x12362a285550485 0x29ea237c46f0485 0x1b3c54844918e96 0x153c23944a9800e) (w 0xf4c24f8460896b 0x12ee1b8829f1206 0xa545468c891569 0x208444288cf10c6)) (q (w 0xb541968e670a72 0x70433089eb12ea 0x2ad40f88854897f 0x12fc4008a251446) (w 0x326c7258d3711de 0x172c2fd86eb0d72 0x90438b89df004a 0x29743108a310e82)))) (q (q (q (w 0x29743a089a30952 0x29743a08ba513a6 0x15c0ab88aa804b 0x9452e87411b12) (w 0xbde17b8006804b 0x1a254c6a91495 0x32d419d44bf96c6 0x1dbc2ea433f867e)) (q (w 0x2c45c644c18c82 0x26468481cd06f2 0x11645ac40b18fa6 0x13163598c6a86f3) (w 0x13363348cd70d15 0x102a267c7450a2d 0x24aa205c7dd0e76 0x76c00344d18c32))) (q (q (w 0xaee15d800683b7 0x1a092c2af0249 0xabc095411d823a 0x42e08580068257) (w 0x1a087c10f000d 0x1b5400341238246 0x136e36d800689a7 0x1a26fc6d9000d)) (q (w 0xa8c00341e183c2 0x78e0f180068547 0x1a0f4c1e9000d 0x2d2400343018602) (w 0x142663780068a03 0x1a28bcc53000d 0x38bc0034519984a 0x148e67880068a43))))) (q (q (q (q (w 0x1a292ccf7000d 0xed4003452b9452 0x15266a98006876b 0x49a2a7c2af1b69) (w 0x369c0034127855e 0xf561ea80068aa3 0x1a2bec2af18f9 0xfb4003453d8a7a)) (q (w 0x15fe1578b3c87db 0x1a2c1c2af19a1 0x4840034307860e 0x161e15786828243) (w 0x2fea2c5c2af1459 0x994003458f855e 0x98e131800684cb 0x17722c8c73f000d))) (q (q (w 0x17bc003459f855e 0x7ae15781ea8b43 0x1a2ddc7d7000d 0xabc004423d847a) (w 0xd9e1b380068013 0x1a0b9c2af02e5 0xdb4003435186a2 0x31e15780c686db)) (q (w 0x1a083c107000d 0x1194003431d863a 0x946128800688cb 0x1a18fc31f000d) (w 0xabc01d40078472 0x8e627583fc8077 0x1a61428a8d00d1 0x181c16f81d31851)))) (q (q (q (w 0x282c4238a0d14c6 0x19a4333871d0d4e 0x74e4228a250e3e 0xa162a385570485) (w 0xabe4d3866f1369 0xac603882b112e5 0x113a1fec4d114f9 0x118c23740cd819a)) (q (w 0xd443608e3888c7 0xf241e980510a92 0x196c6a2446f8b76 0x48c01e84bd0a8f) (w 0xf62dd897303d2 0x7a6225845f0aa5 0xd3a25ece2516dd 0x11841e480c70056))) (q (q (w 0xdc425d8b83093e 0x27e2230c29f1206 0x16840b58e6501d2 0x139c084849b06d6) (w 0x3a4295416b8526 0x2b144fc87ff1de6 0x19bc5e284e70936 0x3a40b581ba81d3)) (q (w 0x3a42a581ba81d3 0x126c317824282d7 0x6ee074854b0a82 0xe0a149c49b0c5d) (w 0xd3c1a683c90c3e 0x11ec14980170026 0x15042a5816b0376 0x25f2074c4e701d2))))))) (q (q (q (q (q (q (w 0x6f4727416b93fe 0x11dc05089168377 0x32c1dd8895011e 0x13ac46181551c86) (w 0x1ec411482270946 0x374a047c9730556 0x15cc0808293837a 0xea61d489728707)) (q (w 0x19844f9874513f1 0x220c22d81c31d1a 0x16c750814d010a 0xea44ee8383119a) (w 0x270c2b982c70612 0x27ec1d2819d011e 0x2164b982ab1556 0x5e40958eb11255))) (q (q (w 0x2742047c015094a 0x282c3898d4b0caa 0x14bc5318a2513f2 0x37a465388031002) (w 0x33120cec5730386 0xe0e11488831932 0x220c06e86990c45 0x84c0ce81df0492)) (q (w 0x26744fd80ef0612 0xaa43b18a8d0e0a 0x2ab4161805b0d7e 0x7e429a8df11d62) (w 0x23344958a9d0572 0x367c27589c3011e 0x2161d28085002a 0x8a417d84410335)))) (q (q (q (w 0x6764f2892a811f 0x84e3b182b91255 0x190a161c85d13f1 0xc2c1868357144a) (w 0x329c3cd88010926 0x27cc22c85b71abe 0x27ec2b989f917b6 0x14e410982350586)) (q (w 0x6744668101037a 0x25c441d84eb1386 0x1cc412e4085810a 0xe9c04289b2833b) (w 0x1034529408593ce 0xfa2109c58d0fba 0xcfa12ec111020a 0xcc05542c38e8a))) (q (q (w 0x18640f185e48067 0x3c41c784748157 0x3c61ad8b5d1676 0x26d20f1c8171981) (w 0xc2e48e89b307c2 0xcfe1518367058d 0x26c41d4c7391059 0xd261a48d828777)) (q (w 0xd1a1f0c1151a79 0x29a41e7840f086a 0x13ec1b886d70c32 0x23ec040849d0d82) (w 0x109a040c1e70772 0x1b5c27d840111f6 0x1d41a743b98102 0xffa213c3d30792))))) (q (q (q (q (w 0xee430883cf073a 0x79c1b884fb00ea 0x157c045858680eb 0xd3c1fa8353079e) (w 0x109c206847b00ea 0xfdc20083b90c22 0x13ec040851907c2 0x1d61b886d711f6)) (q (w 0xdc40f38429006d 0x20617488aa806f 0xba624f849d068d 0xfb2183c30703cd) (w 0x79a1a3c1e71546 0x2a8c730439d852e 0x134428543b992e6 0x1b5c11884b512e6))) (q (q (w 0xa7c23184f306e2 0xd1a118c0371386 0x11a21a3c075024a 0x67c24f8347001e) (w 0xdc436b84b70972 0xa7c23180e909e6 0x6e447680371386 0x8c446681c51106)) (q (w 0x151a074c0751152 0x35414a8e390012 0x1f46ba803d1b2a 0x6fc1b886d7001e) (w 0xdc14f846309e6 0x270c07483bf017a 0x6e447681c51106 0x1d44548231119a)))) (q (q (q (w 0xd945cf8e7c8013 0x2f400480ad00e2 0x3a42a583bf0506 0x6e40e288ed1106) (w 0xa7c2318231119a 0x22a401b89c309e6 0x43473e400980ea 0x10f415883ca807b)) (q (w 0x119c05e8c390542 0x108c18a82e880fb 0xf403e8285096e 0xdc4f983710dae) (w 0x70447681cb1106 0x22a400481c7119a 0x4f4495403d80ea 0x28445128a7080fb))) (q (q (w 0xe0c0b381ac815b 0x2d418a80710486 0x23b40e58883006e 0x240e388cd0382) (w 0x105206ac0751152 0x1f2074c3650662 0x1c406a84670736 0x220c01b89f301d2)) (q (w 0x23340e088ed0396 0x1d44548009038e 0x644068807c80e3 0xa841768165087a) (w 0x119c05e8c391736 0xdc03882850962 0x70447681cb1106 0x22a400481c7119a)))))) (q (q (q (q (q (w 0x1f201ec03d00ea 0x119c06d82a1087a 0xf405b8285017a 0x220c01b81c7119a) (w 0x240e088ed0396 0xcf2038c0751152 0x63c51981b30ea2 0x1c403480d9170a)) (q (w 0xa142ac8467017a 0xf40868163016e 0x71c44188ed119a 0x242d481cb0382) (w 0x2603a88a9006e 0x2a8a01ec55913f1 0xf405b8069823e 0x91c0198b0280e3))) (q (q (w 0x12e435a82dd078e 0x1b5c01e80b700e2 0xfc41f380cd06e2 0x540078aa28067) (w 0x1c6041892a807b 0xf40388b8f12e5 0x7ac17b40338066 0x10744b9819b00ee)) (q (w 0xba458185e1005a 0x12e475a86b5078e 0xa1405b83710dae 0x2dc03480370066) (w 0xce01b8033050a 0x11bc230854d13f1 0xa7c23181e70c32 0xcc03a803706e2)))) (q (q (q (w 0xe8c24483c8807b 0x540f38ce30112 0x25cc028846c80d3 0x147c268802b00d2) (w 0x38e425b855f12b6 0xdc1b886d70d82 0x1b5c1fe803d0066 0x291a01ec03706e2)) (q (w 0x79c38487030416 0x92c551849f096e 0x134458185e1005a 0x94a016c3710dae) (w 0x2d2c10082050caa 0x2a415c82c90f62 0x38e401581e70112 0xf401686c30d82))) (q (q (w 0x77c3b1402d8066 0x18642f2803d8572 0x127c25b81e70832 0x79a028c3710dae) (w 0x14455180698106 0x29941d5402d805a 0x14663283190402 0x15b40a4877b1ccd)) (q (w 0x113c02888ed026a 0x1d445480f503ce 0xcc46680590012 0x13cc4e184e11366) (w 0xb601b89f3005a 0xb408785211255 0x2d1a016c0691546 0xce00a800f0546))))) (q (q (q (q (w 0x1ad424f83bd06a1 0xcc2a483b50972 0x2c52019c03706e2 0xdc40558265081e) (w 0x13441e6892b006e 0xce019802d06e2 0x2ac13284191629 0xdc4019892b0c32)) (q (w 0xf4a019c02d006e 0x13cc14f846309a2 0xb401b83711386 0x1c614a81e680a3) (w 0xa541dc407781ba 0x745c3845f1106 0x31a44bd89fa8107 0x200450884c90d52))) (q (q (w 0xe1409e844b0b6e 0xb400486d70106 0x277401b89f300a2 0x18644fc8559016e) (w 0x4d455788ec8107 0x25cc03a88a90106 0x744fc8559016e 0xb8c3aa40839256)) (q (w 0x25617780948113 0x8740fa81df0465 0x5fa054c691133a 0x29ca055c5b50f0a) (w 0x28940bd8bbf0046 0x203440087690f0e 0x35c0fc8a6e816f 0xa0444140cd8436)))) (q (q (q (w 0x28f44fd80b71cce 0x3e436b80ab0a5e 0x1bec07081590622 0x24ac30c80950152) (w 0x1444ee8083119a 0x27e401b89f30012 0x1d44548033005a 0x4f40a080cc8157)) (q (w 0x112c3898089052a 0x399c2db852f1106 0x22a400486d70b6a 0xdc4f9805100ea) (w 0x2a437d822d012a 0x2264fc802d0c32 0xc44556800b06c9 0x2cc172400b8552))) (q (q (w 0x15a40a4826100c2 0x23b409a81a3034a 0x20343bf87890016 0x3840ac80ab0112) (w 0x186404a80a90df6 0x279c04188cd1256 0x400e802d0012 0xdc4f9805101f2)) (q (w 0x22a44fc803313ba 0x15844ec400180ea 0x27e402880010ad6 0x2c1c1cc87948003) (w 0x26cc005c8f509c2 0x27e401683710002 0xb41b8800a8003 0xf423c400b93f2)))))))) (q (q (q (q (q (q (q (w 0x399c44181e70c32 0x27e44a189fb0ad6 0x2c4d980751152 0x200401b89f300a2) (w 0x90c06282a6803b 0xc24329852d036a 0x3b441ee88ed0dde 0x15ac3308ddf177e)) (q (w 0x156470082ff13f6 0x289450889f30dae 0x14ec204817c807b 0x1e1c41c87d10d12) (w 0x20344038cdb1402 0x34ec64686a905b2 0x19846958bbf1af2 0x1e044a189fb0ad6))) (q (q (w 0x1d7c00687590f5e 0x4dc09881351e5e 0x2b2006c9e712e2 0x344ec856b0cc2) (w 0x2401e88cd01ea 0xdc4f980510002 0x22a44fc803313ba 0x284400589b300ea)) (q (w 0x2882006c01d144a 0xf442cb848d0b1e 0x122200ece010e62 0xf3449584370502) (w 0x95450b8b4b0bf2 0xc24263830f070a 0x3b4435386a90de6 0xebc3308ddf177e)))) (q (q (q (w 0x27cc4d985a913f6 0x289440d8a110ac2 0x79c6e3859e807b 0x288475a826f04d2) (w 0x168c24682e90c6e 0x316400e83d111d2 0x1eb401e873111e6 0x284424384990eb2)) (q (w 0x16a4016897106e2 0x277401b80510002 0x1d445489f90066 0x342b0800b1366) (w 0x79c30c80a88003 0xb436b8a3d05de 0x20042da852f13f2 0x14400685610002))) (q (q (w 0x144c121401d8012 0x12940bc88b30276 0x49475a403d806e 0x54007803d05d2) (w 0x14bc03a8d97087a 0x114400e83af00fa 0x399c2db88830896 0x440085b51ca2)) (q (w 0x27e4005800d0ac2 0xb401980510b52 0x25c445489e70012 0x601b807513e6) (w 0x1fea004c0450ec1 0x1164746400b8ae6 0x7622c8772801b 0x1984266825f141d))))) (q (q (q (q (w 0x20e44228a251036 0x95c507402d909a 0x32408d403399ae 0x206c404832c807b) (w 0x1163308845109e 0x1bbc3538dc10e25 0x18613f81e680a3 0x1d6770857f1131)) (q (w 0x79a03ec6530485 0x83448840839a36 0x2560f081e68113 0xd6c2ff81e30fc9) (w 0x21240cb40a983f6 0x2b608f80b08157 0x65c06980b502ed 0x34fc17983e48163))) (q (q (w 0x1e5c3cc8ca11992 0x3ad413688968167 0x229c3a086bd1152 0x2d2c07b87110e26) (w 0x333444b40b58da2 0x2de013826d1136 0x228474f84851471 0x15cc05b88a91b66)) (q (w 0x2de252866f113a 0x229c3a28cdf1839 0x6f405a852f016e 0x19bc44e85731696) (w 0x10ac0bb8194816b 0xc2405a88890ab2 0x222c18d88ad0622 0x1b4418b8b4b0632)))) (q (q (q (w 0x136205bc41b0caa 0x105c4af85e30782 0x91c0cd80350492 0x10ac38986bb0d7a) (w 0x7f201ac6550da2 0x54752825303be 0x37ca062c177030e 0x219c0e1845f056a)) (q (w 0x229c0628191013a 0x1d0419987451152 0x10ac445866f113a 0xd429786550da2) (w 0x106c18b8b4b06ee 0x390a062c3190622 0x93c262837d0782 0x28e35e82490146))) (q (q (w 0x23a064c1df03cd 0x3b5c2ad873d0146 0x38b418c8377006a 0x106c32a80c50e1a) (w 0x23e18b8b4b0da2 0xec0ad83c106f9 0x390c008805b0682 0x1c3435e808f02ee)) (q (w 0x156c76b80c51c5a 0x2d2c188842b006a 0x19543688319062e 0xd61bb83670836) (w 0xd4444857f0525 0x22742b983091132 0x222c18d88ad0cde 0x219a01ac3670632)))))) (q (q (q (q (q (w 0x66c04e8dc30386 0x1d0444b88a71152 0x15645618eb501ee 0x2d405b8889093e) (w 0xc5c5a58309006a 0x22b4337889d0ae6 0x1b4418c888b0636 0x223a01ac41b0caa)) (q (w 0x2b4c36f85f90996 0x1aec377871d10c2 0x94c0ef888e8077 0x22a401d8713031a) (w 0x2d2c18487410666 0x19bc44e8573062e 0xc64445831b115a 0xd420d86550da2))) (q (q (w 0x22745508b268077 0x1c3429786ef0cde 0x2d2c184803b0bd6 0x19bc44e8573062e) (w 0xc64445831b115a 0xee20d86550da2 0x22a42ef8e431135 0x2a142f48db303be)) (q (w 0x1be42aa84b30962 0x1c3438886bb0d7a 0x16e09386550da2 0x138447a8e430919) (w 0x9b444d88970936 0x1d1445488a7004e 0x2224093805b0e82 0x106c1b380350076)))) (q (q (q (w 0xc64445831b115a 0x19bc44e83171696 0xee2708e42806b 0x1234444826d112e) (w 0x226c24d88a70ab2 0x7c462d405b804e 0xd3475288a1011f 0x138456284b71716)) (q (w 0xd6402840a38936 0x1bd438e85b10276 0x283451288091916 0x3a6c4238845109e) (w 0x28c44b845904da 0x1b4c013889b00b6 0x15cc4518005094a 0x7542924051914e))) (q (q (w 0x2c64582df03a6 0x211c4228a0d144a 0x14444c805b8826 0x1d1445488a7158e) (w 0xc2445180050e82 0x22742b983171696 0x222c18d88ad0cde 0x28e01a889f0632)) (q (w 0x144538ac700b5 0x227444f85731146 0x2a84036405b8cde 0x19fc26781a10a5e) (w 0x19bc44e857300b6 0x16e44f8899115a 0x3205acc8503cd 0x225c05a88a70cc2))))) (q (q (q (q (w 0x1b2474588a11542 0x15cc1bb805b1152 0x36456866f113a 0x3a7c0f38f290859) (w 0x19bc44e8db31142 0xa3c267405b894a 0x182c74d8051109e 0x22742b9805b1152)) (q (w 0x14202dc89f0cde 0x22b41b7867f0c0e 0x36ca028c66f113a 0x16c02888a91472) (w 0x19bc44e88ad1542 0x28c00684a5113e 0xc6c1848b4b006a 0xc64445841b062e))) (q (q (w 0x17fc319400d9156 0xeb400f8008806b 0x14e444440098766 0x1461a188ce803f) (w 0x16e4cf85391195 0x28e22f81c90b71 0x12643a804910ed 0x2de1f383f10ab9)) (q (w 0x79a062c4a91abd 0x76c0f340cd843a 0x1ce03981e681a3 0x185c0f340d582aa) (w 0x3865b682c081af 0x22ea074c5390375 0x164207cc97d0a72 0x3084765410d89a6)))) (q (q (q (w 0x41a087c9a5133e 0x2372083c1e7021a 0x79a086c9950ada 0x44e8411f8d22) (w 0x4c629e81e6824f 0x110a09bc85903cd 0x940f3413d8c1e 0x29d441d81fe804b)) (q (w 0x32a0a0c4f11b3e 0xa441eb80dd0876 0xc2a03cc079044e 0xe940a040cb8282) (w 0x96012898e8283 0x1b741d381410615 0x74427884a5004a 0x9636e83a70616))) (q (q (w 0x1fd436e83a70195 0xe9c18580251482 0x4dc4fa40258dba 0x13c40e880250197) (w 0x9636e83a70616 0x2e440aa849b04cd 0x13c40e880251346 0x56654881e68283)) (q (w 0x1d2c4fa87ab131e 0x1b346df89fd13be 0x504185805709fa 0x15c47c83eb0dba) (w 0x1eac065415b8282 0x36fc4fe815b131e 0x277c1f586cd09fa 0x1b740a0830b00ae))))))) (q (q (q (q (q (q (w 0x5065e7870a8197 0x941048e0f0195 0x32e31081e6804b 0x39020adc21903cd) (w 0x59e1b2834d069e 0x10920bbc4eb0815 0x18344ee417b8836 0x2a740f341878c06)) (q (w 0x63e13b814c831b 0x79a0c6c2a30319 0x344280419183f2 0x164c2cc8242833f) (w 0x69626287128347 0x59a0d6c61314cd 0xd20b3c08b09de 0x1a4c1b241b3853a))) (q (q (w 0x98c0f341b98ffe 0x1c2588742837f 0xb3c0df85a50a46 0x1b4c1fa83ef06ca) (w 0x9c41781b90cde 0xc4c0f340078ffe 0x1c44a86d306ca 0x1ffc1f483ef07ea)) (q (w 0x20bc272891e800f 0x2a140128973004e 0xfa41fa83ef000e 0x59c0f340078ffe) (w 0xfa41fa8007076e 0x25cc07d87ff07de 0xedc1b2850d0512 0xfbc1f487ff07ea)))) (q (q (q (w 0x6b43ec40fb800e 0xd4c1b2860b03ce 0x3a400d4167869a 0xfcc14b88d915de) (w 0x1b7c42788090e8a 0x59c00387f706ca 0x1e0f387ff01f6 0x1c4078c2f0ffd)) (q (w 0x19bc421400783ce 0x2252003c7ff000e 0xfd41b28007016a 0x1e1f783e90ffe) (w 0x84a00dc74f1055 0x1bdc19740e989d6 0x59e251854281f7 0x149a03cc00f00f1))) (q (q (w 0x96c01940eb81d6 0x50636981408067 0x9ca0d6c60105e1 0xa2c0f341b98186) (w 0x71614681e6837f 0x79a0e8c1dd03cd 0x22c0f341db840e 0x1ee03d81e68117)) (q (w 0x79a037c06f03cd 0x8540f341dd83ea 0x78610d81e683bf 0xd9200ac0150161) (w 0x1e00387ff04a2 0x6aa058c39d03c1 0x347c62741ab8836 0x79e18d842483c7))))) (q (q (q (q (w 0xcdc0f5c1dd1519 0x1bb20fac3190596 0x1a0fcc749135e 0x6ca0fec07f1d4a) (w 0x1ec06e41b38712 0xe320ffc09b038a 0x12f2100c8651046 0x15642708ab7158a)) (q (w 0x13406c42058936 0x1fc724404d81ba 0x5540398006840f 0x6aa103cefd040e) (w 0x1a3406e81dd013a 0x9c44c41ab80e2 0x41400342099156 0x54441d8d9f0417))) (q (q (w 0x33f4721843e841b 0x42400342138936 0x5a60b482ac842b 0x35c4c080351371) (w 0x6446f842198196 0x8766f18cfc8437 0x562116c43d1e3d 0x3a5426a4231951e)) (q (w 0x87624d821c848f 0x782127c3091561 0x94616582c9072a 0x58c0b2876b000d) (w 0x27120d8c1b1036a 0x95e26181b586ba 0x6d601281b51385 0x1e2058c1910161)))) (q (q (q (w 0xaac55540798136 0x96e0378d6e8137 0x106a0adc25102b5 0xe74577425181a2) (w 0x98e0ea868c84c3 0x2c635585a70161 0xde22280370871 0x8b65e8822d1db9)) (q (w 0x12342c9807d1441 0x20a03ec0ed01f6 0x3ee36980ed833a 0x6763e18a0d0069) (w 0x5740118771012d 0x90a011c17f0302 0x8ca04bc19301d2 0x5dc04b417f837e))) (q (q (w 0x6400b8006812f 0x5dc11c80138026 0x13dc103401781d2 0xce412885008033) (w 0x94a074c39d0262 0x5de064809d038a 0x1ce039807f000d 0x1fe122824b0199)) (q (w 0x9242818baf01a5 0x9dc0e280cd03c2 0x33c6c0824c81a7 0x16741958a6116fe) (w 0x644037868c8327 0x8e60968986840f 0x67e2698301033d 0x22122c2771c05)))))) (q (q (q (q (q (w 0x1c9a004c0f3094e 0x113447e40f39cda 0x27c05c824284a3 0x19ea026c04d01b6) (w 0xf443d1831b183e 0x37a42b089048173 0x64c4778079110a 0x1c04182c70d7e)) (q (w 0xc6c10d809b1b8a 0x213c40480b9138a 0x263a03cca1d0dbe 0x259a03cc0790172) (w 0x27b205cc00700e6 0x1cc437b83d105fe 0x32c444541938636 0x10447742659156))) (q (q (w 0x31c428b404199e6 0x88c0f3407980f2 0x1e61d4807883cf 0x79e39c81e71155) (w 0x3ce190859d01e5 0xb3c111c66f1155 0x25e28b873b012e 0x1e2031c0631855)) (q (w 0xb3c0f34097812e 0x5e03c8017012e 0x163404bc09705ea 0x1cc0aa407980f2) (w 0xc36e85c30136 0x1b742838079143a 0x18144c041e780f2 0x19fc1d383ba84cf)))) (q (q (q (w 0xec20f3c07903ce 0xe2c4ca84591cb2 0x181436f884f0f92 0x125c06f426f88d6) (w 0xb140b583451ca2 0x22f446e810d037a 0x25444cd8563154e 0x25f4302838b132a)) (q (w 0x267c1ce87391422 0x2114427880904de 0x26644c986050dbe 0x1b7428381e712fa) (w 0x1843b140df80f2 0x39a406f410d837e 0x197c3d1831e81bf 0xc1c0f889a9187e))) (q (q (w 0xc1518131182a 0x26ac36f88451036 0x37c03c8a1d0006 0x25dc26f80e882d7) (w 0x19fc39c83bb0006 0xe06f807902d6 0x7c44cb81e305c1 0xa8c0988c15060e)) (q (w 0xc4be89991326 0x5da001c0df00f2 0xd846f240798caa 0x23bc0e088aa81bf) (w 0x72c0e0886a81d3 0x5de038833682d7 0x9ec0bb81eb03c1 0x55c63841e380e2))))) (q (q (q (q (w 0x217402b40038006 0xe1d485170006 0x140c129840f0905 0x22720abc09d01ba) (w 0x183444b41e7836a 0x71406e41eb914e 0x307c59441c5813a 0x932113c2270652)) (q (w 0x89c163872b05ce 0x1ec1b242278d7e 0x1514009406f80de 0x1c04f825a80f7) (w 0xb1a056c0ad0026 0x338c04b4227844e 0x79406640978006 0x1a32137c0690ce2))) (q (q (w 0x502139c27900b2 0x85c2aa873100fa 0x1a03ec49b0dee 0xe9400b41198232) (w 0x3540a540178a2e 0x2ac4003414189ca 0x22ac73288968297 0x9fe04588d6842f)) (q (w 0x85c272807d131e 0x16642c980130006 0x145c1678017012e 0x2754168841a802f) (w 0x2478f80e30596 0x23c41628c4909ba 0x1f2425083f1134a 0x202422c85b90a5e)))) (q (q (q (w 0x21c203ec6f9109e 0x1984004809781c6 0x23744728c49198e 0x2c8c03e85730ade) (w 0x20e43e4851305fe 0x202422c85b9109a 0x285203ec561109e 0x158403e8d370632)) (q (w 0x1f600b86df1b86 0x5dc06e82490835 0x9dc0d5c0710356 0x23ac2b98de91102) (w 0x27d44fb82ff1646 0x4b4427880900fa 0x5c36f884d1072 0x1cc6b0868c80fb))) (q (q (w 0x3940af42498d72 0xc2405781a9034e 0x39677389a4815f 0x2444031838f0365) (w 0x3ccc438827d06b6 0x24330802d1d96 0x14e462488c50f3a 0x211c5068a6308e2)) (q (w 0x20243e488451036 0x11644268839109e 0x24446b88c3e80c7 0x14ec48788290f22) (w 0x22f4019801d1e66 0x18c08789991842 0x370c6f980e50ade 0x2114512881b08b2))))))))) (q (q (q (q (q (q (q (q (w 0x1b7c4268839025a 0x158401f822e80c7 0x4045ba80870236 0x267c4fb88cb0a72) (w 0x211c53184a107e2 0x20e4096884f1012 0x18c00b86df109a 0x1f603e8513002e)) (q (w 0x222c4558b231111 0x370c6f985730a72 0x226445688a708b2 0x5c1f8848300fa) (w 0x2b6a03ec0050b52 0x203a087c39f0322 0xec20afc1050222 0x5d602c807302ea))) (q (q (w 0x5d40a6810f02bd 0x213c3e4856108b2 0x25a0d3c0170dbe 0x14542b088e50cc2) (w 0x14dc2b9884d1072 0x37cc62480091b86 0x1b7c42787c908b2 0xcd457f81ae812f)) (q (w 0x1c0dc80c30916 0xa94039814d0222 0x10842d480970187 0x4b40d3852f0ac2) (w 0x37cc36f884d1072 0x6a600b8dc308b2 0x308400e84070275 0x20e409681a70352)))) (q (q (q (w 0x370c6f9884d0a2a 0x5e421080050dbe 0x9e40fa401d88b2 0x22843308ecb034f) (w 0x22b436f884d1072 0x15cc0d4c88b002e 0x5c00e88ad1b86 0x37cc29780c2803b)) (q (w 0x15cc47585610b52 0x1622061c01713ee 0x112c0708277038a 0x15842b988eb0186) (w 0x5a2061c01713ee 0x26400384a3020a 0x37405f809d0466 0x9dc038804d01b6))) (q (q (w 0x30c2db844b01c2 0x229c36f884f1012 0x3940a2401d803a 0x2262026c01713ee) (w 0x1454031401f803e 0x5c22c8dc31be6 0x1c406d4099800a 0x3844758277017a)) (q (w 0x14e46f981bb0896 0x2644cf88a71196 0x13436f884f1012 0x7603e8013003a) (w 0x15cc4c78b2311b5 0x1b7c42788090b6e 0x2fca03ec0171322 0x15cc46d8b230ea2))))) (q (q (q (q (w 0x5c4c885a90dba 0x5dc05780da8133 0x236c00582ff00e2 0x1e0c04c898f1646) (w 0x1f40708c8d04ee 0x261c2d482430906 0x211451288510f12 0x213c4048ca31316)) (q (w 0x5e400b89910dbe 0x444087800680fb 0x236c1528073029a 0x16dc29785610ae6) (w 0x1b7c42788091be6 0x2b7a04cc0171322 0x15cc46d81c51466 0x9dc00b89910ac2))) (q (q (w 0x28942188044815f 0x3840578985108a 0x130c03e80990896 0x264436f898b130e) (w 0xb4c0b04045802e 0x374048817d0302 0x323413b878300e2 0x21fc0dd88730896)) (q (w 0x3e42c580a31be6 0x202465180451176 0x211c427878714c6 0x262c44b86df10a2) (w 0x744be89871322 0x761678017000a 0x64438986bf0591 0x275412e86d10ca6)))) (q (q (q (w 0xbfc0ba80e3029a 0x27bc1628c490012 0x11642dc89fd0a5e 0x2642787c9002e) (w 0x23c42c281a70225 0x1b7c42688390012 0x15844f783fb0986 0x5c22c85b90a62)) (q (w 0x22b46e186df1b0a 0x1400e8017134a 0x370c2b780968013 0x1f618c80ce808b) (w 0x1cc048c14d04ba 0x15840228097854a 0x370c22c8df30a5e 0x8e42b981a9000a))) (q (q (w 0x370c36f884d1072 0x1fe429f801d0012 0x159441c82390eca 0x370c6f9884d0ade) (w 0xfec22c80090dbe 0x260028179003a 0x1cc4758091114d 0x229c6f9852f054a)) (q (w 0x27dc2b988eb0ac2 0x27c03b4045802e 0x1de22580e104ee 0x16da022c8a7008a) (w 0x2024022809180ee 0x2445386df109e 0x25a004c2cf003a 0x236c2b08df30a5e)))))) (q (q (q (q (q (w 0x1dc00b89910ae6 0x1b7c42788090122 0x7400482cf112e 0x370c2b280628013) (w 0x301a022c005002e 0x18e05080bb1696 0x9dc03880dd01b6 0x27d422580e111d6)) (q (w 0x232c29c8df30376 0x2024022899f114e 0x7402686df109e 0x372022c2cf0012) (w 0x9dc038841100c6 0x15cc22580e111b6 0x225c6f58df3131e 0x264416788bb01f2))) (q (q (w 0xf9c004804512fa 0x262d48017003a 0x19fc4fe8cff04c1 0x532022c017003b) (w 0x1f4401e803f02be 0x22026c9ef0ace 0x7d469b4045808a 0x18e00b839d17b6)) (q (w 0x2203bc39d03e9 0x106c0bb406380c6 0xa6c04e814d0316 0x2465ed888504ee) (w 0x213c40485b70896 0xd6c0e740978dbe 0x53c31e889f0612 0x1d1417f89551526)))) (q (q (q (w 0x14bc04b88671156 0x18c2db85b508b6 0x28944238a0d0012 0x1b7c4278809108a) (w 0x2f6c4d14045808a 0xb3c004804500c7 0x27f2022c00904d6 0x14204bc01717b6)) (q (w 0x213c40485b917b6 0xe8412640998dbe 0x9dc06d8c9b017a 0x2f6c477839d110a) (w 0x1c8a04fc5730ac2 0x22ac44588670e8a 0x16ac01e803f013e 0x350404c844b08b6))) (q (q (w 0x11c44238a63000a 0x15bc36f884f1012 0x2402280970ae6 0xd0201ec4c3008e) (w 0x1d1406d82c304e2 0x21a446782770532 0x2dd4225845b1112 0x213c404803d0b6e)) (q (w 0xb3c02280090dbe 0x19fc053800900c6 0x62402640098012 0x158400b8175029a) (w 0x213c3e4884714c6 0x53403e815e807b 0xf4022c8f102ea 0x213c3e48561000a))))) (q (q (q (q (w 0xf600b88ad0dbe 0x202401e82510089 0x16bc36f884f0f92 0x5c45685610b5a) (w 0x5435c842a807b 0x81c04e824b0592 0x9dc20d83110322 0x57c17f817700e2)) (q (w 0x70c4438277029a 0x5600b89fd0a5e 0x6fc030815f0c55 0x94a022c1f500fa) (w 0xbfc60380a50cae 0x5402288f0809b 0x2a6c00b852f13fa 0x7400b89f708b2))) (q (q (w 0x5600b88ad007a 0x9dc65e820b0299 0xb1c15580b8803b 0x7443d403d819e) (w 0xfc003401d8322 0x3bc08281110236 0xb247528248808b 0xbec5f38ccf003a)) (q (w 0x70c20d8235037e 0x14c429785a90dba 0x1bcc38f863b0a6e 0x16b401e83090e3a) (w 0x106a00ec845144a 0x23ac37a86690902 0x1c7438f86f3003a 0x14dc298803d0612)))) (q (q (q (w 0x5c00485ad19a6 0x7636f8845144a 0x5340ca816300e5 0x7418c803c80c7) (w 0x760048015000a 0x221420d869901a5 0x70c01e8bef0122 0x2403b8bdb11de)) (q (w 0x5d40a6401d803a 0x25e2b085af00ef 0x116c048818f01c1 0x11404b85b10896) (w 0x211c53184c3008e 0x213c40480870f92 0x2400e80150dbe 0x340868336802b))) (q (q (w 0x11645582ff003b 0x1e44c14015802a 0x70c0d0887303a6 0xbec4c785730016) (w 0xc6420d8c8b11b6 0x261c002803d0612 0x1b7c4228a25112e 0x5400480171322)) (q (w 0x21e03881f4802b 0x308200ac2cf0029 0x16b438f89a317b6 0x112c12240918612) (w 0x15cc0e185b110ea 0xc6420d88dd037e 0x2444c803d0122 0x213c4048845144a))))))) (q (q (q (q (q (q (w 0x5c00a89a50dbe 0x7745a54015859e 0x25e16583370123 0x27f44438ca500e2) (w 0x5c46881bd0392 0xd5c6b588708133 0x2f6c25781fb11d6 0x240445788ef0202)) (q (w 0x213441c884714c6 0x2b7c1d0409f8dbe 0x10c2f9831910f6 0x13741c283b100ba) (w 0x350c255811b091e 0x298c03b80ef0a9e 0x1f24422881b108e 0xb6a021c6df109e))) (q (q (w 0x27c02185110afe 0x211c53185a90dba 0x15942b785610dbe 0x2642d685af0ae6) (w 0x5426180470012 0x123c56f822e8087 0x2cac18c807d10e6 0x10c45d88db0392)) (q (w 0x211c53185610ae6 0x2400a80990dbe 0x232c31a88c48087 0x206c028853917b6) (w 0x17636f8845144a 0x12ac095824f1415 0x53406e80ef0062 0x1c41cb803184ee)))) (q (q (q (w 0x28944238a6302de 0x20242d8844b108a 0x3aea03bc6df109e 0x6fc0ff83371696) (w 0xaa40ee80070466 0x326c03e82cb0556 0x116403b844b0632 0x213c404805d0b62)) (q (w 0x5404c80430dbe 0x1c401840778012 0x22ec44b81c910e6 0x1742d8844b00ee) (w 0x28944238a630086 0x1b7c4278809108a 0xc600480150132 0x326c03e86c50695))) (q (q (w 0x7040e38511115e 0x16a436e8031027e 0x25a018c0150012 0x1c44d180438632) (w 0x6f40e488dd10ea 0x2400a8031117a 0x28745ed84388013 0x341c02040098012)) (q (w 0x3a244b0401593fa 0x32c3648bdc8063 0x17612f82868083 0x4a03bc6bf0645) (w 0x1a7435d867701fe 0xde42db40978d4a 0x49c4c6409988b2 0x27e4ee81870bf6))))) (q (q (q (q (w 0x28600985cf01d5 0x8747218e6511ea 0x29624d80c7024a 0x28203cc30500f1) (w 0x87472188f506d6 0x304436680c7024a 0x126c22484e31126 0x4429481988143)) (q (w 0x334046802b0052 0x8a417d823f0322 0x124439087b10592 0xe7438b852f00a2) (w 0x1d2c4d786e70d72 0x138c27680b507d6 0x191c04b4011826e 0x209c11d40299b56))) (q (q (w 0x52425681d9025e 0x1dfc5318a0d03ee 0x19c68887cb0f86 0x23bc2ff8721110a) (w 0x277c4e98c6d01d2 0x12440b988ab12ea 0x19fc12080510a6e 0x77410f408d8e96)) (q (w 0x18f40ef869d0d4a 0xfaa04bc03503aa 0x2d430789a3011a 0x44698813709da) (w 0x200c53183488023 0x16dc1c4838f00ca 0x180c22c80991612 0x1bcc186805480cb)))) (q (q (q (w 0x375c74688b7070e 0x1562b986610382 0x2361ad80671611 0x2663a086c915f9) (w 0x1d0404c8c4b1695 0x4a2053c52f0133 0x5641ec837f00fa 0x304436680a107c6)) (q (w 0x34c422484e31126 0x4438b852f0936 0x2e638b8d36815f 0x9e40388081070d) (w 0x180c02a88ef03ea 0x17441ec845708b2 0x21c07440bd8cc2 0x31b403240878102))) (q (q (w 0x23a032c9d3131e 0x1c40f181e10612 0xa1c100408f84f6 0x1904061ca23017f) (w 0x200440486f3061a 0x15dc4bd8e8d116e 0x23bc047888508be 0x32c0ac86b91936)) (q (w 0x17ec043806509da 0x268c29b80bd13a6 0x22ac4ef866100a2 0x1964fa84c3008e) (w 0x7d419381bf15c5 0x14403285610172 0x65c073819a80cb 0x3240ab809d00de)))))) (q (q (q (q (q (w 0x23e03881770836 0x29c057806507d5 0x28402d40118022 0x1b2429789f718d2) (w 0x19636480ec80b7 0x221c31e819d1bf5 0x275417f87210e22 0x2694072899112d6)) (q (w 0x3204297806513c2 0x1b9c06b85f91d16 0x295c05a805b0d92 0x31a4050801e80b7) (w 0x14bc364805b115a 0x1afc6fb8724803f 0x27f202dc2c70596 0x183c15f409d948a))) (q (q (w 0x1cdc02889af073a 0x166402d40a193fa 0x28418d89fd044e 0x7c04e89fd0e6e) (w 0x1941f5401f8022 0x46008801f138e 0x138466a8b8b0149 0x2bf200fc6d30936)) (q (w 0x16e17f86d30a5e 0x1f40a583e30399 0xc243a9409d8632 0x2c22050c9f3019e) (w 0xf8c17c8355013e 0x5c44008a250142 0x141447681cb0ae6 0x1164047809d1106)))) (q (q (q (w 0xbfc2978001131a 0x270c02d874513e6 0xf8c35f8962811f 0x27617f807d1936) (w 0x15cc4f9863513b9 0x200440d8a2511da 0x23b422c875b02e2 0x23c102809d131a)) (q (w 0x270c02d874513e6 0x84437c802880b7 0x1d1407b839d1b56 0x8cc5a582d08053) (w 0xb2c35f82a903ba 0x14bc047c3191936 0x277404f8054813b 0x27cc22c809d11da))) (q (q (w 0x1744000898d0052 0x270c29d86d30a5e 0x3422014c05b119a 0x1dc03f802b005e) (w 0x7743118b4b041e 0x326c03e82cb0296 0x2772015c6d30632 0x172017c1f11446)) (q (w 0x288c100800b0982 0x28942b986610b96 0x2024506883913ba 0x5c44018801100e) (w 0x1d6c22c802b11da 0x14bc4f9801f131a 0x274402d89c313ce 0xa600888a90052))))) (q (q (q (q (w 0xa4267844701ed 0x27ea014c6d30a5e 0xa6008802901f6 0x9e40d288390ce9) (w 0x9bc1ba81e5100e 0x220c0a5845f0aee 0x1b4417f81e3019e 0x2774330808f11da)) (q (w 0x1efa02dc67113e6 0xc2420d8e8d00f2 0x15202dc98d00b6 0x198402d8459030e) (w 0x23b44ee85730382 0x22a429785d1011e 0x268429c88cd0a6e 0x444e189f30052))) (q (q (w 0xf7c055871280ab 0x5fa02dc6fb02ca 0xc640fa805b064e 0xbfc2b0857311da) (w 0x220c22781aa80bb 0x98a03bc44b08be 0x16403881f7005e 0x2c2444188031002)) (q (w 0x11641ad808d0b6e 0xbe4e889f30eb6 0xc640fa805b023d 0x964061405b85fe) (w 0x200440486f30c82 0x25ec45b83871d1a 0x1e62fd86610b6e 0xbc4c689dd00ee)))) (q (q (q (w 0x27444f980fd13ce 0x17402d88ed0382 0xbfc454852f00aa 0xa44d08539119a) (w 0x5ea017c0111386 0xbc3a284cf05fe 0x268429c88cd0a5e 0xbe00889c30052)) (q (w 0x15629c81931199 0x133c1018369174d 0x233401789fb00aa 0x14bc01489a10a72) (w 0x444fc80111386 0xa633789f88023 0x36cc0a1402f8022 0x46008802f09d2))) (q (q (w 0xb345c580d50429 0x268454a849b1ca6 0x6c2017c13f0986 0x4c02681bf0666) (w 0x2572009cb230372 0x194c02681bf00c2 0x60c12d404d8da2 0x10ec24581af0542)) (q (w 0x13465c88950026 0xbfc3688afd18d2 0x4e75081111646 0x6c44ae86531971) (w 0x3246038a3300c2 0xbfc03181110026 0x14bc0178539119a 0x4e36880111386)))))))) (q (q (q (q (q (q (w 0x4c026c08511d9 0x13bc29789f9005e 0x4e00884c3157e 0x270c29c805b1199) (w 0x134008852f005e 0x4c29789f9005e 0x83400884c3157e 0x14bc0178539119a)) (q (w 0x2f6c4fc89c30022 0x1e2009c02913f2 0x94009402f8ae6 0x23c01540118022) (w 0x283c143838c8027 0x23b46eb85730016 0x20e40198f330026 0x2004403881b144a))) (q (q (w 0x116459a86611bce 0x27c07d898d13f6 0x27cc4f38011003e 0x22a446689dd038e) (w 0xef403480cc8057 0x8cc28881bf03a2 0xaa40ee824d09ae 0x326c165814b0d8a)) (q (w 0x15cc476807d0632 0x4433080c50ac2 0x270c07a81c713e6 0x27ea026c9a11152) (w 0xac026c04d10ba 0x27e44ee88cd1386 0x2c05f8a0e8057 0x1563308dd70ae6)))) (q (q (q (w 0x13745158237036d 0x23b418c8c9b0b36 0x20e40198f3300aa 0x201c404881b144a) (w 0x116459a8de71002 0x23340e389e7131a 0x27ec01d89dd0cc2 0x27c2a2848d01f6)) (q (w 0x1344f980110936 0x23344e188a913ba 0x3b12015c9f90056 0x2c799838f04be) (w 0x27c33082011446 0x15cc22c89e713ba 0x201c4048839144a 0x4c47682d51002))) (q (q (w 0x15644fd8205131a 0x27cc4e180111c02 0x6fc030820e8027 0x28945b2403383ea) (w 0xb546af88010d52 0x3f44f980110ae6 0xee01988ed0382 0x268401d819313f5)) (q (w 0xac4e188a90026 0x24419c401393f2 0xee18c802b8596 0x4c026cbdb13f1) (w 0x43402140138052 0x10e009808511da 0x87202ac10900e5 0x354261813f1ca6))))) (q (q (q (q (w 0x16e09f84c31ca6 0x16c4d0804313f1 0x217a021c013131a 0x9fc021405b889a) (w 0x28cc19d40138026 0x176039814c8087 0x1a2c0ea81f104e5 0x19840548c3f18f6)) (q (w 0x32dc40d87c71072 0x7ec53587df0fca 0xb2a030c45906b6 0x1b9c18c803b03b6) (w 0xba031c6c90e82 0x265c46e81c108b2 0x22644cc899f12fa 0x19842b980c480ef))) (q (q (w 0x238c4e7807d8382 0x236a03fc89f1392 0x18444b898500fa 0x124c0ae851c80c3) (w 0x16cc2298ce10de2 0x205c401887d0ba6 0x1f8c0eb881b0f8e 0x15cc3ef87e514c6)) (q (w 0x31e42e580a906b6 0xd8c46588eb0382 0x18445389db12da 0x18603a807700fe) (w 0x754038806f0d19 0x37ec73d81f110f2 0x1f1c40b8167187e 0x1f9405b8eb31036)))) (q (q (q (w 0x19842e580990fbe 0x23044dc8c7906b6 0x26044ca89bb1382 0x13a42718061113a) (w 0x1d0437385f90bb2 0x18626180470d92 0x37c1c482b30045 0x205c5a88d110ba6)) (q (w 0x1f9c3f287870f8e 0x31e42e580a906b6 0x269446888f11ae6 0x271c4bc89f71322) (w 0x18445689e113aa 0x1b9c2fc8063008e 0x13a426187410bb2 0x18627180750d92))) (q (q (w 0x10e40581bf0085 0x1fa031c99b00ed 0x1c840b5406f99b2 0x11641ad80fd14d6) (w 0x31200ec043003a 0x1f203bc5730382 0x225c4c288db01fa 0x51a00ec043003a)) (q (w 0x7ec2b980e114c6 0x160c475835b0e42 0x1bc00e88a706c6 0x1b9c2fc804300c6) (w 0x138c17f87410bb2 0x21e200ec0610d92 0x1f943e38dfb0e42 0x17644dc835b095e)))))) (q (q (q (w 0x27043a080fd0c06 0x22744c089951376 0x18427484e3003a 0x34445bb8886803b) (w 0x25ac0fd87e50f8e 0xbfc30185d913aa 0x27dc4c889a501fa 0x22b44f089c71482)) (q (w 0x13a42718061003a 0x21c200ec0130022 0x15941ad83571072 0x31453588070ade) (w 0x180c3308459166a 0x10c0e388ce8087 0x116401888ab13be 0x1d44fa898f0022))) (q (q (w 0x18600984e31346 0x3f44ef80870085 0x268c22c80311156 0xcc46d403189c6) (w 0x261407e866100ee 0x138c4d18031112e 0x4c008806113ea 0x1862ec889e8063)) (w 0x18c01d0061 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1117018615965098104),(1,17114497145),(2,548888),(3,9798992004),(4,7933054824775393484853),(5,1720444883153936415),(6,12819038232),(8,118205553811509),(9,136353871233077),(10,1135039061922136094),(11,17114521721),(12,15101239449),(13,16175079614),(14,5152358509530958722291322460241973),(15,626464158731540552630691627061),(16,11953868503918762827785),(17,212523987742980980700956184073507477238047535863595024),(18,2039961),(19,139102516093015),(20,16644841592),(21,140754468454576),(22,113945944480637461352546351),(23,2576145826152975343767179460083743),(24,42207857181806919557639193582793138229),(25,1302685),(26,13134568225872584286281),(27,1135039611543691369),(29,140754468339871),(30,12751970457),(32,139104932782281),(33,21103786600415720059603590175539855380),(34,10537336856),(35,876630),(36,1139528367697166352),(38,16644972664),(39,66527970263092),(40,1135023664799686749),(41,5030641768989042602242183387447429),(42,117108257235081),(43,16913187028),(45,99135754595091017147949124),(46,10268868754),(48,1153058404005871640),(50,17114833145),(52,13490004101),(54,36573732722546268940345376),(56,1450129),(57,10268852361),(59,314470019017608720323377831956),(60,2576145826152975343767180400001056),(61,1139532216055480524),(64,1134990678645547041),(65,2089132),(68,38387896287281850947977286),(69,13490135177),(73,136352260620318),(74,11074052148),(75,484604630943610285830429459272600665006117),(77,2089107),(79,1117009813630230633),(81,12987016787981905403921),(84,31133566511757490439618580),(86,332151815938966568806694159245406914101393),(88,16174882951),(89,479138676269290042515943663331532865798173),(90,16980582641),(96,1409171),(101,16712016073),(103,1556615),(104,11611185204),(111,107598567378292548068614221),(116,1134993977717301281),(118,17114833140),(120,32522202711121584364800029177627485836237991051268),(121,1153061706836664479),(131,1253428),(133,86321663205428),(139,9298059802901660573783),(140,959350843269857414),(142,86321663090740),(144,139102516387892),(145,117107988668468),(150,13577884560991651110985),(152,1548340),(155,16712081624),(156,124826276816636177120157769),(157,262471399174598936929398964252),(158,17114800357),(160,118211795812505),(163,8437739915967185783375001517850649),(165,12751782020),(172,136905573990601),(173,15570616456),(182,16175079476),(186,812155769086987150014643044425),(187,12752224401),(194,17114800369),(198,1105972),(200,1368199),(207,16979959860),(209,1148549861341847756),(214,572023680713678942),(218,123159664861280),(223,1450157),(238,1433767),(243,123159664394264),(244,614071457461099532494769496145),(245,8855337958877063618584),(246,139104932864213),(247,38387859353261306614046793),(249,161631296610310),(252,136905372737752),(253,12544240884268099248148),(254,91269733884038),(256,129359748680723983330164806),(260,684613669652955160),(265,972895731307839678),(267,7933059331125880094744),(268,881488572200653370440024850517),(269,2089095),(272,16980517023),(273,15100739608),(274,7464206541842064429518990009024528),(277,56494339993988603185526910993064755220),(278,972895730435154067),(280,136903694819380),(286,117110606028852),(288,16711024712),(291,534855084482653431669647245448),(294,122060220711091),(299,123153423269975),(306,1148536112680255512),(307,8265042131474853978208),(310,38387859393790403114426397),(314,16108085391),(315,10268844169),(319,14430052505),(322,1080985420899664029),(337,1466420),(343,14362083414),(346,1080947481573662744),(347,139102583201894),(349,103365100077108),(350,138554572218473),(353,16980517054),(362,12987079838376688607257),(363,108203546837467422681391177),(373,99136086636478846428848196),(379,12684861492),(385,1302580),(398,16911859736),(399,138552827387956),(402,136903425425432),(415,1876020),(431,13208765033582005379110),(433,16107044936),(438,1080950232232017972),(439,16979460168),(445,1139547059529613432),(448,9187505487084370067540),(454,945894393560867997995703713862),(462,1974449),(467,712789),(481,38386973855493774584840214),(482,131949516423255),(488,17114833103),(490,16375775284),(492,16711983320),(493,1121528813936902168),(498,15053020595190753755202),(501,16913473632),(508,262471399174598938578800623644),(514,111225344864159681416372293),(525,1564844),(527,16107970672),(535,11946786982),(537,77380439978843247753101464),(545,17114800368),(551,1117003217701371920),(555,138555176984648),(558,8264789925497070559305),(562,136905372794932),(569,9003002018649833971859),(574,99135754586070623149301765),(575,140754200231988),(578,4685981958111276752969),(607,1098981675117879348),(621,16443416628),(642,9150485859658302169097),(644,136901815468084),(651,2089012),(653,139104932864216),(658,16979886132),(679,954848892909838389),(680,1359924),(699,12987079847173117173777),(702,8264825944947502260245),(748,17181909221),(775,16712081637),(795,9445881522748598501550),(817,13208377720165357969481),(823,2072801),(896,2072765),(906,12618009843414641926169),(912,17181155473),(913,140754468200593),(939,262470492295739760873408970758),(944,1842008532686258180),(945,1425580),(950,3252489),(954,633901773896676373164203933905),(955,111225344864159682825822285),(963,3547421),(968,3350823),(973,29319919527918515213860884),(977,17114833134),(981,4685981958111478079561),(984,1458348),(985,3252549),(995,3481929),(996,3514697),(1000,14610298737421724516418),(1012,136905372737689),(1014,3449175),(1016,3514711),(1018,140754200223945),(1028,3514721),(1035,3481957),(1037,3383655),(1038,15237582624166152822878),(1050,279807698323500494243930701892),(1051,12987079838376689066064),(1052,3481969),(1070,2089213),(1078,16711950537),(1094,1148557009912430780),(1115,279807698323500492044639010848),(1151,13208413752811003355174),(1156,1540281106178498585),(1157,140204444410057),(1164,131956697145449),(1177,633901773896676373164203933900),(1185,17114833118),(1199,981902929958609095),(1239,16712081641),(1259,2072825),(1280,12618036870511105556559),(1286,3416421),(1287,13208422760010325221414),(1288,3383639),(1295,9445818460804647592017),(1296,9445881522748330311893),(1297,124826276857169123925016614),(1298,3383679),(1304,17249017952),(1307,977365239832674376),(1314,140204444410069),(1322,16711852233),(1323,17248010360),(1329,3416405),(1333,29319845709414273399390228),(1349,1139531116745236676),(1351,16712114228),(1354,139104663568468),(1360,9445872460014408704024),(1382,140204713124072),(1400,136904768659609),(1405,140204713124056),(1411,9335169515514951745656),(1413,257520848017045989606123896840),(1420,9002970490152766570589),(1434,12987016787981905764384),(1445,16980091054),(1460,16980582632),(1472,1153058409375506585),(1479,117108659953811),(1480,136904768676053),(1482,140754602655889),(1492,134705074340055),(1502,3579051200253008257049),(1503,14093884496544566927454),(1508,12581147876616525348872),(1517,2072817),(1519,2109568691251538281200733216997384),(1521,12987016787981905371153),(1560,77380587498748243787415740),(1561,27649843304),(1562,108202919607636519171989542),(1570,140754602877087),(1586,1360031),(1590,1135032463845400645),(1592,140197934080053),(1597,99136086640987943144554504),(1604,12617908287),(1606,123314603042287727034376258),(1613,1458335),(1632,13134550211474074664996),(1670,633901773084911525537613578372),(1671,12618036865012607426579),(1672,99135754568056224505602065),(1688,136904097587413),(1691,1144052854421200991),(1735,14093884491596093415511),(1740,14093884489946221633567),(1753,16980582616),(1759,140204444647640),(1772,118761685328007),(1780,12986944728737324982289),(1781,36573843403010710727557149),(1792,140204712829085),(1794,14497161369),(1801,272378244514564324466885181462),(1809,12987016787982039638033),(1843,12987016787982039588881),(1852,1144031963700273247),(1871,1121515609998917656),(1874,1360019),(1875,8302007728899733217417),(1892,139104932864215),(1915,117108525703304)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2719864 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0xe3c099805f17bd 0x13a401889c480bf 0x744fe801d0026 0xc65e484ae803b) (w 0x4a031c0651345 0x3a2032c01d00ca 0x233a037c737188a 0x15c415987210046)) (q (w 0x2a4442803501be 0x1e1c40b81470b96 0x298c4ef801500ce 0x7ec01887e70fca) (w 0x25d44e9860906b6 0x116438b87370bb2 0x4c00884c3008e 0x138c00e806300de))) (q (q (w 0x232a00ac0650026 0x27d2011c0230e42 0x18a00ac065002a 0x4c271801501fa) (w 0xd6c0304015803a 0x4c008872d14d6 0xc645588a708b2 0x219c44482ff1729)) (q (w 0x1cb413281c3037a 0x4c01880679156 0x4c39680608063 0x200c5318a0d01e2) (w 0x180c45180110b72 0x22ac45384591142 0x3a7c018810300ce 0x7400984c3002a)))) (q (q (q (w 0x54032898e802b 0x223417e8082802b 0x1f9440b82190c7a 0x2b344dc835b095e) (w 0x15f44dd8995027a 0x271427484e3132a 0x13a400880151302 0x2b200ac01d0026)) (q (w 0x166c2ca828508e6 0x20446780711a62 0x71c07486cd1b66 0xc64109401d9b66) (w 0x274c01788ee8063 0x74023803113fa 0xf646d984c308b2 0x268c4ef8db313ea))) (q (q (w 0x36cc4ef401d9b66 0x27f2017c013002a 0x233a018c0fd0086 0xc407481c70066) (w 0x7401789f512ea 0x4c00a8db30022 0x540098db31156 0x4c00a83d8803b)) (q (w 0x5457d8012805f 0x70402f4031803a 0x272447186630eae 0x7ec3568493092a) (w 0x298c031879b0956 0x4b4400881b1006 0x11642d888071072 0xcc07e89a28067))))) (q (q (q (q (w 0x1bb45d485f90ac2 0x1cdc5228dbf01e6 0x7400a80130022 0x2202017c02f0062) (w 0x344401a82b30046 0x1e1c3e3881700b6 0x7043f387e507f6 0x7ec054835b0346)) (q (w 0x267c5d488eb01fa 0x1cdc5228dbf01e6 0x276c2ff89e312da 0x4401783d9139e) (w 0x760098015003a 0x7600e80311155 0x5600980151b65 0x7ea00ec01d131e))) (q (q (w 0xfaa011c9950afa 0x5600e8013002a 0x5600a80250025 0x7627686cd02b1) (w 0x198464d807711dd 0x22ac4fe89a301fa 0x13b40ac86b913be 0x1044e28041003a)) (q (w 0x743a687f4803b 0xd8c00a80130022 0x544858015074a 0x5600980250026) (w 0x16ca00ec0b513bd 0x205c4018035143e 0x3a469b87e514c6 0x1ae407e8c9b03f6)))) (q (q (q (w 0x2e4437389d31346 0xe743a580b507b6 0x19fc120801d135e 0x4400980150c1e) (w 0x205c04b8cc0803b 0x8c2ff835b0fca 0x13a44dc89bb132a 0x4dc120874b1722)) (q (w 0x744d7867f073a 0x4c00a80110c1e 0x9400a8013030a 0x1eac4ee40118026) (w 0x26cc4fd801393e6 0x270a00ac011131a 0x270a00ac0150052 0x26cc33789dd0f56))) (q (q (w 0x100c41a401d8022 0x8e09d83f9080e 0x80435487f11401 0x962b583910112) (w 0x7a419b80bb1695 0xbe33789c30632 0x8403581d90bad 0x4d470981490726)) (q (w 0x1ecc03c802f11da 0x1f440e380f50eda 0xe9c4f389710046 0x204c3bc80250b96) (w 0x1c433088330eee 0x20744008e671106 0x27e433789c30ad6 0x24a010c0111366)))))) (q (q (q (q (q (w 0xbfc3f681771212 0x14cc6c788cd10c2 0x399c441844f0042 0x27441d2881d1002) (w 0x270c2b5837b0002 0x444d989f90cde 0xdec4ee809f13f6 0x5400888a913f2)) (q (w 0x1c4017401593e6 0x20dc441844f11da 0x20744008be305aa 0x744e1898d0ad6) (w 0x27c00a88a90cde 0x26cc4fc89dd06f6 0x564fd89f30022 0x1f24419840505d5))) (q (q (w 0x7622a88231036 0x1e8c2b0865f116d 0x14bc510863d1286 0xdec70088cd038e) (w 0x19bc4e184590022 0x1c8c4764021931a 0x20042828a110e2a 0x11640108b351616)) (q (w 0x23344e1838b038e 0x380433789dd013e 0x26cc4fc8a5706f6 0x263400a871713e6) (w 0x220a010c8a90022 0x71c45b845f01b2 0x9d4134863d083a 0x23344e185610cbe)))) (q (q (q (w 0x404f89330eea 0x250c3d186371442 0x2a5437b8e010cde 0x27e41d38a5706f6) (w 0xc6c38b89f31366 0x41e88b068003 0x22a4010801513f2 0xe9c4d040018022)) (q (w 0x13400889b30002 0x5651b81548003 0xe9c4fc8a9501d9 0x27ec009898c8043) (w 0x2f6c00889b30042 0xe9c00a401393f2 0x22c1d280111366 0x462009c0130002))) (q (q (w 0x2e3c02e40158212 0x1540aa4021822a 0x270c00c89a08047 0x26cc1d380010026) (w 0x1eac4fe40018022 0x26d44fa845713be 0x26d408b89f48027 0x2012c9fd0022)) (q (w 0xfac012802f93ae 0x42218001005e 0xbe4eb89b4804b 0x268a018c0010022) (w 0xe9c0658a5516d2 0x9601880250002 0x4fc00883a50865 0x4012874b135e))))) (q (q (q (q (w 0x4012867f0482 0x13d430783808067 0x4008813710da 0xc2019c033004a) (w 0xce0198031874e 0x16a43a58b810865 0x440008025135e 0x41d28033064a)) (q (w 0x2bc452a8896806b 0x401289af0066 0xcc0008325006a 0x13d40fc8024806b) (w 0x4008803303ce 0x1fa444c4041806a 0x401a81e70082 0xc40088033004a))) (q (q (w 0x7c41af824c8003 0x326c40e82cb0ac2 0x46330881b0632 0x2284012c2cf0001) (w 0x15dc00582248063 0x289445180111116 0x1eac016889b0cc2 0x213440488390062)) (q (w 0x1b7c22c8845109e 0x7ac453889d115a 0xb600083a5004a 0xb2019c2b713bd) (w 0x268a016c00118e2 0x1aa411540358cde 0x94111802c8083 0x26ec00489aa805b)))) (q (q (q (w 0x244c940438002 0x26da026c001132a 0x400189c70012 0xae20d802a80ab) (w 0x2c44482550165 0xce444582ff1696 0x2024006803b1542 0x2274422884f144a)) (q (w 0x22ac11187450dbe 0xc430288a3000a 0x444d8017115a 0xee0168025073a) (w 0x8d445587450055 0xb4012839d0076 0x4e400d889c8057 0x1b7c422802d001a))) (q (q (w 0x401886050056 0x197c61a401b804a 0xb2c35f81f10e4a 0x22b439c800d058e) (w 0x211440d802d0036 0xc4302802b0dbe 0x1ea00dc0250002 0x19bc4e9402b8aaa)) (q (w 0xc62b98d98805b 0x25f201ac0351329 0xaf201dc97f074e 0x6c1b74037806e) (w 0x30ca02dc0251156 0x22b445082b50022 0x4012889b002e 0x88a02fc05b0cfe))))))) (q (q (q (q (q (q (w 0x257c1234061804a 0x85c00f8a8b0056 0x138424d83731156 0x34067814b00d2) (w 0x6c01288971136 0x226415a8dea801b 0x22742b981bd001a 0x222402f888b00c2)) (q (w 0x9444d8017115a 0x11402d867f0002 0xe9c104400d804a 0x4012800d002f) (w 0x340118150801b 0xd5458c80a28037 0x9dc63d849f10ee 0x1834006805900e6))) (q (q (w 0x540a9401f8002 0x26c00a805c8047 0x401389fd0436 0x13ec00d4025801a) (w 0x26dc42e89b48037 0x2c40114025804a 0x4e44c784fb0116 0x1b7c0d6884513ea)) (q (w 0xdc00c81b50ad6 0x400680270066 0x7c0a64019804a 0x22fc0c889b1002a) (w 0x1b4c0108c6517b6 0x1f24157800d136a 0x181436f884f1012 0x400c89ab12fe)))) (q (q (q (w 0x26c413688be802b 0x21dc5ed82771dee 0x5446f8e791bd2 0xabc36f884f1012) (w 0x9438b897f0c0a 0x400c89b51356 0x56006801b001a 0x5400183a71349)) (q (w 0x18140f740198002 0xd42b581ad06de 0x6402b8033074e 0x12200cc001002a) (w 0x9e4038868b08be 0x26c45a58661066e 0x31945ed831903ba 0xabc4d58003136e))) (q (q (w 0x1b7c426883900ae 0x6e00080150032 0x323200fcbdb1361 0x1bc402581f30f22) (w 0xe345118031044a 0x7c3308e23177e 0x6c46f8e790016 0x206c51288091072)) (q (w 0x1b7c422884f109a 0x26dc006813f000a 0x15c4d589ad0006 0x400a8019055e) (w 0x1814300836e8007 0x644d580570006 0x32001c001002a 0x1ca005c00304fe))))) (q (q (q (q (w 0x56001800d1d4e 0x7f200cc1550019 0x646ec8073045a 0x66001800d1c0a) (w 0x340aa808b0029 0x245ed89c4802b 0x3427284eb09de 0x6e00080030032)) (q (w 0xc2407780410e35 0x140bc803d029a 0x298c0268047027e 0x16043308a25108e) (w 0x44470881d0af2 0x10c02a801b1382 0x2436f88450986 0x13ac00084e509de))) (q (q (w 0x1600680030032 0x1c32a803900a5 0x1ae4361841b0c46 0xb24165815b1d4a) (w 0x13ac4e2801b0dba 0x153c00084ef0012 0x34001801909ca 0x6fc6444005800a)) (q (w 0x283c3b18b4b0e36 0x53400281f103ba 0x1b7c4228a251036 0x15400d89c10cc2) (w 0x13ac26189c50086 0x6427284ef0012 0x16000800d0006 0x1413b845d02e9)))) (q (q (q (w 0x6c4e0881d0ac2 0x154422884f0f92 0x1b7c02180091302 0x6427584e509de) (w 0xc00680010986 0x10c0048266800b 0x34000800b0282 0x600280030986)) (q (w 0xc00084eb0029 0xe2328001801a 0x48a002c0010575 0x454740098002) (w 0x3600084da8017 0x1422008c0010545 0x428b40158002 0x6e00085248033))) (q (q (w 0x154200fc001097d 0x41ea40218002 0x96000816c8047 0x8f2015c0010241) (w 0x423f40318002 0xde000831c806b 0x13a01cc001063d 0x4085403d8002)) (q (w 0x10e00083028083 0xdb2022c00105ed 0x408e40478002 0x12e00081068093) (w 0x342026c0010129 0x419f404f8002 0x156000819e80a7 0x63202cc0010461)))))) (q (q (q (q (q (w 0x4098405b8002 0x12602480068003 0x1a02ec3eb13f1 0x360068031003e) (w 0x3200fc04d0009 0x36008805b0002 0x260038009003d 0x7e00880550f61)) (q (w 0x1a02fc00d1346 0x16c027804d0182 0x260188008800f 0xc6003801b006d) (w 0xf4002867f008d 0x11e022805b000e 0x213c40482d511dd 0x13448c86de809b))) (q (q (w 0x11c028803d0cfe 0xf60298031094a 0x14020c0410091 0x16022805b000e) (w 0x7042b9806d13a5 0xf4002805111de 0x7c0298031094a 0x2712002c05f0086)) (q (w 0x27e400280070036 0x1040114005803e 0x2e002800b00b6 0xa011c4ed00b1) (w 0xc64fa8003935e 0x268c6368bbd119d 0x263c22c803700a6 0xc4011800b001a)))) (q (q (q (w 0x7c00283eb000a 0x22002c005005e 0x2e0ee81911696 0x27e2006c0171151) (w 0x130c5ed80178072 0x7e1d28363000a 0xf0c2978d0d1861 0x71c18488ed026a)) (q (w 0x3c3a282c30442 0xac00489f3119a 0x130c00b8701004e 0x36029804b001a) (w 0x32007c3c513e5 0x12c261801f0a1e 0x2f6c007400d800a 0x3400284c300ae))) (q (q (w 0x54027841a801b 0x340088001058e 0x130c0d680328003 0x2c02a842e801b) (w 0x130c00b800b8022 0x1644c7400f800a 0x277a008c00b0026 0x3c00887ab0016)) (q (w 0x19fc00284c30e2e 0x15ac006400b8002 0xec0658b68801b 0x344d089990f56) (w 0x1426183a700ae 0x2702000c00b0002 0x1412b89c30006 0x343c3b040038002))))) (q (q (q (w 0x1f243f883e508fa 0x15d4411801d007e 0xb5c1c580090af6 0xd427c8981090a) (w 0x19842fd8a310e02 0x270c4dd85cb0006 0x79c4dc8257138a 0x26f44ac80050986)) (q (w 0x2652001c0530002 0x140008003074e 0x2001c0250003 0xb2001c003083e) (w 0x198447f400580a6 0x840f889df0006 0x19bc36f88451036 0x400280030c0e))) (q (q (w 0x17476480288007 0xabc00085a90006 0x2002c0010b52 0xe02004c0030052) (w 0x1740f6851b09fe 0x130c00085a9074e 0x14c0048003000a 0x1c00d89fc8003)) (w 0x190002 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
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
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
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
  intro h20 h28 h44 h58 h59 h62 h64 h75 h80 h81 h91 h96 h115 h123
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2719864 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3758,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1018,(R u37 Z1908 37),Z2652⟩,⟨⟨Z182,Z3914,Z182,Z182⟩,Z1214,Z2057,Z2862⟩,⟨⟨Z478,Z3999,Z478,Z478⟩,Z1544,Z2267,Z3186⟩,⟨⟨Z697,Z4105,Z697,Z697⟩,Z1762,Z2402,Z3446⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3789,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1050 21),Z1958,Z2693⟩,⟨⟨Z289,(R Z3933 u115 115),Z289,Z289⟩,(R Z1256 u27 27),(R u121 Z2102 121),Z2909⟩,⟨⟨Z504,(R Z4026 u20 20),Z504,Z504⟩,(R u96 Z1589 96),(R u101 Z2307 101),Z3247⟩,⟨⟨Z736,Z4121,Z736,Z736⟩,(R Z1814 u115 115),Z2429,Z3560⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3835,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1104 85),(R u101 Z1997 101),Z2766⟩,⟨⟨Z343,Z3952,Z343,Z343⟩,(R Z1338 u92 92),Z2169,(R u121 Z2942 121)⟩,⟨⟨Z566,Z4044,Z566,Z566⟩,(R u96 (R (R Z1658 u80 80) u92 92) 96),Z2356,(R u96 Z3303 96)⟩,⟨⟨Z784,Z4137,Z784,Z784⟩,Z1858,(R Z2484 u80 80),Z3652⟩⟩,⟨⟨⟨Z152,Z3883,Z152,Z152⟩,(R u21 Z1143 21),Z2034,Z2811⟩,⟨⟨(R u1 Z408 1),Z3972,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1496,Z2251,Z3089⟩,⟨⟨(R Z644 u5 5),(R Z4089 u115 115),(R Z644 u5 5),(R Z644 u5 5)⟩,Z1729,Z2382,Z3327⟩,⟨⟨Z923,(R Z4153 u115 115),Z923,Z923⟩,(R u37 Z1882 37),Z2588,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3762,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1025,(R u37 Z1915 37),Z2659⟩,⟨⟨Z186,Z3918,Z186,Z186⟩,Z1218,Z2061,(R Z2883 u64 64)⟩,⟨⟨Z489,Z4006,Z489,Z489⟩,Z1553,Z2271,Z3204⟩,⟨⟨Z707,Z4109,Z707,Z707⟩,Z1771,Z2412,Z3467⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3816,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1062 85),(R u37 Z1969 37),(R Z2698 u115 115)⟩,⟨⟨(R Z295 u69 69),Z3937,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u121 (R u91 Z1274 91) 121),(R (R Z2138 u44 44) u58 58),(R u57 Z2924 57)⟩,⟨⟨Z509,(R Z4030 u20 20),Z509,Z509⟩,(R u91 Z1597 91),(R u101 Z2317 101),(R Z3262 u123 123)⟩,⟨⟨Z749,Z4125,Z749,Z749⟩,Z1824,Z2435,Z3602⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3860,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1108 85),Z2009,Z2791⟩,⟨⟨(R Z349 u69 69),Z3956,(R Z349 u69 69),(R Z349 u69 69)⟩,(R (R (R u91 (R Z1391 u75 75) 91) u92 92) u123 123),(R (R Z2193 u44 44) u59 59),(R u121 Z2973 121)⟩,⟨⟨(R Z587 u44 44),(R Z4048 u62 62),(R Z587 u44 44),(R Z587 u44 44)⟩,(R u37 (R u1 Z1677 1) 37),Z2365,Z3307⟩,⟨⟨Z792,(R Z4141 u115 115),Z792,Z792⟩,Z1865,Z2488,Z3658⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3896,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u85 Z1159 85),Z2045,Z2815⟩,⟨⟨(R u65 Z440 65),Z3976,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1524 u32 32) u62 62),Z2255,(R (R Z3101 u92 92) u123 123)⟩,⟨⟨Z650,Z4093,Z650,Z650⟩,Z1737,Z2387,Z3339⟩,⟨⟨Z929,Z4157,Z929,Z929⟩,(R u101 Z1890 101),Z2592,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3774,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1034,(R u101 Z1935 101),Z2685⟩,⟨⟨Z247,Z3923,Z247,Z247⟩,(R u96 Z1222 96),(R u57 Z2067 57),Z2887⟩,⟨⟨Z496,Z4015,Z496,Z496⟩,(R u96 (R u91 Z1580 91) 96),Z2275,Z3208⟩,⟨⟨(R Z718 u80 80),Z4113,(R Z718 u80 80),(R Z718 u80 80)⟩,Z1782,Z2418,Z3506⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3823,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1073 85),(R u37 Z1974 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z305,Z3941,Z305,Z305⟩,Z1296,Z2156,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z516,Z4036,Z516,Z516⟩,(R u96 Z1636 96),Z2330,(R u96 Z3294 96)⟩,⟨⟨(R (R Z773 u75 75) u80 80),Z4129,(R (R Z773 u75 75) u80 80),(R (R Z773 u75 75) u80 80)⟩,(R Z1843 u44 44),(R (R Z2456 u44 44) u64 64),Z3613⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3864,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1112 85),Z2019,Z2795⟩,⟨⟨Z391,Z3960,Z391,Z391⟩,(R (R u28 (R (R Z1419 u20 20) u27 27) 28) u32 32),Z2198,(R u121 Z2977 121)⟩,⟨⟨(R (R (R Z614 u75 75) u80 80) u92 92),Z4081,(R (R (R Z614 u75 75) u80 80) u92 92),(R (R (R Z614 u75 75) u80 80) u92 92)⟩,(R u101 (R u65 Z1703 65) 101),Z2369,Z3311⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4145,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1869,Z2541,Z3665⟩⟩,⟨⟨⟨Z174,Z3905,Z174,Z174⟩,(R u85 Z1169 85),Z2049,Z2830⟩,⟨⟨Z463,Z3980,Z463,Z463⟩,Z1533,Z2259,(R u57 Z3117 57)⟩,⟨⟨Z660,Z4097,Z660,Z660⟩,Z1752,Z2391,Z3372⟩,⟨⟨Z936,Z4161,Z936,Z936⟩,(R u101 Z1895 101),(R Z2616 u59 59),Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3783,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1039 u92 92),(R u101 Z1939 101),Z2689⟩,⟨⟨Z284,Z3929,Z284,Z284⟩,Z1227,(R u57 Z2080 57),Z2902⟩,⟨⟨Z500,(R Z4022 u20 20),Z500,Z500⟩,(R u96 (R u91 Z1585 91) 96),(R u37 Z2290 37),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z722,(R Z4117 u115 115),Z722,Z722⟩,Z1796,Z2425,Z3525⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3829,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1080 21),(R u101 Z1987 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z333,Z3948,Z333,Z333⟩,Z1334,Z2165,(R u121 Z2934 121)⟩,⟨⟨Z525,Z4040,Z525,Z525⟩,(R u96 (R Z1654 u92 92) 96),Z2342,(R u96 Z3299 96)⟩,⟨⟨Z778,Z4133,Z778,Z778⟩,Z1849,(R (R Z2461 u44 44) u64 64),Z3637⟩⟩,⟨⟨⟨Z141,Z3875,Z141,Z141⟩,(R u21 Z1131 21),Z2028,Z2802⟩,⟨⟨(R Z403 u80 80),Z3968,(R Z403 u80 80),(R Z403 u80 80)⟩,(R u21 Z1467 21),(R (R Z2220 u75 75) u123 123),(R u121 Z2981 121)⟩,⟨⟨Z618,Z4085,Z618,Z618⟩,Z1724,Z2374,Z3321⟩,⟨⟨Z903,(R Z4149 u115 115),Z903,Z903⟩,(R u37 Z1876 37),(R Z2567 u58 58),Z3680⟩⟩,⟨⟨⟨Z178,Z3909,Z178,Z178⟩,Z1182,Z2053,(R Z2854 u115 115)⟩,⟨⟨Z473,Z3990,Z473,Z473⟩,(R u96 Z1539 96),Z2263,(R u121 Z3137 121)⟩,⟨⟨Z671,Z4101,Z671,Z671⟩,Z1756,Z2398,Z3432⟩,⟨⟨(R u91 Z970 91),(R Z4165 u62 62),(R u91 Z970 91),(R u91 Z970 91)⟩,(R u101 (R Z1904 u69 69) 101),Z2647,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3759,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1019,(R u37 Z1910 37),Z2653⟩,⟨⟨Z183,Z3915,Z183,Z183⟩,Z1215,Z2058,Z2865⟩,⟨⟨Z479,Z4001,Z479,Z479⟩,Z1545,Z2268,Z3198⟩,⟨⟨Z702,Z4106,Z702,Z702⟩,Z1763,Z2406,Z3449⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3791,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u21 Z1053 21),(R u37 Z1959 37),(R Z2694 u115 115)⟩,⟨⟨Z290,Z3934,Z290,Z290⟩,(R u121 (R u91 Z1265 91) 121),(R u121 Z2106 121),Z2910⟩,⟨⟨Z505,(R (R Z4027 u20 20) u115 115),Z505,Z505⟩,(R u91 Z1591 91),(R u101 Z2311 101),(R Z3258 u123 123)⟩,⟨⟨Z746,(R Z4122 u62 62),Z746,Z746⟩,(R Z1817 u115 115),Z2430,Z3563⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3854,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1105 85),(R u101 Z1998 101),(R Z2777 u62 62)⟩,⟨⟨Z344,Z3953,Z344,Z344⟩,(R Z1340 u92 92),Z2170,(R u121 Z2943 121)⟩,⟨⟨(R u28 Z568 28),Z4045,(R u28 Z568 28),(R u28 Z568 28)⟩,Z1659,Z2358,Z3304⟩,⟨⟨Z786,Z4138,Z786,Z786⟩,Z1859,(R Z2485 u80 80),Z3653⟩⟩,⟨⟨⟨Z154,Z3884,Z154,Z154⟩,(R u21 Z1144 21),Z2042,Z2812⟩,⟨⟨(R u1 Z414 1),Z3973,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1500,Z2252,Z3092⟩,⟨⟨Z645,(R Z4090 u115 115),Z645,Z645⟩,Z1732,Z2383,Z3328⟩,⟨⟨Z924,Z4154,Z924,Z924⟩,(R u37 Z1885 37),Z2589,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3763,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1027,(R u101 Z1932 101),Z2661⟩,⟨⟨Z187,Z3919,Z187,Z187⟩,(R u96 Z1219 96),Z2062,(R Z2884 u64 64)⟩,⟨⟨Z491,Z4009,Z491,Z491⟩,Z1569,Z2272,Z3205⟩,⟨⟨Z714,Z4110,Z714,Z714⟩,Z1773,Z2413,Z3500⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3817,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1064 85),(R u37 Z1970 37),Z2700⟩,⟨⟨(R Z296 u69 69),(R Z3938 u62 62),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u121 (R u91 Z1277 91) 121),(R (R Z2140 u44 44) u58 58),(R u57 Z2925 57)⟩,⟨⟨Z510,(R Z4031 u20 20),Z510,Z510⟩,(R u91 Z1598 91),(R u101 Z2322 101),(R Z3263 u123 123)⟩,⟨⟨Z764,(R Z4126 u115 115),Z764,Z764⟩,Z1825,Z2437,Z3608⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3861,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1109 85),Z2011,Z2792⟩,⟨⟨(R Z352 u69 69),Z3957,(R Z352 u69 69),(R Z352 u69 69)⟩,(R (R (R u91 (R Z1392 u75 75) 91) u92 92) u123 123),(R (R Z2194 u44 44) u59 59),(R u121 Z2974 121)⟩,⟨⟨Z606,Z4049,Z606,Z606⟩,(R u37 (R u1 Z1678 1) 37),Z2366,(R u96 Z3308 96)⟩,⟨⟨Z795,Z4142,Z795,Z795⟩,Z1866,(R u57 Z2490 57),Z3660⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3897,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u85 Z1166 85),Z2046,Z2823⟩,⟨⟨(R u65 Z441 65),Z3977,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u96 Z1527 96),Z2256,(R (R Z3102 u92 92) u123 123)⟩,⟨⟨Z654,Z4094,Z654,Z654⟩,Z1749,Z2388,Z3341⟩,⟨⟨(R Z930 u81 81),(R Z4158 u62 62),(R Z930 u81 81),(R Z930 u81 81)⟩,(R u101 Z1891 101),Z2593,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3775,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1036 u92 92),(R u101 Z1936 101),Z2686⟩,⟨⟨Z261,Z3926,Z261,Z261⟩,(R u96 Z1223 96),(R u57 Z2070 57),Z2889⟩,⟨⟨Z497,(R Z4017 u20 20),Z497,Z497⟩,(R u96 Z1582 96),Z2276,Z3209⟩,⟨⟨(R Z719 u80 80),Z4114,(R Z719 u80 80),(R Z719 u80 80)⟩,Z1785,Z2420,Z3519⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3826,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),Z1983,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R Z323 u5 5),(R Z3943 u20 20),(R Z323 u5 5),(R Z323 u5 5)⟩,(R u28 Z1299 28),Z2161,(R u121 Z2931 121)⟩,⟨⟨Z517,Z4037,Z517,Z517⟩,(R u96 Z1641 96),Z2333,Z3295⟩,⟨⟨(R Z774 u80 80),Z4130,(R Z774 u80 80),(R Z774 u80 80)⟩,(R Z1844 u44 44),(R Z2457 u44 44),Z3620⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3865,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1128,Z2022,Z2796⟩,⟨⟨(R Z400 u80 80),(R Z3963 u20 20),(R Z400 u80 80),(R Z400 u80 80)⟩,(R u21 Z1455 21),Z2201,(R u121 Z2978 121)⟩,⟨⟨(R (R Z615 u75 75) u92 92),Z4082,(R (R Z615 u75 75) u92 92),(R (R Z615 u75 75) u92 92)⟩,(R u101 (R u65 Z1704 65) 101),Z2371,Z3317⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R Z4146 u62 62),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1870,(R Z2562 u58 58),Z3666⟩⟩,⟨⟨⟨Z175,Z3906,Z175,Z175⟩,(R u85 Z1170 85),Z2050,Z2840⟩,⟨⟨Z469,(R Z3981 u20 20),Z469,Z469⟩,Z1536,Z2260,(R u57 Z3118 57)⟩,⟨⟨(R Z668 u69 69),Z4098,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1753,Z2392,Z3388⟩,⟨⟨(R (R Z957 u20 20) u27 27),Z4162,(R (R Z957 u20 20) u27 27),(R (R Z957 u20 20) u27 27)⟩,(R u101 Z1896 101),(R Z2618 u59 59),Z3724⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3784,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R Z1040 u92 92),(R u101 Z1940 101),Z2690⟩,⟨⟨Z285,Z3930,Z285,Z285⟩,(R u96 Z1228 96),(R u121 Z2093 121),Z2906⟩,⟨⟨Z501,(R Z4023 u20 20),Z501,Z501⟩,(R u96 (R u91 Z1586 91) 96),(R u37 Z2296 37),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R Z723 u80 80),Z4118,(R Z723 u80 80),(R Z723 u80 80)⟩,Z1798,Z2426,Z3546⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3830,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1083 21),(R u101 Z1988 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z334,Z3949,Z334,Z334⟩,(R Z1335 u92 92),Z2166,(R u121 Z2939 121)⟩,⟨⟨Z530,Z4041,Z530,Z530⟩,(R u96 (R (R Z1655 u80 80) u92 92) 96),Z2344,(R u96 Z3300 96)⟩,⟨⟨Z779,(R Z4134 u115 115),Z779,Z779⟩,Z1851,Z2472,Z3644⟩⟩,⟨⟨⟨Z146,Z3880,Z146,Z146⟩,(R u21 Z1133 21),Z2029,Z2803⟩,⟨⟨(R Z404 u80 80),Z3969,(R Z404 u80 80),(R Z404 u80 80)⟩,(R u85 Z1475 85),(R (R Z2221 u75 75) u123 123),(R u121 Z2982 121)⟩,⟨⟨Z621,Z4086,Z621,Z621⟩,Z1726,Z2375,Z3322⟩,⟨⟨Z920,(R Z4150 u115 115),Z920,Z920⟩,(R u37 Z1878 37),Z2579,Z3690⟩⟩,⟨⟨⟨Z179,(R Z3911 u115 115),Z179,Z179⟩,Z1198,Z2054,(R Z2855 u115 115)⟩,⟨⟨Z474,Z3993,Z474,Z474⟩,(R u96 Z1540 96),Z2264,(R u121 Z3138 121)⟩,⟨⟨Z692,Z4102,Z692,Z692⟩,Z1758,Z2399,Z3434⟩,⟨⟨(R u91 Z979 91),Z4166,(R u91 Z979 91),(R u91 Z979 91)⟩,Z1905,Z2648,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3760,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1021,(R u37 Z1911 37),Z2655⟩,⟨⟨Z184,(R Z3916 u62 62),Z184,Z184⟩,(R u96 Z1216 96),Z2059,(R Z2880 u64 64)⟩,⟨⟨Z486,(R Z4003 u115 115),Z486,Z486⟩,Z1546,Z2269,Z3199⟩,⟨⟨Z703,(R Z4107 u115 115),Z703,Z703⟩,Z1765,Z2408,Z3452⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3810,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1960 37),(R Z2695 u115 115)⟩,⟨⟨Z293,Z3935,Z293,Z293⟩,(R u121 Z1268 121),Z2117,Z2911⟩,⟨⟨Z506,(R Z4028 u20 20),Z506,Z506⟩,Z1595,(R u101 Z2313 101),(R Z3259 u123 123)⟩,⟨⟨Z747,Z4123,Z747,Z747⟩,Z1818,Z2432,Z3570⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3858,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1106 85),(R u101 Z1999 101),(R Z2778 u62 62)⟩,⟨⟨Z346,(R Z3954 u115 115),Z346,Z346⟩,(R (R (R u91 Z1389 91) u92 92) u123 123),Z2183,(R u121 Z2944 121)⟩,⟨⟨(R u28 Z573 28),Z4046,(R u28 Z573 28),(R u28 Z573 28)⟩,(R u37 (R u1 Z1666 1) 37),Z2361,(R u96 Z3305 96)⟩,⟨⟨Z788,(R Z4139 u62 62),Z788,Z788⟩,Z1862,(R Z2486 u80 80),Z3654⟩⟩,⟨⟨⟨Z156,Z3885,Z156,Z156⟩,(R u85 Z1156 85),Z2043,Z2813⟩,⟨⟨(R u1 Z417 1),(R Z3974 u115 115),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1506,Z2253,(R Z3099 u123 123)⟩,⟨⟨Z647,Z4091,Z647,Z647⟩,Z1734,Z2385,Z3330⟩,⟨⟨Z925,Z4155,Z925,Z925⟩,(R u37 (R Z1888 u5 5) 37),Z2590,Z3712⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3764,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1028,(R u101 Z1933 101),Z2664⟩,⟨⟨Z189,Z3920,Z189,Z189⟩,Z1220,Z2063,(R Z2885 u64 64)⟩,⟨⟨Z492,Z4011,Z492,Z492⟩,Z1573,Z2273,Z3206⟩,⟨⟨Z715,Z4111,Z715,Z715⟩,Z1774,Z2414,Z3501⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3820,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1066 85),(R u37 Z1971 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R Z298 u69 69),Z3939,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u121 Z1280 121),(R (R Z2141 u44 44) u58 58),(R u57 Z2926 57)⟩,⟨⟨Z511,(R (R Z4032 u20 20) u62 62),Z511,Z511⟩,Z1599,Z2325,Z3291⟩,⟨⟨(R (R Z771 u75 75) u80 80),Z4127,(R (R Z771 u75 75) u80 80),(R (R Z771 u75 75) u80 80)⟩,(R Z1839 u44 44),Z2439,Z3609⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3862,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1110 85),Z2016,Z2793⟩,⟨⟨Z353,Z3958,Z353,Z353⟩,(R (R u91 (R Z1393 u75 75) 91) u123 123),(R (R Z2195 u44 44) u59 59),(R u121 Z2975 121)⟩,⟨⟨(R (R (R Z612 u75 75) u80 80) u92 92),Z4079,(R (R (R Z612 u75 75) u80 80) u92 92),(R (R (R Z612 u75 75) u80 80) u92 92)⟩,(R u101 (R u65 Z1692 65) 101),Z2367,(R u96 Z3309 96)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4143,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1867,Z2511,Z3661⟩⟩,⟨⟨⟨Z172,(R Z3900 u20 20),Z172,Z172⟩,(R u85 Z1167 85),Z2047,Z2824⟩,⟨⟨(R Z455 u75 75),Z3978,(R Z455 u75 75),(R Z455 u75 75)⟩,(R u96 Z1529 96),Z2257,(R (R Z3103 u92 92) u123 123)⟩,⟨⟨Z656,Z4095,Z656,Z656⟩,Z1750,Z2389,Z3353⟩,⟨⟨(R Z932 u81 81),(R Z4159 u62 62),(R Z932 u81 81),(R Z932 u81 81)⟩,(R u101 Z1892 101),Z2600,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3776,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1037 u92 92),(R u101 Z1937 101),Z2687⟩,⟨⟨Z262,Z3927,Z262,Z262⟩,(R u96 Z1225 96),(R u57 Z2074 57),Z2898⟩,⟨⟨Z498,(R Z4020 u20 20),Z498,Z498⟩,(R u96 Z1583 96),(R u37 Z2278 37),Z3210⟩,⟨⟨(R Z720 u80 80),Z4115,(R Z720 u80 80),(R Z720 u80 80)⟩,Z1787,Z2421,Z3521⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3827,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1076,(R u101 Z1985 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z331,Z3944,Z331,Z331⟩,(R u28 Z1302 28),Z2162,(R u121 Z2932 121)⟩,⟨⟨Z519,Z4038,Z519,Z519⟩,(R u96 Z1647 96),Z2336,Z3296⟩,⟨⟨(R (R Z775 u75 75) u80 80),(R Z4131 u62 62),(R (R Z775 u75 75) u80 80),(R (R Z775 u75 75) u80 80)⟩,Z1846,(R (R Z2458 u44 44) u64 64),Z3632⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3866,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1129,Z2023,Z2797⟩,⟨⟨(R Z401 u80 80),Z3964,(R Z401 u80 80),(R Z401 u80 80)⟩,(R u21 Z1458 21),(R Z2217 u123 123),(R u121 Z2979 121)⟩,⟨⟨(R (R (R Z616 u75 75) u80 80) u92 92),Z4083,(R (R (R Z616 u75 75) u80 80) u92 92),(R (R (R Z616 u75 75) u80 80) u92 92)⟩,Z1712,Z2372,Z3318⟩,⟨⟨Z883,Z4147,Z883,Z883⟩,(R u37 Z1873 37),(R Z2563 u58 58),Z3668⟩⟩,⟨⟨⟨Z176,Z3907,Z176,Z176⟩,(R u85 Z1171 85),Z2051,Z2841⟩,⟨⟨Z471,Z3983,Z471,Z471⟩,(R u96 Z1537 96),Z2261,(R Z3129 u62 62)⟩,⟨⟨(R Z669 u69 69),(R Z4099 u62 62),(R Z669 u69 69),(R Z669 u69 69)⟩,Z1754,Z2394,Z3424⟩,⟨⟨(R u91 Z967 91),(R Z4163 u62 62),(R u91 Z967 91),(R u91 Z967 91)⟩,(R u101 Z1898 101),(R Z2619 u59 59),Z3733⟩⟩⟩,⟨⟨⟨⟨Z35,Z3786,Z35,Z35⟩,(R Z1041 u92 92),(R u101 Z1941 101),Z2691⟩,⟨⟨Z287,Z3931,Z287,Z287⟩,Z1231,(R u121 Z2096 121),Z2907⟩,⟨⟨Z502,(R Z4024 u20 20),Z502,Z502⟩,(R u96 Z1587 96),Z2299,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z724,Z4119,Z724,Z724⟩,Z1800,Z2427,Z3551⟩⟩,⟨⟨⟨Z87,Z3831,Z87,Z87⟩,(R u21 Z1086 21),(R u101 Z1995 101),Z2753⟩,⟨⟨Z335,Z3950,Z335,Z335⟩,(R Z1336 u92 92),Z2167,(R u121 Z2940 121)⟩,⟨⟨(R Z533 u27 27),Z4042,(R Z533 u27 27),(R Z533 u27 27)⟩,(R u96 (R Z1656 u80 80) 96),(R Z2353 u62 62),Z3301⟩,⟨⟨Z781,Z4135,Z781,Z781⟩,Z1852,Z2482,Z3645⟩⟩,⟨⟨⟨Z148,Z3881,Z148,Z148⟩,(R u21 Z1140 21),Z2030,Z2804⟩,⟨⟨(R Z405 u80 80),Z3970,(R Z405 u80 80),(R Z405 u80 80)⟩,(R u85 Z1481 85),(R (R Z2222 u75 75) u123 123),Z3052⟩,⟨⟨Z622,Z4087,Z622,Z622⟩,Z1727,Z2377,Z3323⟩,⟨⟨Z921,(R Z4151 u115 115),Z921,Z921⟩,(R u37 Z1879 37),Z2580,Z3696⟩⟩,⟨⟨⟨Z180,Z3912,Z180,Z180⟩,(R (R Z1203 u20 20) u32 32),Z2055,(R Z2858 u115 115)⟩,⟨⟨Z475,Z3995,Z475,Z475⟩,(R u96 Z1541 96),Z2265,(R u121 Z3143 121)⟩,⟨⟨Z693,Z4103,Z693,Z693⟩,Z1760,Z2400,Z3436⟩,⟨⟨(R (R Z985 u81 81) u115 115),(R Z4167 u62 62),(R (R Z985 u81 81) u115 115),(R (R Z985 u81 81) u115 115)⟩,(R u37 Z1906 37),Z2649,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3761,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1022,(R u37 Z1913 37),Z2658⟩,⟨⟨Z185,Z3917,Z185,Z185⟩,(R u96 Z1217 96),Z2060,(R Z2881 u64 64)⟩,⟨⟨Z488,Z4005,Z488,Z488⟩,Z1551,Z2270,Z3200⟩,⟨⟨Z706,Z4108,Z706,Z706⟩,Z1770,Z2409,Z3458⟩⟩,⟨⟨⟨Z61,Z3813,Z61,Z61⟩,(R u85 Z1060 85),(R u37 Z1961 37),(R Z2696 u115 115)⟩,⟨⟨(R Z294 u69 69),Z3936,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u121 Z1271 121),Z2135,(R u57 Z2923 57)⟩,⟨⟨Z508,(R Z4029 u20 20),Z508,Z508⟩,(R u91 Z1596 91),(R u101 Z2316 101),(R Z3260 u123 123)⟩,⟨⟨Z748,Z4124,Z748,Z748⟩,Z1819,Z2434,Z3582⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3859,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1107 85),(R u101 Z2000 101),Z2790⟩,⟨⟨(R Z348 u69 69),Z3955,(R Z348 u69 69),(R Z348 u69 69)⟩,(R (R (R u91 (R Z1390 u75 75) 91) u92 92) u123 123),(R (R Z2191 u44 44) u59 59),(R (R u121 Z2945 121) u123 123)⟩,⟨⟨(R u28 Z582 28),Z4047,(R u28 Z582 28),(R u28 Z582 28)⟩,(R u37 (R u1 Z1672 1) 37),Z2362,(R u96 Z3306 96)⟩,⟨⟨Z790,Z4140,Z790,Z790⟩,Z1864,(R Z2487 u80 80),Z3656⟩⟩,⟨⟨⟨Z159,Z3895,Z159,Z159⟩,(R u85 Z1157 85),Z2044,Z2814⟩,⟨⟨(R u65 Z437 65),Z3975,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1517,Z2254,(R (R Z3100 u92 92) u123 123)⟩,⟨⟨Z648,Z4092,Z648,Z648⟩,Z1735,Z2386,Z3331⟩,⟨⟨Z927,Z4156,Z927,Z927⟩,(R u101 Z1889 101),Z2591,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3773,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1031,(R u101 Z1934 101),Z2684⟩,⟨⟨Z190,(R Z3922 u20 20),Z190,Z190⟩,Z1221,Z2064,Z2886⟩,⟨⟨Z495,(R Z4013 u62 62),Z495,Z495⟩,(R (R Z1574 u27 27) u32 32),Z2274,Z3207⟩,⟨⟨Z717,(R Z4112 u62 62),Z717,Z717⟩,Z1775,Z2417,Z3505⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3822,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1068 85),(R u37 Z1972 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z300,Z3940,Z300,Z300⟩,Z1288,(R (R Z2143 u44 44) u58 58),(R u57 Z2928 57)⟩,⟨⟨Z513,(R Z4033 u20 20),Z513,Z513⟩,(R u96 Z1634 96),Z2329,Z3292⟩,⟨⟨(R (R Z772 u75 75) u80 80),Z4128,(R (R Z772 u75 75) u80 80),(R (R Z772 u75 75) u80 80)⟩,(R Z1842 u44 44),Z2444,Z3611⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3863,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1111 85),Z2017,Z2794⟩,⟨⟨Z386,(R Z3959 u62 62),Z386,Z386⟩,(R u28 Z1410 28),Z2197,(R u121 Z2976 121)⟩,⟨⟨(R (R Z613 u75 75) u80 80),Z4080,(R (R Z613 u75 75) u80 80),(R (R Z613 u75 75) u80 80)⟩,(R u101 (R u65 Z1698 65) 101),Z2368,(R u96 Z3310 96)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4144,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1868,(R (R Z2537 u81 81) u115 115),Z3663⟩⟩,⟨⟨⟨Z173,Z3901,Z173,Z173⟩,(R u85 Z1168 85),Z2048,Z2829⟩,⟨⟨Z459,(R Z3979 u62 62),Z459,Z459⟩,(R u96 Z1530 96),Z2258,Z3105⟩,⟨⟨Z657,Z4096,Z657,Z657⟩,Z1751,Z2390,Z3357⟩,⟨⟨(R Z934 u81 81),Z4160,(R Z934 u81 81),(R Z934 u81 81)⟩,(R u101 Z1894 101),(R Z2615 u59 59),Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3780,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1038,(R u101 Z1938 101),Z2688⟩,⟨⟨(R Z270 u5 5),Z3928,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u96 Z1226 96),(R u57 Z2076 57),Z2901⟩,⟨⟨Z499,(R Z4021 u20 20),Z499,Z499⟩,(R u96 (R u91 Z1584 91) 96),(R u37 Z2284 37),Z3211⟩,⟨⟨(R Z721 u80 80),Z4116,(R Z721 u80 80),(R Z721 u80 80)⟩,Z1788,Z2424,Z3524⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3828,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1077 21),(R u101 Z1986 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z332,Z3947,Z332,Z332⟩,(R Z1313 u58 58),Z2164,(R u121 Z2933 121)⟩,⟨⟨Z521,Z4039,Z521,Z521⟩,(R u96 (R (R Z1653 u80 80) u92 92) 96),Z2340,(R u96 Z3297 96)⟩,⟨⟨(R Z776 u75 75),Z4132,(R Z776 u75 75),(R Z776 u75 75)⟩,Z1848,(R (R Z2460 u44 44) u64 64),Z3635⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3868,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1130 21),Z2025,Z2799⟩,⟨⟨Z402,Z3967,Z402,Z402⟩,(R u21 Z1462 21),(R (R Z2219 u75 75) u123 123),(R u121 Z2980 121)⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z4084,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,Z1723,Z2373,Z3319⟩,⟨⟨Z901,(R Z4148 u115 115),Z901,Z901⟩,(R u37 Z1875 37),(R Z2565 u58 58),Z3670⟩⟩,⟨⟨⟨Z177,Z3908,Z177,Z177⟩,Z1180,Z2052,Z2842⟩,⟨⟨Z472,Z3989,Z472,Z472⟩,(R u96 Z1538 96),Z2262,(R u121 Z3132 121)⟩,⟨⟨(R Z670 u69 69),(R Z4100 u62 62),(R Z670 u69 69),(R Z670 u69 69)⟩,Z1755,Z2395,Z3427⟩,⟨⟨Z968,Z4164,Z968,Z968⟩,(R u101 Z1901 101),(R Z2620 u59 59),Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3787,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1045 21),Z1957,Z2692⟩,⟨⟨Z288,Z3932,Z288,Z288⟩,Z1235,(R u121 Z2100 121),Z2908⟩,⟨⟨Z503,(R Z4025 u20 20),Z503,Z503⟩,(R u96 Z1588 96),(R u101 Z2304 101),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z730,Z4120,Z730,Z730⟩,Z1809,Z2428,Z3555⟩⟩,⟨⟨⟨Z88,Z3833,Z88,Z88⟩,(R u85 Z1103 85),(R u101 Z1996 101),Z2765⟩,⟨⟨Z336,Z3951,Z336,Z336⟩,(R Z1337 u92 92),Z2168,(R u121 Z2941 121)⟩,⟨⟨Z565,(R Z4043 u115 115),Z565,Z565⟩,(R u96 (R (R Z1657 u80 80) u92 92) 96),(R Z2354 u62 62),Z3302⟩,⟨⟨Z782,Z4136,Z782,Z782⟩,Z1854,(R Z2483 u80 80),Z3651⟩⟩,⟨⟨⟨Z150,Z3882,Z150,Z150⟩,(R u21 Z1142 21),Z2031,Z2806⟩,⟨⟨Z406,Z3971,Z406,Z406⟩,(R u85 Z1488 85),Z2250,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z643 u5 5),Z4088,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1728,Z2379,Z3325⟩,⟨⟨Z922,(R (R Z4152 u62 62) u115 115),Z922,Z922⟩,(R u37 Z1880 37),Z2586,Z3707⟩⟩,⟨⟨⟨Z181,Z3913,Z181,Z181⟩,(R u96 Z1213 96),Z2056,Z2859⟩,⟨⟨Z476,Z3997,Z476,Z476⟩,(R u96 Z1542 96),Z2266,(R u121 Z3144 121)⟩,⟨⟨Z694,Z4104,Z694,Z694⟩,Z1761,Z2401,Z3439⟩,⟨Z1016,(R u37 Z1907 37),Z2650,Z3756⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
