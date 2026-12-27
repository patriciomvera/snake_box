import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s1455406 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 869299194305052832) (lf 3408153) (lf 9518817198302440767492)) (node (lf 99516339658901) (lf 62127843385361) (lf 86871082516496) (lf 99516339658901)) (node (lf 123705863938201) (lf 14967070879) (lf 123705863938201) (lf 123705863938201)) (node (lf 11363464596172608667668) (lf 13577312604388730732592) (lf 11363464596172608667668) (lf 11363464596172608667668))) (node (node (lf 13221798021) (lf 55530236715013) (lf 3440961) (lf 13221798021)) (node (lf 10330428900450345598996) (lf 972894631594852500) (lf 98966650126366) (lf 10330428900450345598996)) (node (lf 1384615) (lf 1603338648727093284) (lf 1384615) (lf 1384615)) (node (lf 1548349) (lf 2072827) (lf 1548349) (lf 1548349))) (node (node (lf 110511187435657) (lf 1646665) (lf 3490133) (lf 110511187435657)) (node (lf 8117288054694580748428) (lf 15101272265) (lf 13423149128) (lf 8117288054694580748428)) (node (lf 12684992677) (lf 1908965) (lf 12684992677) (lf 12684992677)) (node (lf 106115557073053) (lf 140754267521246) (lf 106115557073053) (lf 106115557073053))) (node (node (lf 1220629) (lf 15906513101) (lf 3285391) (lf 1220629)) (node (lf 35736342732825) (lf 139103053766869) (lf 125357211287616) (lf 35736342732825)) (node (lf 132504104607919) (lf 68727060930637) (lf 132504104607919) (lf 132504104607919)) (node (lf 12953575583) (lf 17248952513) (lf 12953575583) (lf 12953575583)))) (node (node (node (lf 1204359) (lf 1153027620096835744) (lf 3522841) (lf 1204359)) (node (lf 117110136316053) (lf 14698586323) (lf 117657408552976) (lf 117110136316053)) (node (lf 123705863905425) (lf 1585320401457348640) (lf 123705863905425) (lf 123705863905425)) (node (lf 846776247694688404) (lf 2056419) (lf 846776247694688404) (lf 846776247694688404))) (node (node (lf 11208351879) (lf 125907840311429) (lf 3260741) (lf 11208351879)) (node (lf 118757994471572) (lf 122060287959250) (lf 1376291) (lf 118757994471572)) (node (lf 1044931881915957384) (lf 1062977070778040484) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 68723839311925) (lf 208915598770236) (lf 68723839311925) (lf 68723839311925))) (node (node (lf 95118293082253) (lf 128106595131529) (lf 3318163) (lf 95118293082253)) (node (lf 122608365609119) (lf 6241869851) (lf 15302197348) (lf 122608365609119)) (node (lf 15906349229) (lf 1908937) (lf 15906349229) (lf 15906349229)) (node (lf 139100905971885) (lf 137454927200446) (lf 139100905971885) (lf 139100905971885))) (node (node (lf 46731190542357) (lf 15906480269) (lf 3482023) (lf 46731190542357)) (node (lf 35736342700049) (lf 139103322218653) (lf 15033172035) (lf 35736342700049)) (node (lf 132503030833297) (lf 139104127590573) (lf 132503030833297) (lf 132503030833297)) (node (lf 12953575583) (lf 3227907) (lf 12953575583) (lf 12953575583)))) (node (node (node (lf 872488965) (lf 1614019) (lf 3309867) (lf 872488965)) (node (lf 6641530511650192507012) (lf 186923151433796) (lf 10201096216) (lf 6641530511650192507012)) (node (lf 1351717) (lf 123709890961569) (lf 1351717) (lf 1351717)) (node (lf 1458342) (lf 1859763) (lf 1458342) (lf 1458342))) (node (node (lf 40133852274697) (lf 8412670170696942895236) (lf 3490121) (lf 40133852274697)) (node (lf 17044376608787) (lf 119311441764553) (lf 15033172003) (lf 17044376608787)) (node (lf 1532077) (lf 15637995687) (lf 1532077) (lf 1532077)) (node (lf 106115557187741) (lf 1153060609606910172) (lf 106115557187741) (lf 106115557187741))) (node (node (lf 97316510998665) (lf 1794253) (lf 3473761) (lf 97316510998665)) (node (lf 1318945) (lf 68725987057755) (lf 16912810108) (lf 1318945)) (node (lf 16040452263) (lf 16175145161) (lf 16040452263) (lf 16040452263)) (node (lf 9298023808194401697964) (lf 2105585) (lf 9298023808194401697964) (lf 9298023808194401697964))) (node (node (lf 46732801122309) (lf 16040845519) (lf 3391869) (lf 46732801122309)) (node (lf 88521357631641) (lf 9298167940976811344076) (lf 16912449603) (lf 88521357631641)) (node (lf 1532083) (lf 1957999) (lf 1532083) (lf 1532083)) (node (lf 1564847) (lf 3350935) (lf 1564847) (lf 1564847)))) (node (node (node (lf 13221568645) (lf 1613893) (lf 3506485) (lf 13221568645)) (node (lf 47830433718279) (lf 117112149942421) (lf 98966515908636) (lf 47830433718279)) (node (lf 125905692598437) (lf 1876195) (lf 125905692598437) (lf 125905692598437)) (node (lf 12819341499) (lf 2097384) (lf 12819341499) (lf 12819341499))) (node (node (lf 84122371432581) (lf 14430052551) (lf 3342667) (lf 84122371432581)) (node (lf 981886983818403986) (lf 14564384921) (lf 12080971828) (lf 981886983818403986)) (node (lf 11879686309) (lf 130857454813350) (lf 11879686309) (lf 11879686309)) (node (lf 139100906021021) (lf 17249034431) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 7674638256168252850312) (lf 6241755205) (lf 3391845) (lf 7674638256168252850312)) (node (lf 35736342749209) (lf 68725987057741) (lf 125356405981236) (lf 35736342749209)) (node (lf 62126769446959) (lf 1925347) (lf 62126769446959) (lf 62126769446959)) (node (lf 12953575611) (lf 17249050865) (lf 12953575611) (lf 12953575611))) (node (node (lf 99516339626131) (lf 62128917192783) (lf 3506557) (lf 99516339626131)) (node (lf 106113677910169) (lf 53332690001999) (lf 15772418144) (lf 106113677910169)) (node (lf 31339638464533) (lf 1958063) (lf 31339638464533) (lf 31339638464533)) (node (lf 11806208975238779568160) (lf 3547567) (lf 11806208975238779568160) (lf 11806208975238779568160))))) (node (node (node (node (lf 1106053) (lf 1153027620231151792) (lf 3424537) (lf 1106053)) (node (lf 117108525703317) (lf 62128917192721) (lf 11275468816) (lf 117108525703317)) (node (lf 123705863938193) (lf 14967038159) (lf 123705863938193) (lf 123705863938193)) (node (lf 103366241173668) (lf 132507192107241) (lf 103366241173668) (lf 103366241173668))) (node (node (lf 1105927) (lf 97926681079912863791333380) (lf 3506497) (lf 1105927)) (node (lf 10330428900450345598984) (lf 990910679573102740) (lf 105563719991326) (lf 10330428900450345598984)) (node (lf 1433767) (lf 13134568226422339960868) (lf 1433767) (lf 1433767)) (node (lf 68723570860085) (lf 2056379) (lf 68723570860085) (lf 68723570860085))) (node (node (lf 110512261243017) (lf 12101532530700077023300) (lf 3359063) (lf 110512261243017)) (node (lf 8117414157133615939732) (lf 15101272217) (lf 14228455508) (lf 8117414157133615939732)) (node (lf 11611185293) (lf 1974505) (lf 11611185293) (lf 11611185293)) (node (lf 139101174472877) (lf 140754267521214) (lf 139101174472877) (lf 139101174472877))) (node (node (lf 29138736029715) (lf 14832738501) (lf 3408241) (lf 29138736029715)) (node (lf 53328528777241) (lf 139103053766813) (lf 131954281152576) (lf 53328528777241)) (node (lf 132503030849681) (lf 132507057823917) (lf 132503030849681) (lf 132503030849681)) (node (lf 1581247) (lf 17248821441) (lf 1581247) (lf 1581247)))) (node (node (node (lf 1597575) (lf 1597507) (lf 3440925) (lf 1597575)) (node (lf 99516339626117) (lf 14295916691) (lf 131951059927056) (lf 99516339626117)) (node (lf 123708011454609) (lf 12986944728738600452128) (lf 123708011454609) (lf 123708011454609)) (node (lf 103366241058964) (lf 2056403) (lf 103366241058964) (lf 103366241058964))) (node (node (lf 13356032135) (lf 125908377182341) (lf 3408201) (lf 13356032135)) (node (lf 118757524668552) (lf 118761685926086) (lf 12080021539) (lf 118757524668552)) (node (lf 1044931881915941000) (lf 1044961022799544484) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 68723839311901) (lf 208915598639164) (lf 68723839311901) (lf 68723839311901))) (node (node (lf 113810124972175) (lf 8560262142083443753096) (lf 3375457) (lf 113810124972175)) (node (lf 999887088878043278) (lf 14967087323) (lf 1376363) (lf 999887088878043278)) (node (lf 11879702695) (lf 1908905) (lf 11879702695) (lf 11879702695)) (node (lf 139100905971869) (lf 2105597) (lf 139100905971869) (lf 139100905971869))) (node (node (lf 29138736029701) (lf 14027448519) (lf 3539313) (lf 29138736029701)) (node (lf 53328528744465) (lf 139103053717709) (lf 15301640259) (lf 53328528744465)) (node (lf 8855301943827497320616) (lf 130307497500845) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1564859) (lf 3252619) (lf 1564859) (lf 1564859)))) (node (node (node (lf 4630618117) (lf 1630403) (lf 3326251) (lf 4630618117)) (node (lf 7822122132367603810436) (lf 186923151433748) (lf 109961363914776) (lf 7822122132367603810436)) (node (lf 55528894341157) (lf 141302345474209) (lf 55528894341157) (lf 55528894341157)) (node (lf 1556646) (lf 1728691) (lf 1556646) (lf 1556646))) (node (node (lf 84122371432583) (lf 1630279) (lf 3162443) (lf 84122371432583)) (node (lf 32437673631771) (lf 14564384981) (lf 15301640227) (lf 32437673631771)) (node (lf 1532079) (lf 15235342503) (lf 1532079) (lf 1532079)) (node (lf 139101174472891) (lf 1153060609606910140) (lf 139101174472891) (lf 139101174472891))) (node (node (lf 7674566190327676371080) (lf 1794255) (lf 3490145) (lf 7674566190327676371080)) (node (lf 18144022470681) (lf 53332555767885) (lf 105565196386356) (lf 18144022470681)) (node (lf 16040583343) (lf 15638012073) (lf 16040583343) (lf 16040583343)) (node (lf 9298023808194401632412) (lf 2105569) (lf 9298023808194401632412) (lf 9298023808194401632412))) (node (node (lf 86321931657363) (lf 16040714383) (lf 3416479) (lf 86321931657363)) (node (lf 106113677910173) (lf 8265136760400524181660) (lf 117661166649416) (lf 106113677910173)) (node (lf 1466515) (lf 1974511) (lf 1466515) (lf 1466515)) (node (lf 1564831) (lf 3416479) (lf 1564831) (lf 1564831)))) (node (node (node (lf 11074117765) (lf 55530505183301) (lf 3522869) (lf 11074117765)) (node (lf 1253401) (lf 121510599237781) (lf 109961632350236) (lf 1253401)) (node (lf 125906229502117) (lf 1876069) (lf 125906229502117) (lf 125906229502117)) (node (lf 12685107355) (lf 2097368) (lf 12685107355) (lf 12685107355))) (node (node (lf 92919001325701) (lf 14430101703) (lf 3391829) (lf 92919001325701)) (node (lf 1286173) (lf 15101272277) (lf 12886278208) (lf 1286173)) (node (lf 12685025453) (lf 127558517047462) (lf 12685025453) (lf 12685025453)) (node (lf 106115557138605) (lf 17248936127) (lf 106115557138605) (lf 106115557138605))) (node (node (lf 7674638256168252833928) (lf 7315496973) (lf 3424613) (lf 7674638256168252833928)) (node (lf 53328528793625) (lf 68725987057693) (lf 131953475846196) (lf 53328528793625)) (node (lf 62126769446957) (lf 2056427) (lf 62126769446957) (lf 62126769446957)) (node (lf 106115691405471) (lf 17249050849) (lf 106115691405471) (lf 106115691405471))) (node (node (lf 117108525670547) (lf 62128917192781) (lf 3539325) (lf 117108525670547)) (node (lf 106113677910161) (lf 53332690001951) (lf 131956697071716) (lf 106113677910161)) (node (lf 1387141674337476644) (lf 1974385) (lf 1387141674337476644) (lf 1387141674337476644)) (node (lf 11806208975238779502624) (lf 3383707) (lf 11806208975238779502624) (lf 11806208975238779502624))))) (node (node (node (node (lf 1204357) (lf 1153027620231151776) (lf 3473689) (lf 1204357)) (node (lf 99516071190661) (lf 8855446076609906966728) (lf 98965710602256) (lf 99516071190661)) (node (lf 123708011454621) (lf 1843297) (lf 123708011454621) (lf 123708011454621)) (node (lf 103366241173652) (lf 132507192107185) (lf 103366241173652) (lf 103366241173652))) (node (node (lf 11208302727) (lf 117111478853765) (lf 3522881) (lf 11208302727)) (node (lf 10330428900450345582600) (lf 1761367) (lf 109961766567966) (lf 10330428900450345582600)) (node (lf 1368199) (lf 128108474179749) (lf 1368199) (lf 1368199)) (node (lf 35738221977645) (lf 2072701) (lf 35738221977645) (lf 35738221977645))) (node (node (lf 1155085) (lf 12101532530700077023240) (lf 3178845) (lf 1155085)) (node (lf 8117414157133615890572) (lf 14564270233) (lf 14362673238) (lf 8117414157133615890572)) (node (lf 15906218149) (lf 16175145161) (lf 15906218149) (lf 15906218149)) (node (lf 139101174472861) (lf 140754267390142) (lf 139101174472861) (lf 139101174472861))) (node (node (lf 46732801122323) (lf 15906480325) (lf 3441009) (lf 46732801122323)) (node (lf 53328528777233) (lf 139103322218709) (lf 13422362691) (lf 53328528777233)) (node (lf 106114751766673) (lf 139104396091565) (lf 106114751766673) (lf 106114751766673)) (node (lf 106115691307167) (lf 3162371) (lf 106115691307167) (lf 106115691307167)))) (node (node (node (lf 1597587) (lf 565315) (lf 3522845) (lf 1597587)) (node (lf 117110136348821) (lf 14430134419) (lf 10200834072) (lf 117110136348821)) (node (lf 8265006124671624773776) (lf 1585320401457250336) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 12752142502) (lf 2056371) (lf 12752142502) (lf 12752142502))) (node (node (lf 40133852209159) (lf 7822338331541218279556) (lf 3424585) (lf 40133852209159)) (node (lf 118757994471560) (lf 122060287959238) (lf 12885426211) (lf 118757994471560)) (node (lf 10994736881380318609442) (lf 1062977070777794724) (lf 10994736881380318609442) (lf 10994736881380318609442)) (node (lf 68723570810909) (lf 1711436585126035516) (lf 68723570810909) (lf 68723570810909))) (node (node (lf 927837190414786694) (lf 12175328519692063703106) (lf 3408225) (lf 927837190414786694)) (node (lf 999903581619609754) (lf 1810525) (lf 1925288) (lf 999903581619609754)) (node (lf 12819243183) (lf 16175145189) (lf 12819243183) (lf 12819243183)) (node (lf 139100905906333) (lf 17249050849) (lf 139100905906333) (lf 139100905906333))) (node (node (lf 46732801155093) (lf 14966972615) (lf 3449251) (lf 46732801155093)) (node (lf 53330676293657) (lf 139103053717661) (lf 1925187) (lf 53330676293657)) (node (lf 1482931) (lf 8855504637150434525356) (lf 1482931) (lf 1482931)) (node (lf 12819325087) (lf 3293443) (lf 12819325087) (lf 12819325087)))) (node (node (node (lf 4630814725) (lf 1728707) (lf 3391797) (lf 4630814725)) (node (lf 47830433718291) (lf 186922681532436) (lf 86871887822876) (lf 47830433718291)) (node (lf 55528894275589) (lf 9445746397716005191840) (lf 55528894275589) (lf 55528894275589)) (node (lf 12752142502) (lf 137454121795762) (lf 12752142502) (lf 12752142502))) (node (node (lf 92919001325703) (lf 47834058006599) (lf 3244363) (lf 92919001325703)) (node (lf 50029859676187) (lf 15101272279) (lf 16107044899) (lf 50029859676187)) (node (lf 128655344124076) (lf 16040648871) (lf 128655344124076) (lf 128655344124076)) (node (lf 103916399665309) (lf 1153060609606779068) (lf 103916399665309) (lf 103916399665309))) (node (node (lf 7674638247921714299016) (lf 1925327) (lf 3514795) (lf 7674638247921714299016)) (node (lf 53328528793629) (lf 68725987057749) (lf 116560312827956) (lf 53328528793629)) (node (lf 16040452239) (lf 1941739) (lf 16040452239) (lf 16040452239)) (node (lf 1564735) (lf 2105537) (lf 1564735) (lf 1564735))) (node (node (lf 99516071190675) (lf 1712209) (lf 3441021) (lf 99516071190675)) (node (lf 123705863954589) (lf 1826911) (lf 131954818023496) (lf 123705863954589)) (node (lf 1482805) (lf 16175194287) (lf 1482805) (lf 1482805)) (node (lf 12819226783) (lf 3449251) (lf 12819226783) (lf 12819226783)))) (node (node (node (lf 11074183301) (lf 55531042054213) (lf 3375425) (lf 11074183301)) (node (lf 13745439023113) (lf 990910679573217476) (lf 125354795368476) (lf 13745439023113)) (node (lf 125906229436549) (lf 1603340847951945796) (lf 125906229436549) (lf 125906229436549)) (node (lf 16845873339) (lf 1900760) (lf 16845873339) (lf 16845873339))) (node (node (lf 110511187370117) (lf 14430036103) (lf 3424597) (lf 110511187370117)) (node (lf 85837127663781805736280084) (lf 14564368585) (lf 1376323) (lf 85837127663781805736280084)) (node (lf 11879686285) (lf 1908841) (lf 11879686285) (lf 11879686285)) (node (lf 106115557138589) (lf 17248805055) (lf 106115557138589) (lf 106115557138589))) (node (node (lf 1234000593027235859) (lf 14027432133) (lf 3457381) (lf 1234000593027235859)) (node (lf 53328528793617) (lf 68725718556701) (lf 109964048269376) (lf 53328528793617)) (node (lf 62126769446929) (lf 1941613) (lf 62126769446929) (lf 62126769446929)) (node (lf 12953575611) (lf 17249050817) (lf 12953575611) (lf 12953575611))) (node (node (lf 117110136283283) (lf 62128917192777) (lf 3383707) (lf 117110136283283)) (node (lf 88521223381137) (lf 15101321423) (lf 88521223381137) (lf 88521223381137)) (node (lf 1387141674337476628) (lf 13577312605488510992464) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 11806208974138999439392) (lf 3391763) (lf 11806208974138999439392) (lf 11806208974138999439392))))) (node (node (node (node (lf 1597573) (lf 1153027620231053472) (lf 3490073) (lf 1597573)) (node (lf 117108257235077) (lf 14430150867) (lf 109960827043856) (lf 117108257235077)) (node (lf 106113677861009) (lf 1585320401457348688) (lf 106113677861009) (lf 106113677861009)) (node (lf 99517749035156) (lf 9445818464106941382832) (lf 99517749035156) (lf 99517749035156))) (node (node (lf 13355786375) (lf 125907571875973) (lf 3547567) (lf 13355786375)) (node (lf 87971199090824) (lf 1540282755446259734) (lf 131951999451166) (lf 87971199090824)) (node (lf 1044928033423917192) (lf 1062977070778040516) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 35738221977629) (lf 208915598770268) (lf 35738221977629) (lf 35738221977629))) (node (node (lf 86321394720901) (lf 12101532530700077006856) (lf 3277149) (lf 86321394720901)) (node (lf 34636696870935) (lf 8265118743802991411352) (lf 15033761888) (lf 34636696870935)) (node (lf 12684992653) (lf 16175145129) (lf 12684992653) (lf 12684992653)) (node (lf 103915996946589) (lf 140753462083774) (lf 103915996946589) (lf 103915996946589))) (node (node (lf 29139004497941) (lf 15906611405) (lf 3457393) (lf 29139004497941)) (node (lf 53330676293661) (lf 123709890928797) (lf 14227767363) (lf 53330676293661)) (node (lf 132504104607917) (lf 139104127590605) (lf 132504104607917) (lf 132504104607917)) (node (lf 12953575599) (lf 3187075) (lf 12953575599) (lf 12953575599)))) (node (node (node (lf 106662426886276) (lf 581699) (lf 3178789) (lf 106662426886276)) (node (lf 117110136283269) (lf 1744981) (lf 11275534360) (lf 117110136283269)) (node (lf 303139) (lf 1585320401323032608) (lf 303139) (lf 303139)) (node (lf 1556658) (lf 1859795) (lf 1556658) (lf 1556658))) (node (node (lf 40133852209157) (lf 8412634141899923931268) (lf 3457353) (lf 40133852209157)) (node (lf 972865490711117960) (lf 122060220809414) (lf 13422362659) (lf 972865490711117960)) (node (lf 1433773) (lf 16040927399) (lf 1433773) (lf 1433773)) (node (lf 106115557187765) (lf 1711436585126035516) (lf 106115557187765) (lf 106115557187765))) (node (node (lf 927837191354310790) (lf 1695949) (lf 3440993) (lf 927837191354310790)) (node (lf 999903581619609742) (lf 53332555817045) (lf 16107503728) (lf 999903581619609742)) (node (lf 12819226791) (lf 15638241449) (lf 12819226791) (lf 12819226791)) (node (lf 7084401006900703232156) (lf 17249050817) (lf 7084401006900703232156) (lf 7084401006900703232156))) (node (node (lf 46732801187861) (lf 13893165199) (lf 3187075) (lf 46732801187861)) (node (lf 53330676293649) (lf 139103053652125) (lf 16107044931) (lf 53330676293649)) (node (lf 12550840499) (lf 9298240007368015970476) (lf 12550840499) (lf 12550840499)) (node (lf 12819226783) (lf 3326211) (lf 12819226783) (lf 12819226783)))) (node (node (node (lf 10000343173) (lf 1859779) (lf 3424565) (lf 10000343173)) (node (lf 47830836387863) (lf 1531274456545656852) (lf 11275567132) (lf 47830836387863)) (node (lf 10773348923200854310916) (lf 9445746396616225063072) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 35737953542169) (lf 17181769944) (lf 35737953542169) (lf 35737953542169))) (node (node (lf 110511187370119) (lf 47833655336967) (lf 3293515) (lf 110511187370119)) (node (lf 87421711769747) (lf 14564384969) (lf 16912449571) (lf 87421711769747)) (node (lf 7315234829) (lf 130857454813382) (lf 7315234829) (lf 7315234829)) (node (lf 139100906021045) (lf 1153060608667254972) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 7674638256168252850316) (lf 1053962173398220994) (lf 3539297) (lf 7674638256168252850316)) (node (lf 18144022437905) (lf 53332555767837) (lf 117659824472116) (lf 18144022437905)) (node (lf 1450033) (lf 1958123) (lf 1450033) (lf 1450033)) (node (lf 35738356146207) (lf 17248952513) (lf 35738356146207) (lf 35738356146207))) (node (node (lf 117108257235091) (lf 53331750412361) (lf 3473789) (lf 117108257235091)) (node (lf 88521357598865) (lf 53332690034775) (lf 131955757547606) (lf 88521357598865)) (node (lf 33538930286629) (lf 1958095) (lf 33538930286629) (lf 33538930286629)) (node (lf 1581121) (lf 3514795) (lf 1581121) (lf 1581121)))) (node (node (node (lf 13221666949) (lf 46734143692805) (lf 3408193) (lf 13221666949)) (node (lf 84626873552489231146975240) (lf 990910679573217428) (lf 11275583518) (lf 84626873552489231146975240)) (node (lf 1026915284316102788) (lf 1603340847951945764) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 16845889723) (lf 17181769944) (lf 16845889723) (lf 16845889723))) (node (node (lf 92919001391241) (lf 7896134315035445444742) (lf 3473749) (lf 92919001391241)) (node (lf 85837127663781805736230924) (lf 14564368537) (lf 1597608) (lf 85837127663781805736230924)) (node (lf 15906250925) (lf 62129454227529) (lf 15906250925) (lf 15906250925)) (node (lf 139101174472885) (lf 16846282943) (lf 139101174472885) (lf 139101174472885))) (node (node (lf 14161191059) (lf 14832771277) (lf 3506533) (lf 14161191059)) (node (lf 53330676293663) (lf 105181121531399715726917660) (lf 117660629778496) (lf 53330676293663)) (node (lf 106114751783057) (lf 68727060930661) (lf 106114751783057) (lf 106114751783057)) (node (lf 12953575599) (lf 17248952545) (lf 12953575599) (lf 12953575599))) (node (node (lf 86321931657349) (lf 53331750363153) (lf 85771570872336) (lf 86321931657349)) (node (lf 106113677893785) (lf 15101321375) (lf 106113677893785) (lf 106113677893785)) (node (lf 1387139475112755220) (lf 13577312605488510992432) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 106115691421873) (lf 3375385) (lf 106115691421873) (lf 106115691421873))))))
set_option maxRecDepth 65536 in
private def p1455406 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13f6201846d089d 0xe9a27fc16d031d 0x4d2280c3f508ea 0x3a0eec1dd03ce) (w 0x116201ec037007a 0xbec153445988e6 0x141623e84428a07 0x1134283c47308e1)) (q (w 0x45a285c3a70a13 0x41f283e7081e 0x1360aa804c822f 0xf020aac3910671) (w 0xe2c14f43e58716 0xe841d843e78762 0x1d4042800e881f 0x5cc0b880b88a1b))) (q (q (w 0x140e04b85028173 0x4d2287c3cb081d 0xed20edc1db03ca 0xed20f2c3a1079e) (w 0x6fc0f245118742 0x112e23e844a8a27 0xc3220bc46d082d 0xfde21183f708a6)) (q (w 0x63a211c1f30325 0x11cc21d447d83e6 0x110a28bc44d0a2b 0x1134187444b8896) (w 0xcea28cc43b07e6 0x1154229451b8242 0x7ee1fb81fa8a3b 0x11321fbc2390555)))) (q (q (q (w 0xe841d9451f88e6 0x148e1e685108a43 0x10da1a9c3530739 0x4b412684110892) (w 0x149603e800e886f 0x104e09683f10825 0x612293c1e3031d 0x4e409a452982da)) (q (w 0x14b623984148a57 0x1104297c4550831 0xb1415c84f28a63 0x1174234843e8a67) (w 0x14de0f581348a6b 0x110229cc519052d 0xf2c1cc444188aa 0x14f61c981908a77))) (q (q (w 0x822096c4110259 0x11d2208c0ff038a 0xeac20bc17d082e 0x150623684748a7f) (w 0xe02292c08f0a49 0x1cc007454388c6 0x1cc01e454580fe 0x130a01ec0ad0152)) (q (w 0xaf41ce45478242 0x123a2a5c3310a93 0x11b4216454d8242 0xf022a8c44f0a9f) (w 0x5141b745538742 0x4aa2aac3270656 0x4ae1b7813f028a 0x6de0db81c90269))))) (q (q (q (q (w 0xee40c7436f830a 0x155e0b983950773 0xeaa2acc4710755 0x1576187855b8a12) (w 0x61a2afc22b0aa9 0x11cc215456182da 0x73409a45638876 0xfc41f741b98372)) (q (w 0xfcc21d829087df 0x159603c800e87e3 0x4d22b3c1710729 0x1bc149456982e2) (w 0x147c20a456b85ae 0x15b6284830e8a3f 0x11d41fa843d0521 0xe622b8c3ab0adf))) (q (q (w 0x145c18445738662 0x147e28f817c8a2f 0xfd421e806d0525 0x9f418743f588ea) (w 0x13640d484e08aeb 0xeac1ae835f064e 0x156c18444d9874e 0x156e1d1813489c3)) (q (w 0x1022218c4550861 0x7040ed440987f2 0x3ce0798209040e 0xa4a0edc21d0521) (w 0xeac2bbc4790882 0x1b416a81a90af3 0xfac1f480008af7 0xb541fa83a687d3)))) (q (q (q (w 0xfd61ae83a687d7 0x14fa2bec1a10755 0x48425c453f8352 0x48c2b4818e8aff) (w 0x160601082308ad3 0x14fa2c1c16d0305 0x14fe25c806d032e 0x160a1fcc3f90835)) (q (w 0x14fc25d441b8236 0xfcc21d82928a7f 0x161e1878585889a 0x161a2c4c27d0485) (w 0x161e07682d504fa 0xe9a280c5010879 0x48426045778aee 0x10d621a824c8b17))) (q (q (w 0x4d20d7c1af0269 0x119a0dac1c7036a 0x1636228846788d2 0x90a2c7c30f0702) (w 0xa522c8c21d067e 0x4842684593843a 0x165e2b983cb0b2b 0x6122ccc4590855)) (q (w 0x5040c2459b803a 0x167e036817e8b3b 0x16a217c469085d 0xc4241405b850a) (w 0x16861b48328850b 0xa542d1c5150801 0x61400e85648b4b 0x15960b681b50b06)))))) (q (q (q (q (q (w 0x74007805f0aad 0x155e0b68583030a 0x13621adc35b0ab5 0x10ec23882910432) (w 0x136622683f308e3 0x2822adc2d50612 0x6122d1c2930b46 0x48c2b245a78afa)) (q (w 0x16a61ea85728acb 0x125c0d080690af1 0x14fc26685650aae 0x15cc16a81210b52) (w 0xccc01582130b2a 0x48425d453f8a9a 0x108423684028af3 0x10861e5853e8807))) (q (q (w 0x15aa29fc3a10785 0xe6228bc2d70a2e 0xaa2210c3310842 0xf7425d4595850e) (w 0xfcc20a817c8b53 0xdbe0b6836e87e7 0x4d40ce81990791 0x5b42b081850282)) (q (w 0x9b409184cd066a 0xcc41ce82b3047e 0x152c109802b0a4a 0x8ac195419d8242) (w 0x149613e855c882b 0x676210819d0a8d 0xea2210c4210a8d 0xacc1ce454b8352)))) (q (q (q (w 0x16ae109823f0abb 0x101e203852f02f9 0x112e153844b0619 0x14be09083d50975) (w 0x127a1dcc38d0771 0x10741fd84430a06 0xf240ea81f303f2 0x6a41dc80ed098a)) (q (w 0x9b419a82330b2e 0x67425c854d0476 0x7b41e441f98a5e 0x7e2119c35b026a) (w 0xf5426941f98242 0x6760ce857e8477 0x7e40ce81970a5d 0x16ac19883990a9a))) (q (q (w 0x152401583310842 0xe720cec3310842 0x67419881f98572 0xfee01c80528773) (w 0xe7220ec2bf0739 0x14642b54421858a 0x37c270444385ae 0x18414944d38352)) (q (w 0x146615484c48a07 0x134a1d3c35f074d 0xb541ea857905f6 0x8642b844d38b2e) (w 0x13cc24480410496 0x9d413e82830a66 0x1564239844d061e 0x13dc26f81a901be))))) (q (q (q (q (w 0xf440ce833109a6 0x92e2cb82d507aa 0x742023c04707f5 0x314060813b0336) (w 0x144053405780ae 0xe8c0f583c880a3 0x30c05b849e8183 0x16401f80c103a2)) (q (w 0x3c02b804900a2 0x5d41d28545008e 0xfc24b404987aa 0x52c09e823280a3) (w 0x1254028805900a6 0x39c068804900a3 0x1660f980ce80af 0x9bc17880570902))) (q (q (w 0x93c129826d04d6 0x84c120823f04aa 0xa3c1d283050056 0x2ba02bc0ef01a2) (w 0xf2021c2c50086 0x10c241403d858a 0x84c23f84870a8a 0x39c068819d0056)) (q (w 0x84c01e404381de 0x6741988420807b 0x3c05b80ca815f 0x9b4135826f008e) (w 0x8fc252849b008f 0x84c02b8043015e 0x67412583350056 0x10e07380d10b2e)))) (q (q (q (w 0x110a023c213008d 0x129c252849504fa 0x133a02bc0f701fa 0x162c029827d007e) (w 0x11b420580bf008a 0x15ac0378443087a 0x12201fc1a905aa 0x9ac136802b0426)) (q (w 0x15c01f805104de 0x9b4135826f05e2 0x8fc12a824f04a6 0xcd40158213015e) (w 0x92c14783a5060a 0x10c2cb819d07a2 0x162c16a8524807f 0x13ea022c5970352))) (q (q (w 0xd7410c821d064e 0x11e421d83af0522 0x114c226845508e6 0x122c27a827f061e) (w 0xb541998331008a 0xfc21085970352 0xcc40ce83d10086 0x9f421084dc807f)) (q (w 0x11c4239844d061e 0x5d40ce83330662 0x10e271859705aa 0x2bc11f826f00b1) (w 0xac109804301a2 0xf5401f824b0946 0x2bc11f403f87a2 0xac109803f04da))))))) (q (q (q (q (q (q (w 0xcc420e8546807f 0xcc40fc803f033a 0x1364187403f833a 0x10e16a828301de) (w 0x121401e8047047d 0x39c07784a10932 0xac10980d101be 0x9b413780ce807b)) (q (w 0xb1402080ac808b 0xac1098045047e 0x10c242404181ee 0x156c17d84a10082) (w 0x107426a81f7007a 0xbec25081f309ae 0xf4426d803d0ab6 0x13542cb833303ee))) (q (q (w 0x135c198819d083a 0xfc11d803f0772 0xfe0dd81ae807b 0x155c060814103a5) (w 0xac10985650ac2 0xe941ea83350666 0x9b412a850d0b2e 0xf41ce82c5047e)) (q (w 0xee4109819d0662 0x131a01ec5730056 0x140414840418242 0x102021c35f043a) (w 0x10601e857307a6 0xa4a022c35f0751 0xda40ee404785ba 0xe840df83b3040a)))) (q (q (q (w 0x8240b281dc8093 0x4e40c14051840a 0x14e09f83b3071a 0xf8c02bc2bb0735) (w 0xd0c1ef839880b3 0xd0418c833a815f 0xa542b18246816f 0xea42a0845a8183)) (q (w 0x166c2c140c38646 0xa3415540cb82da 0x6c40e081348273 0x4f617f83c48277) (w 0x4c40b7811f0305 0x5d601581908263 0xe720cdc3190671 0x6be160819d8692))) (q (q (w 0x4ea0ddc46d08c9 0x746103820903be 0x6320e9c46d08b5 0xd7c06141f9865e) (w 0x11a422e40c3843a 0x2b400b80a88467 0x8fe1a0839c8477 0x92e1ef8343073d)) (q (w 0x6320ddc1bb0859 0x78c0c642538246 0x9ae0a6852a84ab 0x8240c2818b02de) (w 0x9be140824684db 0x642178c3ef0001 0x7c429b4331824a 0xcd608e81868667))))) (q (q (q (q (w 0xf0c1d1c1510319 0x6421dcc3a103e2 0x53e0b684ff029e 0x10921efc59d030d) (w 0xa041c043ef884e 0x102e19984fe87f7 0x6da210c1e309fd 0xe6a1dcc16d0772)) (q (w 0x6cc09a442587c6 0x1bc023442d8386 0x10ee1c683c2808f 0x11f221ec0190541) (w 0xd541d9445382da 0x8140c2826d071a 0x50c08f426d837e 0x9cc026401b8036))) (q (q (w 0x50e108822c809b 0x8c2116c211045d 0xd541b6422f8422 0x9ce10885808463) (w 0x14a111c20d0445 0xd5409540538392 0x30e19f80c28257 0x208bc10f022d)) (q (w 0xff402e400187da 0x726219824c80bb 0x172126c4390499 0x109c206405d88e6) (w 0x72623781c886ab 0x21b6c4610851 0x85400740018892 0x846108800e842b)))) (q (q (q (w 0x3a105c20b001d 0x85c00742138426 0x3e25f800e842f 0x95a006c00d04ad) (w 0x2c12b4007800e 0x95e2b481928017 0xed2024c3cf0091 0xff611883ed8292)) (q (w 0xa7c15182650716 0x63a1f3c2e507ce 0x21c007440d8666 0xd7c1fd442780ee) (w 0xff41d843fb82ba 0xe8414e826507fb 0x9aa214c2e5081e 0x4a4093818d03d6))) (q (q (w 0x4841b9834702aa 0x63628380448253 0x10b40af81e7040d 0x740c141e780a2) (w 0x4d4098c13102de 0x8241028053029a 0x6c062405384da 0x1a414b401b8316)) (q (w 0x53613e8246818b 0x62e16b80690a71 0xf120f5c2b30735 0x6fc02942098742) (w 0x740a2811e80a7 0xed41c68183030a 0x4c40c24183876e 0x57c09a413182de)))))) (q (q (q (q (q (w 0x9ec126416f82ca 0x1614184426d84f2 0x99e13383b484f3 0x8220ddc1bb048d) (w 0xc7c259427b879e 0xd7c18e4297821e 0xc7e10684eb09e2 0xa421a3c27d0b1d)) (q (w 0xf3c2904433841a 0xd961b281dc8873 0x80a224c1f30411 0x9dc122445583c6) (w 0x1176010821088b7 0xac614382b107ed 0x91a027c04f00a9 0xcda02ac30d0aa2))) (q (q (w 0x8e41b982af071e 0x100c0524239868a 0x10142178246855f 0xa84131822c868b) (w 0x32c08f438f853e 0x6842c143f78b06 0x1c11644038222 0xf041c48338885f)) (q (w 0x11861a183d106e6 0xf41e08389066d 0xf441a1846106e6 0xa1c159829e8713) (w 0x11961e5852088c3 0x4d2234c3cb0411 0x586101816702c2 0x29605284fd0619)))) (q (q (q (w 0xfc20b3c23d0555 0x1634185423d85aa 0x72c049446d8702 0x1192049c5610b06) (w 0x7b41e1426784ce 0x5a40b1835b026a 0x5a61dc83f682c7 0xfde04681b50309)) (q (w 0x160a237c14f036d 0xee40b483b3028a 0xe1a0a2c3cb0742 0xf441cb416382c6) (w 0x4c6098816082d3 0x58619b80410671 0xe1e268854b0975 0xe6a1d9c2b90735))) (q (q (w 0xf4c1cd447187b6 0x11fe012800e88e7 0x109a240c2c308e1 0x2a405682ab004e) (w 0xb0c2394485850e 0x10361ef840c890f 0x2040c2814f0369 0x122625c816d099a)) (q (w 0x6ee14081bb07f5 0x64c245c17308fd 0xe6a24ac23b031e 0x574267449987aa) (w 0xbec1cd83d103f6 0x108c25d849f034e 0x754072827f03c6 0xcc26081930906))))) (q (q (q (q (w 0x13140568037004a 0x109c24384c7090a 0xce0548083092e 0x98c120823f0459) (w 0x107201bc2a1053e 0x130405582a10492 0x14241854037806e 0x133c0d682830756)) (q (w 0xf8424b848309a2 0x34407f810707ba 0x64401280aa845b 0x125c16d84d08483) (w 0x92607f83dd045a 0xe4c1458241001d 0xbd42ca4037806e 0x2ac1c9843c8483))) (q (q (w 0x131417d849f08fa 0xdc24384c70482 0xc2e0d4804484c7 0x141c18583cb09a1) (w 0x10f613e830d089a 0x132421e83d1099d 0x896112822b0982 0xf2c268835f070d)) (q (w 0x11342838343099e 0x1302115c4c70612 0xb3411543878692 0x107425d82250546) (w 0x89626380d10736 0x121c112823f0991 0x92413180370066 0xcc24384c70736)))) (q (q (q (w 0xef40c9403784c6 0xae15582a90056 0x31c21b82350895 0x7ec12d813703ae) (w 0x152063c27d08da 0x4b2008c0130022 0x31c000815902b6 0x4405980b50162)) (q (w 0x4940c9400184fa 0x120c0ae81fb03aa 0x9f4000849f01ee 0x8c26584bd0952) (w 0xeac268400181a2 0x2f400084cf07b2 0x11341aa8507017e 0x69c068830908ae))) (q (q (w 0xac2628387067a 0x131c11684bb083a 0x109c0198061090e 0x601b8083092e) (w 0xe6c00081250a79 0x108a000c037084e 0x131417d849f024a 0x109c24384c70482)) (q (w 0xf2c1cd4011806e 0xb6c011c4d10027 0x125c24384c70002 0x600880370106) (w 0x4617a82fb0a31 0x10b410183850871 0x125a015c53f06ea 0x2b2019c0ff008e)))))))) (q (q (q (q (q (q (q (w 0x14540198037892a 0x11e16a8309089a 0xcc14980610151 0x8e4262403385aa) (w 0xbd407c849f05f6 0xa0c26084cf006e 0x1454226830f04fe 0x131c16a80470066)) (q (w 0xce00084c3090e 0x14fa023c2f504f5 0x145c24b4055879e 0xdc263804701fe) (w 0x130c243803309a2 0x41c01b40338002 0x2b411d848a808f 0xbec24f847d0846))) (q (q (w 0xcc02384828163 0x11e05884c48067 0xda058c1ad0755 0x9e2019c03301a2) (w 0x78c019403785ae 0x6a416a84e08067 0x131c06f80010986 0x2ce01984bb090e)) (q (w 0x8a05ac53d0555 0x10429e40238166 0xbec00884c5055a 0x121c263802305ea) (w 0x8ec23f80ac8047 0xaac1c9818f0192 0x10601e82ad0272 0x8ec0568027001d)))) (q (q (q (w 0x64c15481730192 0x10405a853d0322 0xb5c0738278804f 0x1840078073092e) (w 0x8ec05680a9004a 0xd440b44025808e 0x9fc14184c1099e 0x3dc24b84830886)) (q (w 0x108c01280d101e2 0x12ec011849f004e 0x130c24384c70066 0x46c19940018002) (w 0x13340b6840c8047 0x9e0008488804b 0xbec008828d0989 0x1060d583aa8067))) (q (q (w 0xdbc26881ab09c1 0x39c26680750066 0x43401c80aa808f 0x11a039c23b010a) (w 0x11e16b800f029e 0x1cc023816d0661 0x131c24b81f7093e 0x8540ba82ac808f)) (q (w 0xbec0088033098a 0x114c023401185ea 0x121c26180010972 0x108425d4027804e) (w 0x425c80270067 0x84192811e804f 0x9c0448024808f 0xeba000c0010972))))) (q (q (q (q (w 0xf7c08f40258ada 0x114c24f4027830e 0x2039c4c505f6 0xf3c10240ad858a) (w 0x2ce0f181c501fe 0x113418382f50411 0x13fc25c856b0a2a 0xafc26182d707ba)) (q (w 0x4059849703c6 0x131c05684c104fa 0x13fc25c40b3890e 0x113428383ab035a) (w 0x51c01c805a816b 0x2e4100800f04a2 0x95c0c7816502e6 0x3340c980290096))) (q (q (w 0x354241849f019e 0xc3c17a80d101ca 0xb6c0f180b5060e 0x9f41bd84cd0176) (w 0x2cc26880ad0982 0xc9a014c487098e 0x13241a0831907ea 0x141c1488219043a)) (q (w 0xb54183844d0a2a 0x108c0a5813a8097 0x78c24f81d1040a 0x130c02582fb07aa) (w 0x3fc15c82bf098a 0x2cc2688029092e 0x121c26384cd04fa 0xa605684c10002)))) (q (q (q (w 0xf84025c3430731 0x127a014c029099e 0x1440f4848301ba 0x16e06884cd040a) (w 0xd04264821d07e1 0x133a059c44d0732 0x2cc183827d0096 0x130c1d083b5059a)) (q (w 0x424384c7057e 0x118a059c0ad0982 0x13241be821d07e2 0x4d4267836904fa) (w 0xb3419e83710706 0xf041ae81ed03ea 0xf1424f83b50732 0x130c17d83a108ca))) (q (q (w 0x133415c82bf098a 0x121c26380b305ea 0x2ce05684c10002 0xc8205ac0e70885) (w 0xce205cc29502f2 0x2e201ec337007a 0x2ca05cc51508b2 0xbec18640b38796)) (q (w 0x7bc0c740bd81be 0x87419f80b8817f 0x2f422683190992 0x125c0dc80bf093e) (w 0x12ec05984cd016a 0x2b4260827d0052 0x2fe1c88487098e 0x14540ed83190991)))))) (q (q (q (q (q (w 0xb5c073830f089a 0x2fc25c81cb092e 0x9f401484bb0166 0x121c26380ad0982) (w 0x127c0fa83c4817f 0xbd417d83a10796 0xd041bc803c818f 0x13342b584b9036e)) (q (w 0x3361bc83c28193 0x7341d083330796 0x133406484970372 0x2fc24384c70166) (w 0x72c05c84b8817f 0xcfc0ed82d7092e 0x145405f84c9043a 0x131c05684c10166))) (q (q (w 0x7bc12b40b9890e 0xb5c24b81b9039a 0x127c05984cd060e 0x9f405c844d017a) (w 0xa425d80ad0982 0x125a05cc487098e 0x6dc0dc84b9016a 0x133413e80b9018e)) (q (w 0xa425d84c1098e 0x2ce24380ad0166 0x133c05cc3d90095 0xafc26140b38166) (w 0x1312059c0010166 0x2ce00080b30572 0x2fe1e8834d0731 0x3c03f8039014d)))) (q (q (q (w 0x33c09283c9009a 0x3c40c9838d02e6 0x2d424b81f308fa 0x133c13e82fb093e) (w 0xafc26182f50712 0x12ec00082b9098a 0x131c05684c10052 0xc641934039890e)) (q (w 0x13241ae804d8682 0xfc40ed83af0432 0x12e203fc5150a0e 0x131c15c803900e6) (w 0x14a201cc001090e 0x6840d584970102 0xa425d80b309a2 0xd0c1e8839880e7))) (q (q (w 0xc1c13e84cf0103 0xb54039807f089a 0x134400082bf0986 0x131c05684c10166) (w 0x58a039c039090e 0x127c1a1837307a2 0x9f406f8483099e 0xc1c184827504fe)) (q (w 0x12e40d4807f089a 0x130c16a803900e6 0x12ec05984d1057e 0x405684c10052) (w 0x62668487098e 0xfdc014c1f104a5 0xb6c26184970073 0x3b4266830905aa))))) (q (q (q (q (w 0x123c0cb84b902da 0xe8a039c44d0002 0x133401c40a782a6 0x123c0cb84b902da) (w 0xe616d84970002 0x65c25c816d0b4d 0x2ce000848f015b 0x2cc0468041092d)) (q (w 0x424781970972 0xe601c80730a0e 0xb5403985070159 0x424780390986) (w 0xb5403985150a06 0x11ba01cc0390986 0x13440b68185099a 0x123c0cb84b90072))) (q (q (w 0x1f400740418002 0x11bc0654073811e 0x12e401c84d1099a 0x1f6000848f032e) (w 0x3c03c8037092d 0x18403984c300fa 0x65c25c80ed0082 0x2da01bc001091e)) (q (w 0x13340a2407d824a 0x23c2668022811f 0x12e4147809309fe 0x123c01c84d1032e) (w 0xdc00480030002 0xf2c1dc83b48013 0xe426884cd0742 0x424781970972)))) (q (q (q (w 0x8c14d80128047 0x134400484c30082 0x87406240098072 0xe040ab84548047) (w 0x9f4186845108ce 0x16c1a184cf06be 0xde00484bb0732 0x48c1bc843b04a9)) (q (w 0x70409d81dd0073 0xb6c24b84cd006e 0xaf426080090976 0xf541cc839b067a) (w 0x2425d82d50986 0x1061a48398806f 0x24e00484bb07aa 0xd1a056c3d50731))) (q (q (w 0x4ec02d820302ae 0xd0c267835f0072 0x13041ea84cd03c6 0x2425d80ad067a) (w 0x4c201cc0370126 0x2425d81e3099a 0xd7c28540938636 0x24c1d384ce815b)) (q (w 0x38c184844d0a0e 0x42478039092e 0x2b42674093806e 0x15f404940ad87ae) (w 0xc24056844d0a0e 0x123c01c849701c6 0x2425d80370002 0x24c05884b88127))))))) (q (q (q (q (q (q (w 0x38c184844d0a0e 0x123c01b8039092e 0x5bc07940378002 0x127c24184970362) (w 0x36c07580e300b6 0xe6000848f099a 0xf5402dc3410731 0x132400484bb0127)) (q (w 0x5440c94037806e 0x70c21681dd00aa 0x55c1bf40ad899a 0xf3c02a820306e2) (w 0xd7419e84cf03c6 0x1541b2802a80ab 0xb34184845108ce 0xe64056846503ca))) (q (q (w 0x13441e78039099a 0x2600484bb006e 0xae1a083190079 0xde00482f50711) (w 0x51201cc0610b0d 0xe426883b90836 0x133c0b684cd07be 0x13040f584c3006e)) (q (w 0x2417d84c5056e 0x12ec0cb84b90736 0xd6a02ac001091e 0xccc1e383c5014e) (w 0x7cc0fc83c6814f 0xe640538055093e 0x5b400482f5099a 0x123c25d81970972)))) (q (q (q (w 0x114c25c40558002 0x424784bb032e 0x2b615b819c814f 0x61422681a100fd) (w 0x3b416a80390aea 0x134401b84cf02da 0x2b426080550796 0x29c24f82fb098a)) (q (w 0x12ec0cb84b90012 0x11a03fc001091e 0x1cc150818707be 0x130c2ae82b3050e) (w 0x65c25c816d00fe 0x1314000848f0976 0x24053849f05f6 0x130c01c84c080e7))) (q (q (w 0x441ef82b3056e 0x1cc00184ff0666 0x29c24f82fb098a 0x133c02a83cb09a2) (w 0x5b400484cd006e 0x123c25d81970972 0xcbc12a40118002 0xe641e283c7071a)) (q (w 0x2417a81e307aa 0x87406040098022 0x9aa008c3410992 0xea201bc58303b2) (w 0x8cc23c832302ee 0x131a01cc43f0882 0x12a02ac009084a 0x12e00484c707c6))))) (q (q (q (q (w 0x8741af80390529 0x130c16084c100da 0x15402584cf00ae 0x131c1f18399067a) (w 0x123c21084b90012 0xd0426440398002 0x131c1f183990072 0x42c0f340398012)) (q (w 0xc4140801080ab 0x133c19e80550906 0xb0402583990982 0x1b401c84d108e2) (w 0x12e41f180570986 0x424784cd0842 0x106a008c009098e 0x6dc2c14039838e))) (q (q (w 0xc841af811109a2 0x133c19e84cd063a 0x10fc119812f015e 0x5b41ef8061052a) (w 0x132416084c1043a 0x12e41cd83990682 0x131c02b84c3032e 0x123c00884bb0012)) (q (w 0x63c26683330002 0x12ec0cb84b902da 0xf4c000848f0022 0xeba000c009098e) (w 0xb641b085750a12 0xa7400f829e8013 0x12e16a84328023 0x5f202ac53102f9)))) (q (q (q (w 0xc7c277407380de 0x29e1e9839e80ff 0xe5a057c34b0979 0xd3c25e40b18682) (w 0x83410785888167 0x30607a8314816f 0xcfc1218599063d 0x316106820f09d6)) (q (w 0x5f2063c2c506a5 0x169405040c980c2 0x15414a40cf841a 0xa741c583b080ab) (w 0x5ea068c25d04c2 0xec10540d58352 0x5b40c84035806a 0x37608c84bc8077))) (q (q (w 0x48401a81730321 0x4840934035897a 0x3961f781fc81bf 0x3c6276833304ad) (w 0xd8c1b5812b0979 0x3c406e832d0b42 0xd605980350632 0xc74166835d0a1d)) (q (w 0x31428a845903b6 0xcfc05b827d0856 0x12a059c4eb041a 0x4c278831f0a6a) (w 0x31619e839c8027 0x2cc27282c50026 0x2be057841c8027 0x4e01a801309ce)))))) (q (q (q (q (q (w 0x13ba01ac2bf0735 0x13a2009c0130102 0x103a009c013090e 0x64206ec2e5079a) (w 0x2240c340f18242 0x6400f80aa81e7 0x3d609081928157 0x4c055823f045d)) (q (w 0x2e427740f7815e 0x13a402580b709e2 0x10c422080f70586 0x3de27280af09ce) (w 0x6427781290979 0x4c276822f0166 0x2ce27280af09ce 0x13c407cc3cb00b5))) (q (q (w 0x2dc21585150096 0x139c05980bf09de 0x1fa025c4e5015e 0x1204161823f0496) (w 0x3dc22f804b09d2 0x1fe162819c8097 0x2ce062804b8096 0x6405bc0df0979)) (q (w 0xcf4009822f04e6 0x2bc02580b3058a 0x6401080b6818b 0x54c09a4019867a) (w 0x4640c8819302e2 0xca425e84ed0242 0xc6400c814304ca 0xb1427480c50056)))) (q (q (q (w 0x12c19e80b30586 0x61a009c0af0026 0xbc200cc16d011a 0x14fa025c06500e2) (w 0x66409a40658666 0x1c61da83b10292 0x12a2057c10f01a9 0x48425440b38696)) (q (w 0x66a05bc16d0322 0x9940a140c58246 0x37e1e9839881ab 0x3de259835f052d) (w 0x2dc2558197015d 0x41e17483b4815f 0x42e1ea80b30731 0x123419f80c7095d))) (q (q (w 0xfe40e980af01ee 0x114254847b08ea 0x6a404084b50966 0x2cc1cc83cb096e) (w 0x42c25680b70956 0xac1dd80f4815f 0xe6406f84b1015e 0xeca057c4a90166)) (q (w 0xde406240b38796 0x4e0098490816f 0xfea062c25f01a1 0xe8413340c7867e) (w 0x3d61ed839681a3 0x4a07bc3cd0851 0x38c0c54013819e 0x38e19f81ba819f))))) (q (q (q (q (w 0x3d2068c3cb01a1 0xb4c12640f58576 0x4540bf410b859e 0x43e1e68552821b) (w 0x76c14a804b0215 0xd7c012404b815e 0x7a409e402584fa 0x4561e684488217)) (q (w 0xfa208cc0af05e1 0x2bc209411f815e 0x49e15a8470815f 0x90a094c1190499) (w 0x63a095c277046a 0x4cc0e7412d8726 0x69c0394131825e 0x4ce1ea83c280e7))) (q (q (w 0x4de1608349073d 0xd5c01e413987c6 0xf4c27c413d86b2 0x4f61a58399027a) (w 0x13320a1c06d07e5 0xabc0fe413d827a 0xc34168826c828b 0x26408c41478612)) (q (w 0x68c1d44099812a 0x45617f81148233 0x44e0d281130301 0x6a0a5c13d0815) (w 0x8d4111401b838e 0x111422381c906da 0xcca0a7c25905be 0x78c13d4151827a)))) (q (q (q (w 0x43e1bc810e82a7 0x4d20b1c13d03b9 0x4f42af4135827a 0x5a609e81b882cb) (w 0x15520b8c13d0369 0x4f401f4177827a 0x4ee09e813a807f 0x742024c13d0091)) (q (w 0x4f42164179827a 0x1e09e800682f7 0x142029c13d00a5 0x4f40b74051827a) (w 0x2e09e800a82df 0x10ba006c13d0019 0x4f41fb417f827a 0xde09e80368303))) (q (q (w 0x192038c13d00e1 0x58c1024065827a 0x1c006800e827b 0x360d483ae800f) (w 0x144200dc0390035 0x127a01cc3cd02d2 0x12ea0c3c4d1022a 0xeda0c5c4d102a6)) (q (w 0x2c00341418282 0x540d28116800f 0x560ba833a8017 0x40608082c30151) (w 0xf2c08bc34b0731 0x87401880e28323 0x41e1ed810681c7 0x11920cdc3bb0731))))))))) (q (q (q (q (q (q (q (w 0x3520cec0d10462 0x7e1958329003e 0x4a2051c3450145 0xeec0aa40d5846e) (w 0xd2c09080f10326 0xc40ae814481e3 0x36405040e981d2 0x15610e80548243)) (q (w 0x302078c0f1022d 0x8dc02540c185fe 0x167a025c12b0b22 0x65c036817d0016) (w 0x1c616680708017 0x4a61bc81f50a7d 0xe2095c35d081d 0x684291403985d2))) (q (q (w 0x394235414582fa 0x54e17a815281cb 0x172090c0970241 0x8dc0a7800b0592) (w 0xa54153821f043a 0x14b428a850500e6 0x4c2d1840107fe 0x1b404b80d90242)) (q (w 0x5a41da400b832e 0x1760e281068027 0x123a039c05b0939 0x3fc09e40d981e2) (w 0x5ec0b180cc81ff 0x4f61d080cd8386 0x204208813f0339 0x1ca09fc521092e)))) (q (q (q (w 0x4fc1b4831b01fe 0x62a039c13d0a42 0x3440f282f30596 0x2ec06683a5051e) (w 0x3c41d0848100e6 0x9c4104407381b2 0x12ea05dc3a10786 0x60a039c0f100e6)) (q (w 0x14e0df80530622 0x1ce07885a900e5 0x14410381b302dd 0xb1a066c1e101f6) (w 0xa3c1cd83990692 0xf74039809b054a 0xb340a2409b860a 0x100428a852d0526))) (q (q (w 0x1a400080d30142 0x127c04b805d092e 0xf7426383a10216 0xc44024805280bb) (w 0x17425c85130736 0x3c41ee809b098e 0x12607884bb00e6 0x14e113811d0655)) (q (w 0x5a202ec2e30769 0x192039c06506f2 0x734039406586f2 0x10602084c080e7) (w 0x10204dc449093d 0xbbc1d840418796 0x4a40b440d386ce 0x2f4166849f076a))))) (q (q (q (q (w 0x12a06cc3a1060e 0x145413e833f043a 0x12e227854f089a 0xde4003816900b9) (w 0x132401580d306ee 0x12f426580d90096 0x9f405a84970742 0xbec04d402b8092)) (q (w 0xae267802b05ea 0xe601c812f00c9 0x168c234810f00e1 0x61c005809705ea) (w 0x132c00083a501c2 0x131c01c84970742 0x154264400b8092 0x2c24782c30162))) (q (q (w 0x401c8497034e 0x2e01584c70092 0x2c0368481091d 0x1682005c02b098e) (w 0x2a015c3690282 0x2e402084b90796 0x1061bb83e48017 0x15a01bc1ff006d)) (q (w 0xd04047404987b6 0x2e0c8800b0a76 0x6840d38107092d 0x15603484968097) (w 0xc641a0837702c1 0x15602a848e80bb 0x56c034c159015d 0x2be15e839680e3)))) (q (q (q (w 0xf2c057800b0985 0xdf4175812a815f 0x2ec1808371000e 0x127c0f984490786) (w 0x114420484670242 0xe8400584c308ae 0x2f417a809a8163 0x26e1e580b1061a)) (q (w 0x1304267827d067e 0x2e405780ed0992 0x130c07a84c6815f 0x26a057c00b015e) (w 0x133c1a484c104fa 0x120a04dc0ed067a 0x5ac0018017009e 0x3a412780c504d2))) (q (q (w 0xa2c09881490122 0x148c01c804b07fa 0xe8408a80dd01ee 0xf6c17284c107ce) (w 0x131c26783490576 0x26c0fb800b0986 0x123c05c80af0972 0xa242b340178002)) (q (w 0xb8417580068073 0x4d401c80068097 0x12c1d8802b06ce 0xe8405b805d0796) (w 0xc6400584c30682 0x13f40504017802e 0xae17d8097061a 0xc401cc0cd0905)))))) (q (q (q (q (q (w 0x401580a5093e 0xe424f402b82a6 0x9f401580db01d6 0x133c1a484c70982) (w 0xf7405c83990092 0x5c00584c30976 0x741514017891e 0xe841f6840e803b)) (q (w 0x5e0c880168057 0xe610b82130a35 0x4a024c3490a91 0x19c24b401385da) (w 0x91410d80d48097 0x194009404f848e 0x12c1d082ed0056 0x4e00b83cb022e))) (q (q (w 0x2c1e581170985 0x45c25c40138026 0x123a009c0130796 0x4e00983cb022e) (w 0x4a00bc15d0905 0x4e1e58035011e 0x64a015c21d0479 0x9201ac1550336)) (q (w 0x2c262404b85b6 0x3c4261405d8986 0x81401b817880cb 0x126201bc105037a) (w 0x14b408640918566 0x2961e581ea8137 0x2be10a82130555 0xa82058c0f1001d)))) (q (q (q (w 0xaec23940b58566 0x2ee1e980c08173 0x7205ec2d9061d 0x57c09d401d8042) (w 0xbe413b844a8043 0x2d614380b48183 0x2a2062c2bf0151 0xa8a066c29f0626)) (q (w 0x3cc05480470626 0x11e066839307be 0x28a020c3d30081 0x10a051c28101ae) (w 0x11342ba40a985aa 0x84028402b8056 0xb408f402182f2 0x14542c9402d805e))) (q (q (w 0x13fc0cc8528819b 0x67c27f405f80be 0x5b418c805f072a 0xca40a4858280bf) (w 0xc6409181350236 0x62201dc03b00be 0x17e08d83290292 0x474029801f0669)) (q (w 0xc640928014803f 0xe4007401582da 0xc6400f803b002a 0x1054108400f82da) (w 0x84c08e80158656 0xc6419c8337024a 0x2c200fc00f0076 0xcaa00ac015023a))))) (q (q (q (q (w 0xe5408d805f0532 0x4940ca83bf02a2 0xec0b68319002a 0x2c2007c01f001e) (w 0x3a00ac0790116 0xd40ba400f8682 0x107200fc1250682 0xbf402040358692)) (q (w 0xee11a80c08073 0x2ea018c0310145 0x1342020c2e70576 0x1342029c3d3022e) (w 0x10ac137405f81e2 0x93413680bc80f3 0x22e0a382f905ee 0x12a051c23508b5))) (q (q (w 0x12e2025c0e70356 0xd6c2b340bb81e2 0x59c05840bd826a 0x78c19781928183) (w 0xe3409983d50732 0x2c2069c1e30a4e 0x1f206ac02700ea 0xeec0c7401f803e)) (q (w 0xd0418c803d00b6 0x7e00f80b102e6 0x2dc05e81510259 0x1341b583410632) (w 0x3201ec01f0452 0x17c03282d50ade 0x86422e832906ba 0x2ec01e817702ca)))) (q (q (q (w 0x2fc1a08319001e 0x3e400f8003000a 0x1607884ba8007 0x131a001c0930006) (w 0x3c4001834101be 0x6a407680248007 0x26c215814c801f 0xcfc017822100d6)) (q (w 0xe3c03b80ae803f 0x21c05a4025850e 0xc0b380250156 0x9614382bf0092) (w 0xe742478089008d 0x12ea017c0f10736 0x31201ec05707c6 0x31c24181090192))) (q (q (w 0x11ec23b83f908ce 0x123c01a84c1008a 0xbc05d803d0352 0x112017c0f10002) (w 0xea201ac001082e 0x13042c9844108f2 0x1160d48034807b 0x11e0d480f10069)) (q (w 0x1840378101092d 0x194078848f008e 0x30c2494047805e 0x61408881a1090e) (w 0x2ec0b680650ac2 0x1d419880b0809b 0x6bc026848f010a 0x3c402380bb02da))))))) (q (q (q (q (q (w 0x13242128005005e 0xda002c0f10006 0xb0c247402f87c6 0xf2002c0f1000a) (w 0xc2a01bc35f0582 0x6a4000806d082e 0xc40818482807b 0x130404b825d062e)) (q (w 0x4dc19e849f02fe 0xf4c05380410072 0xa2417382bb0002 0xa7c15184c50432) (w 0xb9c022806108c2 0x132401e84c30576 0xa0406685428063 0x55c2608483067e))) (q (q (w 0x4140bc813900a2 0xc40d084bb07c6 0xc07884c906be 0x1e201cc00500da) (w 0x120c0a1821d050a 0xe7c01084c1067a 0xdc1f181050272 0xc400080390976)) (q (w 0x1b400180f10992 0x1642614021800a 0xc01880210976 0x9a010c00501e2) (w 0x64173808d003a 0x5200cc16d0576 0x6a00ac16d0662 0x10c00a814b059a)))) (q (q (q (w 0x130c07184830206 0xbc26484bb0982 0x8405d8019035e 0x5600280f10006) (w 0x11e419184030759 0x8c21f84410466 0x1304261821d05ba 0x13041af833f0172)) (q (w 0xc0d784c9092e 0x6600a800501e2 0x6b403380350991 0x140788003092e) (w 0x1600c80bb002a 0x14c078812700b9 0x49c2624015800a 0x1402980150026))) (q (q (w 0x3c426780f10006 0x560b88184800b 0x133a00cc1df04a5 0x28c027401b81e2) (w 0x6a40c6842a803b 0x18c203809e8043 0x3b4010801d012a 0x7c0d4827d067e)) (q (w 0x22a00ec00f05a2 0x115c08c838100d2 0x1014204850708ce 0x10d2010c0ed0802) (w 0x18c04e802d0076 0x26428f808a8047 0x7c0d480ed0142 0x7f408c8070803f))))) (q (q (q (q (w 0x147420f847b0116 0x3b420c852d07f2 0xddc1e040278352 0xed417180070606) (w 0xf2c1d0807301a2 0x13040258496800f 0x304158807b005b 0xa1c15984610022)) (q (w 0x15d405684c08023 0xb3400684790a3a 0x15ec1af84c30022 0x132425d84d101da) (w 0x5b40148180801b 0x130c16a802a8023 0x130402584970022 0x3b400680bb015a))) (q (q (w 0x3626884c90976 0x132405680a90981 0x4404884c28023 0x125a006c4d1001a) (w 0x87413e8007019e 0x2b426080a50986 0x1342003c4c9001a 0x19426080a90166)) (q (w 0x1c2478025015a 0x6c07880030992 0x32c00c803e800f 0x4c032400d82da) (w 0x3f4062400b8016 0x4c02e40118106 0xafc24c4013898a 0x3bc07280c68033)))) (q (q (q (w 0x125c0088483002e 0x6425d804b0352 0x44c01040118002 0x241688023003e) (w 0x9c00781a9003a 0x9f419f835f01da 0x2406984ba8013 0x1242608011091e)) (q (w 0x131400084bd0996 0x6c003801309a2 0x607880030992 0x13041f5807f091d) (w 0xd7c00084c30152 0xc264801309a2 0x6003801b01e2 0x12c24b802902e1))) (q (q (w 0x32c00684d10976 0xcc406a84c10016 0x26264816d00fe 0x15dc030801500a9) (w 0xb2005c16d05aa 0x2c26180490302 0x23c01484d106be 0x2401984c902da)) (w 0x1c00080bb098a 0x131c00d80f10006 0x4080f1000a 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1455406 : (runProg 5 (evenMask 217) (s1455406,get4 s1455406 0) p1455406).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  intro h20 h44 h58 h59 h64 h75 h81 h91 h92 h115 h122 h124 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1455406 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z1653 u92 92),Z3433,(R (R u1 Z18 1) u5 5)⟩,⟨Z497,Z2030,Z3897,Z497⟩,⟨Z816,(R u127 Z2424 127),Z816,Z816⟩,⟨(R Z1314 u58 58),(R Z2885 u64 64),(R Z1314 u58 58),(R Z1314 u58 58)⟩⟩,⟨⟨(R u65 Z71 65),Z1728,Z3616,(R u65 Z71 65)⟩,⟨(R Z588 u44 44),(R Z2167 u122 122),Z3964,(R Z588 u44 44)⟩,⟨(R u115 (R u91 Z971 91) 115),(R (R Z2565 u49 49) u58 58),(R u115 (R u91 Z971 91) 115),(R u115 (R u91 Z971 91) 115)⟩,⟨Z1500,(R u127 (R u121 Z3132 121) 127),Z1500,Z1500⟩⟩,⟨⟨Z185,Z1818,Z3713,Z185⟩,⟨Z719,(R u124 Z2266 124),(R Z4022 u20 20),Z719⟩,⟨(R u85 Z1107 85),(R u124 (R u115 Z2675 115) 124),(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨Z1540,(R u127 (R Z3258 u123 123) 127),Z1540,Z1540⟩⟩,⟨⟨Z459,(R u101 Z1934 101),Z3823,Z459⟩,⟨Z789,Z2361,Z4071,Z789⟩,⟨Z1217,Z2767,Z1217,Z1217⟩,⟨(R u91 Z1585 91),(R u124 Z3308 124),(R u91 Z1585 91),(R u91 Z1585 91)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1658 u92 92),Z3439,(R u65 Z25 65)⟩,⟨Z501,(R u121 Z2096 121),Z3908,Z501⟩,⟨Z821,(R (R Z2458 u44 44) u64 64),Z821,Z821⟩,⟨(R Z1339 u122 122),(R u121 Z2939 121),(R Z1339 u122 122),(R Z1339 u122 122)⟩⟩,⟨⟨(R u65 Z126 65),Z1757,Z3637,(R u65 Z126 65)⟩,⟨(R (R Z614 u75 75) u92 92),(R (R Z2219 u75 75) u123 123),(R Z3981 u20 20),(R (R Z614 u75 75) u92 92)⟩,⟨(R Z1040 u92 92),(R Z2589 u122 122),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1513,(R (R (R Z3180 u58 58) u61 61) u64 64),Z1513,Z1513⟩⟩,⟨⟨Z287,Z1860,Z3756,Z287⟩,⟨Z760,(R u37 Z2285 37),(R Z4026 u20 20),Z760⟩,⟨(R u85 Z1111 85),(R u124 (R u115 Z2681 115) 124),(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨Z1544,(R u127 (R Z3263 u123 123) 127),Z1544,Z1544⟩⟩,⟨⟨Z472,(R u101 Z1941 101),Z3830,Z472⟩,⟨Z794,Z2371,Z4085,Z794⟩,⟨Z1224,Z2797,Z1224,Z1224⟩,⟨(R u127 Z1589 127),Z3321,(R u127 Z1589 127),(R u127 Z1589 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u101 (R u65 Z1692 65) 101),Z3524,(R u1 Z36 1)⟩,⟨Z506,(R (R (R Z2138 u41 41) u44 44) u58 58),Z3926,Z506⟩,⟨Z883,Z2474,Z883,Z883⟩,⟨(R (R (R u91 (R Z1391 u75 75) 91) u92 92) u123 123),(R u121 Z2943 121),(R (R (R u91 (R Z1391 u75 75) 91) u92 92) u123 123),(R (R (R u91 (R Z1391 u75 75) 91) u92 92) u123 123)⟩⟩,⟨⟨Z159,Z1762,Z3658,Z159⟩,⟨Z619,Z2251,Z3999,Z619⟩,⟨(R u85 Z1062 85),(R u115 Z2630 115),(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨Z1529,(R Z3205 u122 122),Z1529,Z1529⟩⟩,⟨⟨Z391,(R u101 Z1891 101),Z3761,Z391⟩,⟨Z777,Z2332,(R Z4032 u20 20),Z777⟩,⟨(R u85 Z1168 85),(R u124 Z2690 124),(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨Z1548,(R u127 (R u124 Z3295 124) 127),Z1548,Z1548⟩⟩,⟨⟨Z479,(R u101 Z1998 101),Z3874,Z479⟩,⟨Z804,Z2376,Z4099,Z804⟩,⟨(R u121 (R u91 Z1274 91) 121),Z2806,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u127 (R u91 Z1597 91) 127),Z3328,(R u127 (R u91 Z1597 91) 127),(R u127 (R u91 Z1597 91) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1712,Z3569,(R u65 Z65 65)⟩,⟨Z521,Z2152,Z3944,Z521⟩,⟨Z922,(R u121 (R u115 Z2516 115) 121),Z922,Z922⟩,⟨(R u85 Z1475 85),(R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124),(R u85 Z1475 85),(R u85 Z1475 85)⟩⟩,⟨⟨Z178,(R u115 Z1799 115),Z3670,Z178⟩,⟨(R Z669 u69 69),(R u124 Z2259 124),(R Z4017 u20 20),(R Z669 u69 69)⟩,⟨(R u85 Z1103 85),(R (R u115 Z2642 115) u123 123),(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨Z1536,(R u127 Z3241 127),Z1536,Z1536⟩⟩,⟨⟨Z404,(R u37 Z1910 37),Z3776,Z404⟩,⟨Z783,Z2343,Z4042,Z783⟩,⟨Z1191,(R u101 (R u85 Z2745 85) 101),Z1191,Z1191⟩,⟨(R u91 Z1580 91),(R u124 Z3301 124),(R u91 Z1580 91),(R u91 Z1580 91)⟩⟩,⟨⟨Z491,Z2019,Z3878,Z491⟩,⟨Z809,Z2387,Z4136,Z809⟩,⟨Z1302,(R u127 (R u115 Z2850 115) 127),Z1302,Z1302⟩,⟨(R Z1629 u64 64),Z3339,(R Z1629 u64 64),(R Z1629 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z1654 u92 92),Z3434,(R u65 Z19 65)⟩,⟨Z498,Z2031,(R Z3900 u20 20),Z498⟩,⟨Z818,(R u127 Z2425 127),Z818,Z818⟩,⟨(R (R Z1336 u92 92) u122 122),Z2886,(R (R Z1336 u92 92) u122 122),(R (R Z1336 u92 92) u122 122)⟩⟩,⟨⟨Z88,Z1735,Z3618,Z88⟩,⟨(R Z590 u44 44),(R Z2169 u122 122),Z3966,(R Z590 u44 44)⟩,⟨(R u115 (R u91 Z980 91) 115),(R Z2567 u58 58),(R u115 (R u91 Z980 91) 115),(R u115 (R u91 Z980 91) 115)⟩,⟨Z1507,(R u127 (R u121 Z3144 121) 127),Z1507,Z1507⟩⟩,⟨⟨Z187,(R Z1839 u44 44),Z3716,Z187⟩,⟨Z720,(R u124 Z2268 124),(R Z4023 u20 20),Z720⟩,⟨(R u85 Z1108 85),(R u124 (R u115 Z2678 115) 124),(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨Z1541,(R u127 (R Z3259 u123 123) 127),Z1541,Z1541⟩⟩,⟨⟨Z462,(R u101 Z1936 101),Z3827,Z462⟩,⟨Z790,Z2365,Z4075,Z790⟩,⟨Z1218,Z2792,Z1218,Z1218⟩,⟨(R u127 (R u91 Z1586 91) 127),(R u124 Z3309 124),(R u127 (R u91 Z1586 91) 127),(R u127 (R u91 Z1586 91) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1659,Z3454,(R u65 Z27 65)⟩,⟨Z502,(R u121 Z2100 121),Z3914,Z502⟩,⟨Z823,(R Z2459 u64 64),Z823,Z823⟩,⟨(R (R Z1340 u92 92) u122 122),(R u121 Z2940 121),(R (R Z1340 u92 92) u122 122),(R (R Z1340 u92 92) u122 122)⟩⟩,⟨⟨(R u65 Z130 65),Z1758,Z3653,(R u65 Z130 65)⟩,⟨(R (R Z615 u75 75) u92 92),(R (R Z2220 u75 75) u123 123),Z3983,(R (R Z615 u75 75) u92 92)⟩,⟨(R Z1041 u92 92),(R Z2591 u122 122),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1516,(R (R (R Z3181 u58 58) u61 61) u64 64),Z1516,Z1516⟩⟩,⟨⟨Z335,Z1870,Z3758,Z335⟩,⟨(R Z772 u75 75),(R u101 Z2304 101),(R Z4028 u20 20),(R Z772 u75 75)⟩,⟨(R u85 Z1156 85),(R u124 (R u115 Z2682 115) 124),(R u85 Z1156 85),(R u85 Z1156 85)⟩,⟨Z1545,(R u127 (R u124 Z3291 124) 127),Z1545,Z1545⟩⟩,⟨⟨Z473,(R u101 Z1985 101),Z3832,Z473⟩,⟨Z795,Z2372,Z4087,Z795⟩,⟨Z1230,Z2798,Z1230,Z1230⟩,⟨(R u127 (R u91 Z1592 91) 127),Z3322,(R u127 (R u91 Z1592 91) 127),(R u127 (R u91 Z1592 91) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u101 (R u65 Z1698 65) 101),Z3525,(R u1 Z42 1)⟩,⟨Z507,(R (R (R Z2140 u41 41) u44 44) u58 58),Z3928,Z507⟩,⟨Z901,Z2477,Z901,Z901⟩,⟨(R (R (R u91 (R Z1392 u75 75) 91) u92 92) u123 123),(R u121 Z2944 121),(R (R (R u91 (R Z1392 u75 75) 91) u92 92) u123 123),(R (R (R u91 (R Z1392 u75 75) 91) u92 92) u123 123)⟩⟩,⟨⟨Z172,Z1765,Z3661,Z172⟩,⟨Z621,(R u124 Z2252 124),Z4001,Z621⟩,⟨(R u85 Z1066 85),(R u115 Z2636 115),(R u85 Z1066 85),(R u85 Z1066 85)⟩,⟨Z1530,(R Z3206 u122 122),Z1530,Z1530⟩⟩,⟨⟨Z401,(R u101 Z1895 101),Z3762,Z401⟩,⟨Z778,Z2340,Z4035,Z778⟩,⟨(R u85 Z1170 85),(R u124 Z2693 124),(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨Z1550,(R u127 (R u124 Z3296 124) 127),Z1550,Z1550⟩⟩,⟨⟨Z486,(R u101 Z2000 101),Z3875,Z486⟩,⟨Z806,Z2377,Z4104,Z806⟩,⟨(R u121 (R u91 Z1277 91) 121),(R u127 (R u115 Z2837 115) 127),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u127 (R u91 Z1598 91) 127),Z3331,(R u127 (R u91 Z1598 91) 127),(R u127 (R u91 Z1598 91) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1724,Z3570,(R u65 Z67 65)⟩,⟨Z565,Z2156,Z3949,Z565⟩,⟨Z927,Z2541,Z927,Z927⟩,⟨(R u85 Z1481 85),(R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124),(R u85 Z1481 85),(R u85 Z1481 85)⟩⟩,⟨⟨Z181,(R u115 Z1808 115),Z3708,Z181⟩,⟨Z671,(R u124 Z2261 124),(R Z4019 u20 20),Z671⟩,⟨(R u85 Z1104 85),(R (R u115 Z2644 115) u123 123),(R u85 Z1104 85),(R u85 Z1104 85)⟩,⟨Z1537,(R u127 Z3246 127),Z1537,Z1537⟩⟩,⟨⟨Z405,(R u37 Z1915 37),Z3778,Z405⟩,⟨Z784,Z2345,Z4046,Z784⟩,⟨Z1197,(R u101 (R u85 Z2746 85) 101),Z1197,Z1197⟩,⟨Z1582,(R u124 Z3302 124),Z1582,Z1582⟩⟩,⟨⟨Z492,Z2025,Z3879,Z492⟩,⟨Z811,Z2389,Z4144,Z811⟩,⟨(R (R Z1310 u25 25) u58 58),Z2859,(R (R Z1310 u25 25) u58 58),(R (R Z1310 u25 25) u58 58)⟩,⟨(R Z1630 u64 64),Z3341,(R Z1630 u64 64),(R Z1630 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z1655 u92 92),Z3436,(R u65 Z21 65)⟩,⟨Z499,Z2058,Z3901,Z499⟩,⟨Z819,Z2435,Z819,Z819⟩,⟨(R (R Z1337 u92 92) u122 122),Z2889,(R (R Z1337 u92 92) u122 122),(R (R Z1337 u92 92) u122 122)⟩⟩,⟨⟨(R u65 Z117 65),Z1753,Z3619,(R u65 Z117 65)⟩,⟨(R Z591 u44 44),Z2170,Z3969,(R Z591 u44 44)⟩,⟨(R u115 (R u91 Z982 91) 115),Z2583,(R u115 (R u91 Z982 91) 115),(R u115 (R u91 Z982 91) 115)⟩,⟨Z1511,Z3158,Z1511,Z1511⟩⟩,⟨⟨Z247,(R Z1843 u44 44),Z3742,Z247⟩,⟨Z723,(R u124 Z2269 124),(R Z4024 u20 20),Z723⟩,⟨(R u85 Z1109 85),(R u115 Z2679 115),(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨Z1542,(R u127 (R Z3260 u123 123) 127),Z1542,Z1542⟩⟩,⟨⟨Z469,(R u101 Z1937 101),Z3828,Z469⟩,⟨Z792,Z2367,Z4079,Z792⟩,⟨Z1222,Z2794,Z1222,Z1222⟩,⟨Z1587,Z3317,Z1587,Z1587⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u37 (R u1 Z1666 1) 37),Z3458,(R u65 Z32 65)⟩,⟨Z504,(R u121 Z2106 121),Z3920,Z504⟩,⟨Z827,(R (R Z2460 u44 44) u64 64),Z827,Z827⟩,⟨(R (R (R u91 Z1389 91) u92 92) u123 123),(R u121 Z2941 121),(R (R (R u91 Z1389 91) u92 92) u123 123),(R (R (R u91 Z1389 91) u92 92) u123 123)⟩⟩,⟨⟨Z150,Z1760,Z3654,Z150⟩,⟨(R (R Z616 u75 75) u92 92),(R (R Z2221 u75 75) u123 123),Z3987,(R (R Z616 u75 75) u92 92)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R Z2593 u122 122),(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,⟨Z1519,(R (R Z3183 u58 58) u61 61),Z1519,Z1519⟩⟩,⟨⟨(R Z349 u69 69),(R u37 (R Z1888 u5 5) 37),Z3759,(R Z349 u69 69)⟩,⟨(R Z773 u75 75),Z2329,(R Z4029 u20 20),(R Z773 u75 75)⟩,⟨(R u85 Z1157 85),(R u124 Z2684 124),(R u85 Z1157 85),(R u85 Z1157 85)⟩,⟨Z1546,(R u127 Z3293 127),Z1546,Z1546⟩⟩,⟨⟨Z475,(R u101 Z1995 101),Z3861,Z475⟩,⟨Z796,Z2374,Z4092,Z796⟩,⟨(R u121 (R u91 Z1265 91) 121),Z2802,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u127 Z1595 127),Z3325,(R u127 Z1595 127),(R u127 Z1595 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u101 (R u65 Z1703 65) 101),Z3564,(R u1 Z45 1)⟩,⟨Z516,(R (R (R Z2141 u41 41) u44 44) u58 58),Z3940,Z516⟩,⟨Z903,Z2484,Z903,Z903⟩,⟨(R (R u91 (R Z1393 u75 75) 91) u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R u91 (R Z1393 u75 75) 91) u123 123),(R (R u91 (R Z1393 u75 75) 91) u123 123)⟩⟩,⟨⟨Z175,Z1770,Z3665,Z175⟩,⟨Z622,(R u124 Z2255 124),Z4009,Z622⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u115 Z2639 115),(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩,⟨Z1532,(R Z3207 u122 122),Z1532,Z1532⟩⟩,⟨⟨Z402,(R u101 Z1896 101),Z3763,Z402⟩,⟨Z781,Z2341,Z4039,Z781⟩,⟨(R u85 Z1171 85),(R u101 (R u85 Z2736 85) 101),(R u85 Z1171 85),(R u85 Z1171 85)⟩,⟨Z1553,(R u127 (R u124 Z3297 124) 127),Z1553,Z1553⟩⟩,⟨⟨Z488,Z2011,Z3876,Z488⟩,⟨Z807,Z2382,Z4110,Z807⟩,⟨Z1288,(R u127 Z2841 127),Z1288,Z1288⟩,⟨(R u127 Z1599 127),Z3333,(R u127 Z1599 127),(R u127 Z1599 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1726,Z3614,(R u65 Z69 65)⟩,⟨Z567,(R Z2164 u122 122),Z3953,Z567⟩,⟨Z929,(R (R Z2562 u49 49) u58 58),Z929,Z929⟩,⟨(R u85 Z1482 85),(R u124 (R (R (R Z3102 u92 92) u122 122) u123 123) 124),(R u85 Z1482 85),(R u85 Z1482 85)⟩⟩,⟨⟨Z182,(R u115 Z1811 115),Z3710,Z182⟩,⟨Z694,(R u124 Z2263 124),(R Z4020 u20 20),Z694⟩,⟨(R u85 Z1105 85),Z2647,(R u85 Z1105 85),(R u85 Z1105 85)⟩,⟨Z1538,(R u127 Z3247 127),Z1538,Z1538⟩⟩,⟨⟨(R (R Z429 u25 25) u41 41),(R u101 Z1932 101),Z3780,(R (R Z429 u25 25) u41 41)⟩,⟨Z786,Z2348,Z4067,Z786⟩,⟨Z1202,Z2753,Z1202,Z1202⟩,⟨(R u127 Z1583 127),(R u124 Z3303 124),(R u127 Z1583 127),(R u127 Z1583 127)⟩⟩,⟨⟨Z495,Z2028,Z3881,Z495⟩,⟨Z814,(R u127 Z2416 127),Z814,Z814⟩,⟨(R (R Z1311 u25 25) u58 58),(R Z2880 u64 64),(R (R Z1311 u25 25) u58 58),(R (R Z1311 u25 25) u58 58)⟩,⟨(R Z1632 u64 64),Z3403,(R Z1632 u64 64),(R Z1632 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z1657 u92 92),Z3437,(R u65 Z23 65)⟩,⟨Z500,(R u121 Z2093 121),Z3906,Z500⟩,⟨Z820,(R (R Z2456 u44 44) u64 64),Z820,Z820⟩,⟨(R (R Z1338 u92 92) u122 122),Z2910,(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩⟩,⟨⟨(R u65 Z118 65),Z1754,Z3620,(R u65 Z118 65)⟩,⟨(R (R Z612 u75 75) u92 92),(R (R Z2192 u41 41) u44 44),Z3977,(R (R Z612 u75 75) u92 92)⟩,⟨(R Z1039 u92 92),(R Z2588 u122 122),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1512,(R (R (R Z3179 u58 58) u61 61) u64 64),Z1512,Z1512⟩⟩,⟨⟨Z284,(R Z1844 u44 44),Z3746,Z284⟩,⟨Z736,Z2271,(R Z4025 u20 20),Z736⟩,⟨(R u85 Z1110 85),(R u115 Z2680 115),(R u85 Z1110 85),(R u85 Z1110 85)⟩,⟨Z1543,(R u127 (R Z3262 u123 123) 127),Z1543,Z1543⟩⟩,⟨⟨Z471,(R u101 Z1939 101),Z3829,Z471⟩,⟨Z793,Z2368,Z4081,Z793⟩,⟨Z1223,Z2796,Z1223,Z1223⟩,⟨(R u127 Z1588 127),Z3318,(R u127 Z1588 127),(R u127 Z1588 127)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u37 (R u1 Z1672 1) 37),Z3488,(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z505,Z2117,(R Z3922 u20 20),Z505⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R Z2461 u44 44) u64 64),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R (R (R u91 (R Z1390 u75 75) 91) u92 92) u123 123),(R u121 Z2942 121),(R (R (R u91 (R Z1390 u75 75) 91) u92 92) u123 123),(R (R (R u91 (R Z1390 u75 75) 91) u92 92) u123 123)⟩⟩,⟨⟨Z156,Z1761,Z3656,Z156⟩,⟨(R Z617 u92 92),(R (R Z2222 u75 75) u123 123),Z3993,(R Z617 u92 92)⟩,⟨(R u85 Z1060 85),(R u115 Z2627 115),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨Z1527,(R (R Z3184 u58 58) u64 64),Z1527,Z1527⟩⟩,⟨⟨(R Z352 u69 69),(R u101 Z1889 101),Z3760,(R Z352 u69 69)⟩,⟨(R Z775 u75 75),Z2330,(R Z4030 u20 20),(R Z775 u75 75)⟩,⟨(R u85 Z1166 85),(R u124 Z2688 124),(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨Z1547,(R u127 Z3294 127),Z1547,Z1547⟩⟩,⟨⟨Z478,(R u101 Z1997 101),Z3866,Z478⟩,⟨Z797,Z2375,Z4095,Z797⟩,⟨(R u121 Z1268 121),Z2803,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u91 Z1596 91),Z3327,(R u91 Z1596 91),(R u91 Z1596 91)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u101 (R u65 Z1704 65) 101),Z3566,(R u65 Z63 65)⟩,⟨Z519,(R (R Z2143 u44 44) u58 58),(R Z3943 u20 20),Z519⟩,⟨(R Z906 u20 20),Z2487,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1406,(R u124 (R (R Z3099 u122 122) u123 123) 124),Z1406,Z1406⟩⟩,⟨⟨Z176,Z1774,Z3668,Z176⟩,⟨Z645,(R u124 Z2257 124),Z4013,Z645⟩,⟨(R u21 Z1086 21),(R (R u115 Z2641 115) u123 123),(R u21 Z1086 21),(R u21 Z1086 21)⟩,⟨Z1533,(R Z3210 u122 122),Z1533,Z1533⟩⟩,⟨⟨Z403,(R u101 (R Z1904 u69 69) 101),Z3764,Z403⟩,⟨Z782,Z2342,Z4040,Z782⟩,⟨Z1182,(R u101 (R u85 Z2742 85) 101),Z1182,Z1182⟩,⟨Z1561,(R u127 Z3299 127),Z1561,Z1561⟩⟩,⟨⟨Z489,Z2016,Z3877,Z489⟩,⟨Z808,Z2383,Z4129,Z808⟩,⟨Z1299,(R u127 (R u115 Z2849 115) 127),Z1299,Z1299⟩,⟨Z1606,Z3337,Z1606,Z1606⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1727,Z3615,(R u65 Z70 65)⟩,⟨Z586,(R Z2166 u122 122),(R Z3963 u20 20),Z586⟩,⟨(R Z932 u81 81),(R (R Z2563 u49 49) u58 58),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u85 Z1488 85),(R u124 (R (R Z3103 u92 92) u123 123) 124),(R u85 Z1488 85),(R u85 Z1488 85)⟩⟩,⟨⟨Z184,Z1813,Z3712,Z184⟩,⟨Z697,(R u124 Z2265 124),(R Z4021 u20 20),Z697⟩,⟨(R u85 Z1106 85),Z2659,(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨Z1539,(R u127 Z3252 127),Z1539,Z1539⟩⟩,⟨⟨(R u65 Z441 65),(R u101 Z1933 101),Z3782,(R u65 Z441 65)⟩,⟨Z787,Z2353,Z4069,Z787⟩,⟨Z1216,Z2764,Z1216,Z1216⟩,⟨(R u91 Z1584 91),(R u124 Z3307 124),(R u91 Z1584 91),(R u91 Z1584 91)⟩⟩,⟨⟨Z496,Z2029,Z3896,Z496⟩,⟨Z815,(R u127 Z2418 127),Z815,Z815⟩,⟨(R (R Z1312 u25 25) u58 58),(R Z2881 u64 64),(R (R Z1312 u25 25) u58 58),(R (R Z1312 u25 25) u58 58)⟩,⟨Z1634,Z3432,Z1634,Z1634⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1455406 ok1455406)
