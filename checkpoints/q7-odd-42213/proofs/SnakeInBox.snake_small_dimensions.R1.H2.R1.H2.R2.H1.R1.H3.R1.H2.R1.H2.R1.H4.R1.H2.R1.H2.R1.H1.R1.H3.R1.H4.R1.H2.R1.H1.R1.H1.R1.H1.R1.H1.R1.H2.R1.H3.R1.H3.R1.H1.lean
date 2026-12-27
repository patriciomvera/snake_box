import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s2693899 : Store4 := (node (node (node (node (node (node (lf 141838207991812) (lf 131952670539816) (lf 141838207991812) (lf 141838207991812)) (lf 35737416572945) (lf 1531274456545656852) (lf 1153058410315055288)) (node (lf 10035389090457605750792) (lf 4228341811) (lf 139103053717709) (lf 3482023)) (node (lf 1279072875734794252) (lf 9445602264933595545776) (lf 1062977070778040516) (lf 3522881)) (node (lf 97318121824421) (lf 13758931085) (lf 7449927727) (lf 3309933))) (node (node (node (lf 11074084997) (lf 1966192) (lf 11074084997) (lf 11074084997)) (lf 106114751766673) (lf 119311441748167) (lf 1711436586065690684)) (node (lf 12013723795) (lf 35738221977645) (lf 6375989279) (lf 3277083)) (node (lf 123156108132496) (lf 125907840311429) (lf 8781695141208057757862) (lf 3162443)) (node (lf 1433773) (lf 16040730831) (lf 1657386792527724592) (lf 3252619))) (node (node (node (lf 10134560903) (lf 136353669906516) (lf 10134560903) (lf 10134560903)) (lf 102266662445202) (lf 6376104027) (lf 1153060608667254972)) (node (lf 5704687637) (lf 139100905971885) (lf 193520556818512) (lf 3424553)) (node (lf 125905692598437) (lf 127008023044231) (lf 1117024664621465768) (lf 3359063)) (node (lf 12684992677) (lf 6510223377) (lf 1007699) (lf 3539325))) (node (node (node (lf 139273) (lf 131956831289446) (lf 139273) (lf 139273)) (lf 101716973625493) (lf 53332555767885) (lf 141303956119745)) (node (lf 18790662164) (lf 105015844126878) (lf 9445746396616225063072) (lf 3375413)) (node (lf 96218610196615) (lf 1794253) (lf 139104396091565) (lf 3539297)) (node (lf 16040468655) (lf 5704933395) (lf 1126035161941164210) (lf 98966650126366)))) (node (node (node (node (lf 9798992004) (lf 116560312827956) (lf 9798992004) (lf 9798992004)) (lf 91880723694654925561987088) (lf 121510330671253) (lf 1024123)) (node (lf 7674638256168252850316) (lf 16845873339) (lf 6510338139) (lf 3178765)) (node (lf 10551960982613777399822) (lf 9445602263833815416992) (lf 1062977070777794724) (lf 3293509)) (node (lf 101716168335497) (lf 1695823) (lf 132507191861423) (lf 3285391))) (node (node (node (lf 13221601413) (lf 117660629778496) (lf 13221601413) (lf 13221601413)) (lf 132504104607913) (lf 8191327264458147414166) (lf 1711436585126035516)) (node (lf 172051) (lf 68723839311917) (lf 123710025162959) (lf 3490077)) (node (lf 24741763391493) (lf 1630279) (lf 132506789404901) (lf 3293515)) (node (lf 1417261) (lf 16040845519) (lf 132507192107185) (lf 3449251))) (node (node (node (lf 11208417415) (lf 126458199326806) (lf 11208417415) (lf 11208417415)) (lf 33538661720085) (lf 14967087323) (lf 210014909087806)) (node (lf 1237015) (lf 35738356244511) (lf 141302345490641) (lf 3162411)) (node (lf 125906229502117) (lf 4765294601) (lf 62129722662957) (lf 3490135)) (node (lf 15906349229) (lf 132506252353743) (lf 679987) (lf 3441023))) (node (node (node (lf 92918464454789) (lf 138554572243056) (lf 92918464454789) (lf 92918464454789)) (lf 828761849185206420) (lf 6510321741) (lf 3162371)) (node (lf 3959676955) (lf 1441187619047702576) (lf 15504023779) (lf 3506485)) (node (lf 95668787273862) (lf 5436448837) (lf 130307497500845) (lf 3391845)) (node (lf 16040583343) (lf 12470404365078758055954) (lf 2039929) (lf 117658348077086)))) (node (node (node (node (lf 2483101701) (lf 131953475846196) (lf 2483101701) (lf 2483101701)) (lf 97318524493969) (lf 990909030104334484) (lf 1007675)) (node (lf 1543675923) (lf 9224227824150620029082) (lf 6510338127) (lf 3277079)) (node (lf 8191075032088930599054) (lf 6778691653) (lf 1612349146651181094) (lf 3227975)) (node (lf 6789194545579406164104) (lf 6375989319) (lf 1974385) (lf 3441009))) (node (node (node (lf 1105927) (lf 131954281152576) (lf 1105927) (lf 1105927)) (lf 8855301943827497320616) (lf 9076798001593970114710) (lf 141304224653533)) (node (lf 5704425491) (lf 8389107765) (lf 122609976598687) (lf 3227941)) (node (lf 55528088969221) (lf 5839052807) (lf 132506789404841) (lf 3178833)) (node (lf 4094009381) (lf 6510223439) (lf 132507057660081) (lf 3187075))) (node (node (node (lf 1122313) (lf 126458870415456) (lf 1122313) (lf 1122313)) (lf 1387137825643986964) (lf 9224371956933029675162) (lf 141304224751857)) (node (lf 5838725143) (lf 4362592287) (lf 141302345474257) (lf 3326251)) (node (lf 1026919682631073957) (lf 1477224662940811272) (lf 68726792429613) (lf 3293535)) (node (lf 4228259887) (lf 123709085556881) (lf 2023635) (lf 92368640737296))) (node (node (lf 9887797121270329483268) (lf 136902151184565) (lf 8389369941) (lf 3227907)) (node (lf 120409073901723) (lf 175926223011888) (lf 59930162274341) (lf 3277119)) (node (lf 1384489) (lf 7315497029) (lf 1135037413527748780) (lf 3539301)) (node (lf 35737416622121) (lf 14698602707) (lf 3080313) (lf 98967321215016)))) (node (node (node (node (lf 4630683653) (lf 1753174) (lf 4630683653) (lf 4630683653)) (lf 132503030849681) (lf 1540282755446358086) (lf 138555311210682)) (node (lf 10134659219) (lf 68723839311931) (lf 52232909938719) (lf 3424537)) (node (lf 123705863954577) (lf 55531042021381) (lf 127008828350631) (lf 3424585)) (node (lf 8560118009301034107016) (lf 7449731087) (lf 1657386792662171728) (lf 3539313))) (node (node (node (lf 1543626759) (lf 123159530176596) (lf 1543626759) (lf 1543626759)) (lf 1378133375302656018) (lf 136904298930389) (lf 1153060609606910172)) (node (lf 3556941829) (lf 139100906021045) (lf 1585320401457348688) (lf 3309863)) (node (lf 10773132750418941878276) (lf 12027736550504854511622) (lf 136904835899561) (lf 3424597)) (node (lf 11879686309) (lf 7583965261) (lf 9445818464107209818288) (lf 3416479))) (node (node (node (lf 2751537157) (lf 126459138850916) (lf 2751537157) (lf 2751537157)) (lf 101716973740197) (lf 6510321755) (lf 141304224686273)) (node (lf 118208171532423) (lf 106115691405471) (lf 9445746397716005191888) (lf 3244337)) (node (lf 56627600613383) (lf 647245) (lf 139104396091621) (lf 3440993)) (node (lf 7449600047) (lf 1080978823360118928) (lf 2056371) (lf 117657408552976))) (node (node (lf 96216999387271) (lf 136352328261812) (lf 139103053766869) (lf 3326211)) (node (lf 4093812749) (lf 106115557105825) (lf 1603340847750348836) (lf 3408193)) (node (lf 10920688686960707141640) (lf 14832771277) (lf 62129856897071) (lf 3457383)) (node (lf 26941055115281) (lf 1531274456545771588) (lf 136905775325369) (lf 117659019165736))))) (node (node (node (node (node (lf 1106053) (lf 136350717116456) (lf 1106053) (lf 1106053)) (lf 62126769446953) (lf 121510599237829) (lf 1121531562716496056)) (node (lf 6493974569610265067656) (lf 4228341787) (lf 1135030266232520908) (lf 3514795)) (node (lf 1302559) (lf 9445602264933595545760) (lf 1062977070778040484) (lf 3547567)) (node (lf 101716168335525) (lf 15906611405) (lf 13503521126143398363182) (lf 3342701))) (node (node (node (lf 13221568645) (lf 2031736) (lf 13221568645) (lf 13221568645)) (lf 132504104607917) (lf 122610110881991) (lf 1711436586065559612)) (node (lf 12013756563) (lf 4362575925) (lf 105784551419033653416149022) (lf 3326235)) (node (lf 123158188531856) (lf 125908377182341) (lf 9076843046387410583718) (lf 3195211)) (node (lf 1532077) (lf 14966972615) (lf 132507192107241) (lf 3375481))) (node (node (node (lf 11208302727) (lf 138552693194836) (lf 11208302727) (lf 11208302727)) (lf 1482805) (lf 6241869907) (lf 8255299647)) (node (lf 117110136283283) (lf 864795044787683500) (lf 193520556802128) (lf 3457321)) (node (lf 99517145063557) (lf 117661570228358) (lf 1941613) (lf 3408215)) (node (lf 11611185293) (lf 7583965201) (lf 1007667) (lf 3359103))) (node (node (node (lf 2751602697) (lf 136354877866086) (lf 2751602697) (lf 2751602697)) (lf 103915996881045) (lf 68725987057749) (lf 141303419248833)) (node (lf 153933104447496) (lf 1581121) (lf 1859683) (lf 3391797)) (node (lf 127005338443943) (lf 1794255) (lf 132507057627309) (lf 3162467)) (node (lf 11745419407) (lf 6107619411) (lf 16712130791) (lf 1294366)))) (node (node (node (node (lf 1089541) (lf 123157382692916) (lf 1089541) (lf 1089541)) (lf 91882494582086001678942224) (lf 990910679573217476) (lf 8389615707)) (node (lf 7674638256168252850312) (lf 12819325083) (lf 53332690034719) (lf 3457297)) (node (lf 88521357615255) (lf 1613893) (lf 1892455) (lf 3342661)) (node (lf 128105521160359) (lf 5436465223) (lf 131407143362735) (lf 3342703))) (node (node (node (lf 11074183301) (lf 123158187999296) (lf 11074183301) (lf 11074183301)) (lf 132503030800529) (lf 9076798002144061571222) (lf 141304224768237)) (node (lf 3556941843) (lf 8389140541) (lf 123710025162911) (lf 3522845)) (node (lf 55528357437477) (lf 5839118407) (lf 136904835916005) (lf 3342667)) (node (lf 3288703013) (lf 14966972559) (lf 132507057856721) (lf 3473785))) (node (node (node (lf 13355901063) (lf 131955757547606) (lf 13355901063) (lf 13355901063)) (lf 11363464594523139899412) (lf 16846135515) (lf 210014908956734)) (node (lf 2080563219) (lf 4362592315) (lf 141302345490593) (lf 3195179)) (node (lf 125905692565637) (lf 5436399625) (lf 68727060930637) (lf 3539287)) (node (lf 15906218125) (lf 123709085573265) (lf 1666398938913718322) (lf 3473791))) (node (node (lf 79174032212100) (lf 846776247694688404) (lf 8389402717) (lf 3187075)) (node (lf 6107160603) (lf 175926223028284) (lf 15436906723) (lf 3522869)) (node (lf 1035923583082487942) (lf 6241787981) (lf 139104127393965) (lf 3424613)) (node (lf 16040452239) (lf 14430150867) (lf 3080313) (lf 125354929586206)))) (node (node (node (node (lf 4630585349) (lf 136351522422836) (lf 4630585349) (lf 4630585349)) (lf 132503030849705) (lf 990910679573102740) (lf 16980599003)) (node (lf 3422724115) (lf 1548349) (lf 53332689936415) (lf 3326231)) (node (lf 8191210140627843104910) (lf 5704818693) (lf 1612345298024710182) (lf 3342663)) (node (lf 8560118009301034123428) (lf 7449731143) (lf 62129856946257) (lf 3457393))) (node (node (node (lf 1543577607) (lf 136352327729216) (lf 1543577607) (lf 1543577607)) (lf 1466419) (lf 123709622509781) (lf 141304224653501)) (node (lf 172037) (lf 8389107757) (lf 1008928926708908190) (lf 3309861)) (node (lf 29140078338053) (lf 6912794631) (lf 136904835915945) (lf 3162451)) (node (lf 3020201997) (lf 7583965263) (lf 9445818464107210014928) (lf 3219847))) (node (node (node (lf 2751537159) (lf 131956428636256) (lf 2751537159) (lf 2751537159)) (lf 11363464594523139899412) (lf 1810525) (lf 141304224751841)) (node (lf 5838659591) (lf 4228341791) (lf 141302345474209) (lf 3522863)) (node (lf 1026915284316102788) (lf 180324605132808) (lf 13429734148748914294828) (lf 3318163)) (node (lf 7449485359) (lf 132505178579089) (lf 2023603) (lf 1179664))) (node (node (lf 95117487743109) (lf 136901614280873) (lf 8389369933) (lf 3252619)) (node (lf 102265185853586) (lf 106115691421881) (lf 1603340847750594628) (lf 3309887)) (node (lf 26940786663461) (lf 7315628109) (lf 1957999) (lf 3359079)) (node (lf 62125695688745) (lf 14430134419) (lf 3080313) (lf 1376296)))) (node (node (node (node (lf 4630814725) (lf 1835104) (lf 4630814725) (lf 4630814725)) (lf 106114751766697) (lf 1540282755446358038) (lf 2072701)) (node (lf 10403094675) (lf 4094124085) (lf 6376087583) (lf 3473689)) (node (lf 123708011454623) (lf 11953940565911115702276) (lf 131407143297191) (lf 3457353)) (node (lf 385069) (lf 100949364644900102929432590) (lf 1657386792662171696) (lf 3359091))) (node (node (node (lf 2617434119) (lf 125358553464916) (lf 2617434119) (lf 2617434119)) (lf 12550840499) (lf 123159866687700) (lf 1153060609606910140)) (node (lf 5704425477) (lf 106115557138605) (lf 1585320401457348688) (lf 3326247)) (node (lf 10773348923201055662084) (lf 127008023109831) (lf 136905372803241) (lf 3473749)) (node (lf 12685025453) (lf 62128917192781) (lf 9445818464106941382832) (lf 3441021))) (node (node (node (lf 73733) (lf 131956697071716) (lf 73733) (lf 73733)) (lf 101716973740181) (lf 68725718605909) (lf 141304224555201)) (node (lf 86871553228934) (lf 106115691307167) (lf 9445746397716005191840) (lf 3309873)) (node (lf 1324083581899038726) (lf 745549) (lf 132507057823949) (lf 3473761)) (node (lf 91277957943850287122137102) (lf 1728595) (lf 1859795) (lf 125353990062096))) (node (node (lf 96217938927759) (lf 136351858458792) (lf 123709890928845) (lf 3350935)) (node (lf 6241624085) (lf 141300197728433) (lf 130307766132933) (lf 3440961)) (node (lf 1333088032240467976) (lf 15906513101) (lf 7584211023) (lf 3506535)) (node (lf 62125695672361) (lf 1531274456545771540) (lf 141303956054201) (lf 123156577386536))))) (node (node (node (node (node (lf 1204357) (lf 1474612) (lf 1204357) (lf 1204357)) (lf 62125695639569) (lf 121510599237781) (lf 1153058409375531192)) (node (lf 7674566190327676371080) (lf 12685107379) (lf 1826911) (lf 3547567)) (node (lf 52231030431767) (lf 9445602264933595480224) (lf 1044961022799544484) (lf 3178821)) (node (lf 101716705222823) (lf 14832738445) (lf 132507192058063) (lf 3211631))) (node (node (node (lf 10000375941) (lf 2064508) (lf 10000375941) (lf 10000375941)) (lf 132503030833297) (lf 119311441649815) (lf 14020088513050138345532)) (node (lf 7748434236364146507923) (lf 68723839311925) (lf 123710025195735) (lf 3391773)) (node (lf 1351717) (lf 116561924366468) (lf 9076870068535266164902) (lf 3244363)) (node (lf 1532079) (lf 16040714439) (lf 141303419363565) (lf 3408249))) (node (node (node (lf 13355786375) (lf 123159664394326) (lf 13355786375) (lf 13355786375)) (lf 33538661834789) (lf 6376087635) (lf 7449862207)) (node (lf 117110136283269) (lf 1135012671898730668) (lf 123710025212065) (lf 3506473)) (node (lf 125906229469349) (lf 126457663250566) (lf 68727060930661) (lf 3424599)) (node (lf 15906218149) (lf 62128917192721) (lf 811091) (lf 3383707))) (node (node (node (lf 335881) (lf 138553901154406) (lf 335881) (lf 335881)) (lf 846777897163571364) (lf 6510321749) (lf 1157563659344281792)) (node (lf 18790662152) (lf 35738356260913) (lf 6913040483) (lf 3424565)) (node (lf 127004935774343) (lf 14631420108) (lf 139104127590605) (lf 3342691)) (node (lf 16040452263) (lf 5839151123) (lf 16712130775) (lf 105563719991326)))) (node (node (node (node (lf 872488965) (lf 125356405981236) (lf 872488965) (lf 872488965)) (lf 91882494649641645491191824) (lf 990910679573217428) (lf 8389615675)) (node (lf 7674638256168252833928) (lf 12550824091) (lf 53332690001999) (lf 3211543)) (node (lf 88521357615247) (lf 5704884293) (lf 61029808136231) (lf 3162439)) (node (lf 101716705222821) (lf 6376005711) (lf 131957436039342) (lf 3375473))) (node (node (node (lf 13221666949) (lf 125357211287616) (lf 13221666949) (lf 13221666949)) (lf 132504104607889) (lf 9076770979996205891734) (lf 139105067180221)) (node (lf 5704425491) (lf 4094074925) (lf 123710025097375) (lf 3359007)) (node (lf 29139809902597) (lf 6912860231) (lf 128108608659625) (lf 3490125)) (node (lf 4094042157) (lf 16040714383) (lf 132507057856689) (lf 3506553))) (node (node (node (lf 13356032135) (lf 136353804124246) (lf 13356032135) (lf 13356032135)) (lf 1387141674136125476) (lf 16846151899) (lf 210014103650366)) (node (lf 5838659603) (lf 35738356146207) (lf 123709890961617) (lf 3244331)) (node (lf 125906229436549) (lf 5436383241) (lf 68727060930605) (lf 3359067)) (node (lf 1433647) (lf 132505178595473) (lf 2056439) (lf 3506559))) (node (node (lf 92368171745412) (lf 846777897163456660) (lf 68725718556749) (lf 3195139)) (node (lf 6107127827) (lf 1441187619047702576) (lf 1876069) (lf 3211583)) (node (lf 126455112851590) (lf 7315529805) (lf 1080994217999302828) (lf 3457381)) (node (lf 8781505959783715618958) (lf 14698586323) (lf 3080313) (lf 131951999451166)))) (node (node (node (node (lf 2483134469) (lf 1572928) (lf 2483134469) (lf 2483134469)) (lf 106114751783057) (lf 1761367) (lf 16980598971)) (node (lf 1812127763) (lf 35738222026805) (lf 6510338079) (lf 3375385)) (node (lf 8191210140627843072142) (lf 6778560517) (lf 1612349146650951718) (lf 3375433)) (node (lf 8560081976655523119240) (lf 5302181903) (lf 62129856946225) (lf 3482023))) (node (node (node (lf 2617319431) (lf 138551351017536) (lf 2617319431) (lf 2617319431)) (lf 3959857203) (lf 136903762043093) (lf 141304224522429)) (node (lf 434197) (lf 106115557187765) (lf 1843297) (lf 3211559)) (node (lf 55528894341157) (lf 56630687948871) (lf 136905372803301) (lf 3375445)) (node (lf 7315234853) (lf 62128917192783) (lf 9445818464107210014896) (lf 3375485))) (node (node (node (lf 73735) (lf 136354475212896) (lf 73735) (lf 73735)) (lf 1387141674136010772) (lf 53332555817045) (lf 141304224751809)) (node (lf 10256777031044682629126) (lf 4228243487) (lf 123709622460577) (lf 3178801)) (node (lf 1368103) (lf 180325276237832) (lf 13429788193594314162220) (lf 3375457)) (node (lf 4228243495) (lf 132506252353681) (lf 2056419) (lf 105562780467216))) (node (node (lf 112161729912964) (lf 136902151184553) (lf 123709890978005) (lf 3260675)) (node (lf 119859250946194) (lf 106115557171377) (lf 1603340847750594596) (lf 3350935)) (node (lf 22542605918217) (lf 100344827939109294114897932) (lf 7584211047) (lf 3408231)) (node (lf 62126769446959) (lf 1744981) (lf 3080313) (lf 105564391079976)))) (node (node (node (node (lf 9463472261) (lf 1867876) (lf 9463472261) (lf 9463472261)) (lf 97318390276241) (lf 1540278906820018198) (lf 68727732019293)) (node (lf 12013707411) (lf 68723570860085) (lf 6376054863) (lf 3490073)) (node (lf 123708011454609) (lf 125908377247941) (lf 9076870068535266394310) (lf 3490121)) (node (lf 483373) (lf 14027448519) (lf 13577312605488510795824) (lf 3391859))) (node (node (node (lf 4764917767) (lf 126458065109076) (lf 4764917767) (lf 4764917767)) (lf 12148170899) (lf 136354476007638) (lf 1153060609606779068)) (node (lf 5704687637) (lf 139101174472885) (lf 193520556818524) (lf 3375401)) (node (lf 10773348927599370608644) (lf 118211393151111) (lf 1080992019110461608) (lf 3490133)) (node (lf 11879686285) (lf 53331750395921) (lf 9445818463007429755056) (lf 3473789))) (node (node (node (lf 2751537157) (lf 136354743648356) (lf 2751537157) (lf 2751537157)) (lf 103916265447589) (lf 6241869909) (lf 141303956250849)) (node (lf 1543675913) (lf 105565935583406) (lf 9445746397716005126304) (lf 3326257)) (node (lf 1324114368224616454) (lf 181425459019852) (lf 132507057823917) (lf 3490145)) (node (lf 11879702695) (lf 5839167571) (lf 1859763) (lf 131951059927056))) (node (node (lf 113810124972175) (lf 136352328261800) (lf 139103322218709) (lf 3416479)) (node (lf 1279055281267048460) (lf 141300197630113) (lf 130307766132901) (lf 3473729)) (node (lf 1333091880732508168) (lf 14832738501) (lf 7584210991) (lf 3539303)) (node (lf 35737416605713) (lf 1531270608053633044) (lf 1153058410315186392) (lf 125355600674856))))) (node (node (node (node (node (lf 1204359) (lf 105565196386356) (lf 1204359) (lf 1204359)) (lf 62126769446929) (lf 119311307415701) (lf 2056315)) (node (lf 7674638247921714299016) (lf 12685107355) (lf 53332690034775) (lf 3383707)) (node (lf 10551960982613777399830) (lf 9445602264933327044768) (lf 1062975421309026468) (lf 3227973)) (node (lf 97318121824393) (lf 15906480269) (lf 132507192058031) (lf 3244399))) (node (node (node (lf 11074117765) (lf 116561118134336) (lf 11074117765) (lf 11074117765)) (lf 106114751733905) (lf 9076798002144061571270) (lf 14020088513050138345532)) (node (lf 1220629) (lf 4362575917) (lf 123710025195679) (lf 3440925)) (node (lf 29140078370853) (lf 125358017388676) (lf 9076870067985174806694) (lf 3260747)) (node (lf 12483674284) (lf 13893165199) (lf 132507192107217) (lf 3424633))) (node (node (node (lf 13355835527) (lf 125358687682646) (lf 13355835527) (lf 13355835527)) (lf 29140480991253) (lf 104576584825608357357961242) (lf 210014909087838)) (node (lf 98966046916740) (lf 1564735) (lf 141302345490649) (lf 3522857)) (node (lf 125905424130181) (lf 5436399685) (lf 62129722662989) (lf 3473751)) (node (lf 12684992653) (lf 101553901350691461298487312) (lf 811059) (lf 3408255))) (node (node (node (lf 92918464454791) (lf 136355548954736) (lf 92918464454791) (lf 92918464454791)) (lf 846777897163571348) (lf 68725987057741) (lf 1157563658807279808)) (node (lf 18790645768) (lf 1441187619047702576) (lf 194620404039779) (lf 3473717)) (node (lf 127005338427527) (lf 1679437) (lf 139104127590573) (lf 3375461)) (node (lf 12819226767) (lf 6107586579) (lf 16577781975) (lf 116558836432926)))) (node (node (node (node (lf 1409359877) (lf 126455917625396) (lf 1409359877) (lf 1409359877)) (lf 106114751783081) (lf 972894631594852500) (lf 1007707)) (node (lf 1204243) (lf 16845856923) (lf 6510338135) (lf 3227927)) (node (lf 105014166282395) (lf 6778626117) (lf 1612349146651181126) (lf 3211591)) (node (lf 101716168319113) (lf 7449747535) (lf 131407076245678) (lf 3408241))) (node (node (node (lf 13221798021) (lf 126456722931776) (lf 13221798021) (lf 13221798021)) (lf 7084346957107568115856) (lf 9076798002144061472918) (lf 139105067049149)) (node (lf 3556941843) (lf 68723570810925) (lf 122610245099679) (lf 3178789)) (node (lf 55528894308389) (lf 6912925767) (lf 136905372803303) (lf 3359055)) (node (lf 7315267629) (lf 1712209) (lf 141303419347121) (lf 3539321))) (node (node (node (lf 7305658333200028598407) (lf 125359358771296) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1387141674136125460) (lf 16846119067) (lf 1720442135247568958)) (node (lf 2080563207) (lf 4362592303) (lf 123709890961569) (lf 3309867)) (node (lf 810742502202318980) (lf 180325276237892) (lf 68726792429645) (lf 3211615)) (node (lf 3288719399) (lf 132506252353741) (lf 2023651) (lf 3539327))) (node (node (lf 1155085) (lf 106115288703145) (lf 6241820749) (lf 3219847)) (node (lf 10404369013426501148690) (lf 175926223028272) (lf 55531981545509) (lf 3244351)) (node (lf 126455515504774) (lf 6241755205) (lf 1135039063399170220) (lf 3506533)) (node (lf 1450033) (lf 14295916691) (lf 3080313) (lf 136350046027806)))) (node (node (node (node (lf 2483200005) (lf 1736788) (lf 2483200005) (lf 2483200005)) (lf 132504104607919) (lf 52232641372183) (lf 16846119099)) (node (lf 3422740499) (lf 4362575931) (lf 6376087639) (lf 3408153)) (node (lf 106113677910161) (lf 55531042086981) (lf 128108608413863) (lf 3408201)) (node (lf 8560118009301034123400) (lf 7449862223) (lf 62129722499121) (lf 3506545))) (node (node (node (lf 4764803079) (lf 117661971955796) (lf 4764803079) (lf 4764803079)) (lf 3557187603) (lf 136904298930391) (lf 139104127525053)) (node (lf 696341) (lf 139101174472891) (lf 53332690051153) (lf 3227943)) (node (lf 55528894275589) (lf 56630687883271) (lf 132506789388457) (lf 3391829)) (node (lf 7315365933) (lf 6510223437) (lf 8892402629997261095088) (lf 3391869))) (node (node (node (lf 2751537159) (lf 138553498501216) (lf 2751537159) (lf 2751537159)) (lf 103916265447603) (lf 68725987057755) (lf 141304224686305)) (node (lf 118208171532435) (lf 11732417495893935505438) (lf 141302345441441) (lf 3211569)) (node (lf 56628003282983) (lf 180325276221448) (lf 13429788191944442740780) (lf 3408225)) (node (lf 7449468967) (lf 1080987069898670284) (lf 2056403) (lf 116557896908816))) (node (node (lf 87420906365063) (lf 105565532881064) (lf 139103322218715) (lf 3293443)) (node (lf 6241345557) (lf 106115557171361) (lf 1603336999258325028) (lf 3375425)) (node (lf 26940786647049) (lf 14027432133) (lf 62129856897103) (lf 3424615)) (node (lf 35737416605737) (lf 46734814781461) (lf 141303956299961) (lf 116559507521576)))) (node (node (node (node (lf 10000343173) (lf 1884262) (lf 10000343173) (lf 10000343173)) (lf 132503030833321) (lf 1540282755446259734) (lf 1711436586065690716)) (node (lf 10403111059) (lf 8389107771) (lf 6376054815) (lf 3522841)) (node (lf 105563922088080) (lf 117111747289221) (lf 9076870068535266394278) (lf 3539273)) (node (lf 163831125229612) (lf 14966989007) (lf 1657386792661942320) (lf 3424627))) (node (node (node (lf 4765048839) (lf 131955623329876) (lf 4765048839) (lf 4765048839)) (lf 12550824083) (lf 1794139) (lf 1139548160517701820)) (node (lf 3556941829) (lf 139101174472877) (lf 1585320401457348688) (lf 3408169)) (node (lf 99517413531813) (lf 127007486173319) (lf 1117020816129425576) (lf 3539285)) (node (lf 15906250925) (lf 7584096337) (lf 1007715) (lf 3506557))) (node (node (node (lf 2751602697) (lf 138553766936676) (lf 2751602697) (lf 2751602697)) (lf 103916265447573) (lf 8389369947) (lf 141303956250817)) (node (lf 153933104447496) (lf 105565935583390) (lf 9445746397715736690848) (lf 3227955)) (node (lf 1324114368627269638) (lf 1695949) (lf 139104396091597) (lf 3514795)) (node (lf 12819243183) (lf 6107603027) (lf 1728691) (lf 92369580261406))) (node (node (lf 113811198697607) (lf 4228358203) (lf 139103322218701) (lf 3449251)) (node (lf 1279072875734843412) (lf 7121298999747529801888) (lf 130307497435301) (lf 3506497)) (node (lf 1333091880732491784) (lf 15906480325) (lf 7449927759) (lf 3178861)) (node (lf 62126769446957) (lf 12544200348022960848916) (lf 1153058410315186360) (lf 126455112319016))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d62435c32f0831 0x21be34c886d8f52 0x18243254871897a 0x21d61ee841a90e7) (w 0x21de30f85c107f1 0x19fc34087bb0e76 0xc4427c876b0eda 0x170432548798a8a)) (q (w 0x21f63dc876890f7 0x168427c887f8f1e 0x1a1c3a0841e9103 0x221607288838d2a) (w 0x1d02443c0bd049d 0x222e38a88898f8a 0x1d5c446c7b90f6d 0x12f4448c61f111f))) (q (q (w 0x22562a784671127 0x225e2e985dd0a3d 0xc9a44cc5750c91 0x102c2068559005a) (w 0x226e1f686130c72 0x1a5244ec09b01e5 0x228620d889f9112 0x1032451c5c90835)) (q (w 0xfea452c6390bae 0x179c1a248a787ba 0x1f0a454c4290856 0x22b63da88ab8f8a) (w 0x10a621485d1085d 0x187c217c88d0f1d 0x2d412748af8b32 0x22ce2e482a31163)))) (q (q (q (w 0x1932327c5bf0c9d 0x20aa45ac6870f86 0x20d245bc6550ca6 0x22e645b88570cc2) (w 0x69a45dc5cd0c71 0x143a16cc2d905b6 0x1f143d148bd89ca 0x17c245fc5ef0f86)) (q (w 0x1d64460c67f0f4e 0x1d043e287349187 0x193e327850e918b 0x231e37287a90d4d) (w 0x1be2125c24b0202 0x1ecc39148c98f72 0x1f0c3e287549197 0xff2467c4c1119b))) (q (q (w 0x1e6c2e548d1918a 0x1f0c325479b8d0e 0x1b92469c6f70d0e 0x1e543a348d58f52) (w 0x171427b48d78ef2 0x236e3dc873691b3 0x22d43aa48dd8eae 0x237e3af875c916b)) (q (w 0x238e26088e18dfe 0x12fa472c8c90dc5 0x191a473c7cd11be 0x1ea439c48e98c12) (w 0x4041ff86a711d7 0x1a0c374825087ff 0x170432348ed8e7a 0x1f32478c41911df))))) (q (q (q (q (w 0x1d5c26148f38d06 0x1d5a47ac7370cfa 0x1e942f848f78f72 0x23ee304864891f3) (w 0xbc247ec6f905e1 0x59402748ff91c6 0x24063e286f6809f 0xbbc460c8c10df5)) (q (w 0x1a1c37b82ee9207 0x1f143da49058f86 0x242609f81a6920f 0x69a25fc48f097d) (w 0x8a4184490b8436 0x243e3e2878c921b 0x18ea488c5590c81 0x1a0c35449138bb2))) (q (q (w 0x245646184c08d53 0xd7436787530e51 0x17943004917833e 0x30c11e82669233) (w 0x247606180089237 0x23c61ca839911e1 0x18f248fc2bd0c79 0x1b42490c4530526)) (q (w 0x1e92368c19f0cf6 0x13da491c6e30f72 0xca420c49258b8e 0x24a630a81a6924f) (w 0x1a3a471c8e305dd 0x15d4326468f8f42 0x1a4e33d86929257 0x1b8a496c1b9034d)))) (q (q (q (w 0x157c320492f8f72 0x1cf43af86e89263 0x23b647683fc9267 0x24d63b687950e75) (w 0x1f0a49bc4f707fa 0x241432649019202 0x24e647282f0920b 0x1cf247ac8f50801)) (q (w 0x9cc2ff493b8ebe 0x132e265863c927b 0x1e9a49fc5430c81 0x1e924a0c6fb0f52) (w 0x1f143b9494391b6 0x251e307864a928b 0x11424a4c5c30c95 0x11fc26c494b8c26))) (q (q (w 0x253e2e483fc929b 0x1f0a367c6cf033d 0x2546324890f921e 0xd924a9c165032d) (w 0x255e224895586fa 0x1b8c32585c304a1 0x1be4343867d0f86 0x9024acc2ef0dee)) (q (w 0x9c40b4895b834a 0x23543dd495d84ea 0xac4311824f12bf 0x1eea4b0c0b508d6) (w 0x257c31149638f52 0x259e062891c92cb 0x4bc101893904a9 0x25a623586229273)))))) (q (q (q (q (q (w 0x25ae2b885b70ccd 0x18824b6c6090c45 0x114c311496f8c12 0x103c4ab840c92e3) (w 0x694226861892af 0xc8c18f896a92e7 0x35c00480c5081e 0x151441f431f87d6)) (q (w 0x118c413883b0cbe 0x22a24b5c6230c42 0x23243db497592ae 0x1afa4bbc2eb1193) (w 0x25ee37189798f72 0x25f636087a90df5 0x17824bfc37f0add 0x259412649818c2e))) (q (q (w 0x10624b2c2b108d6 0x1a1c3a08983891e 0x261e2e4824e930b 0xb44c4c0990011) (w 0x1134205840d0856 0x25d24c5c3eb0896 0x9dc4ae80a1013a 0x69430c497587d6)) (q (w 0x232c3c2498d82d2 0xb3c4c7c58306ba 0x1d163d487449323 0x265620c89938f92) (w 0x1c624cbc2d105dd 0x266e3ac89998f52 0x19c24cec4c106aa 0x4366899f8f42)))) (q (q (q (w 0x14140e2856e9343 0x7140cc49a38a02 0x69a4d2c56f037e 0x1ea436049a78582) (w 0x10424d5c7911353 0xae44d349ad88a6 0x44cf8724934f 0x224425c499f86ba)) (q (w 0x26be44786229123 0x242413449b18986 0x26d62df84f49367 0x1c5a4dbc9850e69) (w 0x69a4dcc7370f72 0x159428149bb8476 0x26fe30a85e0937b 0x4bc27b49c1847e))) (q (q (w 0x2716466864a9387 0x454088828b05b9 0xa2e33d86788223 0x14140df85af12fd) (w 0x9cc0a285030332 0x1784144826485bb 0x66410f81a70476 0x19ee2e284f28cf3)) (q (w 0x19f439b876907f2 0x271e3af874892ff 0x12f24e4c25904ed 0x272e3a086870eaa) (w 0x182430f49cd8832 0x27462e283fc939f 0xfea4e9c6130bc1 0x1b8a4eac4650182))))) (q (q (q (q (w 0x4bc27c48f791ee 0x276644784c293af 0x238417549db8c3e 0xc4441649dd897a) (w 0x278646e84bc93bf 0x278e40e85451041 0x239612788e505d5 0x12f24f2c3bf0985)) (q (w 0x10d42fe49e7935e 0x27ae10182ee93d3 0x27b60ee818502d1 0xbc44f7c8c90c41) (w 0x1944ce49f1854a 0x27d619489f3877e 0x27d24fbc48f0fe6 0x16ec41049f5891e))) (q (q (w 0x27dc4fcc343073a 0x27ee026816903ba 0x191c31085930981 0x1a0c3e187b70eba) (w 0x1be437f86870cfa 0x18824fec6090dee 0x11ac25e49ff8a9a 0x146c4fd88189403)) (q (w 0x1d7c38e4a038a2e 0xd54503c6c5140b 0x282610183bf02fa 0x1edc32385950c41) (w 0x1d5c343867d0f86 0x27f426082f10eaa 0x182440282a5077e 0x6144fc8815091e)))) (q (q (q (w 0x2064501827304ea 0x1f0e28b851b009a 0x39c34fc6850d3d 0x280e4f4881693fb) (w 0x1f0e28b85e30f86 0x392505c06506a9 0xf142604a0d8192 0x28461588620941f)) (q (w 0x145c509c5e30bfd 0xc4420047c38f86 0x285e18883f8942b 0x130a50cc0b71429) (w 0x9cc4024a1b875e 0x287e47587ba943b 0x150c185861f0802 0x2852510c5030a0a))) (q (q (w 0x288e3dd867f0e72 0x289631185c107f5 0x19fc34187bb0e7a 0x2072372c6e50dd2) (w 0xa9451086231446 0x9d40c188150c12 0x2f423185190bfe 0x178c28b893d100a)) (q (w 0x288e50a881c8e7b 0x19c633986710001 0x172433f873907f5 0x1b94311824f0f76) (w 0x10044dc83508ce7 0x28a634b80e6944f 0x26de1ee89b707f5 0x5ec4bcc9790e6d))))))) (q (q (q (q (q (q (w 0x20b4515c3110802 0x9442e483fa945b 0x18241588672945f 0x28c63e180bd08c6) (w 0x16ca438c87101cd 0x1514400834f075e 0x1c5c3dd861f0a86 0x1cdc39c867d0cfe)) (q (w 0x28843fe83110802 0x113c0524a33824a 0x5342f080090c32 0x2960d2825904c2) (w 0x17fc30d8169100a 0x17f421d8421084a 0x13425a85e31442 0x118c1fa85190a2e))) (q (q (w 0x182451887c30e7a 0x113e0328a2a884b 0x15c251ac7f1101a 0x15c62da85bb06f6) (w 0x216c51bc0651411 0x200251cc7fd105a 0x15c451c8879089e 0x6840ee8a3504e2)) (q (w 0xca421285ff02d2 0x145c02681550bc6 0x1cf4231861b0a36 0x2882212ca310f86) (w 0xd4a227c4630c12 0x1945144a358622 0x6840ee85709477 0x203413881691472)))) (q (q (q (w 0x18245194a3d82aa 0x100439b867d1476 0x113c2ff8a3d0622 0x178c1948425024a) (w 0x146428d8517009a 0x1f0c39e84630c36 0xebc2dd44259462 0x1f0c05b8424889f)) (q (w 0x1cf624789cc884b 0x5343e1c3770649 0x187c2a185030b6e 0x29434b8a0c9463) (w 0xd943db83f10cfa 0x14142a1855b0c3e 0x296304861b0a02 0x32424283db1151))) (q (q (w 0x1ce407284bd07f2 0x19f433f86970eae 0x28c4454c7b70f76 0x1fcc03280a50616) (w 0xfd4304816904ee 0x1f0a052c2e308c6 0x1f0e28185b7005e 0xd944c0c3f11301)) (q (w 0x28c62ae855b034e 0x178c05281dd02d1 0x12d430d82e30cce 0x1941a940a58bf6) (w 0x28ee188880c9467 0x28f605e82a50ce5 0x19fc2db87591435 0xd4c30f87190a86))))) (q (q (q (q (w 0x118c19480651152 0x286e368878a9153 0x22a630488a90fe5 0x28fe1d785430b6d) (w 0x1d5c3dd84c30c3e 0x1cdc39c867d0cfe 0x3240704a4188c6 0x2916188881c9487)) (q (w 0x2940b481dd1152 0x146428d8517009a 0x186c17186670676 0x287421285fb096a) (w 0x2962318609147a 0x1fca454c3710c3d 0x20140a2834d02f6 0x19f435f87570986))) (q (q (w 0x150c092861f0f6e 0x145c0aa85010a0a 0x291418584630a32 0x291e2318609147a) (w 0x8ec524c0bd1009 0x28c452081a70802 0x28c623185af0aba 0x140428181810f85)) (q (w 0xfd42f181631462 0x290405b84008f87 0x1f0c0b481dd1463 0x146428d8517009a) (w 0x199c231833b0c12 0x291c25a861b05c6 0x19fc38c834e8f87 0x29362618a4b8eb2)))) (q (q (q (w 0x1b02527c0a70801 0x1b1a360c4c310da 0x28f440246c78d0a 0x19e2436c60908c6) (w 0x220c0c181030e 0x6045184187847a 0x606304816308c6 0x19fc38c806506a1)) (q (w 0xebc26187f30eb2 0x6040b481dd0b6e 0xca443686030842 0x146c28b804d0bc6) (w 0xb8c33384630a32 0x60652384b50c36 0x20722dbc163034d 0x19fc2e2876b09e6))) (q (q (w 0x187c52087bb07f2 0x1f0c0c085430b5e 0xb8c33380a5148e 0x186c28d8517096a) (w 0x2962318609084a 0x201c2a2865f1021 0x1d642614181901a 0xd5433cc7190cfe)) (q (w 0xd52518c3bf0f87 0x291e0328a41877e 0x205432f89e51041 0x187c3db867d0eae) (w 0x118c30485010a86 0x1a1634286ea94a3 0x2f441083bf11e9 0xc2c40a88050cbe)))))) (q (q (q (q (q (w 0x187a375c46314a2 0x1ce44f1867f0f76 0x1ce640a8a230cbe 0x1ce24d0c9a1033d) (w 0x29462318609017a 0xefc33e8717069d 0x197c30f88110f6e 0x294440381811476)) (q (w 0x146428b83290dd6 0x29421284630c12 0xe0404387dc8303 0x1b41d783bf0782) (w 0x140c01784c3064a 0x1eec30f85430a02 0x1bae0ee81e30eb2 0x194528c0b701cd))) (q (q (w 0x29562a1861e94a7 0x19fc34c8a530fe5 0x118c1fa86090dd6 0x1bae02681690cbe) (w 0x8c529c37f0649 0x51416e85030a0a 0xd844c685e085bb 0x2419283f3047a)) (q (w 0x1342808503005e 0x78c0ee808694af 0xa437581690faa 0xc941d783c10046) (w 0xca4185837f06a2 0x1940b883f5009a 0x187c3db867d0e2e 0x1bae30484630a86)))) (q (q (q (w 0x268c52cc65f1029 0x5a40d2861906c2 0xfcc11e85e10c36 0x178c282814d0012) (w 0x197c37587f48c33 0xdfc0b481a10ade 0x145c02682dd0c32 0x109430d83f50a32)) (q (w 0x295a16ec181014a 0x60416e8503028a 0xfd428c85170bc6 0x1b040bc41818c36) (w 0x28243ee82010782 0x2824408417980ca 0x141216ec065100e 0x1b9412746198616))) (q (q (w 0x28f415280bd0b86 0x1bae1df834e8d83 0xfea366c6cd033d 0x170c2e4861f143e) (w 0x1c96392835c8fbb 0x1ce251ec2b5034d 0x10942318609014a 0x61a052c0b70302)) (q (w 0x60613682670286 0x26ca0c3c8c90c51 0x188a144c5d90512 0x1edc1fc87398b82) (w 0x1e4a4d9c67d0e6e 0x295e3ad87938f2a 0x293252dc4c30b42 0x1ff4526c3bf0622))))) (q (q (q (q (w 0x297e188834e94bb 0x39a530c9ed0b75 0xfcc4e04a6380a2 0x51c0a08009034e) (w 0x299623288f49383 0x299e37187b90d2d 0x190412e81c1029d 0x1404017832506fa)) (q (w 0x27260c189c894d3 0x114c1bc808702f1 0x1c5a535c6410b6a 0x28cc27c8a6d90fa) (w 0x157c42d831114df 0x840138a6b0a86 0x29ae51b812502a6 0x2202538c56514d1))) (q (q (w 0x1f444008207078a 0x84188808714d6 0x54c51c81e303ba 0x18b41c3837b034e) (w 0x5542a1856b0abe 0x18b630a82e3024a 0x200403280b71455 0xde42d98a39149a)) (q (w 0x542440c32908a6 0x1904515c25d0382 0xd94538862d1102 0xb8c4e485e10c26) (w 0x4941fa81550652 0x28b2316c5ff0306 0x22063fa80b700ca 0x9c40a881a102d1)))) (q (q (q (w 0x114c44081518306 0x5545348a2b0c82 0x22060c1812507ea 0x20b44ef8a6f0fe9) (w 0x5460c1812502a2 0x27240a7800512b9 0xd9430985e104b2 0x150c0e281510aca)) (q (w 0x134194862d1102 0x17f421085ff0306 0x146428d85170bc6 0x1b1c0bd41518676) (w 0x18b651982598e3e 0x20c403282591481 0x253c12842598fea 0x19f437187371103))) (q (q (w 0xb7405e80e70d2e 0x1b404342dd80ca 0x1b601783770702 0x49412c8a371041) (w 0x1194526495d8652 0x60c4ae87f29393 0x5540a886550ca2 0x28ae185850092bb)) (q (w 0x964516ca370fe5 0x195409281550652 0x18b212cc1510ca2 0x18b60328a390622) (w 0x18ac0b4895b0bc1 0x140178501029a 0x714515495b8bc6 0x494316814f05ba)))))))) (q (q (q (q (q (q (q (w 0x1b4232817885bb 0x14041b281e303ba 0x1784315861302d2 0x256c00482dd047a) (w 0x96441888010c5a 0x146402681550652 0x194432a81250676 0x2574301842102a2)) (q (w 0x69a036c5170bc6 0x5e609f823d137e 0x13dc2e28a4907f9 0x1c5c33e87370ed2) (w 0xefc522881d14be 0x20844e0817903c7 0x1342f183290012 0x5e60b181250a32))) (q (q (w 0x50c0a381e31041 0x180c210806d02f2 0x4940a8865112ba 0x1b628b85e30652) (w 0x29120a8c0bd04a1 0x16d41d788f50ab2 0x17fc0c28a6108ca 0x13405e88210ca2)) (q (w 0x5e62f185170a36 0x2dc2ac8a3b11e9 0x29842da83af08ca 0x204432885ff030a) (w 0x145c02685e302f2 0x9d42ff41798a36 0x194441041e38caa 0x145c0bc893d04b3)))) (q (q (q (w 0x272440e41798bc6 0xd4430c882c85bb 0x1c6a1a8c3bf14be 0x18b634d86198f2a) (w 0x9021a8c0e706a2 0x18b407340a38146 0x256e18588f48ed3 0x256a4aec9b907f9)) (q (w 0x2dc16e850508ca 0x145c1948179077e 0x20520bcc06d0a32 0x1cdc20042dd945a) (w 0x14143ab830b0cfa 0x119405b8a5d0986 0xd424adc3bf146e 0x256c3fa8065016e))) (q (q (w 0x146428b832902aa 0x2942036c17900da 0x290438d86810d36 0x29021a8c7f100ca) (w 0x1fcc340c0650ed2 0x17fc1388351017a 0x178c194806d0caa 0x130a036c1790a2e)) (q (w 0x1c6e073835190de 0x24e24adc5670a05 0x119425e49398546 0x178c12c85fe937f) (w 0x1945228a269383 0x272622980b70fe6 0xca413880a308a2 0x184c0268169034a))))) (q (q (q (q (w 0x95c4e4863c9457 0x184c2f08a2b04ee 0xebc2af855906ca 0x17ec4108a610b6a) (w 0x146c2f183290846 0x1340b481dd0676 0x14640bc806d1382 0x9642fe41798a2e)) (q (w 0x145c2f1817904b3 0x108412c417980da 0x145c2f1806d02f2 0x5e646d869680db) (w 0x212cc46107f1 0x1002210c66b0cd2 0x1b4412466988ca 0xca44db406d814a))) (q (q (w 0x1b0a052c0b708ca 0x26de34d86c38f2a 0x1d263a488f30c8d 0x542479c9850ea9) (w 0x1f743e089858d0a 0x1ea434c47dd8c3e 0x3844e4c6fb1383 0x1b405288189457)) (q (w 0x10041a684c280db 0x22cc4ea40a581ce 0x28e606887e2945b 0x209c21a89fb1051) (w 0x1fe451b884a9483 0xe7419d85bb146f 0x280c1a14a4d8652 0x146c0268155149a)))) (q (q (q (w 0x280e28b85e300da 0x280c4fdc41513f5 0x146c0ee81631482 0x145c2f185fd00da) (w 0x160c1658a1a9407 0x286e323864b03b2 0x94252ec0b501cd 0x39a530c0e714ce)) (q (w 0x1340b44a6980b6 0x27e2501ca0314d7 0x22cc20c4a6f882a 0x1a1c33e87410dc6) (w 0x13043aa875714e3 0x20544028a73877e 0x6145378329091e 0x146c0268a0304e6))) (q (q (w 0x61628b85e30bfe 0x2062501c06d102d 0x17f40c28a03086a 0x20620c2c5170bc6) (w 0x17f421a89f913ee 0x6140f189ed102e 0x145c02685e30bfe 0x20620c2c06d0a36)) (q (w 0x11e41b241e3891e 0x103c206837d13ef 0x27de24089f693f3 0x264004802d0816) (w 0x10d41f5842b13f2 0x29be02685e30676 0x20a20f1c48503c6 0x292c2604a37946e)))))) (q (q (q (q (q (w 0x25407e4a4b877e 0x1a24346807101aa 0xd94335866f06ce 0x67c25786c90d96) (w 0xb2c16781ff0fc6 0x44019806105a2 0x38407382eb05e2 0x1b8c34c86ff04aa)) (q (w 0x19f433f86830d4a 0x13043ab87590eba 0x29bc15180b5077e 0x206440288210676) (w 0x195440a865103c6 0x201453988208cd7 0x1944194866b102a 0x61432a8a0303c6))) (q (q (w 0x9cc4d3818083c7 0xfac4fc466b82c6 0x2082337c343086a 0xca40b88a3713ea) (w 0x1954337833b02aa 0x78c02689670ca2 0x2002337c1851406 0x19ac0aa832905ba)) (q (w 0x280c0f189670cde 0x1340c286550ca2 0x10440118008830b 0x9a40cc85df047a) (w 0x259c0c0813f0376 0x50c1f7800883c7 0x26ec4b382690bc2 0xd7c1b1848303c6)))) (q (q (q (w 0x180c14484350686 0x178c0b182730302 0x1344b385190a2e 0x61425a87f30303) (w 0xa26191850483c7 0xb1216ec9f51031 0x109416e88210cbe 0x6840f18185104a)) (q (w 0x9c416242dd834a 0x178c16e84350c06 0x6940d081850a2e 0x130c1d7831e85bb) (w 0x19fc11e875901b6 0x39422586990bc2 0x114c1be80c906ca 0x103c215827100ca))) (q (q (w 0xfac4ab8603081a 0x178c19d89e9086a 0x146428d8517096a 0x78c0268967030a) (w 0x29320f1c1dd0342 0x5542fd8a4113f6 0xd0c036851b0a2e 0xbc004431f809a)) (q (w 0x177c1f7826b0cd7 0x19be4b3840d0826 0x177c11e866b0821 0x19bc18f826704da) (w 0x6140c0804d12ce 0x78c16e81dd096a 0xd7c25a81850906 0x1340f1834306c6))))) (q (q (q (q (w 0xbc2418410863f 0x9b42ef823d0012 0xd8c18f827104ce 0xb740f1834306be) (w 0x12d40c2804d12ce 0xb764e480e483c7 0x5a218fc06501c9 0x13425a818103c6)) (q (w 0x1b60368817030a 0x6064c185c912c1 0x28fa0f1c0b901cd 0xbc4260862103de) (w 0x19be37b87550f6a 0x263233fc12f02f5 0x9d44ba85e11316 0xfac21a804d102a))) (q (q (w 0x324242842a8d07 0x1a5c3ab80e1097a 0x11ac31187b70cfa 0xfac41282a5016a) (w 0x2092341c4350d06 0x10d430186830c12 0x146428b85e30676 0x1a0e501806d030a)) (q (w 0xd7c4d1830b0dd5 0xd0c38a85910652 0x61428c8517009a 0x6063a081808a33) (w 0x1a3640c86090652 0x1ed428c89e31421 0x18242c8868d0d0e 0x14663418185104a)))) (q (q (q (w 0xa9433786870301 0x1464410865f102a 0x20943048819091e 0x146c28b83290d06) (w 0x170c3114181830a 0x19f437187b7049e 0x146631680e48a2f 0x279a337c48f13e5)) (q (w 0x194073467d88d6 0x19fa343c0b50d07 0x123c3fc468d80ca 0x1a961f1873c8d33) (w 0x60440246e388ae 0x1094412406d80da 0x1d82036c18500da 0x12f4053818193fa))) (q (q (w 0x10963048624830b 0x16ea312c7c50d79 0xac44f3473d8ca2 0x1ede304875d88d6) (w 0x10aa3fcc5450c3d 0xa342f0495787d6 0xabc310428f851e 0x232c3a749618a9a)) (q (w 0x804178474f86ba 0x25d63df87f89197 0xb124c5c2bb1479 0x2242162c1a1034a) (w 0x1514304898d88d6 0x243c2cd49bb877e 0x26ac0be49e38c8e 0x27d651582f093e7))))))) (q (q (q (q (q (q (w 0xbc24fcc3eb081d 0x1f143b349fb8556 0x127c168864a9407 0xac423886729423) (w 0x28ae2e384f48ce7 0x287c3114a3784a2 0x30423888a7147b 0x10d43014a3f8562)) (q (w 0x5f44db80e69483 0xcec21d4a4d80ca 0x29ce032817c94df 0x107a4a8c9510b35) (w 0x143a53ac32f093e 0x29e620e8a778b8a 0xc1c18182151315 0x2dc23888a694f7))) (q (q (w 0x18ec27e826494fb 0x18042e685d309fb 0x10dc48c4a7f8c0a 0x17640dc82649233) (w 0x37a540c1bf0c76 0x28f41fd4a83913e 0x1824542c471147b 0x2a262ba8646950f)) (q (w 0x245a545c47107f5 0x37a074c0e901d6 0x1ea43e440eb82f2 0x2a3e21c8600951b) (w 0x14bc548c65d0bfd 0x13a42914a938bc6 0xd5a54ac5e30a56 0x3ac1fe4a979372)))) (q (q (q (w 0x2a66330891881d7 0x109a54dc9630ed5 0x10cc4fc4a9d8952 0xfc42528426953f) (w 0xc4446c83fc9543 0x2a9606480de9547 0x2a9e27985bf0c3d 0xfea554c0b7150d)) (q (w 0x141a555c875118a 0x241c3b94aad8616 0x13942a285110c42 0x145446b841c920f) (w 0x8ec0a98264955f 0x18b406f4ab18346 0x1ee43ba462d86aa 0x2ad61d2858c9567))) (q (q (w 0x245a55bca6d06a5 0xd4a55cc57f0b02 0x1ea43c8488b9116 0x2af63c6859e9577) (w 0x241e3048575120d 0x143a55fc87f0b35 0x15d42cd4ac18aea 0x2b162df850e9587)) (q (w 0x1daa563ca1f0c4d 0x1d7c3b7476b8f52 0x2b2e49a84f29593 0xb62546ca8d0eed) (w 0x2b3618183090446 0x1cda3bcc7950ef1 0x28ec1fe47379566 0xf2426f4a3b87ba))))) (q (q (q (q (w 0x2b3e25584de9567 0x2b461e484a909bd 0x1882312c6250ee5 0x2a6c31347738a8a) (w 0x1e543b6462789f2 0x178c29586028edb 0x1c6655d87189537 0x262c16c81dd060d)) (q (w 0x88416c41dd8576 0x7b255dc3030612 0xb6410a8ad380f6 0x2aec15d898b03ba) (w 0x188c4b187a683bb 0x258e30487a78bd6 0x107c56ac8890f45 0x258a56bc32f0bd6))) (q (q (w 0x22fc4394ad988e2 0x255e219895695b7 0x9b256ec30b09ed 0xfea56fc01f0042) (w 0x18ea4a1c5eb1286 0x127c56d4ae18ab2 0x1d06501874095c7 0xcbc188841d09ee)) (q (w 0x77c4964a0389ca 0x2b960228522925b 0x99c136823b1259 0x1eb42f5492d8612) (w 0x1c761aa871d0ebe 0x168256acad50bd5 0x992573c61f085e 0xf0c1ab4ae98bba)))) (q (q (q (w 0x2bb62ee826895d7 0x2577c37b09c1 0x1824573428b8516 0x2bc6031835695cf) (w 0x2bce14982c70605 0xb1c16c8ae30fc5 0x2bd6197851495c7 0xd5257bc4710c45)) (q (w 0xf0c2ba859f0e32 0x2bee272851095f3 0x27ba57ec95d06a5 0x1c0c3804aff8a8a) (w 0xbb63e782ed0e03 0xcbc580c4e50a25 0x2c16303863e9607 0x127c50889930835))) (q (q (w 0x6e41184b078c12 0x15d41978aae8463 0x2b26564869c955f 0x2c2605b83dd150d) (w 0x2c2e08d82d9060d 0x10323bbc7a90eed 0xadc0d34b0d88fa 0x3045454b0f857e)) (q (w 0x2c46274851c9517 0x28fa555c3dd1555 0x18245084a3f8c12 0x2c4e16889029423) (w 0x219258ac2ab1049 0x88c1844b178556 0x17542834b198576 0x24b41814b1b8c72)))))) (q (q (q (q (q (w 0xc4442f492d857a 0x9c0e18152963b 0x27a62f289e88387 0x2902051c28d0145) (w 0x34453a428d8bca 0x29d61608a809483 0x2aea339c0c10ce5 0x12744784a81822e)) (q (w 0x77608b81dc91e3 0x233bc6770001 0x19d4000466d8cda 0x19d6364819e8003) (w 0x76a0cfc6cb033d 0x1b7c11c41db8da6 0x1b26390835c8473 0xd72365c72306b9))) (q (q (w 0x1ca41ae46d38e4e 0xd76395835c8dbf 0xe6a1bac72d06e9 0x1ccc1f4439b8e5e) (w 0x111e3a6844687d3 0x139a390c76509cd 0x1e742e544e78ec6 0x172e3cf85ca8e47)) (q (w 0xe6a356c7c50d59 0x1f14223439b8f8a 0x1c8e3dc8722888f 0x172a345c7950d15) (w 0x1d7c34e45cb8f52 0xdd63af83748d3b 0x76a355c7030d55 0x1ec438641db8e06)))) (q (q (q (w 0x19d63d886748e07 0xfa2364c7b10d91 0x1ec427343e98f62 0x19b63d9866c89cf) (w 0x1b2a0cfc7b3033d 0x1e8435846cb8f66 0x1ade3d086b68d63 0x1c42383c7a10e0d)) (q (w 0x1e8411c470d8f42 0x63c480008473 0x1c22369c7890da5 0x1d4c3a847098ea6) (w 0x19de3a986768e23 0x1a8a36fc7530dbd 0x1bd435d46a38dea 0x1b7637a86dc8d77))) (q (q (w 0x28da37ac3611135 0x23041784727825e 0x4bc492824c8e53 0x8dc11a89a08e57) (w 0x954127812d0e5b 0x24bc43e872a8e5f 0x1dac515824c8e57 0x18843e087bb0d0a)) (q (w 0xb0a399c12f0a8a 0x18e42de8615043e 0x1d3629b85590c82 0x1d462b681c90c79) (w 0x1034209837f0bae 0x93a3a9c47d114a 0xbaa3afc5ed1246 0x245a3b1c5ef1282))))) (q (q (q (q (w 0x13d427b81af06e2 0x1e26197880e8ecb 0x107c1f283310ce1 0x50c13447958836) (w 0x1d463a886388f3b 0x13d23cfc3c909b1 0x16fc3d0c6e70eda 0x15140978733049a)) (q (w 0x1ec622984bc8f53 0x1ea23d9c30b0821 0x1922399c7330b86 0x32421647a98ae6) (w 0x1f161948a468f73 0x99244dc3af0119 0x2ac411d88c18056 0x29d40ef81a71247))) (q (q (w 0x24b649683090606 0x25061f083df133d 0x23d2515c3bf06ad 0xd5a51bc465016e) (w 0x5e420047698ed2 0x2dc558c0e702f3 0xd5a58fc4651577 0x49427b46798cf2)) (q (w 0xfe405385c504da 0x7142b64b218802 0x236c43e8b209647 0x2c9602989409643) (w 0x9941c1c3831645 0x17342e9863b0c7a 0x236c4a7824e964f 0x6fc494494f925e)))) (q (q (q (w 0x1802494c6410c7a 0x2682594c5e5086a 0x166a595c15702b2 0x24b2596c5430ae6) (w 0x7140a9492d857a 0x176413282670056 0x99a597c6410c7a 0x69a491c23b1246)) (q (w 0x251a110c221042a 0x151c1ae49478912 0x2cce2a385989663 0x12f259ac0b301cd) (w 0x80c178448b8916 0x1fac08b87da966f 0x35400086908fb7 0x2b43f5c03b0d23))) (q (q (w 0x39c072817d0176 0x2c9259cc6c70d3e 0x1e042ab4b2580b2 0x233425e4b3b8dbe) (w 0x11542448947167b 0x2d0636187aa967f 0x122425e45f58bea 0x122a5a2c4551687)) (q (w 0x32c070448b88aa 0xfea5a4c0ad168f 0x1d5446d88ab10f6 0x9aa5a5c4bd0eae) (w 0x18f25a6c0a7024a 0x11645a14b4f8c2a 0x2d461c080749687 0x5f405480b30fd5))))))))) (q (q (q (q (q (q (q (q (w 0x1b1c34f80e701ca 0x121432547eb80ca 0x2d56032817e96a7 0x191a5abc0a90ced) (w 0x13945604b598f96 0x184423089169583 0x193432584b90af6 0xc441ab4b5b928e)) (q (w 0x150c2cc4b5d80ca 0xed41dd8b2496bf 0x2dc26180e707f6 0x237c3d7869f08ca) (w 0x17cc3d288db0f5a 0x11941dd84c2964b 0x2d8e169864a96c3 0x2d9602980cf01c9))) (q (q (w 0x205a5b3c1170fa5 0x29c4d64b25964a 0xd5c07384c30616 0x3924d6c065077e) (w 0xfac4d64b698f72 0x1a7c3d68a0511be 0x2c9440c85f30f5e 0x18243b949ad9046)) (q (w 0x2dae24a84c0964b 0xa7c5b6c60d0c45 0x2dc62a689ce96df 0x273a5b9c88d139d) (w 0x3640044b758a8a 0x74c3244b7781ae 0x74c3264b7983a2 0x181c3d44b7b83a2)))) (q (q (q (w 0x2df613e826c8f53 0x14c072803b02f5 0x15525bfc6c70d3e 0xc123bfc6c90efe) (w 0x1dfa5c0c56105b2 0x160c3234b83835e 0x6ac3b285bf09ca 0x1b5c3c2820d033a)) (q (w 0x19d436a4b858d96 0x13e236ac20d0ceb 0x1ea42dc4b878032 0xb1c16c85610c76) (w 0x1ea64108659060a 0x1552398c6c90e61 0x2d9c3d44555835e 0x22ac0f782bd0fc6))) (q (q (w 0x17cc24a83af0f46 0x237c25e84c30782 0xd723d4c5f30f5a 0x1ebc5bf80d50d26) (w 0xd7416586d08d27 0x20540f882eb1713 0x4940d58b7d0526 0x39405380910d26)) (q (w 0x5c403283b701ce 0x17cc3d7869f0e02 0x1a4e2448495071a 0x8e614082390d99) (w 0x1a4a140c1e5134d 0x130c25e89ad0f52 0x1a4e2f987ad11be 0x20923d4c5830c91))))) (q (q (q (q (w 0x1b741ae46938d26 0x6b42a7820d0dbb 0x1224248861f16f2 0x836446860912c6) (w 0x18245bc8299122d 0x13943914b8b835a 0x2e2c1e0820c971b 0x258c244861f0a9e)) (q (w 0x1e8c45589ad0c12 0x130c1c687a5111a 0x8362f987ad11be 0x25fa5c5c1ad0c51) (w 0x2db25c7c54f062e 0xda45534b918532 0x8343494aa78a9e 0x17cc3d688df097a))) (q (q (w 0x1a4e01e8512841b 0x2e4e0e981cf15f5 0x2e5602c80bb01cd 0x13d45cbc76d0f55) (w 0x25025ccc4e50be2 0x2e6e1fd8401062e 0xe445cec3970a1d 0x1a4e01d8692973f)) (q (w 0x3945d0c69f0f5d 0x19c436c4ba38be2 0x2e9627284f28db3 0x1c925c3c131170d) (w 0x32c3364ba78762 0x20825d4cb6501ca 0x2eae41288150cb2 0x2eb61b7837309f1)))) (q (q (q (w 0x2ebe39280a90ce1 0x19025d8c9ad1755 0x1f8c15e8b671702 0x7bc41288151042) (w 0x2dfa5b3c49508a6 0x2e1c1358691024a 0x29c04885430bb2 0x39407386410c7a)) (q (w 0x209440a805f057a 0x1a7c229849516ce 0x17cc3d2887d0f5e 0xe3c22c8b8496cf) (w 0xaf431e86070c8e 0x21f42298825102a 0x1e8c4558b7b0f4a 0x1eb446f84c106d6))) (q (q (w 0x176431e4b818be6 0x2e1e15e8b8584d6 0x2d9c26083c11701 0x1eb446f820d135a) (w 0x2e0a5b3cbb10be6 0xf41aa4b8186e6 0x39407380910d22 0x125425b81770262)) (q (w 0xb2c3c287a8896f 0x2e642df89170d96 0x1e9443e8bad09ea 0x12dc2f987a31156) (w 0x26b422084911702 0x28143d7869f041a 0x7dc0f885f30f5a 0x1b443c144b796ce)))))) (q (q (q (q (q (w 0x245a3d4c5550f0b 0xb2c22c8b838762 0x29c5be829305d6 0x5c4092817701ce) (w 0xb8c3d7869f0e02 0x13041b581f703e2 0x2eb62f987ad11be 0x1ea45c082cb128d)) (q (w 0x2e642df8a1a9763 0x1e9443e8bb109ea 0x2ec62f987a31156 0xb2c2df87a909e9) (w 0x2ec41c7864d0c8e 0x1e8c45587a510fa 0x13045d6836b0be6 0x237c10689ad096e))) (q (q (w 0x7dc0f885f30f5a 0x184432544b796ce 0x2e842f947a98596 0x2eb6272869296cf) (w 0x191a5d8c5430c71 0x2ece24884c1071e 0x2ed62a881ad0c41 0xd525dbc2cb05d5)) (q (w 0xb241754bb98762 0x11ac25b4bbb8532 0x15840a9420d841a 0x2dfc5a680e6896f) (w 0x20725a6c69f00a6 0x125425e420d841a 0x2ef61db835c96ff 0x1eba5c5c1af1715)))) (q (q (q (w 0x5fa3f5c5f30fd6 0x2d1a5dfc13100b2 0x2d1e36786770152 0x2d945a3812b16a9) (w 0xbbc13f869f0fd6 0x1b1c5df870105e2 0xbba5a3c5f30f5e 0x1ebc3808bc1859e)) (q (w 0x2d1e1068b470be6 0x3825e1c69d01c1 0x17d40be4b6796ce 0x2efc5d98bae8beb) (w 0x2d3445588df01ce 0x1e8c3d6869f0d8e 0x17cc2ec86070f5e 0x2eac41282bd0c7a))) (q (q (w 0x11642348065102a 0x5fa5a6c46b08a6 0x5fa5a0c5f31682 0x1eb25e2c0e7136e) (w 0x17cc1ab8bc7940a 0x8344d68b4c9793 0x16fc5d949ad968e 0x2d362428428968f)) (q (w 0x25fa27cc12509f1 0x2d325e5c36906da 0x8b43e94b4d8652 0x1e1c2c14bcd9042) (w 0x2f4616682ee979f 0x1faa5e9c6110c91 0x1eb446f84bd092a 0x8364d6820d0be6))))) (q (q (q (q (w 0x1fae207837d0905 0x21da106c20d1039 0x267a4d6c36906da 0x2e542458b651692) (w 0x1b7c3c0855297ab 0x2f663c5858297af 0x2e545b28b491341 0x1c0434f8bbb17b7)) (q (w 0x245a5eec1f703e2 0x122c5c889ad071a 0x1d843e084c3097a 0x7dc0f88bdd0e7e) (w 0xaa44d0448b88c6 0x2e545b28b49059a 0x1a7c17782f11776 0x118c25e87610e02))) (q (q (w 0x2eee01e8690935b 0x1b3a5dbc299176d 0xd5a5eec1f103ee 0x2eda4cdc4c11336) (w 0x1c044fd4bdf8e02 0xbbc4be817c97c3 0x2f96149896c97c7 0x208a5f3c2ab13cd)) (q (w 0x1c04175420d841a 0x2fae0ac851297d3 0xb3c5f6c2a70d9d 0x234c1754bef8596) (w 0x2fce3d4891697e3 0x29425fac3df07f1 0x2fde3b08a518d3e 0x2d2a4e4c9c901cd)))) (q (q (q (w 0xc541a94bf9816e 0x2ff61888b1e97f7 0x8b611681170609 0x191a5ffc1af09e9) (w 0xca42144c018ae6 0x14740f281a69807 0x15842ea86150a46 0x26b2602c6410c7a)) (q (w 0xc9a245c4950916 0x26b6206840f06fa 0x120a603c0050186 0x25dc4b6448386c6) (w 0x302630a863a92ef 0x39a59ecb3d10e5 0x158431d4c0b9592 0x36a606c1a7134e))) (q (q (w 0x303e21584270096 0x17941f58435180e 0xce44cc83529823 0x2ea45ea870f0eb2) (w 0x1cf25d4cb65172a 0x1934177857303de 0x1a544e088ab0df6 0xebc285852f1752)) (q (w 0x12544cd83b70762 0x2d245ca86709753 0x2e0425e4b6596ca 0x1bec3ac84f305de) (w 0x2d9434b89c110fa 0x207c2728b3f0e4a 0x20941d883b71752 0xb4424a848b1336))))))) (q (q (q (q (q (q (w 0x1f8c6088817148a 0x834032881d0b22 0x2d9618583528917 0x1a6c0628619081e) (w 0x36419480e50012 0x301c21584270192 0x2e062f283eb086a 0x4ac15485510c4d)) (q (w 0x205c5228b1e8c4f 0x1942458b81172b 0x18244f3448b841a 0x2c7a5eac4951753) (w 0x2052609c82713be 0x2c5433e448b8916 0x19f64128609104a 0x1a7c5b44c15890a))) (q (q (w 0x192c25987cf0746 0x2da62428607089a 0xc1d5816d03d9 0x168c224832706ca) (w 0x18f4207855f0b5a 0x2ca412b825b0c76 0x178411d82df181a 0x27a429784eb16d2)) (q (w 0x1f8c1688c150ca2 0xfac40a85e5096a 0x2554207416d886a 0x12044984257881a) (w 0x2ca412b825f06ca 0x12bc258867d0ca2 0x12141f5843502da 0x5c42458b95102a)))) (q (q (q (w 0xbaa0b6c065041a 0x122436f42df93de 0x1224392448b8922 0x11945fc44eb8922) (w 0x103c22981848b47 0x6161f584350816 0x19f61f584350819 0x28cc07283290f71)) (q (w 0x238647084bc8f73 0x18645238b810fd9 0xca406480e50d36 0xfac21a84270856) (w 0x26dc07247ed8bca 0x61430c8b6492ab 0x32407284950d36 0x1fb4213842b0652))) (q (q (w 0x179440b83eb086a 0x2d7459c871e936f 0x27be5fe885a8e3f 0x80c1df871f1039) (w 0xefc471471f93de 0x238e16889ef0406 0x1944db871f092a 0x26724dbc20d02da)) (q (w 0x1fb42138329092a 0x304c2f283eb086a 0x1944db8831077e 0x266a4dbc16d041a) (w 0xefc59cc1850616 0x2da603288171042 0x266a38fc8e30e3d 0x20c44ef88e3877e))))) (q (q (q (q (w 0x12140328b690e3e 0x5b60b6820d136e 0x1c7e60881030fd9 0x262a3f6c39d07ad) (w 0x2a040ee8a7b03d2 0xef426141dd822e 0x26de5948816877b 0x2ff24efc2710cbe)) (q (w 0x85c0d34a7b80ca 0x29ec40e42238446 0x277e106816d13be 0x2da606483290861) (w 0x99c07283530bbe 0x2c8405386970e2e 0x1c7a5c0c3111562 0x21bc260471f80ca))) (q (q (w 0x118c4124b9581ce 0x2fe6032881d1702 0x118c261888f12d5 0x216c42f83bf0c12) (w 0x205c5fc829314f6 0x1c7c13882e30bca 0x277c0b6820d0caa 0x83413889b68e3f)) (q (w 0x10c42ef8266911f 0x39407380c9014e 0x130c19487610d3e 0x2e0442d83bf0f86) (w 0x5c45fc8b2f08a6 0x118c4d845df80ca 0xefc53d885f0c12 0x177c14982bd13de)))) (q (q (q (w 0x179438f8065111e 0x277c106816d04e2 0x1a7c4cc87b88bbf 0x11ac25e87610eb2) (w 0x6141df830b10d2 0xfac21a80651672 0x61632a84850bca 0x224238fc9ef107d)) (q (w 0x1514073896b01f6 0x210c34f888d0c12 0x130418887610eae 0xb8c38f83bf1336) (w 0x2fdc26047b98caa 0x1ee442d883b077e 0x616242818500ca 0x1c7e38f831111c5))) (q (q (w 0x99c39082330b95 0xf405383f70516 0x1a7c07280e70122 0xc4c3b087590526) (w 0x266c260899d13ce 0x217c1df860908c6 0x18ea1fbc71f10b6 0x99c13685d90706)) (q (w 0x1d8434f80e7014e 0xaf45978453097a 0x194447850b07ee 0x61459485ff0a7a) (w 0x9c44ef85df090a 0x8342f2817102da 0x2c8414989b282db 0x118c2a2897e830b)))))) (q (q (q (q (q (w 0x61e0c382f0841b 0x28da1c1c8c905e1 0x7940b443f78616 0x103a0b4c5230a3a) (w 0x23741fd45cb8186 0x99a38fc4bd0bbf 0x237c25e47219182 0x2bec0b9859a8f73)) (q (w 0x23063c9888f89ea 0x191a471c3f30011 0x9aa4b5c4bd119a 0x12dc132497f8812) (w 0x17342e9863b0e42 0x13942ba888e896f 0x223e1d0858c8e43 0x206243cc46310f1))) (q (q (w 0x154072416d82da 0x277e5c982ee936f 0xc9a4f7c329084d 0x15419c4a7b86fe) (w 0xce41a74b39869e 0x2ce659c83569703 0xfe25c9cb9f0981 0x6525cfc76f1276)) (q (w 0xe2c2874bf780a2 0x2e4e5c98bf9871e 0x13020fec1fd05e1 0x6d409c44938926) (w 0xc6405d840097fb 0x304e46184bc9823 0x1eb260ac2a50c41 0x11ac4494c1791be)))) (q (q (q (w 0x306e1e084c09833 0x224045801d00e9 0x15d430488ae803b 0x15d430489e2915f) (w 0x3076329860093c7 0x6f4012838500e9 0x2542012c0850116 0x132a4a8c5450c12)) (q (w 0x195c31c44cb898a 0x308623e8412983f 0x193a611c5590c71 0x61447c4c25858e) (w 0xcbc57c41858622 0x25c6149897091f3 0x2b9257cc5430a11 0xcbc4ce4ae58086))) (q (q (w 0x1d54444841a984f 0x11ac6094c29897a 0x79428d816a9827 0xefc48a416b809a) (w 0x245632a86008a37 0x1682615c6510c01 0xe8c1a243c5878a 0xfcc2168c2d8856)) (q (w 0xcb42874c2f8bca 0x295c2614c318aee 0xc4447a4c338b3e 0x230e46189be986b) (w 0x30a225bc4b7164d 0x18a261bc9e70b82 0x52428149d993b2 0x1b428f4c398aba))))) (q (q (q (q (w 0x13a42814c3b8a3a 0x30fe29a85fe987b 0x310629584e90a01 0x30fa621c3eb0859) (w 0x271425e4c458ca2 0x14ac2748c3a938b 0x14ac2ff4c478bc6 0x19545944c498bc6)) (q (w 0x31362bd86469897 0xa2a627c1b50efd 0x1e54628c0cd01a6 0xe6a629c72506ba) (w 0x15ec195839b91e2 0x143a478c8ab1112 0x22ec6224c5591ae 0x1ac43924c578ab2))) (q (q (w 0x54c56f808698b3 0x243c2cc415383ce 0x243e185840a83cf 0x2b7e2728311126d) (w 0x2baa47cc06111f1 0x251453c4aeb80c2 0x1c541aa4a799112 0x317623e864098b7)) (q (w 0x286262fcacb07f9 0x19ec1fe4c6188e2 0x319627284f498c7 0xbc2633c3e31851) (w 0x19225c5c2a91716 0x31ae3048c69917e 0x31b6220844507f5 0x1782486c26f1219)))) (q (q (q (w 0x2f0c3744c6f89d2 0x2c7e0328b1e9787 0x31c6205802d0819 0x2dc232817901c1) (w 0x8f433541798192 0x382335c26d04ce 0x19ac2084c73816a 0x19a605b86688cd7)) (q (w 0x247a63ac48f137d 0x24cc1274c778caa 0x17b45cb84f298f3 0x195c1ea84dc972f) (w 0x1c6344807098f7 0x1a262f78bc706a5 0x10425e3c5e70859 0xf2c26f4c7d89fe))) (q (q (w 0x3206342877098ff 0x10b2641c89f01c1 0x10aa642c42b0746 0x19a2643c5e5086a) (w 0x231c07f4c8991ba 0x9c413348c7849e 0x32362f185fc9917 0x1032647c4391619)) (q (w 0x2a3428747eb8fd6 0x178c29785fc951b 0x324e2958c8c9923 0x10aa64ac47b0825) (w 0x10d464bc4270096 0x10c264cc5e507d6 0x19742fe4c9b81b2 0x140a64ec5e5086e)))))))) (q (q (q (q (q (q (q (w 0x21fc2cc4c9f8ab2 0x15a40a7487f89e6 0x328612e85028ad3 0x31a651c48509b1) (w 0x17f2652c003000e 0x229461085d109f6 0x15642af8326994f 0x32ae03080e49953)) (q (w 0x32b62e685d7192d 0x31aa577caef0c81 0x1845d14caf8aea 0x30262ac8c089963) (w 0x14120e5c1cb0add 0x12944a54cb389d2 0x32de32d891e996b 0x18e265ccc7907f9))) (q (q (w 0xddc1bd840b0bae 0x27fe15489fe9977 0x81c65ec3c30b3d 0x33060e4856e997f) (w 0x180a661c2ab1551 0x18243394cc58a66 0x3326101859e998f 0xc94319802d04d9)) (q (w 0xa342828503137a 0x1932665c273028a 0x9c42ff4ccd919e 0x334646f8a00999f) (w 0x16d2669c4850981 0xd142134cd58b12 0x33661f8842a99af 0x244266dc2b112c5)))) (q (q (q (w 0x114c5d84cdd8cae 0x91c3914bb189e6 0x338632885fe99bf 0x12ca671c47d0815) (w 0x14bc6704ce586c2 0x33a635b815e99cf 0xbaa203c4070a09 0xd044714ceb854a)) (q (w 0x238e2f384290856 0x13e1a08077009d 0x992676c1e10b19 0x242a677c1450476) (w 0x84c0cb490b841e 0x27844ea4cf182c6 0x5d41a949e188ca 0xd72679cb03065e))) (q (q (w 0x17f267ac3730882 0x18244494cf78872 0xbc0a74cf988c6 0x33f628081c119f7) (w 0x18e42ea8cff8a06 0x340632885591222 0x143c28981d702b5 0x118c304896a9a07)) (q (w 0x26ce23189b29a0b 0x32d623b83f11969 0x96e04e825b0481 0x25a2396c72d049d) (w 0x1ba24b4c6090562 0x22fc43d47b98f72 0x127c1688ad50836 0x280e1ee8a02917f))))) (q (q (q (q (w 0xcbc58188d7083d 0x2f9e2358be695ab 0x1e72668ccd10f99 0x2e84073479d818a) (w 0x34445f4ba18bde 0x2b7656e8410917f 0x106a683c54309e9 0x17c07348ef91de)) (q (w 0x11fc2b6863a9a13 0x34360a4895a9a17 0xd3a027c067009d 0x29c5104d0f86e2) (w 0x344e24786469a23 0x11ac2614d158c12 0x34661e0899c9a2f 0x346e13782b519dd))) (q (q (w 0x347628f83a50685 0x310268fc293127d 0xe7c2704d218806 0x348e16882ea873f) (w 0x2ecc1c585c11305 0x349e49983fa9a4b 0x2b3a694c2a304a9 0xbc1924d2b87aa)) (q (w 0x157c1e785bc9a5b 0x2bbe23f8aee9a5f 0x34c61f584331619 0x72a699c05106ad) (w 0xfac64341cb870e 0x30ee2f18c3a990f 0x315a65dc3791975 0x3640274c578ca2)))) (q (q (q (w 0x33c62988cf0809f 0x2e3a37ac4790de9 0x1c6174b8f88da 0x120e1af8482985f) (w 0x332a478c49d11e1 0x173c2924ccb8a72 0xfbc60345218a42 0x2f2e1b58bca8a4b)) (q (w 0x2a9a603c5351a01 0xecc4784aa786d6 0x270e27289c291e3 0x31f25abc0b316ad) (w 0x18f43208b850bae 0x17c44a787a498fb 0x34d609b82509a03 0x16f269bca9707f1))) (q (q (w 0x95269cc561044a 0x114c14983fb1266 0x338269dc6390c76 0x33cc27b4d3d8a76) (w 0x1cec4a286190eda 0x13941ee8a170e6a 0x35061bf86409a7f 0x2ac2227c573089d)) (q (w 0xdf46964d438616 0x14046a3c5031a8b 0x10726a4c55918ae 0x352e19783e5019a) (w 0x35361288c8109ed 0x353e070889f10e9 0x28f62e185c91479 0x276236cc6d90415)))))) (q (q (q (q (q (w 0x143a6a8c3bf0a8a 0x35562728d53865e 0xb062b082c10c81 0x106a4a1c5c51285) (w 0x305c2614d57819a 0xcd44cf4d598bd6 0x356e43a8419019a 0x13ca6aec32f0839)) (q (w 0x357e2e2830f0a8e 0xfe257fcaff05e1 0x223446d846d1152 0x358e0d5813c9ac3) (w 0x359623583c11ab1 0x136a4dac9b50ee5 0x111425c439f873e 0x75c2cf44438886))) (q (q (w 0x170462641d7839e 0x31362198ce2888b 0x1a146b3c87d0e4d 0x35a62f887af0f4a) (w 0x16642cf81af1675 0x35b64678a889ad7 0x35be024804d0851 0x35c602080450851)) (q (w 0x1425580d711c5 0x183c24b86469ae7 0x34424f88ee9aeb 0x34424c841a9aef) (w 0x125c24e89168933 0x35ee11a88869af3 0xf461e883cb06c9 0x12f26bec0d101c9)))) (q (q (q (w 0x17f26bfc4c106d6 0x30aa6c0c5e50ca2 0x178c40f4c2b8bca 0x20fa6c2c6031b07) (w 0x23926c3c8430ca2 0x362616884951292 0x41c08480390515 0xd7405f80f7015e)) (q (w 0x12f42608d7f071e 0x1bfc46f86f70d5a 0x12544a3864d05d6 0x56a01ccd8905a2) (w 0x1a4c33b80af8d72 0xccc28940bf8122 0x160c338878681ef 0x21ac4c183930662))) (q (q (w 0xe45f487ce820f 0x19dc359403985a2 0x1adc0ad41098276 0x127432646ad8d9a) (w 0x2fa621b8c1c8f0f 0x1c7a60ec3bf0b3d 0x35026c4c48708aa 0x4bc128437d86fa)) (q (w 0x362e3b689c29a83 0x13ca6c6c5b70a41 0x5c0844ab7956e 0x16626c7c24d049e) (w 0x22ac2bd8647071a 0x36463d587930f46 0x364e24e832b0831 0xb0a6cac0d11a9d))))) (q (q (q (q (w 0x148a6cbc1a1034a 0x36662f381650682 0x267a443c2a3110d 0x34420d4d9b861a) (w 0x26ac0bf4d9d893e 0x1a1446d8a2e9357 0xd0a517c7af0f4a 0x4bc0bf4d9f808a)) (q (w 0x326e1a08c9a9b43 0x22626d1c06101cd 0x369e4558da58c12 0x38a4a8c57512a1) (w 0xd2c28a4da9817a 0x32641f58cd69b57 0x153448b4dad8bca 0x34fe1888d3e9b5f))) (q (q (w 0x17b43d587931979 0x36c608e84e0997b 0x17d26d9c0b504a9 0x33ec28045f580ca) (w 0xf943914cfb8a06 0x36de21b83429b6b 0x31c2626c3eb1899 0x13d26dcc47d07d6)) (q (w 0x245a6ddc1b1036e 0x21ec4354dbd83b2 0x2caa6dfc8891156 0x1b026e0c235046e) (w 0x19c42754dc388c6 0x2f8e0328be29b8b 0x187a6e3c5810d99 0x35526e4c60b08b6)))) (q (q (q (w 0x22122c9ca5f0b26 0x174c1324dcb81a2 0x373e02683449b9b 0x245a6e8c0bd129d) (w 0x9241784dd38af2 0x375646f8c748493 0x1d542df89451aa5 0x15d41df84c11ada)) (q (w 0xc4451b4dd7891e 0x376e33b86b89bb3 0x114c4f24ddd9a06 0x378609282549bbf) (w 0x378e304848f1319 0x1442399c2b10e65 0x21f43bb8c6502e6 0x25143b588c09bcb))) (q (q (w 0x13943da87bb0f7a 0x379e1978ac09183 0x1ddc43585c51aa5 0x123c68a87c90e8a) (w 0x12fe1df84be9bd3 0x1dcc2cd82e51131 0x1de4446878d0f96 0x15d42a28775128a)) (q (w 0x29b41a74deb8c12 0xefc51b4a6d89e6 0x238647082f09bdb 0x37be2a48547122d) (w 0x285a4e4c9c905e1 0x37ce30f8df1943e 0x2b024cac9951511 0x1ddc6a94df59bd6))))))) (q (q (q (q (q (q (w 0x2a244ca87c90b8a 0x9323bbc32f0aea 0x25f40bf4995825e 0x6044f2497d85e2) (w 0xbb61768da48303 0xff2023c0470689 0x1440cb4df78622 0xca438e4df982aa)) (q (w 0x61623181848e3b 0x17ac3d2888d12d1 0x13dc5fe84f29bf7 0x37f611a824c97fb) (w 0x37fe248857f0c8d 0x12f20f1c05903c5 0xc444a74e0188ae 0x116c5fa4e03817a))) (q (q (w 0x1062702c31117eb 0x381e19783e3092e 0x144a704c2370d21 0x7dc0bf4e0b9656) (w 0x1cc41e34e0d8256 0x33405680e2878f 0x4c418c84f68e63 0x56419b8b009c1f)) (q (w 0x384e24e87249c23 0x1942f98a510f5d 0xd5c1b784c294a3 0x2f46804e15876e) (w 0x385e1658bd29a03 0x38661c584450831 0xb5a70dc57b0b3d 0x16433b4e1d8dda)))) (q (q (q (w 0x1941ab4e1f81ce 0x388e1df84b89c43 0x35ea712c1d502f9 0x110430f4e2784fe) (w 0xa743104e298c16 0x114c31c4e2b8c1a 0x38be14986409c5b 0x2a22718c1ad122d)) (q (w 0x6bc2cc4e338c12 0x34c4db4e358b3e 0x38de187834e936f 0x384a71cc4610985) (w 0x33406980130ce2 0x187c1b585989c27 0x1e4c3d2888d0a96 0xe441a74e3b8f56))) (q (q (w 0x38fe1858e3d871a 0x1b3a720c46b13c9 0x2262721c2cf0596 0xf746b04e45958a) (w 0x954093872e9ac3 0x39262df85109c8f 0x245a725c5751512 0x119c1de4e4d871e)) (q (w 0x7540ec8510877b 0x39460db85a09c9f 0x2362729c3111641 0x28b246cca170622) (w 0x38a516c68511b6 0x1ca272ac05301a6 0x3445b34bef97de 0x396633b8e429caf))))) (q (q (q (q (w 0x396e1ae84970f51 0x2e766ad83351739 0x106472ec39311d1 0x2e743924e5f893a) (w 0x251444483dd0ce2 0x2fbe5f78902973b 0x37da72ec3911cb9 0x15443104e6187ba)) (q (w 0x5fc0e7815e9cc7 0xfc0bd4e6582f6 0x399e0698053083a 0x5f2306c60d0c41) (w 0x5fa6b1c17b1ac6 0xd240734e698362 0x22243d7869f0832 0x236c1ee83fd0f46))) (q (q (w 0x38a735c5f10f4a 0x39a736c41d0692 0x39ac6368e6d1c26 0x1e8c44487af0d3e) (w 0xf741fd83fd06de 0x31b62f887a511b6 0x384e1ee8e6d07f9 0x1682636c0b718d9)) (q (w 0x2f745f74e6b840e 0x39b60978d2897df 0x17c43d7869f0d05 0xa8409a82549cdf) (w 0x39ce05e8df69ce3 0x2bea731c2a91cc5 0xcac4cf417382e6 0x196c1844e758626)))) (q (q (q (w 0x33a43664e77857a 0x2e142a184f899d3 0x5c0bf44f98c82 0x1ad47324e79801e) (w 0x49c15082549cf7 0x49c0d682549cfb 0x2d8e3088b629cff 0xe4c740c60f06b9)) (q (w 0x192a741c64d0c96 0x1b32742c61104fe 0x1c920fdc1fb03e6 0x37f2743c46d08b6) (w 0xb343664dfd853a 0x1aec0af42c98592 0x57e195832f06ba 0xb361498de11635))) (q (q (w 0x1aee2ac8cdd0cae 0xb362ac82cd1221 0x378618683311ce9 0x39d632b86591055) (w 0x1e6a744c3711675 0xab412a479b848a 0x15c1a94e8b824e 0x6d40bf4e8d8662)) (q (w 0x3a462ea85009d1f 0x3a4e40d86571041 0x53a74ac5290a01 0x13a474a4e978ace) (w 0x3a6610185a09d2b 0x3a6e3e98c7b1041 0x198c1148b191615 0x23164628d5c9d3b)))))) (q (q (q (q (q (w 0x14dc0a0855d0a05 0x346c30a8d0a8abb 0x83c53a890b1252 0x243615e8e77121a) (w 0x1072349c6931a05 0x14b46594d0b806e 0xa5415086ce9967 0x14dc2ac85089a37)) (q (w 0x3a8627284f69d3f 0x32ca751c0bd1021 0x1ec0414cb3828a 0x84c10f81a68107) (w 0x3a9e08d87e29d4b 0x1902754c4e51a05 0xc644cf4eab8382 0x3abe2bc859e9d5b))) (q (q (w 0xd72758c1f51205 0x2d146bf8c510716 0x3ace24780bb0982 0x2432753cea71035) (w 0x86c16c490d8cb6 0xadc4858b0a9d6b 0x2c1454eb7857e 0x366e1898d9a9d73)) (q (w 0x2bea75dc57d0c91 0x2ec6284ebd82b6 0xba275fc45b06ba 0x258472186490b2a) (w 0x3b0630482a50c42 0x3b0e32b83c909b9 0x3b1633186571069 0x166a763cb7905d1)))) (q (q (q (w 0x222c20c4ec98afa 0x1564748488b865e 0xb5a748cc230a6e 0x6c409d4ecb81a2) (w 0x3b3e1b5834e9d9b 0x2b1a768c2230609 0x2b1e54584710562 0x34762998d1d0a45)) (q (w 0x167a769cab50a3d 0x3acc20c4ed594ae 0xf744e388df10ea 0x285c50f87f89d67) (w 0x2c1e0688b069daf 0xf7463a84650bbd 0x18241558a848bbf 0x366c1fe4a8587ba))) (q (q (w 0x1cde39b8ac098eb 0x284a76cc4651555 0x5044ad4edb8a66 0x10be21787729dbb) (w 0x37c62388df112d9 0xf746614edf8556 0x3b5e2388ed69987 0x99c09280a7126d)) (q (w 0xf7476b4ee184ca 0x161c28f4ed78c12 0x3b9625683649dc7 0x285a761c4ad1d85) (w 0x316a462c3dd118a 0x308a62dc8f10656 0x15d45624ee78cae 0x3ba66368822958b))))) (q (q (q (q (w 0x1ed2775c4851115 0x294c2814eed9b4e 0xcbc39b83fc9ddf 0xf7440f8a451042) (w 0x2e7e5cf84f68e6f 0x12fa778c8dd142d 0x300246eca1711ba 0x23cc25f4a17891e)) (q (w 0x20546fa882091e7 0x207c1978825103e 0x1cda600c65d0cc2 0x300449e853b016e) (w 0x205239bc81d1dd2 0x284c33088251dbe 0xf746f84c018a66 0x1cdc1ee8c009be3))) (q (q (w 0x2a4239bc81d1dd2 0x15d46f44a918a76 0x209440d8821103e 0x235e46b8d549803) (w 0x180c29d85331801 0xfd439b843b1803 0x37c276fcee9082a 0x3b7c6e688250526)) (q (w 0x2de47644df1903a 0x11b422d8b9c9dbf 0x34c04880bb0ece 0x280c56f84f7173e) (w 0xc441ee881f09ca 0x280e41285e3024a 0x207477487371be2 0x3ba45018c008e6f)))) (q (q (q (w 0x105439b843b1be2 0x298a39bc81d07ea 0x49439f81990d3e 0xae456f83fd1d4a) (w 0x34f42e98ee1016e 0x139418883dd0a76 0x280e3298edb103e 0x1cec4a286190b25)) (q (w 0x2dc62f83fd0e6a 0x13941978a031042 0xf743298edb103e 0x194430245938622) (w 0x14cc6c24a038a76 0x280c4108dd7103e 0xfd42c9843b1036 0x178c6624593882a))) (q (q (w 0x1cdc2c98ee89407 0x1cde0d5859a8b27 0x15ba2c9c5931039 0x174c0e4837f1522) (w 0x9a413685050a06 0x298e0a2853915da 0x1414281802d14a5 0xf745438824805b)) (q (w 0xb45748293014e 0xfd40a2853914c6 0x174c016826894a7 0x194c5294a638b9e) (w 0x298c301893d0876 0xfd42c98539028a 0x222c9cee9082a 0x8ec4844a53811e)))))))))) (q (q (q (q (q (w 0x17fa484c26704da 0x2a1e32a8c770b9a 0xc22548c54b1b5d 0x2b7e08d8b0b0382) (w 0xd0c0b1858d0a39 0x23e25cec5e31a3a 0x2b2c1fc4b9f83de 0x24ec2df89749597)) (q (w 0x25d62a283f91596 0x20125d8cbb107f1 0x7d417745938b26 0x164c13988229803) (w 0x12746cd459398da 0x331619289a298bf 0xd522c9c5931009 0xc445654daf8c32))) (q (q (w 0x69c2db8ee29597 0x3b862ea86151be3 0xc0c779c56705b1 0x91c27b4ef58c76) (w 0x236c43e872307fa 0x28fe51f85929def 0x1cb4763c2cf1d8d 0x1a1412a8e71026e)) (q (w 0x253c37c87c70e7e 0x7d47644ef987fa 0x34c02a80e29d93 0x380c77c86971df7) (w 0x1cd277ec3dd0622 0x1e6e1fe89370f36 0x2be277fcc5106b9 0xcc44cf4af98616)))) (q (q (q (w 0x1a7449d8e129e03 0x384e37086e91112 0x2092781c92f110d 0x173c2824a3f947e) (w 0x297e38b8a5e9e0b 0x177a46bc8d710d5 0x116c48b45df8182 0x14e43014f0788da)) (q (w 0x25d618889749e13 0x25a22a9c7850aa5 0x31523c2c93b0f7e 0x1ddc197886b0b7e) (w 0x3c2e2ba848f18ab 0xb22786c3cf0649 0x81c4e442c98ce2 0x2f45424f0f80c2))) (q (q (w 0x3c461e784e0950b 0x1cfa789c609158d 0xa8c65c49fd93fa 0x32e42e18efc9e2b) (w 0x17fa77ec0bd07ba 0x14cc4304f178a72 0x10ec3024f198a76 0x3c762df8ac69e37)) (q (w 0x2b1a68ec5e31a39 0x2e7c3e94ac78a86 0x27861ee89e0973f 0x215278fc0c10b25) (w 0xa8409d4f218bbe 0x3ab2791c24f04a2 0x123c42a4317862e 0x3bf2756c8330cb6))))) (q (q (q (q (w 0x3be277ec3110546 0x1e6e2e385c30f36 0x3b2277cc237062e 0x19c41ae86cd0a8e) (w 0xa543428d350516 0xff465c873f0542 0x342c0714317862e 0x342e06986970e86)) (q (w 0xd4c1dc805b1dfd 0xff439d8619069e 0x3c9606683dd1b36 0x2f46a74f27882e) (w 0x1e3c18b4f298b26 0xbc218bcef91e06 0x390c37c8ef983fe 0xa8c44388e5125e))) (q (q (w 0xf741fe83190cee 0x3c0e06980cd017a 0x38643c382e50b3d 0x22244558793049e) (w 0x1cfc39a873b0d0a 0x34c18b857b1e06 0x164c05e8f29019a 0x7d40ed42e587ba)) (q (w 0x1b3c721839502ba 0x1ad473884191ab6 0x19b433b86850e8a 0x191c18c87cf0f92) (w 0xb942e182350f36 0xf7418b83590af6 0x3342c980bd02e2 0x39820aecf2901a6)))) (q (q (q (w 0x396432541db817a 0x1a144558e711a6a 0x2f40ed873f0e6a 0x76e30780d3019a) (w 0x7d4172c57d1209 0x1e8218bc6cf1c86 0xc5c73881350a92 0x8d43cd83190cee)) (q (w 0x34c0ae81db0b8e 0x2f41ee8f29019a 0x11fc1b2415d8b26 0xe841b241db88ee) (w 0xd6610383c4862f 0x114c0608d27110d 0xf1624f8d94872b 0xf243cdc3cf06c9))) (q (w 0x3b9c3a686130f43 0x349e0088254910f 0x206a6adc0d11db1 0x365651f8ee90ca6) (w 0x164c6ca89e1091e 0x236c4788c7493c3 0xefc26087570eaa 0x63ac3dd1b12))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289377796),(14,62871669684270893737582734),(18,66800826099900788803485832),(22,8560320698774942154901),(28,436884902009806879),(35,126457663250575),(39,8523364128893101547655),(54,1121523314164293729),(56,14315015698960621871108),(65,53199193144132843315757192),(81,12081062043),(82,106398017173118718021640212),(87,1819479540909793286),(95,7261357683375770661288368354271236),(116,2878034374362090692635),(117,3136315825084940058632),(123,1612345298024448007),(131,56826768724532771194585053812261797892),(132,30224768984008543076139012),(136,67102467322050530428240014),(168,1387155418031472676),(169,20828717869472982687118714755260691850276870693004),(174,51081285297793986240094273),(175,27204041017110589323141126),(180,74357498236005667501834374),(181,131404995559591),(182,1026920227353051177),(185,108202919603131817482592293),(188,83019638153284),(192,508960090380992520),(194,55617265986644105547751509),(195,4612172457769041362992),(207,216057927548972),(225,125355601207437),(229,138554573168781),(235,1657386790648406055),(237,139103322218702),(238,9445602261634590695569),(241,153935184994309),(243,1724940787072729168),(253,1783487578738401321),(254,1441187618913361937),(262,126035128889805808591347780),(272,106115355779217),(273,132504104681649),(278,77380144655278989489987729),(280,8855301943827497287845),(284,2324523968508660645906),(292,11806208970290171781141),(293,27807507699143586621849612),(299,8043753310768959438996),(300,12544222866021097775172),(301,102266997989525),(320,1139542110049312935),(324,8560320698775009263749),(325,224851335888900),(326,1121523864994226360),(327,1108009767241474203),(352,9445872508950931742893),(354,138551351550127),(356,19647369056666438735020036),(358,6247616059698279057990599152410644),(364,106115691282591),(366,21542125576),(367,4612235516959917588540),(370,4169387534761620537391),(374,37783101291024319976538160),(395,131406270963916),(399,18790817814),(424,154487894016080),(428,13577312604388260847633),(430,224306412503116),(442,129661279064764051601522700),(446,1153060606586691772),(449,209461327659056),(458,8153843731632287555634),(461,8377581055865370199753447348756550),(463,9445746396616225054880),(478,1585335794821341201),(482,47834460315668),(483,33853465129440271045066768),(488,123709689569425),(500,14351972260597132320786),(507,108308405592144),(511,27808430166961558508437516),(515,70126147164367078200475797),(528,213856219611140),(530,1711436585126035516),(532,999917878962077846),(535,13614260143428863828028),(545,1585320401255948368),(546,1720437186371412047),(547,124826092304153396034289690),(551,9445818460804647608401),(577,138553499295951),(581,222657614962764),(585,1585320400517718047),(588,1540281106178916383),(603,633901773785923822537653264552),(607,1585329197751697495),(613,9335178524913900683425),(627,213861857525859),(629,217709812637772),(636,7221171720672784290419942993207364),(638,5192923331761166971029948466634930),(651,15385147558008749203476),(652,22078996488),(653,66528037576798),(656,1071984270166769830),(658,1026939476591943827),(681,33853944789819433645621292),(682,13429788193594314162225),(686,1085493419445690537),(692,71637304344289428509073540),(696,633901471333153050184327233708),(713,92914571714612),(721,53332622876734),(731,1040433780048076967),(741,7969952822025031950483),(751,53332153114677),(762,66523675041830),(774,1711436585125773371),(780,3481929),(786,2941225),(787,309521885785499986357414895657),(790,360326454573170696),(807,115465624137406452391788606),(820,186923486978116),(821,544758000333941088814342766726),(822,216055242866692),(823,508960090045857833),(824,218254266122244),(825,68727664713781),(826,167679415926828),(827,222652312633348),(828,436899746759081992),(829,1603340847750471748),(830,1121517267924459668),(831,10920927384338228887560),(832,508960088904769556),(833,18790817812),(834,3547445),(835,18790916137),(836,66525151657992),(837,3481873),(838,1333121018595975206),(839,3252503),(840,3172975101312455720964),(841,108209708004949294739423255),(844,963862685744357416),(846,3514649),(847,3547417),(849,3350811),(850,436899747497435206),(852,3514653),(853,3547421),(854,2140029502325107515398),(856,3252517),(859,3252519),(861,6247608628430823146992894694826004),(864,563000536660975669),(865,3481897),(867,3547433),(868,213861052039244),(869,216060075294796),(870,217707194990636),(871,222105241501740),(872,224854020571180),(873,220458121805900),(874,33852284393686771224117264),(876,2271751207637107473949635981131780),(878,167681563672652),(879,222657145061452),(881,563003285842878534),(882,11400650838089163833364),(885,1477242806694625348),(890,9445872508950864920789),(896,3547457),(897,3187015),(899,3252549),(900,3318085),(902,3252551),(904,3318111),(908,3023177),(909,436899746758688776),(910,109409527791624),(911,3579091739247865643028),(912,911232080909486138256526188585),(913,1878068121400131634),(914,217709342736460),(915,107605761626495690282967060),(916,66524816048176),(917,15385039458423552778281),(918,762589200042650530362150666244),(919,762589200042650530363560067078),(920,1261055730123956232),(921,563012082606710825),(923,13577312605488510509093),(924,1711436584052219964),(926,76473745654672370307825840),(928,2924887),(930,3449175),(932,188574432346206),(934,5192923329040936262423042153939113),(935,192970331111500),(936,77380587633869427754893516),(937,633901773527669425848832401556),(942,563017030140936245),(943,544968543817842708),(945,66524816064572),(946,7220787912409933663545093641322532),(948,43985028677640),(949,3449189),(950,3481957),(953,14020088513050473963580),(955,549501283859152983),(956,3481959),(959,37480832969667857997201452),(962,187475121938485),(963,1720435536634175550),(964,1035926876180766772),(969,3481969),(970,14648255077280829849604),(973,1085491219885859022),(974,7859141737249454235781),(975,77380144799411771899838671),(976,132506252427473),(979,563017031751532604),(980,210013029670971),(984,193528878342238),(985,990909030103941189),(987,68725987065909),(988,169881056821340),(993,436899746759098376),(994,1477290086768582697),(1005,8412584580857035210768),(1006,309521886043754412734392074260),(1013,76170591758970140204089492),(1014,1080987069898653895),(1020,14020088513050473963612),(1077,1540287703718486098),(1078,810716658913681473),(1079,2892057),(1080,436900847075622920),(1081,210015110283326),(1082,1540282755446382614),(1083,114860497212369227316109380),(1084,4612194980717128228900),(1085,210013029818430),(1086,3416421),(1087,34156213174253781957345348),(1088,102770058244436240212721684),(1089,1265563178176659478),(1090,423386198426435592),(1091,5192923329040936284947637360558249),(1092,3383639),(1093,3800452665383399751688),(1094,3416445),(1095,131957436063918),(1096,37783433354953239219109968),(1097,4612235516962065334364),(1098,4612235513113774637133),(1099,1071984270166614182),(1100,1720442135448969278),(1101,6493974569610130817105),(1102,102265185853589),(1103,2810137),(1104,1265563178176757782),(1105,1540282755446104086),(1106,77380587570808037050065044),(1107,1531274456680013844),(1108,14020088513049064480837),(1109,3383679),(1110,3137917),(1111,4612194984565821636688),(1112,169328817643570),(1113,169330361245749),(1114,194071185047614),(1115,1157564209166024768),(1116,1157562001754161216),(1117,1153060609405583580),(1118,1612349146651205702),(1119,66526292484127),(1120,115154353777909426801123369),(1121,66526963810389),(1122,3800484193329906098198),(1123,3394471154680613519380),(1124,3121473),(1125,1441187618913329169),(1126,3137889),(1127,210562987049040),(1128,1544781406935744532),(1129,176479804309566),(1130,3449141),(1131,4058747622509366665298),(1132,13135613059886018633764),(1133,3416405),(1134,34155881083315910743859282),(1135,3514721),(1136,3579091739246523285552),(1137,8523395679932774531204),(1138,2398355985748044693524),(1139,1724931989905834064),(1140,210015110414430),(1141,3449173),(1142,25692699239112873404039188),(1143,14094852763866106617878),(1144,227056735150159),(1145,4169401060405587624006),(1146,3579082728199984545812),(1147,2892085),(1148,508963388580560913),(1149,210015110414398),(1150,228702781145136),(1151,3579091732649453518896),(1152,3137857),(1153,66524816064560),(1154,495447640419844144),(1155,4612194981816908087334),(1156,6936804533563708219540),(1157,106115355779241),(1158,76472859994754359898742944),(1159,990910679573217349),(1160,9445872508951536042172),(1161,1153060608666992819),(1162,9335174032858675683512),(1163,3320765255823988736044),(1164,1153058408905760952),(1165,959370087072440467),(1166,959366236432547972),(1167,9445872513898734166197),(1168,1153060609605738557),(1169,8412562077158187901096),(1170,1603336997244919844),(1171,1540340480276619346),(1172,9445872497403912134830),(1173,1720437186975481918),(1174,633901773084789919550507647136),(1175,3416373),(1176,9445872508950931939516),(1177,2793781),(1178,2924885),(1179,30528992889958886600376340),(1180,4169419059958408093716),(1181,3514709),(1182,9445854497302006636713),(1183,1153060607593250925),(1184,3136320334185749331972),(1185,544989986912116756),(1186,3383655),(1187,210013231210558),(1188,210013029646387),(1189,9335052421375286984858),(1190,77380587521269540660576461),(1191,15384967400829514850324),(1192,4612194981816908103728),(1193,70126220762169645747732615),(1194,19931512840),(1195,9076811516241478590614),(1196,28412155116925685023932436),(1197,9335097462319832473764),(1198,1481731012152557588),(1199,3121461),(1200,14020088513050473570349),(1201,68727597662268),(1202,4612235510911798231076),(1203,117110136283270),(1204,208915598680117),(1205,549499634189058140),(1206,208915598639164),(1207,208915598770236),(1208,1711489367120257146),(1209,138555311251631),(1210,4612194980716792684626),(1211,563000535318773820),(1212,2793769),(1213,2531625),(1214,2398346971950914764808),(1215,66801010733996155004666020),(1216,9076816018191838306482),(1217,1540284404713799750),(1218,1950105371452784676),(1219,1387154318989631508),(1220,83023128215684),(1221,106115557138606),(1222,4612235516962065334352),(1223,33854018585810625662386222),(1224,277332120254960645426268086335),(1225,3137879),(1226,11363649245956354228265),(1227,175926222913567),(1228,3449161),(1229,436900846270709768),(1230,436900846270726152),(1231,3320765255821304053764),(1232,2140029502323630850052),(1233,76171182117838041390874820),(1234,623994324093810174514053849224),(1235,139100905971886),(1236,3449129),(1237,1661854653530537992),(1238,8412688192243149996164),(1239,1589839396126556220),(1240,4612235510914415722556),(1241,15385147560759206117436),(1242,940942028867029695485570416676),(1243,18791194631),(1244,2793801),(1245,563012082607071326),(1246,9335097462319832735908),(1247,193520556818517),(1248,3449113),(1249,13134545706772720951337),(1250,549492487162134590),(1251,3514711),(1252,292766964349304840),(1253,188572754493532),(1254,3579091739247999860806),(1255,208915598770268),(1256,1531278304836354068),(1257,9335160511064878760114),(1258,1531277205324841013),(1259,13134568224770857803817),(1260,4612172460519632535612),(1261,4612235516962065317968),(1262,3579091739246523301948),(1263,108210667235642776568184879),(1264,141298586280021),(1265,4612194984565821653040),(1266,193521630584924),(1267,4612235510914550038588),(1268,1153058409375523029),(1269,1441214007528112169),(1270,101716705206406),(1271,9076798002144061571143),(1272,4612235516959917514800),(1273,1661854653530554376),(1274,292766964349321236),(1275,139103053717710),(1276,972895731307806868),(1277,175930249584688),(1278,22884286472),(1279,14020088513050473668653),(1280,193522435891294),(1281,1121523315305283753),(1282,3514697),(1283,2695465),(1284,34155733387751284634075144),(1285,180325276237865),(1286,18791718920),(1287,1585329197751713809),(1288,1720443782971269151),(1289,1153058409375654072),(1290,1531279404817883156),(1291,1720506457483124823),(1292,186923755470933),(1293,945823066384058867567972327468),(1294,136901614182452),(1295,3121493),(1296,4706086072895540145821421006397460),(1297,1531349223806246932),(1298,114860497212360430753120276),(1299,27808430157955459302195208),(1300,27917451272),(1301,1477242806694608904),(1302,15976758422209103929397),(1303,13909259409475521249300),(1304,508960090381402120),(1305,180324605132841),(1306,1477236208819552264),(1307,53332018856004),(1308,10603913239),(1309,102767107193236858792738836),(1310,4612100396326377119764),(1311,138549807210581),(1312,188023401275423),(1313,18791718932),(1314,15301517381),(1315,1477242806694625321),(1316,12080291861),(1317,508960090515619908),(1318,26391030841364),(1319,1531305793096949828),(1320,8120868905),(1321,8993669139),(1322,1711498158918287452),(1323,3023201),(1324,141303956250688),(1325,4169450602750603296816),(1326,18790916104),(1327,1873552976028237894),(1328,238718270457413640),(1329,74659729681894428019957924),(1330,436895898468384788),(1331,2531609),(1332,18790645765),(1333,109413085282471),(1334,3984951637365066612804),(1335,8523404687681584226503),(1336,126045754128816173979541557),(1337,162730942472230),(1338,9445872477612233072813),(1339,1612349146651058246),(1340,15237506057473788264470),(1341,130307430326404),(1342,186925366042709),(1343,633901773859715317825550090421),(1344,9445602263833815277713),(1345,188567720722440),(1346,562997787881906229),(1347,76473745614130075439399093),(1348,1720442135448969310),(1349,1531292598487629877),(1350,1724939137335443526),(1351,9445854497301537136824),(1352,37783101318059662709833774),(1353,1121528813870391480),(1354,1121523316177813670),(1355,187472101801992),(1356,1121520016703365304),(1357,1121523316177961144),(1358,74357239914028594649227462),(1359,1013428127954141332),(1360,9076811514592278274246),(1361,13135613059885548470292),(1362,153941761490952),(1363,14021128846212858519629),(1364,68725181661244),(1365,3468402264857574031380),(1366,1062975421308764229),(1367,4169428079254236872726),(1368,414377899525832712),(1369,77380144799411771631329440),(1370,131957435981998),(1371,3984951637364395507720),(1372,4095641104608263618604),(1373,50583239688200),(1374,1855545176266244144),(1375,1607847196761096240),(1376,1612350795918647366),(1377,1657386792527913008),(1378,1612356294147891270),(1379,8744319707967662997557),(1380,2924825),(1381,3984951637365872042066),(1382,77380144655277889709932703),(1383,77379554463065167451390111),(1384,77380144799408473029337248),(1385,71938096822548198350643345),(1386,3800484194429417340950),(1387,544992186069606422),(1388,68727597604924),(1389,68727597678654),(1390,881479806750528373025441333284),(1391,77379554359465331444195487),(1392,9445872513900143747260),(1393,7121303494547104276567),(1394,9076843046387410083975),(1395,4612194984565083340848),(1396,1022420481855627428),(1397,180327490813969),(1398,1022418282630906004),(1399,77380587521266241387331744),(1400,1477224662806372369),(1401,9445602261633180622909),(1402,1612349146651090982),(1403,1711436586065502268),(1404,1044961018638082117),(1405,1612349146651205670),(1406,3136315826187538694152),(1407,37783433377473434432798768),(1408,1612345298226036774),(1409,1612345298226176038),(1410,1139540462862303355),(1411,562997787680579615),(1412,68725315903548),(1413,77379554359465331444252831),(1414,9335065929974743187604),(1415,139101174472878),(1416,9076870068535266418886),(1417,66524815949855),(1418,16911966269),(1419,1135033556780195901),(1420,77380144655275690485457056),(1421,77380587570812985120686244),(1422,1135032458745126981),(1423,53332018757673),(1424,1032498819066746063026261762116),(1425,1080994217999302821),(1426,1711436585461653564),(1427,633901773785977887723682726069),(1428,1153058408234655928),(1429,31131979875570177766735876),(1430,1657456070417588272),(1431,633901773084911518939671339176),(1432,15053052130835049431118),(1433,13577312605488041033805),(1434,18790547461),(1435,1441214007528095785),(1436,99143944944950097314693188),(1437,37480722248671019093557292),(1438,563003286044246078),(1439,53332421550142),(1440,544961945942654984),(1441,23623114843),(1442,193520556793941),(1443,1720568578346590287),(1444,153937332396051),(1445,3579091739247865479188),(1446,972895727079120967),(1447,1153060607593251003),(1448,108313439215748),(1449,210021687181374),(1450,162730942472228),(1451,27179261958),(1452,233104653271134),(1453,63477776486713987117138349255876263980),(1454,1477236208819634217),(1455,1657454962584436816),(1456,1585329197751640141),(1457,210013029621791),(1458,180333127974920),(1459,8120352788),(1460,9076798001593969074199),(1461,193520556703775),(1462,1711436584052031547),(1463,208915598639163),(1464,1711436585461579821),(1465,229256563884124),(1466,1711436585461653596),(1467,118208171532420),(1468,210014908588079),(1469,210013029539887),(1470,74960485212607560323203220),(1471,193520556802079),(1472,812187196989031197201966596102),(1473,29319771904421380357472300),(1474,77380587498732848476881044),(1475,77380587498735597255950484),(1476,27203708975713965157236780),(1477,14020966716625669070893),(1478,15385134053259932745778),(1479,1878069770868924493),(1480,1711436584052072507),(1481,13209454080476299665487),(1482,436900846270316552),(1483,544994935318528068),(1484,544994935452770340),(1485,841829755485587614731245502468),(1486,5050914272654343869436540451364998),(1487,797216306465923159),(1488,8120336392),(1489,8120352776),(1490,1603340847884836932),(1491,1783478784793124940),(1492,563003286044246076),(1493,141295566585920),(1494,1612345298225651719),(1495,3320765255821505380356),(1496,59157542465595771808195836590479261764),(1497,1720568579890094159),(1498,14020088513049668231213),(1499,175930249584699),(1500,1477234009393643528),(1501,3173159752745804251140),(1502,1837521980321570894),(1503,1333121018260430853),(1504,175926222913583),(1505,20736819220),(1506,216195324518236168),(1507,8523368657784919343254),(1508,66525822746632),(1509,1878056575655616589),(1510,106114751266832),(1511,14610325770565971460142),(1512,1441187618108071967),(1513,210014103388219),(1514,563003285909766175),(1515,33853944789827131569438764),(1516,15053047628335000698926),(1517,84627943580750642961260575),(1518,1819489987478298665),(1519,238052656554043),(1520,238052656554032),(1521,292768063861104678),(1522,208919893876828),(1523,563017030140936257),(1524,9335174032859279843512),(1525,13208332681418425835527),(1526,1819489987679698990),(1527,1819520774273712169),(1528,549490835948290108),(1529,945814603091556729632995000364),(1530,1531292598890307652),(1531,8560081976655523119113),(1532,1612345298024800335),(1533,1477236207812411397),(1534,881501563282706316697627066372),(1535,13134536697922923634724),(1536,1441214007528112175),(1537,999917878961684551),(1538,5192923330552536312854939442921660),(1539,76473745654667421699965096),(1540,9445872508951535780027),(1541,23958028296),(1542,77380587633869974691815598),(1543,74357129233564152391516306),(1544,1531279404817883141),(1545,68727597703262),(1546,14020088513050138124341),(1547,3088737),(1548,563017030879158366),(1549,193520556818449),(1550,1657386792662081584),(1551,9335178533710866424028),(1552,9335065929974743072916),(1553,9445872513900143747292),(1554,115465624502201871103672390),(1555,3800466180030908203016),(1556,3579091739247999860758),(1557,9335174030109896794296),(1558,609136020532996765652402487430),(1559,9187514495383337353363),(1560,1612350795918622799),(1561,4169459609949858037808),(1562,3726679202636424151060),(1563,37782510954696409709248534),(1564,8892375604550803300525),(1565,9187550532977523703905),(1566,1062977070912282788),(1567,9445854497302611009720),(1568,1121526065091354820),(1569,9076770979996407218326),(1570,9335174032860353700024),(1571,1121527164602982497),(1572,1153058409308528824),(1573,9335174015816044126392),(1574,1139534415213011140),(1575,37480832969667857997201445),(1576,224855966539780),(1577,103366625970308452287348740),(1578,4169459613248527196242),(1579,9335174030110769250488),(1580,161084493905996),(1581,508954592018030600),(1582,9445872506202488479932),(1583,28715309021640612074635270),(1584,186925366157397),(1585,107606942218116409841975316),(1586,1603340847884836900),(1587,3579091739248268337174),(1588,67078330368062),(1589,68727597809726),(1590,8120885333),(1591,9224480049372071608498),(1592,990910679573217413),(1593,18790916118),(1594,279803768798001342640252141574),(1595,9335178538107838931125),(1596,1535760461839351828),(1597,76473450434700800018350225),(1598,633901773121805020831254225044),(1599,77379554490087314904318097),(1600,2924853),(1601,23018520596),(1602,9076770979996205965462),(1603,1121518367436087446),(1604,194070312558660),(1605,9187347846801680384148),(1606,1153058409375654104),(1607,9335174021313602404500),(1608,1153058409979633880),(1609,1153058409308528856),(1610,8302007727800557535380),(1611,9076798002144061571207),(1612,1121518367436087431),(1613,74357461301979076927676551),(1614,1121528813937500375),(1615,9335137996365948010660),(1616,71335183677961894706487477),(1617,9445746396616225063007),(1618,12080816263),(1619,42540427931310390674857142852433633428),(1620,1139543212782297220),(1621,18790662161),(1622,1130525566757953671),(1623,563016481458937918),(1624,8120352785),(1625,1040457421158785193),(1626,1139534415481462938),(1627,9335178524913699397813),(1628,25692699239116721896177684),(1629,9445872495206566863053),(1630,544997684701167633),(1631,1657386792661819409),(1632,1135039063399170237),(1633,68725315903553),(1634,623994323909329235074583462020),(1635,8389304373),(1636,13577312605486631624745),(1637,636377653938286083874718392489),(1638,495449291633590334),(1639,9445854497302006735029),(1640,210564866121822),(1641,193529012559952),(1642,77380144848956864486310063),(1643,609136020754362200886062203014),(1644,9076798003793396162710),(1645,68727597662261),(1646,9335137994716412084412),(1647,126035018141776923609833493),(1648,9335174032860353724600),(1649,9335065929974743187652),(1650,1008928925903593630),(1651,9335174032860353716408),(1652,3763397025106856566790),(1653,1441220604597878837),(1654,131957436039345),(1655,8449455565305607004329),(1656,8892371076208741654664),(1657,886464203846024866999950450725),(1658,1837528577726980174),(1659,9445854497302006997205),(1660,563009333559541845),(1661,71335183677961894102401192),(1662,584377824689863841435209760933),(1663,71335183677961894706446504),(1664,544982288719904821),(1665,108209708004949294739423238),(1666,563010433071169621),(1667,1603411766250586148),(1668,153934379515921),(1669,1873545279245025287),(1670,9335097462319832539309),(1671,1477240606530576454),(1672,4706086072895540253909463344054357),(1673,1720442135247593559),(1674,1720443784515035223),(1675,193522435891280),(1676,436900845599203336),(1677,1819489987679658030),(1678,75264155684703894810968198),(1679,1153060607592603709),(1680,75264340174670879870623957),(1681,175926223011871),(1682,115465403821309382422569039),(1683,11363464594521126412293),(1684,1387144422915080212),(1685,633898146196754211053176610961),(1686,116561924366501),(1687,77380587593332632860598448),(1688,1139534415213011092),(1689,180329101525060),(1690,11363649242107861958661),(1691,3394583760616229994504),(1692,77380587593332631719485585),(1693,5192923331761277002917761473871892),(1694,9335174032860353331369),(1695,3800484193329906098217),(1696,11363649242107862130708),(1697,887259709831282696),(1698,121510263562405),(1699,71335183677961896854192325),(1700,626472924403049034315885871288),(1701,188023401275411),(1702,30528992813381748808515604),(1703,423386199433068564),(1704,4612194980717128286268),(1705,1612349146651181143),(1706,1612349146651205719),(1707,1540282755446358035),(1708,66526963794000),(1709,3579091736499086155796),(1710,1540287703248683030),(1711,1603343596529541197),(1712,15385147574503235821645),(1713,732948758531360015135107252228),(1714,68727597703185),(1715,126041880375618785197236244),(1716,4464598510126361813012),(1717,7464233777429770628539699872514124),(1718,4501514517374382620752),(1719,999917878961823879),(1720,999917878961578119),(1721,8523409190731656716435),(1722,210014103625815),(1723,1720563081526566943),(1724,3505273228957730586668),(1725,1387155418501308469),(1726,153937466613768),(1727,193520556818509),(1728,9335174030110970544343),(1729,16712130662),(1730,1121523865061097574),(1731,9482747966750479745108),(1733,15680196388944639074345),(1734,71939646596761015184359593),(1735,6247229764068414440926157362839558),(1736,1697924137312157775),(1737,188022327492687),(1739,105565801316527),(1740,8560329705974398263431),(1741,3320796782121629925382),(1742,188022327492639),(1743,117661570228361),(1744,10920927384338698674184),(1745,18790645777),(1746,1720443784716410942),(1747,1860055373164896318),(1748,1261054628464869384),(1749,13208364209365334671369),(1750,75264118773202451481403598),(1751,233651590184968),(1752,77379554481080115716956305),(1753,169328817643556),(1754,15385134050510213890067),(1755,9187491977934352736390),(1756,9335065929974877429893),(1757,1603336999258267693),(1758,33551012259561783922475052),(1759,1860043277261791294),(1760,31131795439656287464644612),(1761,563003285440045109),(1762,3579096234046903074820),(1763,1783486482246746156),(1764,1711436585126027349),(1765,423386198426509320),(1766,1112492474403037348),(1767,126457663250599),(1768,1878047778421571637),(1769,279808000370424894123485380652),(1770,235851754430549),(1771,62129319977047),(1772,55531847458896),(1773,162179173105668),(1774,886396201584064465941450244100),(1775,193528878473313),(1776,3320805793169309999122),(1777,563009333559484496),(1778,8539926918379562255679575762018345),(1779,1612350795918647383),(1780,563010433473847383),(1781,13245325257006199382081),(1782,62128917225540),(1783,34156176249234388490338350),(1784,609139345669368582630597296297),(1785,37783433354955438108090450),(1786,4612194981816908169281),(1787,1531279404348096532),(1788,8560118009301033082889),(1789,68727597703221),(1790,1387177408666705956),(1791,1720442134777831503),(1792,1585335794821480539),(1793,1878056575655444533),(1794,1531292599561445461),(1795,188023401308247),(1796,25993860706286415682519044),(1797,7261357683376656186071449692422148),(1798,10920927390935567114248),(1799,13134536697925339521029),(1800,13208332683068834127879),(1801,1391660119317725204),(1802,1585447395251560456),(1803,210014103412795),(1805,1657386790648668208),(1806,14462535618802949144606),(1807,14943123730141731241990),(1808,180325276221481),(1809,1585329197751713884),(1810,10920756244804012417032),(1811,1387155418702635061),(1812,1711436585126060123),(1813,1711436585125765173),(1814,1153060609606910045),(1815,1153060608667254845),(1816,27203708975711765798461486),(1817,1720443784716410974),(1818,1657386792661942317),(1819,1477236208484065350),(1820,1585320400853270605),(1821,13909408048608216727629),(1822,180326282944580),(1823,180333128179791),(1824,193522436022369),(1825,222105711403052),(1826,115465624150921100168577086),(1827,93089501958331363368271878),(1828,1612356293946564646),(1829,14094924823110016024614),(1830,33551012273072582468943916),(1831,1612345298024652847),(1832,13577312588992682000429),(1833,126037453499358650271760469),(1834,1261055727171174407),(1835,66526292205588),(1837,123324527305020543552987195),(1838,210015110160455),(1839,14094852772111974023247),(1840,1531279404482338836),(1841,14020088513049668362285),(1842,89471357796387604540751878),(1843,103374078441400680801665031),(1844,10920747237604623458312),(1845,13577312604387119996945),(1846,11363649248705133223956),(1847,8120508436),(1848,11363649248705133256724),(1849,1531279404348096565),(1850,1157564208629153856),(1851,76472859994754359898800288),(1852,1333091880732368901),(1853,118485651254114999571906566),(1854,11363487112520941248532),(1855,11363433067126389547028),(1856,224308627095628),(1857,15054263590886797008958),(1858,210013029638203),(1859,1783494178157273166),(1860,37480722248671019093499948),(1861,1387137825308483604),(1862,1477228511097069575),(1863,10920963410386737242120),(1864,77380587593330983257538729),(1865,141304223629408),(1866,1085497268072390852),(1867,76473302878739515617616004),(1868,13577312604387119996969),(1869,76472860125378538892034064),(1870,596755108134178589692923216031),(1871,9335137994714465509540),(1872,1603338098971279396),(1873,1080962874132307989),(1874,132503634845865),(1875,106113677393950),(1876,108209708004950944006864902),(1877,9445872506202152607909),(1878,77682819079699906169593920),(1879,13577312601638340788271),(1880,544997681681383471),(1881,15827743316089535897621),(1882,869299743322611871),(1883,633901772974109457857230741663),(1884,224859053506566),(1885,1720442135448633391),(1886,886453928234821574578258903046),(1887,309513120556767426532935393301),(1888,1000371018179327175831755169845),(1889,76473450434699699634307231),(1890,1157557610485874752),(1891,14094753691269427855407),(1892,1657386792527601711),(1893,96112812681096859511799831),(1894,10773348932546904498180),(1895,1477231810236170308),(1896,77380144655278989490208928),(1897,609139043437913678974176051366),(1898,1589832798251384880),(1899,563012082606989397),(1901,1153058409308160169),(1902,9335097462319832473769),(1903,14094969864054763257903),(1904,626473529050466816413817733289),(1905,74357830281905344559308966),(1906,1013432526336262303),(1907,9335178533710396661980),(1908,16643711061),(1909,8227711775470338473992),(1910,1715940185089040446),(1911,70126147164364328347664516),(1912,1589826199973699666),(1913,9335119980315754881183),(1914,5192923331761019234947772204712095),(1915,1032478868728189097843257540661),(1916,1441214007528095789),(1917,153937466523655),(1918,454911396825014325),(1919,3320805789321354469380),(1920,27204041026120539034501124),(1922,1112516666678870180),(1923,37782363340203724858834988),(1924,9187586560124268249257),(1925,508963389251969106),(1926,8892344070006422151300),(1927,508942496047464465),(1928,77380144799410672119685280),(1929,563009332754137141),(1930,25692699239119470675247124),(1931,9445854497301805334697),(1932,1121524411662205030),(1933,77380439978843247753199800),(1934,4612172461618674417717),(1935,92914571714581),(1936,9150593932853005426741),(1937,6247705145133200958469876819853316),(1938,2292135140716983000785491796852742),(1939,2292147521024144037805102945435654)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2693899,get4 s2693899 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2693899 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1aea62ac57518a9 0xfec1858a4508a6 0x1aee49788db07fa 0x34bc23b858506c9) (w 0x4641158c7b0e7a 0xd4c1d780610fa6 0x33420b8d9b069e 0x1a5c38b8d0b01c2)) (q (w 0x208440d87e30d76 0x3ba41ee8f19103e 0x121478f89e1147e 0x164c24b849d093e) (w 0xf746418d5c9b13 0x171c2728f229907 0x19dc35986b91a06 0x251430c835300b6))) (q (q (w 0x1cfc39a873b0d0a 0x3340698d9b07fa 0x3624641c32f1906 0x3c7c2c9817107ba) (w 0x3fa6c4c497093a 0x8d4629846f01de 0xff439f86ab1e2a 0xa8c20c832b1bc2)) (q (w 0x39c02d80010d42 0x21d40668d0b0d2e 0x61ee86bb0e86 0x11741a4806f07fd) (w 0x8ac1ea808d0002 0x14403087d30232 0x1d0c20c82a301ce 0x206c3f186bb0d2e)))) (q (q (q (w 0x36241e283dd1042 0x177c78f8a3f0b26 0x3bf42c940018b26 0x1a8620b80e080df) (w 0x342c3508f250839 0x1cd446d869f1112 0x952350c3dd0e7e 0xa8c0928c511c26)) (q (w 0xc34189850506ba 0x13a435083fd0616 0x207c299806f103a 0x424b849d07ba) (w 0x320c2c98ee91e3e 0x5c41ee849d092e 0x18f2037cf1f0b26 0xd940d286130586))) (q (q (w 0x147c68e833f156a 0x159c2b28183152a 0xc2c2298c410a0a 0xf7420a83fd07f6) (w 0x13a476d85330bc6 0x1f4c08c8114867f 0x32fc25683ad058e 0x5942b98b9d0c9a)) (q (w 0x3241948a950a3a 0x22ac3c988750832 0xcfc39a873b1112 0x178c299881d09d2) (w 0x206c3f1881f02ba 0x10540378c55078a 0x28fc2c9824307ba 0x3c7c17189e11dd2))))) (q (q (q (q (w 0x31d2037c0010b22 0x123c6a780cd01a6 0x60008f1f00de 0xb2c16781ff0d59) (w 0x3bdc3038bb080df 0x3820aec8db10fa 0x295c260433f81a2 0xc440ae46a18b32)) (q (w 0x3ad4181415d89ca 0x28fe08d8eb70612 0x6740cd82d70c95 0x171c2df82530276) (w 0x1bbc35786b51a06 0x34433884210cda 0x67619780d3019a 0x208406f8df9155d))) (q (q (w 0x242c40e853918ae 0xfec229874b0d3e 0xcbc20c874311b6 0x67415b80bd07ba) (w 0x1d2c34281710526 0x271c3e687470ef2 0x2f446d83fd0626 0xcbc20c874302ba)) (q (w 0x15d4612419d87ba 0x3c5c485885b0602 0x18f42e686151a7a 0x1f341fd8453033a) (w 0x271c46d815d0ef2 0xf7420c87430e8e 0x1f8a0aec32f017a 0x206c0ae849f147e)))) (q (q (q (w 0x20544f085930bbe 0x57476d881e82bb 0x9d440a415d93c2 0x77c494415d82ba) (w 0x4bc18888ec833b 0xe8c1ce84dc83bf 0xea41d681108ddf 0x284c40f41118b16)) (q (w 0x278677884b891db 0x2162509c3c115e1 0x208251fc52f0a6a 0x237252bc81d0a6a) (w 0x3c2c40848dd87ba 0x2cba557c80f1016 0x2e7615e892d099e 0x39dc1818a7505b1))) (q (q (w 0x185411d84fc9763 0x342227eca75034e 0x1802507ca0f10de 0xfd440282710876) (w 0x177c32a84b5082a 0x77c2e3893694eb 0x2074522812f03bf 0x34b2612c0bd07ba)) (q (w 0x301c620850308fe 0x10ec61284e90ab2 0x14bc121841507ea 0x195429785fd0fe6) (w 0x320e541887498eb 0x32fe19481551529 0x2224361841902f6 0x7ea681c6e10dce)))))) (q (q (q (q (q (w 0x3426732817f0d6e 0x150c0fd85730b39 0xd1c32086710a3a 0x106422983130652) (w 0x22243cc88a707fa 0x1afc35e86c711b6 0x95411a82931a12 0x142c1ee8d0302a2)) (q (w 0x320c06680d309d2 0x249a2cec0bd00ca 0xc39a81691112 0x26f4185832507fa) (w 0x20842ce81250a0a 0xf741fa8c2509d2 0x167632a8c75017a 0x2a5428e81e5111d))) (q (q (w 0x1074229832909ba 0x1a5446d8889114e 0x2f41ee80e30d2e 0x34c793488f89d2) (w 0x20847538065111e 0x127424b8c250876 0x17f42ce8485093e 0x2f432a841507ea)) (q (w 0x14ac612459d98ea 0x77a2cec7f30b3a 0x7ea0efc12f0622 0x1a140bf8151046a) (w 0x138c28241fb8d8e 0x7ec2ba81251aa6 0x1aec3bc86711042 0xc2c18980d3019a)))) (q (q (q (w 0x320c3a587430e8e 0x2f41ee84191116 0x357235dc065065e 0x389c595488b9506) (w 0x15d409385150c9e 0x1a140fd87790f9a 0x1d2c3a389c714ae 0x19c440e84190d76)) (q (w 0x34c1978afd0626 0x2f4032888b019a 0x125c6cd41fb87ba 0x33457e81fb093a) (w 0xcbc032888b01a6 0x206c0ef881f03f7 0x1fcc2ce80bd07ba 0x34424f8c828b3b))) (q (q (w 0x10ec13889148c9f 0xb6c27e46bb9016 0xaf408d8e770606 0x2e74032864f0fc6) (w 0x20141388ccf0c02 0x10541fa86bb016e 0x29d43f9859d0caa 0x7743e942db82ba)) (q (w 0x356c41087e3141e 0x322c25b80a715c2 0x19544028271057a 0x57424785d30b9a) (w 0x5743f985df05b6 0x95449083fa89fb 0x1dc43b786851276 0x139469d854309ea))))) (q (q (q (q (w 0xf7440f881d025e 0xf740fd459d817a 0x1674276881f017a 0x178c2e686551036) (w 0x5743f984fd05b6 0x9c415e84b683f7 0x3bd43f144b78caa 0x2dc1e28a7f099e)) (q (w 0x9c415e891f096e 0x19540ae88051036 0x7ec27e82db0b9a 0x7ee138880482bb) (w 0x1c9a16dc68504a9 0x2052267c2551a3e 0xed45d7415d82ba 0x13045b08b4500a6))) (q (q (w 0x1d2c34f80bb01ca 0x123c43a88890eaa 0x13f62c581a6876b 0xb622c5ca6701c5) (w 0x167631d83010ac2 0x77a2efc11b0fbd 0x3a5c28241df8182 0x124291464f8a02)) (q (w 0x65e48581968093 0x1aee4a288ab1c95 0x3b420aec15d1dd1 0x344753472785b2) (w 0x223e533825490eb 0x88a507c1cd1c8d 0x157c2de4a759812 0x30ec2c381a69507)))) (q (q (q (w 0x2d162b085d50c2a 0x69a5b0c6851a51 0x3c844094b9d8ac2 0x320e13b85fe98eb) (w 0x2522681c5890b65 0x6e42de4d0b9202 0x13a46a38c409a3b 0x33fc5704d1f8a6a)) (q (w 0x19442ac85cd0b9e 0x34742814cff8a6a 0x6e42814d1d99f6 0x8d470541b999f6) (w 0xb2c55c4d29846e 0x77a69ec64b0c8e 0x34c62f41df87ba 0x37841ee841d0832))) (q (q (w 0x24bc444824f046e 0x117407386970d2a 0x2dc4fe8a3a883b 0x34b2612cc2500ca) (w 0x1754280850306fa 0x14d42ac865115c2 0x14d467f8c8298bf 0x19440ae82e3184a)) (q (w 0x31d663a8c258fe6 0x218c39785811aa5 0x140c18585291d1a 0x3a2c12a81250a0e) (w 0x1cec34289450c32 0xa8c1fd873f0e6a 0x114c1ca85c70182 0xf7457089110baa))))))) (q (q (q (q (q (q (w 0x77c42e855902ba 0x14a461e4d2d8cae 0x218c1978e0a987b 0x49c0968945187a) (w 0x8d469d8735024a 0x18bc1fd85c7046e 0x5741ee8453072a 0x195c0ef885d0ab2)) (q (w 0x17459543959a5a 0x8dc11a851315fa 0x32e419787750b8e 0x30f41858863129e) (w 0xb0c0d481c11636 0xf741ca8c230c2a 0x21742ac815d05c6 0x34b4149865703be))) (q (q (w 0x200c63a88130182 0xa4c16d41c1984a 0xe5655f8c6483bf 0xff2317c4ad09b1) (w 0x25e618c8bbf12f2 0x2afe35f87431ccd 0x33ea612c6df1c85 0x1f8a63ac6390baa)) (q (w 0xdb459d4cb985a2 0x15d4623881e9a5b 0x14c0724d3b8ae6 0x19dc7348e429a8f) (w 0x34c06e82ef05e2 0x2ec1da86ff0d8a 0x5741018eb3015a 0x1945ca43b5891e)))) (q (q (q (w 0x18e41bd87509a9f 0x36261df8d4e9ab7 0x193a696cd2d1991 0x1944e44d95864a) (w 0x229a6f0c2031393 0x1a5c46d894f083a 0x1076151806501ce 0x253e2b38eab12b5)) (q (w 0x125c4adc0d31e49 0x107620e815c9bf3 0x1072705c6450b3d 0x362220ec7f30182) (w 0x15ec55e4d89891e 0x346a55ec3b311e2 0x13b451d4e1383ea 0x15247218b5a9477))) (q (q (w 0x1d5c60e8e990afa 0x236c36f88ab0f26 0x118422a87350e76 0x80c55e88dd1476) (w 0x1e5a22ac3bf091e 0x311c2b98c1d1baa 0x5741018455101a 0xf7440884b5155e)) (q (w 0x39e45038a2a88ab 0xed422a4797801e 0x390c74143b59022 0x19dc20b8c510772) (w 0x2d745198e0d0e62 0xf74032897901d6 0x18641888e8d0406 0x1cec34f86c71156))))) (q (q (q (q (w 0x28ec075c73f0e6a 0x14ac641445582ba 0x5741718455101a 0xed440586531022) (w 0x2dc2f1841d0fe2 0x1944ad888a876b 0x1e24407881107ba 0x203c62a8497016e)) (q (w 0x1fc41018abd076a 0x5741ee841d1022 0x15dc6e941c18382 0x107668588e4876b) (w 0x2fa222ac02916a1 0x10cc6dc45778bca 0x237632b8d2e8e63 0x1262472c271150d))) (q (q (w 0x10d46d6449987c6 0x2436137890c92b7 0x3a724bcc52f1689 0x14d46a44a0784de) (w 0x2a1e05a8e569477 0x57a557c3b318b5 0x31c4193415f8662 0x102c1bf860509f6)) (q (w 0x11f431c84390ba2 0x2d163298a8f0b9a 0xf12503c11b140d 0x178c67343c5816e) (w 0x2d6e0328bc496a3 0x28ee62285cf1475 0x19440e89fd1bed 0x317c12e8c3c93fb)))) (q (q (q (w 0xfd45a889fd0ab2 0x2bf65228afc93fb 0x17541858e2d1561 0x14d412e85030a12) (w 0x2bf451d855918be 0x19444fe881f065e 0x27f603283dd07ea 0x37da57ecd891041)) (q (w 0x2722075c3dd01d6 0x2cb428f4b518526 0x1a6c0aa85030f26 0x2d6c0738a4d024a) (w 0x1942f1852b09d2 0x37e44454b2d8406 0x2cb440f832f18aa 0x208455780eb103a))) (q (q (w 0x57403283dd13fa 0x222e493851c81d7 0x3ae0e080eb0fe5 0x18f432086151739) (w 0x3ac000815c8383 0x6dc2cd40eb9dd2 0x249e096825082bb 0x245a20ec41d05d5)) (q (w 0x2dc07549fd8c1e 0x2d6e15c892281d7 0x32425cece491131 0x7d43684be98ca2) (w 0x269c4844c5b83fe 0x324663680ea9213 0x339e2748cfd1879 0x2d3e4d38b4f034d)))))) (q (q (q (q (q (w 0x161c6788d9f1b19 0x175431e4cf1834a 0xcfc06888a099fb 0x191c5d989909a17) (w 0x1d843e78d7f10f6 0x4bc53049918b82 0x21f42674a6180ca 0x382267c12f125e)) (q (w 0x2f0c12848a19142 0x286a5e1c237019a 0x39f412885c31766 0x1a7c49788ab0ec2) (w 0x34be09786970d2a 0xa845ee8e4312b1 0x23f24acc12f052a 0x954165892f17ba))) (q (q (w 0x16433b8959083a 0x123c69780e71caa 0x23f649c812f1786 0xb9672182e50d9d) (w 0x22861f280cd1141 0xb9614a82a105c9 0x1cb2441c88301c1 0x24e67388255026e)) (q (w 0x359a172ce1305c9 0x194c67b4959925e 0x219c41f88531a5f 0x1fdc69787fa9a93) (w 0x133c51447f79006 0x2d1447e881a9acf 0x2074402881704ee 0x142c64888230fe6)))) (q (q (q (w 0x348421d48fd85c6 0x34865f48559180e 0x19346bf83b11849 0x22ac2478d751a9e) (w 0x39c34f87610d2a 0x1a5c4978e7d00ca 0x311c2b9806501ce 0x1a0465f8a4c984b)) (q (w 0x33dc68f4cbf8406 0x19442ac8c071a42 0x2d9268fc52b0bc6 0x2cb46a44b658652) (w 0x324420a8c251a3e 0x208c47e852b0bc6 0x19dc68d824e965b 0x34c02d85c3059e))) (q (q (w 0x38407386470c9a 0x1d5434f86851156 0x1a6426088a10ec2 0x15cc40083bf082a) (w 0x14ac3fb8c3b1a3e 0x105459688030bc6 0x2cb647e84e91922 0x347c4058cbf1021)) (q (w 0x1fc42f1852b1a5e 0x105459688131012 0x1302404c8fd1922 0x1d843d848fd9daa) (w 0x1a7c24784cf0f63 0x1944596c0e70d2e 0x3096418882d00ca 0x195440e80651659))))) (q (q (q (q (w 0x121c0af4b2d984a 0x151c33f8a470982 0x256436186190ec2 0x1a5c34d869f03e6) (w 0xefc09780e7178a 0x377a0afc82d00ca 0x1a5c34f84cf0ec2 0x2074032895981ce)) (q (w 0x2014596815f0caa 0x33dc40d415f9012 0x186c45c85e3102e 0x11f40328d66948f) (w 0x324440e88171036 0x57c402861b1172 0x21bc070415f9012 0x291c68f8afc965b))) (q (q (w 0x10543f9815f0a56 0x16ea0afc8091922 0x85449448098b0e 0x57c4114a47860a) (w 0x1ca40bb825482bf 0x5de2f787af0d0a 0x260a57ece6f02bd 0xec41a58c5307c6)) (q (w 0x35fc2608c2580b6 0x237c68fc0e7197f 0x1eb434f88891a43 0x1a642f787af0f46) (w 0x2bf60af841515fa 0x283e1498a0f161d 0x5da6a4cd250981 0x5de40287f30546)))) (q (q (q (w 0x9426a7ce6f0fe5 0x36f2684cd09046a 0x384c1774d678726 0x36367218d8985d6) (w 0x1a7c07381771029 0x5de0af85ef0f5e 0x342634286c71a11 0x36b62b2831d0a0d)) (q (w 0x36e60da81ab0b41 0x676181819d0611 0x283c0ce887501c1 0x206c72a847d0cb6) (w 0x1fcc402881704f6 0x1ebc34f868502ee 0x57c2f48c910bde 0x1d2420c415f95fa))) (q (q (w 0xbc45bd893882ef 0xa8c40e87011156 0x12f474f87610eaa 0x9ee60284530806) (w 0x19dc6c682e51df1 0x2e543b0805b0e02 0x1ee2172c3bf0982 0x9ee602827b08a6)) (q (w 0x1d3414581371039 0xebc1d8845306ba 0x35fc26084bd1686 0x16c36c4749900a) (w 0x368c0738b7b0356 0x1c0434f88ab05e2 0x5c43a487610eaa 0x201440a82e51042)))))))) (q (q (q (q (q (q (q (w 0x222434e8d208db3 0x9543a4c6e10dd2 0x208413d82930db2 0x205c402848f05ca) (w 0x34c06688151922 0x17f476d806d0306 0x18f213dc5e30a66 0x114c11585bd12f2)) (q (w 0x130425e87d3075e 0x2d823a6c5331836 0x1441158195024a 0x1a7c6d180e70fa6) (w 0x1d36299874d0ec2 0x1d2440286d904a9 0xb94410874d0526 0x334069827b091e))) (q (q (w 0x264213dc815100a 0x106c26083e3077e 0x1a7c4448761091e 0x1d2607086d98d2a) (w 0x9ee40a850b04f6 0xb923a6c1f51271 0x123c450882101a6 0x205413d86510e92)) (q (w 0x142c41188051036 0xa4c691427b82be 0x1d261dc859885cb 0x34ba3dccdaf0d35) (w 0x208c40b85e30a66 0x9ee0af8c9104f6 0x25e613a86551db5 0x9ee0af827b1046)))) (q (q (q (w 0xbc407381ef17ed 0x283e0ff8e429323 0x2bf627481470511 0x13dc27a83711af1) (w 0x171c12289491d76 0x35d459842458b86 0x1b342be8ec90f0e 0x91469a8c510ce2)) (q (w 0x34c0668e71052a 0x9143a682e8848b 0x1ebc342870101a6 0x1e8c45587a510fa) (w 0x9162f787ab0f26 0xbc23a6c29717d9 0xdd23c3c2eb141e 0xdd62a3830f0772))) (q (q (w 0x35d41ae85470e91 0xa6c15686ce8e93 0x95409a872c941f 0x19dc3a4857d141e) (w 0x2cc606980cd18a2 0x4dc69a83151249 0x23c459880e0826f 0xf8c6af8724924b)) (q (w 0x24925b0c41b0f2a 0x207429888211156 0x14b440e81370a5a 0x1ebc342869f0f46) (w 0x1eac3c987a510fa 0x23741b249258bde 0x3a6c761822b094e 0x46472182451042))))) (q (q (q (q (w 0x368c09b87d30cee 0xcfc3f187a510fa 0x324440b847d0d3e 0x1a1473880d3019a) (w 0x91640e85ef0f5e 0x36343c3819b1a35 0x39c02d86770337 0x1a7c06980cd0e02)) (q (w 0x20545b385ef0f5e 0x195c443433f9042 0x11f45b38245067e 0x20544928c91102e) (w 0x123c65f4245900a 0x1eb446f87a31112 0x17bc3d7869f01ce 0x57c13d82451036))) (q (q (w 0x207409b8b30848b 0xb5c5a9433f9042 0x1ec2e18235022a 0xa4c587824f039a) (w 0x67a443c2e3148e 0x73433682350266 0x2c3c376824f04aa 0x4ce52388870526)) (q (w 0xb640998da30fa5 0x23c419f84e91dba 0x21f43d786850d3e 0x1e4c3d188ab0f4a) (w 0x196c49285ef0f56 0x324648881708fa 0x34c06684b510ea 0x20845b380d10fc6)))) (q (q (q (w 0x129c6d18e9a8267 0x8a476188dd06ca 0x3443f181330b22 0x12d423e8b6710ea) (w 0x1ebc34f8c91102e 0x347a099c9250bde 0x914099881b091e 0x1eb434f888911be)) (q (w 0x20142f787af0f46 0x38da099c15f04f6 0x105c24b86df0772 0x91611a824e82bf) (w 0xbc213dced31529 0xcfe15082550356 0x31d2376c2751db5 0xe941b24887929e))) (q (q (w 0x16dc18e85230a3e 0x175c30a86130822 0x249629684e90b9a 0xd924a7c11918f5) (w 0xc741b24b318c26 0xd541878f0096a7 0xe4c5e74bed86ae 0x1e5620f88ef0f2a)) (q (w 0x2f3e02a83311109 0x35d44a382cf020d 0x123c1d88c5307c6 0x2fde3368e7a820f) (w 0x351a099c0b50265 0x34c5e74c0581a6 0x106c0ec887a979f 0x2eba3cac79511de)))))) (q (q (q (q (q (w 0x201243dc0d30762 0x324c3a941338266 0x5fa63ac6530872 0x41c26042498492) (w 0x123c50288df1c2a 0x22244558794820f 0x10e45f48c748f2b 0x31ee1658bdc98eb)) (q (w 0x92265fc2f105d6 0x2792124c7010d8e 0x147260bc5eb182e 0x17342ea85270316) (w 0x125c1f1841a8317 0x13045a18ba68837 0xec5044ba79afe 0x347e1988057083e))) (q (q (w 0x23fa3cbc0190f2d 0x1eca47fc3bf0406 0x1cae267872b014e 0x1c9a5ecc6d117b1) (w 0x18f432086150ac2 0x34861938ce28e4f 0x5fc69ac97b04a9 0x2ab62a18aac9a8f)) (q (w 0x24bc44488a3049d 0x228e63986970d2a 0x339e2ac852919cd 0xc54195845917d9) (w 0xf0450983550976 0x171420c4a1380c6 0xf6c2e28adc9b1b 0x9bc09f826495bb)))) (q (q (q (w 0x25fe4bf85069b5f 0xb860d081a305c1 0x36f62b081bb0b71 0x3c5a6e9c2a31029) (w 0x15941b24dd584ea 0x31c453d840a9bbf 0x17244c14df98c72 0x1a5449788891a82)) (q (w 0xcbc03280e70d2e 0x17545704e13816a 0x1ee63dc80e69c33 0x284c11a81cf0da9) (w 0x1d846a08e7f02f6 0x1a7c49786c30c32 0x39c5e286970d36 0x2d45e1848f00ca))) (q (q (w 0x20741718591025e 0xc5c2da4a138fe6 0x175457082f50b7a 0x12042fe84030a02) (w 0x14d467f8c4508f2 0xbd65098c070ab2 0x2d418bc88f01cd 0x1843e945b58546)) (q (w 0x315c2018500911f 0x17e46fc4a138ab2 0xd522fcc5cd0ba2 0x184c5a945198a32) (w 0x308a5e1cc231d22 0x16142018b530c26 0x2fa42ac8c471882 0x180453f84b68807))))) (q (q (q (q (w 0x18ea53fc2bd04e2 0x54c0904b239646 0x167460685610b56 0x9b42ec81c30c76) (w 0x88c20283011916 0x12dc5ad8b2f199e 0xaf41388a7f125a 0x31142e78a128243)) (q (w 0x9c453f81210a6a 0x17645914121902a 0x12042028c8b04da 0x29fc15e8271165e) (w 0x104418589d682a7 0x1cb20e1c5d70a86 0x341c60f44b79df6 0x1cac4ca85d70b8e))) (q (q (w 0x1676097887d08fa 0xa4c62e81c30c79 0x11f426780a70b3a 0x1a7c34341c390fa) (w 0x1e6a2cec5f10f5e 0xbdc270839f0dea 0x113c505468788fa 0x203c3c4844f9aaa)) (q (w 0x1cae40687f10a7e 0x70a3cdc5d70815 0x24b63d787a50d0a 0x17c24cacc8104a9) (w 0x1fcc411881d125a 0x104405382cc93af 0x70e49781c29647 0x175c15e87b309f1)))) (q (q (q (w 0x1c9c3f144f9923e 0x13e40538e571d4e 0xaf42f887a510fa 0xc5427b44f988fa) (w 0x2c3c0e044f78262 0x3a9466a81a68383 0x15642ea86151dba 0x4dc25b47b38a6e)) (q (w 0x1c9c1498255026a 0x2d454387e31d4e 0x1e9434f868510fa 0x7040e685f10f5e) (w 0x4de402881d08fa 0xd9225bc8891481 0x2a1e37a88a50abe 0x2d6e23e8c711a41))) (q (q (w 0x133a3d9c7b31785 0x2f0e42d84cf816a 0x247c0a285d904c9 0x31a622c2bd04de) (w 0x15b462e4c818132 0x1d442ec82bd1b5e 0x4bc2da475188fa 0x301c2ea8ca09917)) (q (w 0x15646118c571222 0x175c5ad4c078a6a 0x317431e855f18af 0x1382343c47d0d0e) (w 0x18f46ad8ca185ee 0x32ec650837c99ab 0x33542eb8b5b0816 0x338a343c47d0d0e))))))) (q (q (q (q (q (q (w 0x18f453d8ca18bae 0x335612f80c518ba 0x102c373830b1b15 0x18404387d099ff) (w 0x2adc01180290756 0x16b41858a7b09b2 0x229461083c90a86 0x1f7a3e8c47d150e)) (q (w 0xf6c24284ad1a16 0x16ac5ad836509b2 0x2ade37a847d0abe 0x32ec0dd858f0b71) (w 0x365c5ad82c306be 0x317460f85d70c2a 0xcbc3e880a7156e 0x6ee27282e308fa))) (q (q (w 0x9347068dc102f5 0xa4c3b8868500ca 0x29ec31e8c650016 0x229461085d70a86) (w 0x4bc21c847d191e 0x132a005c1c30d7e 0x13843b885d703be 0x16ac6328b5b09b2)) (q (w 0x4bc23e85430abe 0x175c67f825483bf 0x77c62e8c1f0526 0x6ec097800b014e) (w 0x2d1423e85f90bfa 0x322a005c43917d2 0x2c3ff81bb80ca 0x1362005c43917d2)))) (q (q (q (w 0xf6c1e4830b1dd6 0x11f46478a871842 0xf2431741df8872 0x8c1d580868587) (w 0x29ec22a84d9023e 0xf241cf82c30b5a 0x11f454388a51842 0x132e23e8cd4873f)) (q (w 0x21aa1cfc2c1073d 0x1364671848507b6 0x282c1a983af0616 0x1a5434d88890c32) (w 0x1940ef80a701ce 0x17e42fe8a3f065e 0x1ff421c8b4508fa 0x1f462e68d2e8c5f))) (q (q (w 0x10e423e8ca7191d 0x18f427d8ca0947f 0x18f43e8847d18ba 0x357227dc43908fa) (w 0xb045a747d18b92 0x2ade24f8dca950f 0x21ea610c2430265 0x13046bf8b430166)) (q (w 0x1a7c03280e701ca 0x17ac3d688df0f5e 0x39ba43dc48f0fe6 0x21ec40d4c8f814e) (w 0xedc23484c290f7 0x329e0f882ee9943 0xec45a186df17dd 0x123c3d484c11afe))))) (q (q (q (q (w 0x1e8c45587ad11be 0x1d343944bef8bde 0x2d5c4508e1e99ab 0x33565ee8cd499c7) (w 0x1ea466a8c0519c5 0x1e8c45587af0d3e 0x5cc3b247a98bde 0x1ca417582cb0c8a)) (q (w 0x1e9443e87af0e02 0x13942f787a3128a 0x105c0ba8b0082e7 0x150c5b380e71732) (w 0xa4c3a6864116ae 0x1ebc34f8e1102e6 0x12742f787a3128a 0x329a0b9c7a9092e))) (q (q (w 0x71c00e4175859e 0x98c208401d8112 0x8640d341c79636 0x1d961978a3284c7) (w 0x1a145028b230616 0x2c062f687af0f5a 0x25143d2887d0e41 0x1c863d587930f46)) (q (w 0x1dde3bb85c118a9 0x314a3cdc79b0c79 0x13046928c25166a 0x3f258dcb431afe) (w 0x1a7c05980e7001a 0x123c58d40fd8d56 0x1a7c44488ab11be 0x17bc3d787a30f5a)))) (q (q (q (w 0x17418a8a2a9637 0x2c8e02c8c5080bb 0x2d9c0728053175d 0x16459a4b9998a2) (w 0x35225cccb99166b 0x260a612c8ab1112 0x2ecc1c587c90e8a 0xbc262ac48f0982)) (q (w 0x160a653c2a703ee 0xd722c1c64703b2 0x13a42a04b999732 0x150c09285070a12) (w 0x2bc42d0817f0616 0x1c12578c20500c6 0x243c1a947058842 0x3356435832f07b6))) (q (q (w 0x35d2671c469175d 0xb543264cff8aea 0xd3c009831a9a0f 0x2ac1454d0b86aa) (w 0x2e45d74d218172 0x2224459886a9a4b 0xdec1bb85009a83 0x84c40443d787ae)) (q (w 0x34c0844809950e 0x38419f8255046e 0x1c0415180b5049e 0x17bc3d786850d3e) (w 0x42469380e68213 0x1a1434f82a3016a 0x1caa084c5ef0f5e 0x11f40e0821713ae)))))) (q (q (q (q (q (w 0x1eb450287a3128a 0x2c6c73a887b0be6 0x24b4403472b8bd2 0x17cc39587f5105a) (w 0x1cae58d8e7510f6 0x13542dd85891661 0x85c46e85d716b6 0x16ec1e48364900f)) (q (w 0x2374403830503d2 0xaf448f82170c26 0x1cac543881508fa 0x2c6c73a887b08fa) (w 0x1fcc496881c8e57 0x17b440d8657100a 0x2c6c40d48079636 0x207c0b9881c90f7))) (q (q (w 0x21ec32b847d0fe6 0x11f432b8a87039a 0x5ce395880710f6 0x2c6c40e84f91029) (w 0x14fc0b944f98cae 0x2c0440241738bd2 0x175c32b87f3103e 0x11f40b98559183e)) (q (w 0x1d9440f472b90f6 0x17cc3d68a050fe6 0x175c39581c70616 0x11f432b8c5d183e) (w 0x5ce0b9855910f6 0x125c0698b35133d 0xf6c6c9886b1aba 0xda41858c8f081e)))) (q (q (q (w 0x1946a58a0b06a6 0x1a7c4448a05087a 0xcbc3d787a30f5a 0x1fec2f484150be6) (w 0x2d5c63d41c79636 0x1c04073876305e2 0x1cae2f987af0d3e 0x2d5c33b80cd01c1)) (q (w 0x1d8c17882cb17ba 0x17cc3d7869f0e02 0x2c6c0e38850900f 0x2cac1458e5a838f) (w 0x2c0c706831517f2 0x23761b484e51c22 0x1ff22efc5df0fe9 0x17ac3d189451bce))) (q (q (w 0x12143bb492d9002 0x2d7c443499f89b6 0x177c26e84e3075e 0x15d452084851aa6) (w 0x25143c9892d0eee 0x196c3d187ab1112 0x1ffc3fa88010bd6 0x11f42f481730a82)) (q (w 0x379c4164887838e 0x2f0c40849d79062 0x12143ed84dc9023 0xf0c3bb8de71482) (w 0x275c50583af1022 0x22243d2847d065e 0x1eb450287a3128a 0x133c42c47db8bda))))) (q (q (q (q (w 0x17b43d287db101e 0x221c0e3847d02e6 0xd7475c864e8fb7 0x354c28a84e302b2) (w 0x282c185836911e2 0x222419787651a96 0x35d43d68a05128a 0x17cc3d188ab0aea)) (q (w 0x1f6c40f88210c9f 0x221c2f481730a82 0x379c327882c8fb7 0x20c42f987a3128a) (w 0x221c3ed865b105e 0x71c2f481730a82 0x2084390881c8c9f 0xaf462e8543125a))) (q (q (w 0x1f6e0b981c70be6 0x177c3ef82c70225 0x290403f8649090a 0x259c5a785750eee) (w 0x3d4647847d06ca 0x15942b388210186 0x185430387db18fa 0x222415e8c5d0c26)) (q (w 0x32dc2f987a31156 0x5cc0e3864f08fa 0x46426e407f903e 0x290424287e501eb) (w 0xebc1e187d50eee 0x1eb44448a051416 0x20c419785f30f46 0x5cc03f87f5105e)))) (q (q (q (w 0x205203fc1c708fa 0x71c03f81138cb6 0x71e628870a80ff 0x137659a80e50636) (w 0x1943b28a0b06d2 0x200456087fc8bbf 0x1d9446e8a0a8c9f 0x1b1c42d8d4b00ca)) (q (w 0x281445588890f5e 0x1e8c4a2864f0f5a 0x2d523edc32f0be6 0x35d41b68b3b036a) (w 0x379c4788ac31992 0x193c3ed82030aea 0x1b1c4a288ab0f26 0x17cc3d787a30f56))) (q (q (w 0x1fc0b9861b065e 0x167c1b686ca8c9f 0x56c0ff86b51586 0x226416582cf0d5a) (w 0x14546ba85bf0076 0x23c42ba8d5314f2 0x22ac4a2832f1002 0x13b464885de8fb7)) (q (w 0x28143d7869f065e 0x1eac3c987db0f5a 0x5cc32785f30f46 0x57c3a645df80fe) (w 0x5d407287a902bf 0x1ebc34f87010e52 0x2af42f987ad140a 0x218442c80650406))))))))) (q (q (q (q (q (q (q (q (w 0x5cc2ef87ff00fe 0x3a6457c8e208c9f 0x1f6e5ab874c8f53 0x39bc17881751d1a) (w 0x4943d483b909ba 0x193c276806502fe 0x1a7c3638a050f26 0x1ebc3d687ab0e02)) (q (w 0x1ffc43082030be6 0x32442a0807f0bbe 0x4da03fc1730bd2 0x2b5a09bc2431636) (w 0x281c51c87e3093e 0x21ec03f8137100a 0x2b5a09bcb1b1cea 0x4dc40a41738c8a))) (q (q (w 0x5ce0b98d54826f 0x1e8c4a28de71041 0x31ca26ec81d0bd6 0x177e2f587af0d3e) (w 0x5ca09bc13709b9 0x193e272832f0d26 0x1846d180bf01c9 0x193c5d68dda817f)) (q (w 0x2fea0b9cd4b02e6 0xcbc0b9864f80b6 0x1eb4502894502e2 0x5ce2f987a31112) (w 0x368c05f801906a5 0x1f8c4a787d300c2 0x36fc5818581090a 0x1ebc34f832f1aaa)))) (q (q (q (w 0x1eb4502847d128a 0x5c40b984e50f46 0x4dc43d88bf0be6 0x355a05fc81d00fe) (w 0x352c6ee413787ca 0xcdc53c4173865e 0x2fc26e47a981a6 0x11f43d98ee6817f)) (q (w 0x196c62244dd8cae 0xee402d83548f67 0x56c35a86cb0cda 0x14542df864903aa) (w 0x23c43d48d751aa6 0xcbc6a588210aea 0x222443d84dd02e2 0x28143d188ab128a))) (q (q (w 0x1fc05f85f10f5a 0x19b45ab8a6880ff 0x207a05fc6b50d72 0x3e41ba407f80fe) (w 0x125c3c3872501f6 0x1545b086770ce2 0x384072800f0152 0x3e6099807e801f)) (q (w 0x3ee16582970ec5 0x56e07c84f910f5 0xdd639580d301c9 0x1fcc59780650526) (w 0x1ebc34f85e904fa 0x195c0ad82e30be6 0x13e607c887b08fa 0x175c2b6837d0821))))) (q (q (q (q (w 0x2e1c65b8641038a 0x205423e865b057a 0x13e40e2c87b01f2 0x1ad60538d4e8823) (w 0x29a433b44118822 0xb3c600472b96ae 0x33439587870e9a 0x2004478800f01a6)) (q (w 0xdd23efc8890ffa 0xdd62f987af0d3e 0x2d5a408c29300ca 0x2b74737874d1cce) (w 0x73c101885b06ea 0x1b1c032817b02fe 0x22243d2887d0f5e 0x2df409285f30f46))) (q (q (w 0x11f42f487df1022 0x1c043d687a301f2 0x1e9443e87af0d3e 0xb8c27c887b0be6) (w 0x2a1a0bdc6b50822 0x56c0e24375834a 0x1841e1862c838b 0x149c19488210fa6)) (q (w 0x242c5a7830103d2 0x21d430a856b0b6e 0x190467e8b27023a 0x9bc4868cb70ea2) (w 0x1fc58d865b057a 0x5ec07c887b08fa 0x56c0e280a7102a 0x367c12e819482b7)))) (q (q (q (w 0x161c1e4852119e2 0x14c454388091d4a 0x195c16083750b6e 0x33f42e6851e838b) (w 0x2a1c0e285870c7a 0x195c16083750b6e 0x11f403f84150a62 0x5ee0bd80f910f6)) (q (w 0x34c0e2c0cd0e55 0x2084478800f0f0e 0x3ac21bac889103a 0x334395874d1c86) (w 0xdd4153800f01a6 0x5ec40e882111e2 0x1ebc34f87010f5a 0x1e8c44487a510fa))) (q (q (w 0x1d32007c15b0be6 0x1b3a0adc0e1038a 0xa9c0fa817b8e56 0x1d8c17780d3019a) (w 0x1a7c38080e101f6 0x9aa07dc5f30f5e 0x20520e2c63f09fe 0x3c23e8c7d057a)) (q (w 0x21ec089887b01f2 0x20443f941138d6a 0x80c41043758226 0x1b1c3f9806502fe) (w 0x2df409285f30f5e 0x11f42f4837519ba 0x21ec08982e301f2 0x652089c6b5001e)))))) (q (q (q (q (q (w 0x69c572889703c2 0x8f411d80090b6e 0x1ecc40a43758ba6 0x21ec08980f908fa) (w 0x26dc5ab4411801e 0x1c0434f89910f0e 0x16dc41085eb0f5e 0x14b476e82930572)) (q (w 0x24940e2814509d2 0x21ec26e841108fa 0x3e40a28cb306ea 0x44c2968afd1dba) (w 0x71603f800f09d2 0x1c0434f815b1321 0x17ac07d87af059e 0x2401881651042))) (q (q (w 0x13740e280a70186 0x3e4296814515fa 0x1fc007887b0226 0x1964419400f8822) (w 0x1ddc418407f8ca2 0x219c756877681f3 0x20ba07dc07f10c6 0x22dc32a848f01f2)) (q (w 0x200207cc07f01f6 0x1fec3ff86990eee 0x3c41140fb882a 0xbd4709882c8227) (w 0x7166eb882082b7 0x3c07c811302b6 0x201440f881b0fe6 0x22244a2817282b7)))) (q (q (q (w 0x15402d875502e7 0xbd6197899d0982 0xd4a105c6750415 0x1c2c6df831b0e2a) (w 0x49c62886771c86 0x34c032832f025a 0x22141db85b5019a 0x1940dd848f133a)) (q (w 0x21621bacc91065e 0xdd63f983750376 0x10466f3862502fd 0xdd442781bb0ff5) (w 0xcdc44241bb82b6 0x2732029c0d300a6 0x31441ae83e308b2 0x2d0c55c43758166))) (q (q (w 0x1d846aa82cb1c1a 0x1a7c4a28dbf0d86 0xdd407386950d36 0x267444283b1076e) (w 0x1fc403284dd891e 0x203c406880b0f12 0x17f20adc15b0376 0x6ee21c8b450bf2)) (q (w 0x2d1400586870fe9 0x3c40187fd0872 0x85c22744f98cae 0x70c0e087170eea) (w 0x3c42e853f1066 0x113e32b832f08fa 0x77c0e180a71451 0x70e03286570c5e))))) (q (q (q (q (w 0x70c42e8c8b089d 0x56c00784f900ca 0x1fdc2fc8b448387 0x113e23e84b51006) (w 0x11f46f384cf0ee9 0x6ec007885d10ce 0x11f40078c91089e 0x4bc03284108377)) (q (w 0x217440188670406 0x14f40dd865301f2 0x6ee0ad800f0386 0x34bc417800b0a79) (w 0x10e45a285f90d0e 0x6ec43188590ca6 0x2e0ad847d001e 0x18641e78ca319a9))) (q (q (w 0x1a5434d83651112 0x29c3f080e70586 0x1bd403281df156e 0x2d142fc8d2f0a7a) (w 0x1fc43c486530872 0x11f40058813101e 0x1372005c00f02b6 0x1fcc40d8065065e)) (q (w 0x207400581130242 0x200c337886682b7 0x6ee197800f10aa 0x1e5c246848719c5) (w 0x1a040ac899d0f86 0x20841018a09077e 0x3ec03288151036 0x2c0ad81bb02a6)))) (q (q (q (w 0x186466a415b865e 0x1ec434a869b1112 0xedc1ba80e70d3e 0x194442899d0762) (w 0x2154401848f087a 0x56c19784150ca2 0x57c07241bb801e 0x1a7c502817505e2)) (q (w 0x2abc3be877b0e02 0x214c1018de70eee 0x3ec03281c5109e 0x3c0ad80f90376) (w 0x3ee1d88bf281f3 0x34ba07cc0f9103d 0x132c2fc8753073e 0x44c21c8b4514fe))) (q (q (w 0x2e07c847d0016 0xba432482931609 0x150c2a486df1c86 0x166c6ba83b90766) (w 0x1c043c687cb1992 0x379c3be89450ef2 0x20cc43382030aea 0x195c42e880310c6)) (q (w 0x11f400586530cb6 0x392005c00f01f2 0x116422340f98db2 0x190c6f783e501da) (w 0x347c02e8e990ce2 0x26643c986cd05de 0xa9c14b87011112 0x1d543ac875b0afa))))))) (q (q (q (q (q (q (w 0x130447e88ff0ec2 0x80c55e848f077e 0x286c3078bf280bb 0x3b638088ab02ea) (w 0x1d843aa830f0656 0x123c260899b133a 0x1d84076875482b7 0x5d43a682ea81db)) (q (w 0x2d0c0f880fa82bf 0x5fc7068ca10982 0x1bfc45589a911be 0x57a07dc6f70df6) (w 0x3b45a186df1c86 0x123c0ad83b1076e 0x4c408340ed994e 0x1bfc07d88891156))) (q (q (w 0x3b4032848f0dee 0x3e603280f881db 0x19406680ed1039 0x13c40bf40ed81f2) (w 0xefc1018a2b1d32 0x3e63c986190d86 0x1fcc076805d1039 0x17640d800b0a16)) (q (w 0x17408986551029 0x4cc0a9881481db 0x2c08980ed00ba 0x1944090813281db) (w 0x2c089805d01da 0x31d4265813280bb 0x2c3298439168a 0x832005c11300ba)))) (q (q (q (w 0xa9416f405d8622 0x35342e4893681db 0x109a07dc12f0622 0x2c42083c3eb0866) (w 0xb4407641138b0a 0x4864c383fa81db 0x100a098c7931ad5 0x2f407041538ca2)) (q (w 0x57e2a28cf882b7 0xe20ddc48f0f6d 0xe346c641c38546 0x11ac6a841df97f2) (w 0x147c535851c841b 0x2c2c15a822286eb 0x2a2a1cfcb19159a 0x3ca1f2c0c118f2))) (q (q (w 0x100e085809f050e 0xd841b186f507b1 0x29b221ec8410823 0x218c18884e50a86) (w 0x179c194885d0c72 0xf6466c84291dce 0x32444268cb50216 0x184c1b08363087a)) (q (w 0x136c08c84d9075e 0x2b246d1443d88ee 0x211c05b8311174a 0x16ac6c087d91092) (w 0xd8c1ec8be91dce 0x11dc31c854306c2 0x104441b44478c26 0xf6422385ab1b02))))) (q (q (q (q (w 0x11dc31c836106c6 0x104440b44478c26 0x136421e844701d6 0x3ae23b84db0232) (w 0x28141aa832b17d9 0x2e843d680a90166 0x3b9c030883b0bde 0x324400787d707b2)) (q (w 0x184c1b0843f06c6 0x10a221ec3af08ee 0x18465a810b0e3a 0xebc20887d7106e) (w 0x136c08c80eb087a 0x2e82208c47709b2 0x132e05b844f80c2 0x179c6e781ed034d))) (q (q (w 0x7b61b18cd90852 0x7b4265c4cb0fb1 0x4341ec85b10b4e 0xd8c078810b021e) (w 0x1044075843d06c2 0x72426c84db0232 0x184c23b86390c7a 0x3c465a84ca81e3)) (q (w 0x46420880eb087a 0x3ae23b84d909b6 0xd12078ca0f0e59 0x100c0798429000e) (w 0x36a003c63d050e 0x179c66c8c97013e 0x1e1f88cb5000e 0x136c075861306c6)))) (q (q (q (w 0xc443b4409f88ee 0x27c3ec884700c2 0x184c77383d5016e 0x324423b84d9075e) (w 0x1c04172863c81e7 0x20a43f485eb0f5e 0xf6408e80071922 0x184c1b0836301e6)) (q (w 0x3ac23b84db09b2 0x3ce1ea8446800f 0x16643cc87011a45 0x324c41488490aea) (w 0xf642b6884b023a 0xa4c2a181c901e6 0x21343f4863d0c72 0x184c1b08363013e))) (q (q (w 0x11dc26c83af09b6 0x1e0038c9101d6 0x2c3422882871139 0x205c23b861307da) (w 0x3ac23b86130c7a 0x2da41aa4007800e 0x1eb434f8a0501ca 0x33c145409f8f5e)) (q (w 0x3822075c35d0196 0x2e843af803300b6 0x17c5d040f396ce 0x158415f86408217) (w 0x43e17b863c821b 0x10cc39880c71619 0x73c0bf41c987d6 0x7b609780650cfe)))))) (q (q (q (q (q (w 0x1902143c87d1749 0xc445d242e58aca 0xff42a1867a86c3 0xf6646d887d0c82) (w 0xd92201c2d51d75 0x12a463f439d873a 0x1e25280068823 0x193206dc00301b5)) (q (w 0x25f221ec4910af6 0x35e2223c1f70552 0x2e6a265c2a90532 0x304407080e70066) (w 0x13a4295851c899f 0x1d0443544dd8bc6 0x1f2227cc3dd06c2 0x15d44f187c71bca))) (q (q (w 0x13fe2a284e51c66 0x3b82293c2bf05b1 0x2bb4144453f8a62 0x11cc48b456b829a) (w 0xcc00989408adb 0x384073840107f6 0x16ae08c8d2a8b4f 0x16c640c8c91102d)) (q (w 0x155a2dac3c315e1 0x2cca312c6d10f06 0x14ac28243bb8776 0x25a44568d148c5b) (w 0x190e15280388c5f 0x3572176c20305d9 0x2814327466f9166 0x8c4d2467b8ef6)))) (q (q (q (w 0x24bc444866e8d03 0x2d407086970d2a 0x3ec2e28df68cdf 0x9ee295827a8d33) (w 0x3b3a35ac5591879 0x165c68546d986de 0x1d3c25145978a8a 0x1e94446896e8e3b)) (q (w 0xcb41a747418bd6 0xa8c6e8474f97f2 0xe461c889168ea3 0x25a23b4c3e107f5) (w 0x12144f7478992be 0x1e6646f8cd28f2f 0x1bda3d8c48b1c85 0x125428d47b39b4e))) (q (q (w 0x19d633a82088f97 0x21da34cc0bd0d31 0x1e923ecc30d0a96 0x2f123efc5f316e6) (w 0x199c64647e18406 0x43e08784da8fd3 0x136a13dc5e304f5 0x10bc2cd47f186f2)) (q (w 0x10be2a285750c12 0x136a063c0c70ea5 0x1fde25287f588ea 0xd0a3fdc20705e1) (w 0x24fc27946ef8dde 0x1ffe22d86228ffb 0x1f62400c34709e5 0x30c448b47d988da))))) (q (q (q (q (w 0x2b405d86769007 0x14740f2858c815b 0x10d420748098a46 0x20361388a989017) (w 0x3182407c0651b51 0x15146b4481191b6 0xefc02e8a5e9027 0x211e2ba8d52906f)) (q (w 0xa7c1598edf122d 0x212e3b9847308be 0x325a426c4a9192d 0xacc3104855894a) (w 0x36c2431c6d11522 0x1882433c66307aa 0x7e615981f91d1e 0x21ee2e085bf1595))) (q (q (w 0x18244e78d911095 0x22ac3d2888d0a8a 0x212e3d587930f46 0x277a43dc87b0c3d) (w 0x2cda443c4e51c9e 0x109615584251192 0x94e3728a3d04a5 0x1d4a1f2c2b107c9)) (q (w 0x15b2372c439147e 0x1540b9475388be 0x19c4a9417380b6 0xedc23384c2912f) (w 0x44e19d8112913b 0x202a459c4af19b1 0xac40548bf87d6 0x2d4a015c3eb005e)))) (q (q (q (w 0x238c21684490746 0x109a1d1c5e707d6 0xea62f3851d0752 0x202e02a803b01c9) (w 0x19fa024c04902d1 0x2a72464c06512aa 0x103246ec5e70676 0x3c4247fc3eb08ea)) (q (w 0x6bc394490b88f6 0xac412a490d836e 0xfbc2e54925816a 0xda61b4831a87df) (w 0x172e32e85350c09 0x14ec2998c2f018d 0x9e413b865313d2 0x196c34340c78e62))) (q (q (w 0x1ff2063c0c704f3 0x37441fe82930b8a 0x3362343c8db10fa 0x197426c47fd894a) (w 0x13a4316492d8792 0x12be2578b528c5b 0x1d5a49bc2bd1981 0x95249fc761145a)) (q (w 0x2ea24a7c1ad0356 0x21bc18f4953891e 0xc7464a486f8982 0x10bc579895092ab) (w 0xb1c776862092a3 0x7bc18483070526 0x2546304854512a2 0x37ca4bec2d112ed)))))))) (q (q (q (q (q (q (q (w 0x1eec3b584f30b8a 0x9d448a47f98ff2 0x26961e98a829323 0xd461e083511b45) (w 0x26b2471cb7711c5 0x320437249b79902 0x10dc3298731018e 0x11c421240c78aee)) (q (w 0x287c50c49d78a8a 0x1c6638c8e9893bf 0x1c7416a82d310c5 0x11a4f1c60906ba) (w 0xccc1a94047874e 0x42e05b810a874f 0x152456181ab18c9 0x1dac40088bc93df))) (q (q (w 0x13943da87bb128a 0x14141bf86809003 0xd5a340c1470a06 0x26bc25c4a0780b6) (w 0x197c29a85fc935f 0x283e1df85989413 0x137428f804d0ddd 0x13762f1852b09d2)) (q (w 0x147428f804d13d9 0x31ac08288e8809b 0x85c5878a74820b 0x10ac22685e0842f) (w 0x178204cc099013a 0x103c22583a30142 0x179c1f58099081a 0x179c089409989d2)))) (q (q (q (w 0x44e2ad8e948143 0x2cb426143a396a6 0x16c02a8670881f 0xccc1968d9a8897) (w 0x10d41f58426889b 0x22ac722455b8bca 0x133a377c575128a 0x133e23289bf0922)) (q (w 0x193624a82d10c99 0x7210bc659042d 0x7610a811700f6 0x33924dfc74d0f0d) (w 0xc3412c49ed86be 0x28629480a084b3 0x12e22c1c5830c95 0x2f1a516c4910762))) (q (q (w 0x2cc1454a3d8682 0x70632c81c08167 0x10ac19484851339 0xa1c3c74a5f885a) (w 0x32644c48c86850f 0x245c15482d69313 0x192c47481d91d0a 0xb5e36f86f30c12)) (q (w 0xbba379c84b0bd9 0x262433e4a69835a 0x29ae1f5843518e2 0x1c92249c3b10925) (w 0x261c4ea4a6d8896 0x1d8434280c1130f 0x1632060c75711b6 0xa1c2cd41e983d2))))) (q (q (q (q (w 0x14b476e42878aea 0xe041924a7589d2 0x151463140298052 0x29e643e88db0622) (w 0x127472183730dbd 0x23a432486210c46 0x1a1445587c11aea 0x77a53fc6090dc2)) (q (w 0x123c61241df8716 0x32c06782c89507 0x32c06786708593 0x2a2e1448008950f) (w 0x2a2e545814d0011 0x274a344c0650d11 0xb744cb49d387e2 0x1f41e5808685bb))) (q (q (w 0xf2e5a9850080fb 0x2d4c1e585690c59 0x31022b4c52b09d2 0x263a1c3c3870702) (w 0x74c2ca83970882 0x1c04174864b0c92 0xdcc3d188ab0f5e 0xa944b68609182a)) (q (w 0xd921b9c7a5111a 0x8044fd4a9d88f6 0x7441b68916955f 0x2e4417882eb0c52) (w 0x47420846299716 0xaf432d8bb08823 0x30143384ac18236 0x351435a4ac9966a)))) (q (q (q (w 0x2e0a35ac5591d2a 0x35fc25e84c108ae 0x2b41f08df69597 0x16c35786b30842) (w 0xdb4687442180aa 0x1e9444686d9139e 0x1b662f587ad140a 0x2b3643981d911d1)) (q (w 0x164a56bc52d15f9 0x194c51f4add8486 0x13ee32984fa947f 0x21522b5c0c50ad5) (w 0x194c372485587e2 0x23fe21988fe8dcb 0xea229fc5cd0a7d 0x17dc2fc43a98676))) (q (q (w 0x9ee274827a8bef 0x43a1cfc663073d 0x1940b9410f8cb6 0x17e605e868682e7) (w 0x7f22dac1710b69 0x51477741fd8552 0x160a343c4e91966 0x3a043c5835d092e)) (q (w 0xd7430488628b07 0x218e32f8cce8f17 0x110630584410c45 0x2bc650889011a45) (w 0x13d2579c3b71c71 0xac445841ab8356 0x2be632b8c5c9163 0x2b3a57ec5351939)))))) (q (q (q (q (q (w 0x20723f8c4ab0fe2 0x2b3e41288151bea 0x2c06648800f1079 0x1b32581c6250b31) (w 0x32b466b4b058896 0x2c462eb85cd06be 0x234e16888d31a45 0x2c661c7838d11d1)) (q (w 0x145258dc2a50e51 0xd4a593c1d503b2 0x1fd21b4c35506d2 0x171c42347f5894e) (w 0x136c1bc84de965b 0x250422583a686f3 0xf7c1f0874f0e4a 0xf744688d5c874f))) (q (q (w 0x1c6638c8b5c91a3 0xf746ae889f101d 0xf744ae8764901f 0x1cfc2e38984913f) (w 0x2f4097869901f6 0x236c43e8aa281f7 0x272234ccb550d7e 0x257610182a3016a)) (q (w 0x2a0a382c70506d1 0x261634a869f0ec2 0x3312551c3b10981 0x20240b4835f0006) (w 0x4ac5ff4b3189d2 0x2261c280889667 0xfec1ef83e11b35 0x12ac47143858802)))) (q (q (q (w 0x2d7e2328842969f 0x37225b0c4e5172d 0x1c3c49d86cb0f7e 0x14344a083391bee) (w 0x28cc1dc83b30076 0x29cc2cd80e3177e 0x1afc38b878f0b42 0x29e42a282030d2e)) (q (w 0x21c201dc0650622 0x2c8c073433980ca 0x15440c3450d81c2 0x25ba0c3c1f70552) (w 0x223443e85511b76 0x29e62478acc90e3 0x15e62bc81570a21 0x2c8e2a7846d1be5))) (q (q (w 0x160c1ad8aa717d9 0x2a9c5e4435b8516 0xcac5dc4583861e 0x2a545b2862c954f) (w 0x5f45aa8155024a 0x2da603289991352 0x80c5b486fb13f5 0x896112826296e7)) (q (w 0x2712131ca1f16e9 0x2e325bec2d1092a 0x1d5c1c98bd90472 0x273414c82cf019a) (w 0x254c4e28c29097a 0x123c304896b030e 0x398c72f8bf2830f 0x223444488ab02ea))))) (q (q (q (q (w 0x1d843ab87550e02 0x2f7c3e742398c12 0x398a4e2cbf3122e 0xe0e15481f70706) (w 0x24060ba890114f1 0x1bdc37f88df1505 0x4a609484469707 0x2f9a106c2ab0419)) (q (w 0x2e2e3048b87891e 0x33243c8cb690f21 0x80c1df8c470ae6 0x2e463ab8af2971b) (w 0x26761d8832b1339 0x2e3c5c84b97938a 0x5ce0b98754971f 0x2ff25c8c90d12dd))) (q (q (w 0x37dc02d84210b8a 0x2d8c48b4b9b81ce 0x12e41b6861e9753 0x34420f44b988ce) (w 0x263e22b898e975b 0x5ba5d8cce71221 0x15746f8416f8086 0x19d230bc4e90c2e)) (q (w 0x19d62cc859f035e 0x26825dcc94107f9 0x248c11140b18162 0x88e11482bd042e) (w 0x35fc26081ad1c99 0x19345bd894716c6 0x1c0445588df1a46 0x240c3d787a30f5a)))) (q (q (q (w 0x262c402464d85a2 0x262e15e88049247 0x20921b7c36f1151 0x21341b248a9801e) (w 0x14a461c484d90aa 0x10cc3fb452989d2 0x26862c38ad28fef 0x101e574840704d9)) (q (w 0x2532569c46b16bd 0x10cc5ad494d8cae 0x2b145444b5f87d6 0x27542e089b0958b) (w 0x130c3ab88db0562 0x4bc4b249d588c6 0xaf4111830892cb 0x2f0e23183fa8613))) (q (q (w 0x29722d4c5a90371 0x2aaa533c8b114ce 0x162c4584aab817a 0x15cc2b84bc7816a) (w 0x1e263c489249793 0x1eb446f848f1401 0x12544614bdd8bde 0x2f7e11b8db49187)) (q (w 0x28ba5f6c6851249 0x331c4024a2f817a 0x2fee606880497f3 0xabc4b781b504a9) (w 0xb4c16a891692df 0x16e42b98c6897ff 0x2c0658088489803 0x16320cfc19f1c39))))))) (q (q (w 0x19cc40b4c0d8cbe 0x1324268834314d6 0x46403e808d1012 0x1f0438087fb0fa6) (w 0x30543f181650312 0x199c30480ed04f6 0x20840d08c930bc6 0x6fc2a1855d0396)) (w 0x209415281410a06 0x201429584e91dba 0x2a6c13a881504e6 0xfb)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,92914571714625),(3,9445872500154771898583),(5,1139536064345866327),(7,139102516093015),(14,62871669760841434258464913),(18,66800826099900788803485832),(20,14228693133),(21,1121514519010779269),(22,8560320698774942154901),(28,436884902009806879),(29,309519165702378841189856387092),(35,15436669071),(36,74357498236005667501834391),(38,74357719601440902302081201),(39,8523364128893101547655),(41,463922444504473607),(46,15385147569556373119061),(54,1121523314164293729),(55,34154552764596573671055366),(56,14315015698960621871108),(62,9187519006129857601705),(63,1157564208629350464),(65,53199193144132843315757192),(68,66800826302577616448790670),(76,571997517233665424539738333316),(79,113950335296680393685205000),(80,1085494519158989007),(81,12081062043),(82,106398017173118718021640212),(86,222656809050118),(87,1819479540909793286),(88,25691813696313193794682884),(89,224851537313798),(95,162196755726342),(96,1589824000480477237),(99,626472924366137529570195841204),(109,86871553228933),(116,2878034374362090692635),(117,3320765255822176608260),(120,1000348640986259650151614300164),(121,4464499408394571202580),(122,77379554490089513994674321),(123,1612345298024448007),(124,128452537753131901211975688),(125,55531041890345),(126,238048294158341),(130,14093875488795354456087),(131,9076811516241478590662),(132,4464562473633566859304),(133,66526158069777),(134,9445872508950931841197),(135,626473226044163086669726621881),(136,72241841050086833722220694),(137,1085494519158907076),(144,102770058275970783923052564),(148,4611978777144930140165),(152,8620331124837915842704693195817036),(153,139103724535895),(155,188022797295635),(168,1387155418031472676),(169,76473745654668521815842913),(173,153937332576278),(174,13577312605485356417069),(175,4612194980717128302677),(180,74357498236005667501834374),(181,131404995559591),(182,1026920227353051177),(183,126455515504777),(185,1589827299887996937),(186,175926222905385),(187,4501501001627026997318),(188,83019638153284),(189,10330437915347456770054),(192,508960090380992520),(194,55617265986644105547751509),(195,20771459314108127282574705510612107305),(197,9261337508720391168169),(203,70124818818631641123307656),(205,1819630178901958709),(206,77380587498735597725876384),(207,2361467000100271521822),(213,13134568224772871036973),(220,71335183677961894102442152),(221,68725987008565),(224,1139543211641413806),(225,53330676457503),(226,131948308340823),(227,178676478173188),(228,9335065929424987127954),(235,1657386790648406055),(237,139103322218702),(238,9445602261634590695569),(239,13209409044479287631951),(241,153935184994309),(243,1724940787072729168),(244,131957436039359),(246,1333121018596024361),(252,940923894979775973805952999432),(253,136902151184436),(254,1441220604597739537),(261,33852062992223840661471248),(262,563012082607071297),(267,1139543212245393585),(272,106115355779217),(273,9335137974922451001521),(274,132503634845841),(278,77380144655278989489987729),(280,8855301943827497287845),(284,58654720865302170363897030776887713833),(290,1387141674538803220),(292,130868618288730361684992008),(293,27807507699143586621849612),(297,37782326446705681499455508),(299,8043753310768959438996),(300,1531277205324841037),(301,102266997989525),(305,1535796199994204252),(316,76472970819351584565633209),(317,9187559539626887987366),(320,1139542110049312935),(323,4169450606049742061616),(324,8560320698775009263749),(325,224851335888900),(326,1121523864994226360),(327,1108009767241474203),(352,9445872508950931742893),(353,77380144799410672119701663),(354,138551351550127),(356,2398360480550102425604),(358,6247616059698279057990599152410644),(363,945823972414286739894553780254),(364,106115691282591),(365,1950091627557322772),(366,292760366138703880),(367,4612235516959917588540),(368,12819210398),(370,9445872502353862172860),(374,37783101291024319976538153),(378,31133455853815995061370920),(388,77380587593311189632196768),(395,270245117116448776),(399,18790817814),(412,436900847075794964),(415,11807303351597028188180),(424,53332488126481),(428,13577312604388260847633),(429,285881050869593041873567338879396412311533934486798340),(430,224306412503116),(432,1603340847884836949),(436,99143871148965503038455812),(439,1711436586065436741),(441,13909408037609878831157),(442,74357719601440902301991080),(444,9445746397715736666272),(446,1153060606586691772),(449,4612235513111626752041),(450,12544200348022692020230),(451,1121523316177870989),(456,28715308972093318854197292),(458,34156213174254881670037540),(461,8377581055865370199753447348756550),(462,119860794851527),(463,72846082535910472374550687),(465,72846304058987637320040653),(467,7261914757906525021000201266561028),(468,70126220951342823417462991),(474,34156250045217882449068076),(477,13577312605488041173069),(478,1585335794821341201),(482,5839167519),(483,33853465129440271045066768),(485,71335183677961896652873934),(488,123709689569425),(491,72544109497576526230200526),(492,8458398706495536186236740628414484),(498,562996688168853554),(500,14351972260597132320786),(503,972894630655205523),(507,108308405592144),(511,27808430166961558508437516),(513,1720442135448510495),(515,574473397238435683150463410340),(519,436899746758705172),(520,77379554463065167384551569),(525,188022595969046),(526,3468280653922062213140),(528,1531384958538129417),(530,4612194984565083217961),(532,999917878962077846),(535,4612194981816908087344),(542,1720437186572705854),(544,1711436584253612092),(545,1585320401255948368),(546,1720437186371412047),(547,4611978777144930369544),(549,26642366473),(550,3800434649884640452626),(551,8120336401),(554,13221855373),(577,138553499295951),(581,222657614962764),(585,193520556695583),(588,188022595969055),(599,69219231389185426411004063),(603,227056064061471),(604,114860939934234693262360653),(607,1585329197751697495),(613,37782437136186119910039598),(615,106398017173120917380440084),(622,5192913424614001442187910292619424),(627,213861857525859),(629,217709812637772),(635,1603336999258103813),(636,3984960646214528458837),(637,9335174023513430991036),(638,1076487318427615404),(639,4612194981816908365865),(646,1842126185061228564),(651,15385147558008749203476),(652,43985162911752),(653,66528037576798),(656,1071984270166769830),(658,1026939476591943827),(659,1139516821416157343),(660,1085494519158710445),(671,9335183037310157815977),(681,33853944789819433645621292),(682,13429788193594314162225),(685,1121518367436087494),(692,41376907172466382389112919395623305348),(693,8560320691626237665413),(694,37782363362721722995687468),(696,633901471333153050184327233708),(699,1139547610023649464),(700,13208377720165357707305),(705,114861087508186733451255816),(709,169876023050248),(713,92914571714612),(715,6653432572926306143529197095141425),(718,8120606761),(721,53332622876734),(723,102769025258302657396310036),(724,596759340813595965367361347752),(725,77380144799408473028944017),(728,16980295892),(730,7464738912279247243005853398540305),(731,1040433780048076967),(741,9187564042126735638712),(751,8120606742),(762,66523675041830),(763,76473745681688469708644537),(764,1032519373351505834279147438133),(774,1711436585125773371),(779,621520257551542803344121356457),(780,3481929),(786,37480722248663321169739820),(787,309521885785499986357414895657),(788,7708107968795103873711117114548284),(790,1121523316177797284),(791,563010433071112245),(801,563003284097769503),(806,13909390020464536461343),(807,180326685523973),(820,186923486978116),(821,544758000333941088814342766726),(822,216055242866692),(823,463918594737479702),(824,218254266122244),(826,7464206541841105018671076584259600),(827,222652312633348),(828,436899746759081992),(829,197369115754501),(830,1121517267924459668),(831,10920927384338228887560),(832,623994323909329235072704127109),(833,18790817812),(834,3547445),(835,70126220964851420994281604),(836,66525151658025),(837,3481873),(838,1333121018595975206),(839,3252503),(840,3172975101312455720964),(841,108209708004949294739423255),(844,3726625135248686743572),(846,3514649),(847,3547417),(848,4169459615997507649616),(849,3350811),(850,436899747497435206),(852,3514653),(853,3547421),(854,2140029502325107515398),(856,3252517),(858,9335137995816192155860),(859,3252519),(861,1860048775423967270),(864,563000536660975669),(865,3481897),(867,3547433),(868,213861052039244),(869,216060075294796),(870,217707194990636),(871,222105241501740),(872,224854020571180),(873,220458121805900),(874,33852284393686771224117264),(876,68727597539398),(878,167681563672652),(879,222657145061452),(881,563003285842878534),(882,9335174029560744943764),(885,1477242806694625348),(886,1153058409308233897),(887,1860048775423770686),(889,68727597834341),(890,9445872508950864920789),(896,3547457),(897,3187015),(898,812118892016068092316455321604),(899,3252549),(900,3318085),(902,3252551),(904,3318111),(908,34156139355743492426440745),(909,436899746758688776),(910,29017724957496355706208286),(911,3579091739247865643028),(912,13909353997715435724841),(913,1878068121400131634),(914,217709342736460),(915,633901773564526867605167014047),(916,66524816048176),(917,222669895254022),(918,762589200042650530362150666244),(919,762589200042650530363560067078),(920,1139534415213011077),(921,563012082606710825),(923,13577312605488510509093),(924,1711436584052219964),(926,76473745654672370307825840),(928,68727597793340),(930,3449175),(932,1010274538049956106891910897742),(934,222105711386670),(935,13209345994085242626116),(936,1878047778421612597),(937,4612104896077579534380),(942,563017030140936245),(943,544968543817842708),(945,66524816064572),(946,1477237308465381417),(948,1531274456545263635),(949,3449189),(950,3481957),(953,14020088513050473963580),(955,62129319952471),(956,3481959),(959,37480832969667857997201452),(962,187475121938485),(963,1819630178901958716),(964,68725986730020),(965,940872212958121493595920220206),(968,13614818649713825677353),(969,3481969),(970,124825723405301818104922116),(971,9076770979996205047879),(972,235860210229328),(973,77380587498748243787415740),(974,7859141737249454235781),(975,77380144799411771899838671),(976,132506252427473),(979,563017031751532604),(980,1860047126156468231),(984,3579096234050057658412),(985,1445724207446810686),(987,68725987065909),(988,43985162895368),(993,436899746759098376),(994,1477290086768582697),(997,66528037576735),(1000,1540287703248429078),(1004,14021056788619625930829),(1005,292767513970909190),(1006,309521886043754412734392074260),(1007,68727597793372),(1008,4169256917176542199816),(1012,623997044287584786718045962432),(1013,76170591758970140204089492),(1014,1080987069898653895),(1016,77379554463065167250063519),(1018,77379554476576516424859807),(1019,9445746396066402181280),(1020,309521886228293919864236187716),(1021,1441214007528095761),(1022,9076811514592278274198),(1023,14020088513048997437500),(1024,14056914439506230026321),(1025,7261382443689632329996143281160236),(1027,36573216069578321876271108),(1028,74357793388417197140459718),(1029,18790801415),(1030,1121520016703365301),(1031,3800421139084550152214),(1032,229256563826773),(1033,37783396483985286208233492),(1051,4612194980717128228934),(1059,1612350795918622807),(1061,207266331369573),(1062,74357239914028594649202823),(1066,9076811514592278274183),(1073,9187586566722411831477),(1075,8892344074404938391697),(1077,1540287703718486098),(1078,810716658913681473),(1079,436900846270488598),(1080,1878069770869030957),(1081,210015110283326),(1082,869283245211705367),(1083,114860497212369227316109380),(1084,4612194980717128228900),(1085,14020088505353087189077),(1086,3416421),(1087,34156213174253781957345348),(1088,102770058244436240212721684),(1089,423386198426435604),(1090,423386198426435592),(1091,13209309965288424874031),(1092,3383639),(1093,6937193222887846288861612481372242),(1094,3416445),(1095,1179657),(1096,37783433354953239219109968),(1097,4612235516962065334364),(1098,4612235513113774637133),(1099,70126220762169645747806343),(1100,1720442135448969278),(1101,6493974569610130817105),(1102,193522435891277),(1103,3800421139085556785172),(1104,51682885140499),(1105,3468379732013882720276),(1106,77380587570808037050065044),(1107,1531274456680013844),(1108,117106310848599),(1109,3383679),(1110,3137917),(1111,4612194984565821636688),(1112,169333179719730),(1113,9076784491345179041942),(1114,194071185047614),(1115,1157564209166024768),(1116,1157562001754161216),(1117,1153060609405583580),(1118,1612349146651205702),(1119,1121514519011033236),(1120,115154353777909426801123369),(1121,66526963736607),(1122,3800484193329906098198),(1123,3394471154680613519380),(1124,454892702174330902),(1125,1441187618913329169),(1126,3137889),(1127,210562987049040),(1128,3800421139085556629524),(1129,549490835948273695),(1130,3449141),(1131,4058747622509366665298),(1132,13135613059886018633764),(1133,3416405),(1134,8523409190731657134287),(1135,3514721),(1136,3579091739246523285552),(1137,8523395679932774604932),(1138,9335174025162362724533),(1139,1724931989905834064),(1140,210015110414430),(1141,3449173),(1142,1153058409375268966),(1143,14094852763866106617878),(1144,227056735150159),(1145,4169401060405587624006),(1146,3579082728199984545812),(1147,2892085),(1148,508963388580560913),(1149,210015110414398),(1150,4169459609949992255536),(1151,1013430327111753876),(1152,4612122915424361111593),(1153,66524816064560),(1154,495447640419844144),(1155,4612194981816908087334),(1156,9334881263145949929620),(1157,77380144799408472895103136),(1158,66527768879149),(1159,990910679573217349),(1160,9445872508951536042172),(1161,1153060608666992819),(1162,9335174032858675683512),(1163,3320765255823988736044),(1164,1153058408905760952),(1165,959370087072440467),(1166,959366236432547972),(1167,9445872513898734166197),(1168,1153060609605738557),(1169,106115557081140),(1170,169333179719716),(1171,11363433067675876753413),(1172,9445872497403912134830),(1173,1720437186975481918),(1174,75264524615086170844102863),(1175,3416373),(1176,9445872508950931939516),(1177,2793781),(1178,2924885),(1179,8855504620655411175605),(1180,762601591975086493424551100422),(1181,3514709),(1182,9445854497302006636713),(1183,1589824000480518197),(1184,3136320334185749331972),(1185,544989986912116756),(1186,3383655),(1187,210013231210558),(1188,210013029646387),(1189,9335052421375286984858),(1190,76473450434700799750308045),(1191,1387137825576951828),(1192,633883637574033570398586331237),(1193,563003285909987388),(1194,8449622214436684669076),(1195,9076811516241478590614),(1196,5192923290350587114244062465654792),(1197,9187514498681872752846),(1198,62126769479721),(1199,3121461),(1200,14020088513050473570349),(1201,68727597662268),(1202,37783433323428039075708969),(1203,117110136283270),(1204,208915598680117),(1205,549499634189058140),(1206,208915598639164),(1207,14020912673427523215380),(1208,1711489367120257146),(1209,138555311251631),(1210,4612194980716792684626),(1211,563000535318773820),(1212,1139547610426122409),(1213,2531625),(1214,563000535318757407),(1215,4787215711312250152694669966196900),(1216,9076816018191838306482),(1217,1540284404713799750),(1218,154487893975119),(1219,102770058298488782059905044),(1220,9187478466036428349572),(1221,139101174472756),(1222,4612235516962065334352),(1223,2535578532576713795172276541947950),(1224,9335174032858675683497),(1225,3137879),(1226,1607818055877165076),(1227,175926222913567),(1228,3449161),(1229,436900846270709768),(1230,436900846740561928),(1231,633893310309008281559657930839),(1232,596756921412191515098672783505),(1233,76171182117838041390874820),(1234,77380587593332631518183569),(1235,139100905971886),(1236,3449129),(1237,1661854653530537992),(1238,8412688192243149996164),(1239,37783433305411993916276796),(1240,4612235510914415722556),(1241,15385147560759206117436),(1242,940942028867029695485570416676),(1243,68916741670855886916214916),(1244,2793801),(1245,563012082607071326),(1246,9335097462319832735908),(1247,1819630178901958702),(1248,3449113),(1249,13134545706772720951337),(1250,309513422898871268334845149228),(1251,3514711),(1252,292766964349476884),(1253,188572754493532),(1254,3579091739247999860806),(1255,208915598770268),(1256,1531278304836354068),(1257,9335160511064878801074),(1258,563003285440167989),(1259,4612194980716322758697),(1260,4612172460519632535612),(1261,4612235516962065317968),(1262,3579091739246523301948),(1263,209463743840341),(1264,30528956037008634526974032),(1265,63140865380787427025187267252635402303),(1266,193521630584924),(1267,4612235510914550038588),(1268,1153058409375523029),(1269,1441214007528112169),(1270,123160269267102),(1271,13578406981846893895725),(1272,4612235516959917514800),(1273,1661854653530554376),(1274,292766964349321236),(1275,139103053717710),(1276,972895731307806868),(1277,175930249584688),(1278,4538250364688819142700),(1279,14020088513050473668653),(1280,193522435891294),(1281,1121523315305283753),(1282,3514697),(1283,180325276221445),(1284,9187586566722210693313),(1285,180325276237865),(1286,18791718920),(1287,1657386792662171745),(1288,1720443782971269151),(1289,5132066196709777689115737393373368),(1290,1531279404817883156),(1291,1720506457483124823),(1292,186923755470933),(1293,945823066384058867567972327468),(1294,136901614182452),(1295,3121493),(1296,4706086072895540145821421006397460),(1297,1531349223806246932),(1298,114860497212360430753120276),(1299,27808430157955459302195208),(1300,27917451272),(1301,1477242806694608904),(1302,193520556802127),(1303,1697907642758242340),(1304,508960090381402120),(1305,180324605132841),(1306,1477236208819552264),(1307,53332018856004),(1308,10603913239),(1309,9335174030110769184952),(1310,8523368657784918950023),(1311,9335174023513430990996),(1312,188023401275423),(1313,18791718932),(1314,15301517381),(1315,633901772789642017670159401105),(1316,12080291861),(1317,508960090515619908),(1318,26391030841364),(1319,1531305793096949828),(1320,8120868905),(1321,8993669139),(1322,1711498158918287452),(1323,136904834941028),(1324,141303956250688),(1325,4169450602750603296816),(1326,18790916104),(1327,609131789255712075312540549128),(1328,454892702778335252),(1329,74659729681894428019957924),(1330,436895898468384788),(1331,68723033915400),(1332,1441187619047710765),(1333,1121518367771648213),(1334,405366852517249033),(1335,8523404687681584226503),(1336,126045754128816173979541557),(1337,162730942472230),(1338,1139537714687090857),(1339,1612349146651058246),(1340,1720443783642538031),(1341,130307430326404),(1342,186925366042709),(1343,93394131746692323263086636),(1344,9445602263833815277713),(1345,1860180166660776015),(1346,562997787881906229),(1347,218255138676740),(1348,1720442135448969310),(1349,70126147164364877029589126),(1350,1724939137335443526),(1351,9445854497301537136824),(1352,37783101318059662709833774),(1353,1121528813870391480),(1354,1121523316177813670),(1355,187472101801992),(1356,1121520016703365304),(1357,1121523316177961144),(1358,1013431426824708302),(1359,1013428127954141332),(1360,9076811514592278274246),(1361,193520556818511),(1362,153941761490952),(1363,1477234009930588168),(1364,68725181661244),(1365,3468402264857574285334),(1366,1031448570488528965),(1367,1441220604597706769),(1368,414377899525832712),(1369,77380144799411771631329440),(1370,131957435981998),(1371,47833453682696),(1372,4095641104608263618604),(1373,50583239688200),(1374,62128246087728),(1375,15348082927576656674823),(1376,9335065917328413073567),(1377,1657386792527913008),(1378,14094924823110016024646),(1379,8744319707967662997557),(1380,1788082989532782610),(1381,106390084249006639556182060),(1382,210015110283311),(1383,9298185939425354899526),(1384,77380144799408473029337248),(1385,138552692973661),(1386,3800484194429417340950),(1387,1040457422299537541),(1388,68727597604924),(1389,68727597678654),(1390,99517144424533),(1391,77379554359465331444195487),(1392,9445872513900143747260),(1393,7121303494547104276567),(1394,9076843046387410083975),(1395,4612194984565083340848),(1396,1022420481855627428),(1397,180327490813969),(1398,1022418282630906004),(1399,77380587521266241387331744),(1400,562997786539687967),(1401,193520556744781),(1402,1612349146651090982),(1403,1711436586065502268),(1404,9335137998564702724284),(1405,1612349146651205670),(1406,1121528813736173783),(1407,37783433377473434432798768),(1408,1139537163924217958),(1409,61147003104704680988952183158996320300),(1410,261234070107865097),(1411,562997787680579615),(1412,68725315903548),(1413,77379554359465331444252831),(1414,9335065929974743187604),(1415,139101174472878),(1416,9261301474976778084557),(1417,66524815949855),(1418,16911966269),(1419,1135033556780195901),(1420,210015110176847),(1421,563016478237302832),(1422,1135032458745126981),(1423,53332018757673),(1424,1032498819066746063026261762116),(1425,4612235513112969232461),(1426,1711436585461653564),(1427,1612345296145604655),(1428,1153058408234655928),(1429,31131979875570177766735876),(1430,1612350795918532659),(1431,633901773084911518939671339176),(1432,5111776359163658860515331640180904),(1433,13134536697922923634729),(1434,18790817797),(1435,1441214007528095785),(1436,99143944944950097314693188),(1437,37480722248671019093557292),(1438,563003286044246078),(1439,53332421550142),(1440,544961945942654984),(1441,23623114843),(1442,1139547610023633080),(1443,1720568578346590287),(1444,153937332396051),(1445,3579091739247865479188),(1446,972895727079120967),(1447,8523409190731656716420),(1448,851216066922487828),(1449,1031444175731146949),(1450,162730942472228),(1451,27179261958),(1452,233104653271134),(1453,76472970819351584565772492),(1454,1477236208819634217),(1455,9335079445721561866444),(1456,544994935452770372),(1457,210013029621791),(1458,180333263233032),(1459,8120352788),(1460,15533280033379619045417),(1461,193520556703775),(1462,1711436584052031547),(1463,208915598639163),(1464,1711436585461579821),(1465,75264155698165761666719785),(1466,1711436585461653596),(1467,118208171532420),(1468,210014908588079),(1469,210013029539887),(1470,549492487027695647),(1471,193520556802079),(1472,812187196989031197201966596102),(1473,176478126530639),(1474,77380587498732848476881044),(1475,563017030140878913),(1476,27203708975713965157236780),(1477,68725987008577),(1478,75264155698159163523211305),(1479,563005485268770893),(1480,14020088512497496588333),(1481,13209454080476299665487),(1482,436900846270316552),(1483,20771155060630796152821707172078780424),(1484,84629271890461680395190313),(1485,7221379702755242727682439632977940),(1486,115465624150921100168511526),(1487,797216306465923159),(1488,8120336392),(1489,8120352776),(1490,1603340847884836932),(1491,217726925414494),(1492,945814603091556729631719915551),(1493,141295566585920),(1494,1540282755446259743),(1495,3320765255821505380356),(1496,633901773564576426994425036968),(1497,1720568579890094159),(1498,14020088513049668231213),(1499,175930249584699),(1500,841824919265759784256474759172),(1501,3173159752745804251140),(1502,1837521980321570894),(1503,1333121018260430853),(1504,175926222913583),(1505,12544348973407935283220),(1506,216195324518236168),(1507,562979093835071496),(1508,633901471333126026384050061423),(1509,1878056575655616589),(1510,106114751266832),(1511,6308945927),(1512,1441187618108071967),(1513,210014103388219),(1514,563003285909766175),(1515,33853944789827131569438764),(1516,33854018585804027250196524),(1517,84627943580750642961260575),(1518,68727597703255),(1519,15385134050510213914643),(1520,238052656554032),(1521,292768063861104678),(1522,208919893876828),(1523,563017030140936257),(1524,1139547611097522392),(1525,13208332681418425835527),(1526,238052656455716),(1527,544988887064780841),(1528,549490835948290108),(1529,945814603091556729632995000364),(1530,1531292598890307652),(1531,732891332378140449311146688516),(1532,12080619605),(1533,77380587633869974691758132),(1534,881501563282706316697627066372),(1535,3320765255824324263967),(1536,633898146602546530434740592702),(1537,999917878961684551),(1538,153937466695687),(1539,77380587629366377950445736),(1540,9445872508951535780027),(1541,23958028296),(1542,9482747981599390310574),(1543,74357129233564152391516306),(1544,1531279404817883141),(1545,68727597703262),(1546,14020088513050138124341),(1547,66528037576796),(1548,563017030879158366),(1549,193520556818449),(1550,1657386792662081584),(1551,9335178533710866424028),(1552,139103723774005),(1553,9445872513900143747292),(1555,3800466180030908203016),(1557,9335174030109896794296),(1558,609136020532996765652402487430),(1560,1612350795918622799),(1561,4169459609949858037808),(1562,3726679202636424151060),(1563,37782510954696409709248534),(1564,8892375604550803300525),(1565,9187550532977523703905),(1567,9445854497302611009720),(1568,1121526065091354820),(1569,9076770979996407218326),(1572,1153058409308528824),(1573,9335174015816044126392),(1574,1139534415213011140),(1575,37480832969667857997201445),(1576,224855966539780),(1577,103366625970308452287348740),(1578,12987057320378216628303),(1579,76473819383094722090934476),(1580,161084493905996),(1581,1842034374364053553),(1583,9335174030110769184956),(1587,3579091739248268337174),(1589,68727597809726),(1590,8120885333),(1591,9224480049372071608498),(1592,990910679573217413),(1593,18790916118),(1595,9335178538107838931125),(1600,98966181159044),(1601,77380440041898039106240680),(1602,9076770979996205965462),(1603,1121518367436087446),(1604,194070312558660),(1606,1153058409375654104),(1608,16979255381),(1609,1153058409308528856),(1611,9076798002144061571207),(1612,1121518367436087431),(1613,74357461301979076927676551),(1614,1121528813937500375),(1615,9335137996365948010660),(1616,23623114829),(1618,12080816263),(1619,175926222889001),(1620,1139543212782297220),(1621,18790662161),(1623,563016481458937918),(1624,8120352785),(1627,9335178524913699397813),(1628,10603733055),(1629,9445872495206566863053),(1630,544997684701167633),(1631,1819630175680692265),(1632,1135039063399170237),(1633,68725315903553),(1635,8389304373),(1636,13577312605486631624745),(1637,636377653938286083874718392489),(1638,495449291633590334),(1639,9445854497302006735029),(1640,210564866121822),(1645,68727597662261),(1647,126035018141776923609833493),(1648,9335174032860353724600),(1652,3763397025106856566790),(1653,1441220604597878837),(1654,131957436039345),(1655,8449455565305607004329),(1657,886464203846024866999950450725),(1658,1837528577726980174),(1659,9445854497302006997205),(1661,71335183677961894102401192),(1663,1720437186975457367),(1664,544982288719904821),(1665,77380144848956864553672879),(1666,563010433071169621),(1667,1720435537103675423),(1668,8782563163659615729223521450131462),(1669,99143871148965503710101574),(1670,9335097462319832539309),(1672,4706086072895540253909463344054357),(1673,1720442135247593559),(1674,1720443784515035223),(1675,193522435891280),(1676,436900845599203336),(1677,1819489987679658030),(1678,5192893616968946859784893688610984),(1680,224853684822022),(1681,175926223011871),(1682,3320765255823652986886),(1684,7261357683376656163557300047781892),(1686,500916249433740749382317311395753055584297),(1688,1139534415213011092),(1689,180329101525060),(1690,1337602078234935316),(1691,3394583760616229994504),(1692,77380587593332631719485585),(1693,1121522208880844897),(1694,945823066051981443245023961132),(1695,3800484193329906098217),(1696,124832954533482311876878389),(1697,887259709831282696),(1699,18135842865286575351300104),(1701,188023401275411),(1706,1612349146651205719),(1708,66526963794000),(1710,1540287703248683030),(1711,1603343596529541197),(1712,15385147574503235821645),(1713,732948758531360015135107252228),(1714,68727597703185),(1715,33551012250551835888664620),(1717,7464233777429770628539699872514124),(1718,4501514517374382620752),(1719,999917878961823879),(1720,999917878961578119),(1721,8523409190731656716435),(1723,1720563081526566943),(1724,3505273228957730586668),(1725,1387155418501308469),(1726,153937466613768),(1727,193520556818509),(1728,9335174030110970544343),(1729,16712130662),(1730,1121523865061097574),(1731,9482747966750479745108),(1732,14906410425564845817909),(1735,6247229764068414440926157362839558),(1736,1697924137312157775),(1738,5132024103121443089840328007811204),(1739,105565801316527),(1740,8560329705974398263431),(1741,3320796782121629925382),(1742,188022327492639),(1744,10920927384338698674184),(1745,18790645777),(1746,1720443784716410942),(1749,13208364209365334671369),(1750,9335083949870810767524),(1753,169328817643556),(1755,9187491977934352736390),(1756,1657386790648389669),(1758,77380587593335930254500013),(1759,1860043277261791294),(1760,31131795439656287464644612),(1761,563003285440045109),(1762,3579096234046903074820),(1763,1783486482246746156),(1764,1711436585126027349),(1766,1112492474403037348),(1768,1878047778421571637),(1769,12885401653),(1770,9445854497301805408425),(1771,62129319977047),(1772,55531847458896),(1775,1139541013222342862),(1776,508942496047636500),(1777,563009333559484496),(1779,1612350795918647383),(1780,563010433473847383),(1781,13245325257006199382081),(1782,62128917225540),(1783,34156176249234388490338350),(1784,609139345669368582630597296297),(1785,37783433354955438108090450),(1786,4612194981816908169281),(1787,1531279404348096532),(1789,68727597703221),(1790,1387177408666705956),(1791,1720442134777831503),(1792,1585335794821480539),(1793,1878056575655444533),(1794,1531292599561445461),(1795,188023401308247),(1797,13577312597240294400048),(1798,10920927390935567114248),(1799,13134536697925339521029),(1802,1585447395251560456),(1803,210014103412795),(1804,9445872508951536099516),(1805,1657386790648668208),(1809,1585329197751713884),(1810,10920756244804012417032),(1812,1711436585126060123),(1813,1711436585125765173),(1815,1153060608667254845),(1816,27203708975711765798461486),(1817,1720443784716410974),(1818,1657386792661942317),(1821,13909408048608216727629),(1822,180326282944580),(1823,180333128179791),(1824,193522436022369),(1825,222105711403052),(1827,93089501958331363368271878),(1828,1612356293946564646),(1831,1612345298024652847),(1832,13577312588992682000429),(1833,126037453499358650271760469),(1838,210015110160455),(1839,14094852772111974023247),(1840,1531279404482338836),(1841,14020088513049668362285),(1842,89471357796387604540751878),(1843,103374078441400680801665031),(1845,13577312604387119996945),(1846,11363649248705133223956),(1847,8120508436),(1848,11363649248705133256724),(1849,1531279404348096565),(1854,11363487112520941248532),(1858,210013029638203),(1859,1783494178157273166),(1860,37480722248671019093499948),(1861,1387137825308483604),(1862,1477228511097069575),(1865,141304223629408),(1872,1603338098971279396),(1873,1080962874132307989),(1875,106113677393950),(1876,108209708004950944006864902),(1879,13577312601638340788271),(1885,1720442135448633391),(1886,886453928234821574578258903046),(1887,309513120556767426532935393301),(1888,1000371018179327175831755169845),(1890,1157557610485874752),(1891,14094753691269427855407),(1892,1657386792527601711),(1893,96112812681096859511799831),(1894,10773348932546904498180),(1899,563012082606989397),(1905,74357830281905344559308966),(1906,1013432526336262303),(1913,9335119980315754881183),(1917,153937466523655),(1919,3320805789321354469380),(1922,1112516666678870180),(1923,37782363340203724858834988),(1924,9187586560124268249257),(1926,8892344070006422151300),(1927,508942496047464465),(1929,563009332754137141),(1933,77380439978843247753199800),(1934,4612172461618674417717)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2693899 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18b4281831d0add 0x2062076c52b09d2 0x1f0453589ff14fe 0x954637868512e6) (w 0xfb420680a704b6 0x15cc092882108ea 0x14ac28f8ab5034a 0x60c54a84e90bc6)) (q (w 0x20141528c930cce 0x2a6c13a881504e6 0x9520c4c8250c12 0x150c0538c1512be) (w 0x6241b283cb12aa 0x209433382a50c12 0x205413988051926 0x2a541d2812504ea))) (q (q (w 0x14ac54d81830a3e 0xf2a0c4c4e90bc6 0x366400480991bbe 0xe940c481331032) (w 0x178c0c18a950a3e 0x2a6c139852b09d2 0x2742f0418995ae 0x36641f5867d0012)) (q (w 0x18ac31881331032 0x2b5c0c4850301da 0x324c29584e90bc6 0x27603e8a9b04e6) (w 0x15bc3298ded1035 0x18b4281830b06fe 0x1f4649852b09d2 0x3b604e88171042)))) (q (q (q (w 0x9444a587990dd1 0xd942f082330146 0x20142b2862b0c62 0x346c2458b948313) (w 0x21c3e98f0f00c2 0x1404192802906ce 0xf5c1f983bf0312 0x16c440d8d990012)) (q (w 0x9d440a8c930ca6 0x27440b8a491042 0x51c0928273100a 0x7341d2818d031e) (w 0x147c54a8ab503d6 0x14ac54d80ed0306 0x20620c6c4e90bc6 0x27fc3f18a7f169e))) (q (q (w 0x1a1437c87c11a46 0xa943048255125e 0x15cc0c688250cce 0x4940a381830a3e) (w 0x27440b8a4901da 0x14ac27485e31042 0x205413988051926 0x206204eca9b04ea)) (q (w 0x1b841a088ab1a2a 0x8cc11f824d0012 0x185c1f68a950bc2 0xf2c56b81250306) (w 0x16942c288170a06 0xa9461d8dc30ae6 0x19746f888251036 0x205403e809d0ca2))))) (q (q (q (q (w 0x178c1398275100a 0x2a6c649852b09d2 0x276247875c80fb 0x206c41281bb1009) (w 0x198413b40ed9032 0x2a6c64980ed031b 0x2dcc40a40ed80fa 0x1fcc54d82710377)) (q (w 0x3b4412882100fa 0x10341f683ca8397 0x140c229881704c2 0x16942c2896b1a0a) (w 0x18242478c3b0ae6 0x3b40e5865d1036 0x2a6c29584e91032 0x28f2076c8251926))) (q (q (w 0x15a2024c3410092 0x2641b28b5307de 0xfac02483a90012 0x178c274852b00fa) (w 0x12401582888093 0x206a024c52b09d2 0x13a432e85a51876 0x16341ba40998a56)) (q (w 0xdfc04c856f0342 0xcec649862d0a06 0x13a4295800302d2 0x72e076807d0bc6) (w 0x52c67d809904f5 0x5ac64981cb029a 0x13a4295800302d2 0x166a0b5c07d0bc6)))) (q (q (q (w 0x1f4c10280631356 0x5ac0f081eb010e 0x9c01081250ae6 0xdec3f988210a86) (w 0x33ec64980990ade 0x13a4295807d0296 0x206a010c1cb029a 0x5340108c3b031a)) (q (w 0x324c29584e90396 0x2f8a010c07d1536 0x35cc10187e305a2 0x19840048821102a) (w 0x206c0aa81670cba 0x178c61d83750a3e 0x1fcc649852b09d2 0x9e010807d01da))) (q (q (w 0x2da43f186fb132d 0x199c1a080091ae6 0x14ac2f182e31662 0x164401080491926) (w 0x26603e80ed0fe6 0x198440d87911839 0x15cc6498099102a 0x26603e87f3004e)) (q (w 0x2ad451081a1029d 0x2cc452484630c12 0x205433082711036 0x178c2c880990406) (w 0x324c54d852b09d2 0x205c03e88250fe6 0x9c01080ed0092 0xc2c58f87f28043)))))) (q (q (q (q (q (w 0x19742d2881b0a02 0x205c01380211042 0x14ac27480ed0092 0x206a010c07d1926) (w 0x194c4108815171a 0x1fcc01086510caa 0x1fca010cc9300fa 0x1261398027971a)) (q (w 0x8c40048ae5010d 0x246c03a812319de 0xeb408881a7080e 0x794140835f0742) (w 0x260c19485231012 0x23bc68980c90b82 0x1d543f188891156 0x123c66684c105a2))) (q (q (w 0x178c17180490ad6 0xefc61d8573096a 0x4cc68681531042 0x14ac01084351032) (w 0x1954667404989d2 0x4cc024881500fb 0x14ac2f184351032 0x9044e940498042)) (q (w 0x29bc55a8365034a 0x3654002800302d2 0x33ea04cc5b109d2 0xd7c2b2858d0342) (w 0x2ec204cc4e90132 0x375466780990d6a 0x30ec25a85e30caa 0x84024852b09d2)))) (q (q (q (w 0x14fc35a8c2281db 0xfdc316411194ea 0x178c19d85230306 0x16c440b852b09d2) (w 0x108c54a41239892 0xa1405185b71296 0x15941b289d307e2 0x13a42f1863d0c72)) (q (w 0x1f4a051ca750042 0x190404382931e1e 0xe1c4de8565031e 0x1634676836503d6) (w 0x48c1eb80a30c26 0x29242748c3b096a 0xefc6248817102a 0x178c64181111042))) (q (q (w 0x12407685b10a56 0x114c49f89e48147 0x320c08888210146 0x3b440a852b0bc6) (w 0x28e0248817100a 0x17840c4823f09f9 0x4940a3800907e6 0x2924620862d0c56)) (q (w 0x29d441083bf102e 0x28c32880991b32 0x178c01084b51876 0x1242d8852b09d2) (w 0x194441083bf07ee 0x26602488170146 0x194466580271041 0x205402485b109d2))))) (q (q (q (q (w 0x2082013c09901da 0x301a051c815171a 0x24f43f980a30d6a 0x1240768099004e) (w 0x16c2013c52b0bc6 0x9c40d8439086e 0x7dc4fa40278042 0x314c7838eff0996)) (q (w 0x5d45db831308b6 0x1bfc1fe83fb1cbe 0x236c6b088891156 0x39c34b86950d3a) (w 0x2dc304806507ba 0x9c41288150fe6 0x10e440b84371032 0x16ea024c0211036))) (q (q (w 0x2b1c68e404d809a 0x3c3204cc4e9099a 0x140428185bd005e 0x333c0fd85a9158e) (w 0x197454984e90c12 0x205c21b881907ba 0x8401388250872 0x132076c5e30a56)) (q (w 0x26407684dd09aa 0x18240248ccf03f6 0x13a42f1865d1526 0xf7401388250a56) (w 0x10e440b84371032 0x33ea024c0211036 0x15bc1928503029a 0x59c1a1835f1346)))) (q (q (q (w 0xdd428f851d0342 0x333c0dd404d89d2 0x14ac02487f31042 0x26601388250bc6) (w 0x1cfc46d8abf1a11 0x140c185812507fa 0x3c4a076c3dd0a02 0x201452480ed0a86)) (q (w 0xf74274850b0132 0x208403288171032 0x10e421b80490fe6 0x2094010852b1036) (w 0x12c08a4099804e 0x1f8c0f48db703d6 0x2cc458383a5156a 0x198426384d7102a))) (q (q (w 0x178c024804d0132 0xf7401388250a56 0x10e440b84371032 0x2fe2024c0211036) (w 0x13a42fd86810d0e 0x205c01388250a56 0x124010881b0872 0x12c49e8bf88097)) (q (w 0x9c412852b0bc6 0x8440d8439102e 0x440a404b8092 0x124025865d1baa) (w 0x10e421b88171032 0x12601085e31036 0x2014025cdc31029 0x14ac2f1893d1baa))))))) (q (q (q (q (q (q (w 0x1360248027104a 0x2054281814510d9 0x9c412865f0b4a 0x14ac27480491876) (w 0x14ac3434099809a 0x1445248a2681db 0x6940b18329032e 0x118c2f18c0d1012)) (q (w 0xd7c1858821077e 0x12461d80ed064a 0x1342fd8681104a 0x9c40b80990042) (w 0x2092088c52b09d2 0x3b440280490096 0x13a404c85fb0d02 0x9c40b804d0a56))) (q (q (w 0x150c4ed404b8042 0x12c0888c410c12 0x118c04c8821077e 0x1240138825102e) (w 0x34542478cd08097 0x30ec2b98027104a 0x206429584e90092 0x12e010804b086a)) (q (w 0x122026c9b90801 0x26602587f30146 0x13a461d85730c5d 0x9c41288050a56) (w 0x16f42c640a38092 0xc941af8377181a 0x6e467d802f0342 0x150c3ee40ed8a02)))) (q (q (q (w 0x288440a812501da 0x205c2318a491b86 0x18240518819086a 0x9c4128021100a) (w 0x14ac27480491876 0xca43e140a38096 0x197c4108b31077e 0x12401385e3199e)) (q (w 0x19421a80a30a56 0x3b602587f30042 0xd94089830b163d 0x30e40d3823b1302) (w 0x3b404c85850b0e 0x842f18435102e 0x14ac27480491876 0x86051804b0fe6))) (q (q (w 0x30ec2b9848f12d5 0x206429584e90092 0x9c41286090042 0x124013882508d6) (w 0x9e14a8d7a8043 0x1260ba8d1b197d 0x12e12780ab1b1d 0x2663298437000d)) (q (w 0x3052051c32106c9 0x22d425e40ed8b86 0x44e4e5841e8223 0x1c5c0f78d330331) (w 0x118c02e8ae7024a 0x205c1df88790622 0x1761398545086a 0x206424783bf1319))))) (q (q (q (q (w 0x1514299860900ba 0x206c4128021103a 0x1d74402405d9042 0x123c412860900ba) (w 0x98c50a41159036 0x10d440b8a4908c6 0x8440e81151032 0x174412881b1042)) (q (w 0x45650f887a80bb 0x48e41285451bc5 0x58c3ce891d1211 0x147429085dd0297) (w 0x1f4c2b981ef112e 0x5361ac85990b42 0x16543a48e170da1 0x52a0a9c54903ea))) (q (q (w 0x147429085dd02ca 0x5340a988fd0ae6 0x23c445584150b62 0x13043ad87930eaa) (w 0x29b20a5c3bf091e 0x23cc51886a51abe 0x4dc478875710fa 0xefc26087551112)) (q (w 0x314420f414d891e 0x534187845906ba 0x52c194864f069e 0x1d6444488f11332) (w 0x9cc24784c10eaa 0x207429985e30266 0x205441083bf0042 0x122c0cd414b92f2)))) (q (q (q (w 0x390c2e08eba829b 0x37447388df71a36 0x1be4455892f11b6 0x11840a6848b0dee) (w 0x54e18883bf11ea 0x66c6fb83e10ced 0x15402d870111b6 0x13044cd87610eae)) (q (w 0x292418883bf02a6 0x20744bc8815100a 0x376440b41538042 0x52c40c843502cf) (w 0x207440d805d077e 0x13ca02ec8210042 0x398439d876d1e3a 0x164c4128a490a8a))) (q (q (w 0x16c418883dd15ba 0x10e421b88171032 0x2084010881d00ba 0x142c13a8d8480bb) (w 0x54a0b4c05d0a66 0x109a0a9ca0304e6 0x25d4194848507b6 0x2094231883702be)) (q (w 0x178c000881902a6 0x1744108021103a 0x54e0b4881b102a 0x14cc02e81690fd1) (w 0x13c529867682bf 0x16c38087d30336 0x27b43b0806100aa 0xc2c19384c11336)))))) (q (q (q (q (q (w 0x29ac2058c71090a 0x845018273100a 0x13e1f5881b077e 0x321405a869f1485) (w 0x11e44f283650ec2 0xfac02784530902 0x20840af814b1032 0x5a440a881b0bc6)) (q (w 0x205c5018273100a 0x222a027c05d02a6 0x23c43a485730c8a 0xff20a5c8ab1112) (w 0x205c0a9ca49148a 0x1b440a5881907d6 0xb7c5db81f503fe 0x1ed42ed83db13e2))) (q (q (w 0x1ef43c987bb11d6 0xa9460a87c10e02 0x201440e85450c12 0x57e77d89388297) (w 0x9cc329814b1049 0x14cc2f18a03191a 0x205402e88210042 0x54a0a5c04f02d2)) (q (w 0x205a0b5c4f30b8a 0x29140b54183998e 0x23741b2416b903a 0x57c23d84751032) (w 0x13d418582470816 0x205c45885c709e6 0x1dac3c98ec902d6 0x1ef434f868511d6)))) (q (q (q (w 0xa9460a87c10f76 0x194c41286090a8a 0x280c1398805191a 0x5a440a804f0296) (w 0x14cc40e882100ba 0x2fb43b8404f8042 0x1514402812f09ea 0x80c5f0405d8fe6)) (q (w 0x2c544e4414b8fe6 0x13cc1858413014e 0x151430d814b0ee2 0x52e3f98203103a) (w 0x1fcc0a584530849 0x206c21c881d0a8a 0x1741388815041a 0x2c5457f405d903a))) (q (q (w 0x9c440a82030297 0x186c3f98021103a 0x2074399880482bf 0x1fcc02e85bf02be) (w 0x1760108821009e 0x205410186090295 0x4dc564414b8cc2 0x313412f837c826f)) (q (w 0x206c32986e516be 0x206a0afc81902da 0x9e405a865512b2 0x1940af880504ee) (w 0x208402787f30016 0x1744128021103a 0x10d4005881882bf 0x8402e882502be))))) (q (q (q (q (w 0x2d445c2405d809e 0x19405b8ab108a6 0x80c40e80fb100a 0x114c1ec415f8fe6) (w 0x5a60738ab10d2e 0x1a620c4c0a704be 0x6240af80b7024a 0x2054101880500ca)) (q (w 0x20743f980fb03f6 0x209405b803a82bf 0x7ec40a815f0077 0x20743f98a4501f6) (w 0x57c329803a82bf 0x7ec0b688151036 0x13c3f980fb100a 0x205c010881d1042))) (q (q (w 0x121c449403b80ba 0x1514789415f8c16 0x32444eb88248313 0xf740c481fb102a) (w 0x205c01d8c91104a 0x2084010881d00ba 0x205201dc04f0fe6 0x1763f9881d13ae)) (q (w 0x17441285770b61 0xfd401083bf1036 0x6260b6881a80bb 0xfd42d88c910aee) (w 0x20942a28718831b 0x3ec402805d031a 0x20543f98021103a 0x2cbc2298b2080bb)))) (q (q (q (w 0x2d744028717057a 0x206c52283bf01f6 0x1fcc2d886551532 0x1741fa8021103a) (w 0x105454c8188831b 0x62640e80fb100a 0x1fcc0c48ed71031 0x1740c68825103a)) (q (w 0xec0108821009e 0x2074005812280bb 0x156a091c3bf102e 0x1eec24289990f8a) (w 0x15141df8b751122 0x1fcc40e846b0c12 0x208440d81231032 0x17440b8021009e))) (q (q (w 0x201434d8a5c8313 0x195440a816d01f2 0x18040918189104a 0x2084010881d0bc6) (w 0x17402787f300ca 0x245a07cc81b0076 0xcac159829f03e6 0x27640af8a5b061e)) (q (w 0xefc23586791462 0x2c412854500ca 0x206c07c84351032 0x2074410804f0fe6) (w 0x3e602e88170042 0x20842f1814b151d 0x2d14412804f0fe6 0xec02e881701f2)))))))) (q (q (q (q (q (q (q (w 0x1b4201dc021103a 0x3b4127404f8552 0x11c408a8a1880bb 0x3ec41340ed8a8a) (w 0x3ec40240f9905a 0x48e2388aba822b 0x2e5a0a5c5c117cd 0x254c480889508ae)) (q (w 0x57e223848f0c12 0x1b9c3b6846311b1 0x14620c4c6e91276 0x297c064886f0f2e) (w 0x63e1df818d80ca 0x3ec0cbc16d1009 0x21f444689b4834b 0x3ec41c41b98a8a))) (q (q (w 0x9c408a87f28377 0x413b411584ea 0x1940914001902a 0x205c00088188247) (w 0x33dc40b8115193a 0xec297881d0cba 0x2a4c01085e31036 0x2092000c81b0076)) (q (w 0x32743f985b10246 0x845228001127a 0x14bc32e8cf7102e 0x62f1881b0076) (w 0x150c4558a170b65 0xf741fc8df30e6a 0x182440b831108c6 0x6960d2881c8247)))) (q (q (q (w 0x123c09183af13c1 0xec29781a507ba 0x205c2318021103a 0x123c4f041238002) (w 0x1c345c041cb87ba 0x124427580570c32 0xfe44f08d370e76 0x72c30483111646)) (q (w 0x624126405788c6 0x5b4402812f054a 0x62640e85c907ba 0x20140b6848f1435) (w 0x22ac3df8623054a 0x15c39a893b0762 0x2054313818907f2 0x142c30481230cbe))) (q (q (w 0x4231803b0b22 0x8440e88170622 0x281427b835a80af 0x21f44468bdf1156) (w 0x19fc35f86bd0d8a 0xcac198852102aa 0x194304850b0652 0x306c59986d48247)) (q (w 0x1d540f68b551bfa 0x2224363868510fa 0x48c4c1874b0e86 0x14bc2c88c3b09c6) (w 0x8440e812f0076 0x33a2091c001091e 0x19fc6fe8e67176a 0x22343a281ed16aa))))) (q (q (q (q (w 0x1f1c3e486c70d0a 0x5b6032812f0f9e 0x15cc09182a502bd 0x142c032816d1a2a) (w 0x4010881d025e 0x197c13b41238c12 0x48c40c828d13d2 0x5c401d852f0486)) (q (w 0x8e462a405780ae 0xe0c44a8457138a 0x182424781871202 0x20140cb8863102a) (w 0x14bc2c885e300ae 0x8440e80010076 0x240444a8b9680af 0x20540328383091e))) (q (q (w 0x20140cb886307c6 0x401d852f0bc6 0x15c2e08021103a 0x15c2e485c112ca) (w 0x15e010881d0002 0x1fcc01d865f0dd9 0x23dc565412380ae 0x107416782cb1272)) (q (w 0x2e0c675415f854a 0xa2c33b835d1c86 0x22540af80b90156 0x115c2478bcf0c12) (w 0x263a0afc2a512a6 0x29e454184bd112a 0x22ac304848f1a2a 0x5b63df88df0f6a)))) (q (q (q (w 0xa3440b84631431 0x1eec475816d1032 0x2c5431141878b22 0x186c146881708c6) (w 0x48c40a81870c12 0x14bc0008021103a 0x20620c3c50b0076 0x43048187170e)) (q (w 0x398a0c3c123102a 0x1644285815f02da 0x4010881d0076 0x1fcc0c38273100a) (w 0x1824091881500ae 0x238c2428be682bf 0x8ac034819482db 0xf042ad87d300da))) (q (q (w 0x114c4f389b1090a 0x1f8c0b68c710056 0x10d41f586090c86 0x370c40b815f1032) (w 0x61c1398805054a 0x15c3f98123102a 0xae000803b0a5e 0x16c400582730265)) (q (w 0x14bc6708021082a 0xac412803b0bc6 0xe44908b4a8017 0x390a02bc2d1092a) (w 0x1b7c34282eb067e 0x28b4579873f0df2 0x24fc33484650ea2 0xc4421f88151ba6)))))) (q (q (q (q (q (w 0x2924402881d022a 0x40d287f304e6 0x178c2978ce10042 0x2c40c8435102e) (w 0xec015882517d2 0x18e4229835080db 0x87c115853f0fa6 0x4ce0308b948247)) (q (w 0x26942de87d3075e 0x1f8a0afc55f0246 0x1614258818b00ae 0x1214211815f06ca) (w 0x176c0bc843080af 0xc442c2833b1876 0x2014524806d00ae 0x20540d287f304e6))) (q (q (w 0x205c010881d022a 0x2fa40058819086a 0x209432885e319c2 0xec29780010056) (w 0x16f41d78a3680af 0x15c1b2855f0246 0x1fcc1398a4900da 0x10d440b8311034a)) (q (w 0x33845f4800b1032 0x207401588250ca2 0xec29780210bc6 0xe4c5ec40018002) (w 0x8f4061826a8017 0xfac21a840a8043 0x115c30589ae8057 0xc442a287f88077)))) (q (q (q (w 0xa4c4d940578c12 0x27ea036c4631642 0x6f403a41238406 0x1c7203ac08b010a) (w 0x2dc5cd40858c1e 0x324466188248117 0x20ac21b882882bf 0x3b6076883882db)) (q (w 0x319a0bccded10d1 0x292a0c3c48708b2 0x76c27041898652 0x62e08e841107a2) (w 0x220d2c485190d 0x26e63884510136 0x2c920dec0c91479 0xdac1da41cb915a))) (q (q (w 0x348a0f0c59b0b42 0x10aa0f2c2d10f66 0x17f206bc3f301ae 0x1fec3e941e98ca6) (w 0xcdc03741eb9042 0x152409a839480df 0x1794550413583fe 0x87e5a9840a841b)) (q (w 0x992118c8e71c65 0x25aa119c1490576 0x2e407142398b82 0x1cdc27a423f80b6) (w 0x2dec2cf42418a92 0x125432642478afa 0x9865c88e4284b7 0x292131c4410c51))))) (q (q (q (q (w 0x12a449640a5816e 0x9ce1e7894c84e3 0x96211ec23d1009 0x2de42cf425991b6) (w 0x382c177427b8afa 0x1eac3c987af0e02 0x43632c810c8503 0xcfa142c1b51585)) (q (w 0x1f0451242bd816a 0x1aac08043218e7e 0x2012190c4710642 0x994402413f827e) (w 0x9a6134880484cb 0x2012133c2671009 0xaec40242b5856a 0x9ae13588048577))) (q (q (w 0x2012136c26d1009 0x97c40240c38186 0x316062880484bf 0x2012137c26f1009) (w 0x8ec40241438286 0xae615c88048477 0x20120a2c1451009 0x90c13b41498292)) (q (w 0x53e121814e84ef 0x201212ec25d1009 0x2ba44024331934e 0xd0e5768804866f) (w 0x20121a8c5251009 0x774402435992ce 0xd6e335880483bb 0x20121b3c91f1009)))) (q (q (q (w 0x32dc402436b98ee 0xb06160880486eb 0x365a1bdcdcd1009 0x61440243878486) (w 0xe4e1218ea2830b 0x20121cac8e51009 0x25fc40243a194c6 0xea62b58804874b)) (q (w 0x32021cfc39f1009 0x90c0e443ad8486 0xf2e49b88048393 0x20121ebc80d1009) (w 0x90c4db43d99236 0x31e12180c687b7 0x20121f7cac11009 0x90c65243f19516))) (q (q (w 0xc26184880487e7 0x54a1fbc8631009 0x101c40241538486 0x86010880487f3) (w 0x2012111c2231009 0x90c0b544078a52 0x90e729880482d7 0x2012036c06d1009)) (q (w 0x8cc402407d80fa 0x4c00888808467 0x2104000883c8817 0x128424d8bfe883b) (w 0x2c6472e8354883f 0x111e09382548847 0x7b65eb81ed122d 0x602228c06114b9))))))) (q (q (q (q (q (q (w 0x2e4493418180ca 0xd8449a8a1888c3 0x18ec31e854308a6 0x17f42fb8604890f) (w 0x9fc5bc8e30898f 0x1d046c8859b1c52 0x1eac3c987a5111a 0x1e8c45588e918d6)) (q (w 0x132630485ed1c76 0x133624d84a113c5 0x107620e8c911091 0x87e21983eb043d) (w 0x13a00ec01d1245 0x270409b404f8532 0x4de37b86fb1112 0x123c36f8725197e))) (q (q (w 0x228226ac46908b2 0x1b34602867116ae 0x5d459a82cb1c86 0x2e0c4c282eb194e) (w 0x2fca26ac48f09aa 0x22ac3b08b431afe 0x329c34a869f130a 0x2a445044d782ea)) (q (w 0x4dc26b8ac889bb 0x223402e413789ba 0x6bc0d5405d925e 0x1cc46548c4c8357) (w 0x3c2d841af95f2 0x13de412841509af 0x1fca27ecc911049 0x32f43e9451f8bea)))) (q (q (q (w 0xc1411482271042 0x206c32d8ea7161e 0x76440a88250a3e 0xb3c16a81d103aa) (w 0x2bda0e6c2c7039a 0x236c09041d58562 0x122c5654121925e 0x22645e989fc8a3f)) (q (w 0x7fc1d983b91156 0xa1c43f876703ea 0x15d4272831106c2 0x72e0e58da48a43) (w 0x2e22291c76d1d41 0x14961758175194e 0xe7a294c9411ce5 0x171c2bc439f8236))) (q (q (w 0x14ae745824f0e5e 0x2062297c1f31d5d 0xfb41b245339472 0x18d468183308a7f) (w 0x85403d80888ab7 0x7608b8923003a 0x1ee56480a90a19 0x55c72340899382)) (q (w 0x145434281590153 0x145c31187750f82 0x2d415885750c12 0x14346028d20842b) (w 0x1e9444682608a1b 0x17bc3d7870105d6 0x15762448e0084c3 0x27a2b4c49516c5))))) (q (q (q (q (w 0x258204fcc1b090a 0x18243428a7f0f82 0x161601f86ac8ad7 0x2ce207ac3d501e9) (w 0x21541a2458d8e1e 0x8362f28437041a 0x15d413d81d71c91 0x1e4c3d188ab128a)) (q (w 0x29a43b141d78f56 0x1364588839c868b 0x39221cec5d7084e 0x8320e7cb79039e) (w 0x200a106c00106c6 0xc3462c43639c9e 0x100400d813b07be 0x236c05e8a2f07f6))) (q (q (w 0xa9413144278f4a 0x293c1354263871a 0x1636365858c871b 0xd5e1ab838b1469) (w 0x11dc1c2838906c9 0x24c223bc45308fe 0x1406d459f88fe 0xbdc172853c800b)) (q (w 0x17942bb89910bfa 0x36e23f865b0002 0x173425488dd0739 0x11bc1d342e58bae) (w 0x39c50c8df700b6 0x1a7c4a28a051276 0x13943b887670ede 0x28d21d3c0b70622)))) (q (q (q (w 0x315a01ac035007e 0x11f43cd863d06fa 0xc44291873a807f 0x19dc024437d942a) (w 0x12741cd404983c6 0x22ac4448b190afe 0x25144558b9c83c7 0x7c4fc439b8aea)) (q (w 0x11fe30587fe803f 0x4b42958b2b01ed 0x9542e38235046e 0x119440b40f7849e) (w 0x236c44688768a47 0x205c63688188a57 0x16a61cd86bc8b4b 0x28ea2d9c1211451))) (q (q (w 0xc1a12ecc5f04ba 0x602110c221022e 0x8e438f45b7816a 0x79e0f386488473) (w 0x39aa110c2d90441 0x2de45e045d78786 0x1b7c1ae8261009e 0x1c0430483bd0aba)) (q (w 0x237c3d188ab0f5e 0x1fca130c5ef0f5a 0x262c13341998332 0x5160a287f2877b) (w 0x2c2184c6590611 0x1fca058cb7116de 0x18240ea455d9e12 0x176e54c881a83ab)))))) (q (q (q (q (q (w 0x17860978d351b41 0x2f4a03fc07f0de9 0x2c540f545e384fe 0xe5c5ec45f5902a) (w 0x17ee0e68eba872f 0xbac15e81d10e59 0x1ebc01987010d0a 0x17bc5d08b670e52)) (q (w 0x26c2309c0b50546 0xd8c6d2461788d6 0x25144558e2b12c2 0x115c3c7878d111a) (w 0x1394457859908ce 0x15d41df86090a8a 0x152c23388ae86c7 0x167e32b859e88af))) (q (q (w 0xd7226bc4d71031 0x148c60b407b80f6 0x1c5c3b246279046 0x17e618885f88c53) (w 0x1072315ca7d09f9 0x44ad441d9602 0xd7e1af83a28c5b 0x13f21d1cb0909f9)) (q (w 0x12344ce462f9ac2 0x62e003818a891b 0x1720e7c1d3039d 0x1824763405d854a) (w 0x156e31b855a83a7 0x165a0f1c33503c5 0xfb404d45978a96 0x2ee05d840a8137)))) (q (q (q (w 0x337a1cec5cd0739 0x139446283610c3a 0x186467987f30b26 0x3a8446887470ef2) (w 0xf746ae874310fa 0x1fca1f6c31109fa 0x86c3f9440b8a76 0x87610e87f28437)) (q (w 0x1fca09fc13f0fe5 0x89c3f9420f841e 0x8a611487f2844f 0x1fca29cc5390fe5) (w 0x14b43f945378a6e 0x14c629887f28a5b 0x1fca13ac2750fe5 0x8ac3f9426f84de))) (q (q (w 0x84e10987f28457 0x1fca108c2110fe5 0x19c3f9406980d2 0x50e0a187f280cf) (w 0x1fca0b0c1610fe5 0x5943f9416382c6 0x5060a087f282cb 0x1fca0a3c1470fe5)) (q (w 0x64c3f9453b943a 0x6460c887f28327 0x53a0cac1950fe5 0x5c4117414f82e2) (w 0x9f60b8827c845f 0x14f22a0c1710a81 0x5c413b453d82e2 0x9de05b84ce82e3))))) (q (q (q (q (w 0x2e82267c5910b69 0x14122c9c065017a 0x32c22545b5828a 0x18c629b85b48c3b) (w 0x197c20582750bfd 0x190e32e8a8e8c6f 0x1a4a105cb790415 0x1a404640bf817e)) (q (w 0xb6a039c073043a 0x184c5d087af0022 0x23605a82a30bde 0x2b605687690ced) (w 0x1a5c07380330d21 0x87604a80bd0242 0x3412585c907fd 0x261a006c0110026))) (q (q (w 0x3fc35388eb11aa 0x1a5c073800d043a 0xc02006c0bd0242 0x1dec562401184de) (w 0x8341b240138f9a 0x10dc32e837915a2 0x92e21b8270843b 0x5fc0ac801b0e09)) (q (w 0x1d144d48d4b14e6 0x26643b28065065e 0x352c05f80e082ff 0x1bec44489451382) (w 0x342a05fc32f0dee 0xa2c392870b0766 0x9c602d80550896 0x107216dc473139d)))) (q (q (q (w 0xde620a8c21001e 0x13321b9c2d106e5 0x15d46578e331c76 0x1e8c45587a5111a) (w 0x2b121ffc6090bda 0x94220ec4850652 0x38a266c0ab046e 0x3fa01bc037007a)) (q (w 0x30b462140e981d2 0x13a40a382888c27 0x4ac0f041478a5a 0x6e4212860d0c16) (w 0x223410185450ee6 0x2cdc37e87930df2 0xc8c4fc412b8556 0x10344b882668373))) (q (q (w 0x24ac5a686ee83c3 0x102a133c6f71156 0xa266c08c2b02e2 0x310a212c3eb0c25) (w 0x8c00f4045808a 0x1060208044803f 0x11610185a902f9 0x9122b5c5750ad5)) (q (w 0x102c6704245853a 0xb3c2c088fa8b53 0x162e2c582548c17 0x16602c812d1a8d) (w 0x22ac1cd8e171655 0x80c72182e90dee 0x1be402442e98aea 0x39f4374892f0d3a))))))))) (q (q (q (q (q (q (q (q (w 0x80c02c867705d2 0x23a472783908093 0x139455c8649117a 0x1d3c62740598c12) (w 0xba627283611d42 0x10c0d3813f0331 0x1040c8436182c2 0x18f45fd8161080a)) (q (w 0x3142ec823b0012 0x841bd826d04ca 0xe46114898b04de 0x183629881631dc5) (w 0x16e2309c4a90f3d 0x8be2c78dbd045e 0xb34149830b1a01 0x380a166c0bd1222))) (q (q (w 0x5ac40e85431c5e 0x1a1446d887d059a 0x5ae2f887af0f4a 0x109a166ce19193d) (w 0x236c0908a19055a 0x53a213c5f10f4a 0x514284402f805e 0x584035414f8a6e)) (q (w 0xd861b0819280d7 0x158e1e785630b71 0xd92326c90b06c9 0x46c3f887f515a2) (w 0x1fdc326411b8866 0x314a326c43315a2 0x21ac2e483e308c2 0x11863fa8ee487c7)))) (q (q (q (w 0x5062b381410a05 0x17a440d86271041 0xb2433b8d888acf 0x189e62d835c8593) (w 0xe32335c1ad1ca1 0x1424281830b0bba 0x223439c8bc2871b 0x14aa339c46311b6)) (q (w 0x9b2295c5430616 0x1414016837f0796 0x13a429681450a06 0x7bc44d43cb84de) (w 0x330233fc59b0b32 0xed4581468186fe 0x2fd45568dc8876b 0xb2343c88d11b6))) (q (q (w 0x8ec4c04693866e 0x1e9c0db861e8d33 0x1a9614e8b6c836f 0xf8e0328aa707c5) (w 0x1a9e03380690011 0xcfc5b380cb0591 0x17cc3d786850e02 0x2d9c07380cf00b6)) (q (w 0xb262f987af0d3e 0x1af60a285370329 0x205235fcdfb1035 0x112c1a946c5811a) (w 0x7bc02881908d97 0x1600283da80a3 0x92603282491cdd 0x146a09ec6b30279))))) (q (q (q (q (w 0x3b3426643db8916 0x13ac29486b10896 0x2ee02a80bb0922 0xec4294c34d1771) (w 0x2ec07946d58982 0x236c3428415092a 0x1eb446f8af30f4a 0x2f45d085f30f5e)) (q (w 0x236c46f8af30daa 0x1e943d6805b00aa 0x205c05a85f31742 0x1b561e683648177) (w 0x91a370ce851af5 0x1eac3c987a31156 0x2ae46838916848f 0x7660ec819e8dcf))) (q (q (w 0xcfe3808685067d 0x12441d8857f1999 0x1f3c5a38b928ddb 0x3602382c7610efa) (w 0xfcc212470b8816 0x10d433e8c71075a 0x179429183ad87d6 0x1c3622988230002)) (q (w 0x17fa38cc52d0a05 0x26544e1471f8a72 0x12c4257472f825e 0x12c6000881e895f) (w 0xeb62f280010759 0xbc280473388a6 0xbe61185d5193e 0xba280c5351b01)))) (q (q (q (w 0xbe32885350ab2 0xbb2172c2e51bbd 0x7943f147379972 0x1ce61d6881683cb) (w 0x69c2c782250ac5 0x307c1c3822f0c2a 0xd942af83cf0b3e 0x26432980010496)) (q (w 0xb8c0b88576845f 0x92e238881b104a 0x1dd40cd874f0dbd 0x13942fc86f90e2e) (w 0x11bc40f881d148a 0x14e4229882108ba 0x209432981e90e16 0x206c21b85e50002))) (q (q (w 0x114c39c84710496 0xd92125c8230e1a 0x195c13980070c26 0x4ce1e0813284e7) (w 0x197c20582750c09 0x20e1088082870f 0x148a0f3c57503cd 0x4a108c81b0e66)) (q (w 0x111a2b1c6bb0b0a 0x1946054447855e 0xccc692458f9386 0x844411459f865a) (w 0xc6e00d831a8423 0x18442a481d10ac5 0x23f4666875511be 0x15d42608d6d0d42)))))) (q (q (q (q (q (w 0xec44678dfe8ac7 0x184e2f38c9a8bf3 0x87e25284a9043d 0x2462252c313140d) (w 0x208c350c66104ea 0x1aee12588150422 0xc5a087c39d021d 0xa4c2ea8507024a)) (q (w 0x1384577863906ee 0x14f406d80650aca 0x12a41b285e503d2 0x10dc3308577021e) (w 0x36e05a80990002 0x20941d68471102d 0x208c22986bb01b6 0xb9431e410f8422))) (q (q (w 0x3a2c07b82930c82 0x1a5c34a892f128a 0x2d407c806501ce 0x44178437075a) (w 0x209404c88b91062 0x11c44134099896a 0x26407bc453075a 0x208c12586bb021e)) (q (w 0x295a04cc4530422 0x15dc0f48817022a 0x43e2c884370bca 0x20ec158812f062d) (w 0x2d41c3806515fa 0x10dc1d6810f104a 0x114c41182110132 0xeb4087882508e2)))) (q (q (q (w 0x844411809908a6 0x10dc117870a822b 0xb9407b882485cb 0x8444118099022a) (w 0x30d204cc24b08a6 0xf7c22640f7877e 0x1c4080411587c2 0x1aac1db83c10d92)) (q (w 0x1f044d884890922 0xac44b486090f6e 0xa7415786cc80e3 0xa0c04a8b048203) (w 0xbc420780e703a2 0x2d417582bd01fe 0x1a7c34286ab0546 0xefc4f287610e02))) (q (q (w 0x12f465087b081ff 0x1bfc3b082bd05d6 0x1a5c34e869f125e 0x25446341d18546) (w 0xcc02d8691046e 0x70c0e880e101ce 0x25620a80b50546 0x98c26141c38132)) (q (w 0x223437f8761097a 0x74634b869d0d3e 0x484006869702b5 0x2f40c0400d817a) (w 0x187c44e81ec82b7 0x1b0c3b08447048a 0x1a6c34f892f111a 0x39c24484910d2e))))) (q (q (q (q (w 0x60630480650672 0x2a1c08082d510e5 0x1d5434f88ab063e 0x12545bf8bd50ec2) (w 0xab45ed41018172 0x30416982d50d3e 0x12545bf85a30ec2 0x30c419983848183)) (q (w 0x7b64a288eb0a1e 0x136189804d0949 0x7d439689330159 0x1be40cd82f103fe) (w 0x39c02a805b0242 0x9ca0cdc1210d2e 0x846219847d043e 0x94c0d9801500e1))) (q (q (w 0x233451640158642 0x96448b40719bfe 0x1bb42e087570b02 0x12f408882a1052a) (w 0xe41688b7d167e 0x1e4c2674039892a 0x1a943ec89168367 0x142125c8db111a)) (q (w 0x3dc40e405182aa 0x10dc41088171036 0x195438f8435016a 0x4c207bc2750bca) (w 0xc343ad84910912 0x28dc26182390622 0x20bc41883bf0aea 0x2d407b816d104e)))) (q (q (q (w 0x186c21a8001082a 0x4c607f883e81ef 0xfec2d3814d0889 0x1c0434f88db1156) (w 0xc343b087570eaa 0x5361df88f50986 0x218401c82a30019 0xe605a8131029a)) (q (w 0x20e442982a30335 0x161201cc0b50072 0x22f457d8135110e 0xe407b41318aea) (w 0x10d40008099082a 0x185a01cc823086e 0x3de1df86090562 0x219209ac83f1086))) (q (q (w 0x92c6b5414d93aa 0x22ac3c981cf1c6a 0x1224188830d128a 0x1d5c3aa875b0922) (w 0x279411c88f51866 0x5340aac575077e 0x208c04c8001077e 0x21a41588014829b)) (q (w 0x10d409a80b5029a 0x5601c80991046 0x1ed43dd85c503d9 0x2f415881d51552) (w 0x214c42b819b8aea 0x26400a883910a2 0x208c21b84350002 0x55c4f940158072))))))) (q (q (q (q (q (q (w 0x20fa01cc52f03e6 0x56e0ad81d58b6e 0x73c0be41ed886a 0x22ac361817d82ae) (w 0x1a5434d8917128a 0xa6c15684910912 0x3419c80e7061a 0x218403280c1163e)) (q (w 0x3712006c4150002 0x282c25d83e10666 0x236c30c876107f6 0xc3434b869b0d3e) (w 0x1340328ab101ce 0xe142e28bea809b 0xec446d894507f6 0x1341a386970d2a))) (q (q (w 0x1360328ab101ce 0x7540f683930019 0xf7c1da400d886a 0x1e4c1fd85e30cd6) (w 0x1a6c46d81211156 0x39c18686970d2a 0x3062ba80bd1562 0x3020eaca970801)) (q (w 0x186c03280fb0072 0x10d441c800110a2 0x29dc1fd4039886e 0x1a5c34a88db128a) (w 0x30655880e7068e 0x20e403280bd0072 0x21444298575086a 0xe60008437001a)))) (q (q (q (w 0x18641fd81151415 0x75434b869b11b6 0x66c428411580ca 0x20e4429803910ae) (w 0x421b8435001a 0x364118099002a 0x1724359813b02a1 0x1e4c1fd80ad0cd6)) (q (w 0x15434288db0242 0xc4c3b087570eb6 0x23d44f2871b0622 0x3dc4324015877e) (w 0x321a01cc00110c2 0x25144558c43083a 0x279420787550192 0x2072056c3bf0bca))) (q (q (w 0x2b441040f786c6 0x245401c8135016a 0x218201cc5e504ea 0x9d448a8001029a) (w 0x3401c80bd0bca 0x552056c0991046 0x1e1450a4135817a 0x2b409a886910b6)) (q (w 0x245404c8039017a 0x179400682750aba 0x3fc43040399046 0x2b6000882f0002) (w 0xca44fb890f0dd5 0x3244cc8c43190a 0xefc4f2840f0eb2 0x26440b85e507d6))))) (q (q (q (q (w 0x3fe00680b51046 0x26407f80bd0029 0x540e18830802b 0x14e42fe40158072) (w 0x208407b882481ff 0x2b400a866701fe 0x3441185e50132 0x161200ac039096a)) (q (w 0x69425e40399c2e 0x145c07087570192 0xefc2f2818c815b 0x3de410815b07d6) (w 0x5209ac0bd0099 0x34411809901ee 0x3de13a8914802b 0x179429c81e91035))) (q (q (w 0x534063881a829b 0x25140138130818f 0x1cfc39a87010d0a 0x291440a80bd0802) (w 0x12c407b8817103a 0x2642f280c7029a 0x2084411800d002a 0x7c01281b8804f)) (q (w 0x7ac26984d1008e 0x29ac0838c990012 0x1f0425580d70e02 0x1824152862303ca) (w 0x9d4333881f102a 0x1794000855d01fe 0x2dd440088ae803f 0x213c012c5750a8a)))) (q (q (q (w 0x94417404790a2 0x1a8402340c7905a 0xca456740478002 0x22ac7198485020e) (w 0x207c40d896d0f6a 0x7c02380c7054a 0x208441285e50002 0x5400688230132)) (q (w 0x9d42ae401f804e 0x15c360884f1056 0x20f2023c8251072 0x2052063c85900ae) (w 0x205a07bc8170d82 0x1a8407b40ff82a6 0x26441285e5008e 0x208c00a8027001a))) (q (q (w 0x262200fc821003e 0x9e398847d043e 0x11e1f5881b161a 0x3de2548a9d043d) (w 0xca44108215103d 0x206c10680f7020e 0x179404c8047104a 0x208c0008015001a)) (q (w 0x2d43f04047803e 0x213c09780251172 0x194000885110a6 0x41c3308170820f) (w 0x11c29e86030bfa 0x5400685e50132 0x11e4118001003e 0x1f4c1e1811514b9)))))) (q (q (q (q (q (w 0x205c0ed80bd0822 0x36e329806501b6 0x2f4060811501cd 0x36c4ae8065104e) (w 0x208c04c84b10aea 0x2f415185b28183 0x206c060882081b7 0x3400a801f008e)) (q (w 0x340c18824801b 0x99c177400d808e 0x12145468e32802b 0x15d4216842b0652) (w 0x2ddc2578c86803f 0x11e21a81b9117e 0x179413a865f0bfd 0x208c00688150816))) (q (q (w 0x64c0b781988183 0x216407d883c820f 0x2322098c001022b 0xab411b80c91656) (w 0x298464283150536 0x2d41b2858f062e 0x17941d6807f0902 0x194000881f07d6)) (q (w 0x10d440e812f001a 0x209203fc0c11046 0x2074097807f0f12 0x3441185350182) (w 0x53609a883a80ff 0x1a6c6e086c30d19 0x39c5308315035a 0x4bc2c78317178a)))) (q (q (q (w 0x54e05a815180ca 0x14d403f8131029a 0x208c00680c10132 0x207c09a881680ff) (w 0x26403f89e90002 0x208c006865f0182 0x13140028c8680ff 0x197c08d864d075a)) (q (w 0x1640d843507d6 0x16ca098c1bb109d 0x209440b80bd0562 0x140328131021e) (w 0x2bf440d40058a6a 0x205c07d881c821f 0x197c4f4810f029b 0x208c04c807f000a))) (q (q (w 0x20b2002c0c1001a 0x304000882f02a6 0x1f9203fc823000a 0x6040538101008e) (w 0x1fc29a8d81106a 0x16444118099086a 0x11e00280c1001a 0x2640238135104d)) (q (w 0x4002882f0182 0x11f417240479046 0x321c34e8aa480ff 0xeb449284c50dd2) (w 0x193403f8825016a 0x197441680f9025e 0x194023882b15fa 0x3040068823000a))))) (q (q (q (q (w 0x2bf404a881a800b 0x25142cf88bc808f 0xedc05684890c8a 0x7444f3881d0f6a) (w 0x18244b689b112ee 0x440f8825054a 0x102c64e881a80ff 0xb8c1444095812a)) (q (w 0x144118435001a 0x208c04c807e815b 0x208c0068047015a 0x53203fc0050132) (w 0x1fc04c8095008e 0x1fe0068823000a 0x17940b886431035 0x254171800d1046))) (q (q (w 0x1404c8823001a 0x36c41d40ad80fe 0x46407487e68183 0xe2456887d70d52) (w 0x7c40fb82010dd2 0x178473681db061e 0xa8c05a822f0e5e 0x10dc08a80c101f6)) (q (w 0xb8c00080650262 0x3063288095008e 0x1b043eb85ab0fcd 0x348c09884370cba) (w 0x25b43e087011196 0x2b40608825054a 0x3404a804700fe 0x1600280991046)))) (q (q (q (w 0x249411b831b0d95 0x11cc39287071162 0x19c430c8e8c801b 0x8dc34d812d0636) (w 0x1945e380e30b16 0x11e38382b1016a 0x4b4492897b1cc9 0x1adc02380d318a2)) (q (w 0x117c239872506ba 0xb1c0f3404780ca 0x36744c98e3280ff 0x3b2a04ac3dd093e) (w 0x314c05c823f048a 0x1b4c3788acd10e6 0x2b620b80e28133 0x12644398acd033d))) (q (q (w 0x30624b88891156 0xf8a06dc4e90e31 0x222430c87610972 0x1a6c34f892f111a) (w 0x34a2074c6970d2a 0x171c0968127128a 0x114453383170d2a 0x3e615880b500ca)) (q (w 0x1dd434280a90a25 0xf94090873f0b8e 0x2f415884710c56 0x3502054c4fd07ba) (w 0x3ee34b8695125e 0x1d5419f8e431b7d 0x1cac2258ba70ec2 0x2d424780fb01ce)))))))) (q (q (q (q (q (q (w 0x3ee33780cd01a6 0x40634b8a710d29 0x25b40e982bd0ad9 0x22341528497093a) (w 0x1a7437f86951156 0x1a5c49780b5048a 0x22243e8824e821f 0x38c34b8695125e)) (q (w 0x83c17c8928822b 0x83c587412185fa 0x309a093c303060e 0x69a031c0630782) (w 0x52c4e6412d80e6 0x86c2b7412f88d6 0x12c2098c1990a06 0x206409ac81b038a))) (q (q (w 0x207a0a5c823000a 0x375c40f40fb81f6 0x149c540414d8002 0x2062093c275024e) (w 0x9d440a4153800a 0x54c27e8817168a 0x556411814b104a 0x207c27d82f7133d)) (q (w 0x40aa817104f2 0x10e45a2847d1172 0x20940a984fd102e 0x2084411814b096a) (w 0x56e753895082ab 0x1ddc40e816f893e 0x12d421c86050a72 0x9d43308001103e)))) (q (q (q (w 0x6041d188168303 0x11820c6c2b1102a 0xf4426f84e108f6 0x2a440b84390fea) (w 0x21d406985330fa6 0xcbc330811501f2 0x1440f881500ca 0x40a980b5096a)) (q (w 0x2082054c2b11046 0x208c0aa80a9031a 0x2a42054c14b02a6 0x12c441140f9893a) (w 0x138465d8460822b 0x46421c847d09b6 0x3c3c29987d30b62 0x1405a82a30cde))) (q (q (w 0x209408a88230ca6 0x52e0a580a902a6 0x171c39580bf0f0d 0x1ddc02488b1021e) (w 0x33405a82a30ad6 0x52c40f866f01a6 0x2a4411800102a6 0x34b456140499042)) (q (w 0x2a6101857519fe 0x206427e85b11085 0x119c1db87c2817f 0x1b8c2868bbc821f) (w 0x1bea0a5c065184e 0x3e4561415582fe 0x22ac3c98e3319fe 0x17e207cc7b50f7a))))) (q (q (q (q (w 0x684083418d8922 0x49a0cdcadf1616 0x4cc3e94127822e 0x123c4518533024e) (w 0x14412881b102a 0x49e05a81531046 0x4ce328865f1069 0x220c2b082d90a65)) (q (w 0x209440d848f0c76 0x4cc00284b1065e 0x2d441181530092 0x9d431b83010b9a) (w 0x4cc09382930452 0x49e40a88230092 0x17da0d0c0611a31 0x33dc23e85cd1846))) (q (q (w 0x209440b81a5968a 0x1242058133024e 0x27440d41279046 0x49c0a9809d8c12) (w 0xe1c21c8816824f 0x49c40a80491046 0x127c2388aaa824f 0x40cd87e31472)) (q (w 0xe1c21d84fd0816 0x208c13a800507ea 0x20540a980490452 0x1244118a59024e) (w 0x308c2ea8c9e824f 0x49c00080fa8267 0x66e0a9881b1046 0x124411840b0349)))) (q (q (q (w 0x1f4c0808da2834b 0x138426c8119090a 0xcfc0bd4101816a 0x1f0416782cb0d2e) (w 0xa944b689770a2e 0x129c04d417b816a 0x4041f983cf06ca 0x5ec229840d0586)) (q (w 0xcbc33780cd01a6 0x26e1528af10fc6 0x6944128001103e 0x17342e8812702a6) (w 0x208c21c840b19ee 0x4060cd88170092 0x49c0a98a8509f9 0x27441241018202))) (q (q (w 0x12408086510cba 0xba04ec82302a6 0x114c40e802f821a 0x208c024833902a2) (w 0x45440a80b5013a 0x4060a9848f104a 0xcbc0c680e90295 0x2740808609022a)) (q (w 0x9e2074c153091e 0x10e45a2847d005e 0x1440a881b0b62 0xbe04e80491046) (w 0xebc21c8ea709bd 0x146440b8485093e 0xcbc032880f110a 0x2acc1b241019036)))))) (q (q (q (q (w 0x10e448587f508c2 0x229c0ef8e86821b 0x19c446d8889128a 0x1ee418986970d2a) (w 0x205c05e889f01ce 0x34c43a8533021a 0x1940028101019a 0x54c04e881b065e)) (q (w 0x205441180490cbe 0x3a40178825022a 0x20945a28816800b 0x3a640d802f89fa) (w 0x2a3c2e685d10135 0x12440d865d0872 0x407d811501d2 0x27400282e302e2))) (q (q (w 0x205a024c82302a6 0x3ec0748049150a 0x27417181710002 0x16002882302a6) (w 0xd92024c49f1109 0xcd40bb409b87a6 0x181204ec49d0afe 0x3ee61f85cf1426)) (q (w 0x406197848f025d 0x456104848b0db5 0x572093cca107b5 0xdc06a412f835a) (w 0x112c24780e306aa 0x1a7c12782371292 0x1e8c45587af0d0a 0xefc2f787ad140a)))) (q (q (w 0x35634780050f96 0x354055844b1c29 0x67c4a3843d0dbe 0x1e8c45586cd0d9e) (w 0x17bc3d688df140a 0x168206ac0050f96 0x1a442788cab0412 0x28143d7869f1672)) (w 0xefc3d587930f5a 0x52e336870f0dae 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2040039),(2,983093),(3,9445872500154771898583),(5,33854018585800178959499308),(6,54504595118854711901881867540202307637),(7,139102516093015),(8,77378373754336014173110312),(9,1927602769834524742),(10,534855082268620750574531887152),(14,66800826248541567678816308),(15,4990007617582793320975727556616290),(16,959370085729984564),(18,563012082741321820),(19,76473745600622026812989589),(20,14228693133),(21,1121517267924459716),(22,8560320698774942154901),(23,1121520014622425175),(26,1477236208819298311),(27,153936392781831),(28,945819438093800350059491295271),(29,4612122919274396909628),(31,77380587534781988810170556),(32,9076770979996406718599),(34,34155954726160521744400392),(35,2535553770451049997192277480874025),(36,391851652568760328),(37,762601289559132622183368818694),(38,3800466178931262038036),(39,1842040971433844782),(40,6789140436404723310601),(41,463922444504473607),(43,563012082607030357),(44,7748766871445798781374069129822252),(46,15385147566805177770004),(49,3800466180030907883537),(51,79723788034088),(52,79723788017704),(53,6457112606110146134056),(54,1032497607963850357529677168692),(55,2292167327157487853287933605117991),(56,549495785898344527),(57,7674624745369370665000),(58,62871669612198455084646532),(61,119996218178805023392759849),(62,9335174032859749425204),(63,7047205737441243488336),(65,52896408282395678191190056),(66,37178011155901248191430686),(68,1896240319893790761),(69,881516076996489590781547806760),(70,8120705077),(74,4612194981815968768031),(76,4259907890378254085773046559965882589450338357),(77,1085487370991157393),(78,549495785227173967),(79,7647340004721207609602285500506120),(80,1085494519158989007),(81,1031444175261311109),(82,12988039205702968508501),(84,520012603658298674737405199539597140656169),(86,10330604571075469803528),(87,1819479540909793286),(88,7707625168553005094022775515955204),(89,224851537313798),(93,7933054781343073214504),(95,14363033724),(96,124826202971104288818282540),(97,117107988783156),(98,117107988668468),(99,69521647297970637164560476),(106,279803767691075086186547888172),(107,9076798002144061153427),(109,1062976521021718568),(116,1121497470607294551),(117,3320765255822176608260),(118,8265096176869942534240),(120,1000348640986259650151614300164),(121,4464499408394571202580),(122,77380144799411771899371665),(123,8449622218285310992597),(124,943348093036750805887468568622),(125,633901773859769369819923259576),(126,238048294158341),(127,1531349231859286069),(128,563006584780415041),(130,14093875488795354456087),(131,70126183868681498664402984),(132,4464562473633566859304),(133,66526158069777),(134,77380440019376194087813279),(135,563003284903215112),(136,495449291633688638),(137,3579091739247999762454),(138,1967628963133628229996176812081168),(141,77380144799407923139190943),(144,9335043399329806295080),(145,1441220607819128873),(147,1824151371252637793),(148,4611978777144930140165),(149,4612194981816908128297),(150,62871005592470442862485544),(151,1657386792661786669),(152,343044507402265591544284910129212891922472),(153,77380587593332633129156772),(154,136905305620567),(155,14647151695372124430377),(158,14905419600110310170628),(159,95118829191208),(160,9335097462319832473640),(161,90718635196456),(162,125905154768936),(163,1040457422299242536),(164,125905692565556),(165,18932431598245388884250656422418163532257864630235065898549252),(166,136896781754455),(167,8892393618947298459688),(170,97020097503760972568199209),(173,5192774759005191682571366336036894),(175,5839167553),(176,96218475716648),(177,127005338427432),(178,127004801294376),(179,116555011334224),(180,633901771608636008054615343112),(181,77380587593326028810526773),(182,9187455935386055524416),(183,42539210825770530263624633024814768215),(185,1589827299887996937),(186,175926222905385),(188,9298239945236414111812),(190,115465624975075979928346632),(191,127243242994126701935853609),(192,616562149500654938646253330472),(193,14228103221),(194,55615199933282456183676980),(195,53332421566486),(196,896278454764027972),(197,77380587521266242058461329),(198,67077122302031),(199,74356907868128912960397353),(200,6789194543930004275240),(201,8560118009300832780328),(202,8560081975006121230376),(203,1026874047126208553),(204,8560118009300698333224),(206,77380587498735597725876384),(207,2361467000100271521822),(208,53332622753809),(213,1603336999258169389),(215,9335137992516717682876),(217,1052348176231371143501888954385),(219,14020088513051010760749),(220,8449581681490282053765),(222,8523368657784918827031),(224,1139543211641413806),(226,131948308340823),(227,178676478173188),(228,9335065929424986849333),(229,4612194981816908103740),(230,558512880690389039),(231,1720571877149515823),(233,14094753692918695297071),(234,3394583759515912667144),(235,1697919188838514735),(236,4095465449378181120030),(237,139103322218702),(238,9445602261633114185780),(240,63142711327683824854047714339330146356),(241,1860055372493676623),(244,9335174032859749687512),(252,940923894979775973805952999432),(253,136902151184436),(254,1441220604597739537),(261,945823066383860684443074494480),(262,136904298946775),(263,106114751782952),(264,9335137994716412043477),(265,132503030849576),(267,1139543212245393585),(270,9187564039927511048352),(271,8449622218285445210325),(272,77378373736319416372813969),(273,9335137974922450968628),(274,132503634845841),(275,106114751537192),(276,132504104607784),(277,132503030603816),(278,77380144655278989489987729),(280,37783101291041914310328400),(281,8449478081654073696308),(284,4058720597063177510932),(285,12550823988),(286,12013690932),(287,153935184838661),(288,111234309995293603084910637),(289,126037453499314669202612276),(290,1387177408666705940),(291,1697919188234534959),(292,15975425339125068595241),(299,8043753310768959438996),(301,1697923586482249759),(302,76473745654667421162971188),(303,103916265185332),(304,4612231007313848705041),(306,846777896962129972),(308,828760198978109492),(309,846774597487591476),(310,846777896022474804),(311,106115287646248),(312,6652910154673092677639977549578249),(313,76473450434700800018809047),(315,12988039205703236984917),(317,14094969864054763028527),(318,136352328261673),(320,13909353990567066345520),(322,13577312601636193280037),(323,4169450606049742061616),(325,224851335888900),(326,1121523864994226360),(327,1108009767241474203),(346,106115557187636),(348,139100906020916),(349,106115557072948),(352,9445872508950931677236),(354,138551351550127),(356,4464621008333289283604),(358,77380587593332633128894628),(363,945823972414286739894553780254),(364,106115691282591),(365,208915598770253),(366,292760366138703880),(367,4612235516959917588540),(368,12819210398),(372,487343506729533701417110764021195110711364),(374,37783101291024319976538153),(378,31133455853815995061370920),(388,9335137974922450829364),(399,18790817814),(408,139100905914420),(411,1022420481855488052),(412,436900847075794964),(417,1022418281489924148),(418,1441218405574623277),(424,1026939476591665204),(427,12101519022650376617992),(428,117107988676660),(429,544758000333941088812128059444),(430,224306412503116),(431,8892371100950639321293),(432,574460400068223070638363279400),(435,9445872513898734166068),(436,99143871148965503038455812),(437,9335178538107838930996),(439,1711436586065436741),(441,13909408037609878757407),(442,9335178524913699397684),(444,1139477233024032821),(445,1112492474402897972),(446,3800484193329771479060),(449,4612235513111626752041),(450,12544200348022692020230),(451,1121528812863496232),(454,6896603643066257636832965005320244),(456,5192923329040419722055532677595176),(458,9335174025162362724404),(459,33854018585813373099032620),(461,1860048775423705126),(463,8892344059559383654452),(464,74659729681894428019818548),(465,5839167548),(466,4787215711312250152694669764755508),(467,196269738598485),(468,8560320691626237272116),(477,13577312605488041173069),(478,9334921797192131969076),(482,5839167519),(483,33853465129440271045066768),(485,72544072604080680148041768),(491,1121520016703365172),(492,959370087072161844),(500,14351972260597132320786),(502,463926292795531286),(503,9335065917328412893236),(504,70126147164364874680680500),(507,9187586566722411831348),(508,574473397238435683150463270964),(511,37783396483986388605911071),(513,1720442135448510495),(515,1085494519158644788),(517,136905372803112),(525,188022595969046),(527,427883750270271519),(528,1531384958538129417),(529,1720555385951739912),(530,74357424381469331945603206),(531,36573400627100947929432084),(532,999917878962077846),(535,4612194981816908087344),(544,1711436584253612092),(545,1585320401255948368),(549,26642366473),(551,8120336401),(552,18790916113),(554,13221855373),(555,4612194981816639815757),(571,102768029733176194780790790),(575,1711436583985127484),(577,138553499295951),(579,77380587633840832062988373),(581,222657614962764),(582,53332153065480),(585,193520556695583),(603,227056064061471),(607,1585329197751697495),(611,633901773859728835223649714389),(612,563016481458995308),(613,37782437136186119910039598),(614,169328347742227),(618,3579087232898116845609),(619,16980295801),(622,6308945939),(627,213861857525859),(629,217709812637772),(635,8322490455),(636,3984960646214528458837),(637,9335174023513430991036),(638,8322211925),(639,4612194981816908365865),(640,9335174030110769217751),(653,66528037576798),(655,1002837821905407019412242153516),(656,34156139364759488109748286),(657,14227873885),(658,96717386334426158435106857),(660,6896229739531872340345105166680068),(661,15385652018895737552981),(662,128108608659496),(664,132506789404712),(667,132506789388328),(668,136904835899432),(669,136901613223976),(670,1080992019110461481),(671,117112150016204),(672,1117024664621465641),(681,33853944789819433645621292),(682,13429788193594314162225),(685,626470506219318860588716105780),(686,9187586560124268249128),(689,34155954888309353340338216),(691,131956429455481),(692,210013230948383),(696,633901471333153050184327233708),(699,1139547610023649464),(700,13208377720165357707305),(705,114861087508186733451255816),(706,2619698892536864374823),(710,812119496700410920199153877060),(713,66526158168105),(715,812186593374793230411278893105),(718,8120606761),(719,3800434644936837996565),(722,14363033721),(724,9335174032860353331240),(728,16980295892),(730,8560320698773867495464),(741,9187564042126735638712),(747,1657386792527601681),(749,1121514517668757600),(751,8120606742),(753,210014103380027),(762,1441290435331358864),(765,115456991115233048730009647),(773,1720443784045010991),(774,9076883578784056729640),(777,8523395679382683246727),(779,563017030140821564),(780,3481929),(782,218255138676745),(786,37480722248663321169739820),(787,34155475169369098644045873),(788,1873554075673985065),(790,1121518367436087502),(791,1878068120661958733),(792,8892362092100639424552),(795,1121531563320287272),(806,9445818456958974992544),(807,180326685523973),(820,186923486978116),(821,1657386790648520749),(825,15385147560759206051860),(826,7464206541841105018671076584259600),(827,222652312633348),(828,436899746759081992),(829,197369115754501),(830,1121517267924459668),(831,911172231297010827590720405612),(832,1135039063399112893),(833,18790817812),(834,3547445),(835,126038966321514534566322261),(836,66525151658025),(837,3481873),(840,3172975101312455720964),(841,574473397053855650222317936692),(844,9076816018191838306356),(846,3514649),(847,3547417),(849,3350811),(851,80274080735272),(854,2140029502325107515398),(856,3252517),(858,9335137995816192155860),(859,3252519),(862,72846230033291969760231464),(863,123153691910197),(865,3481897),(866,12885893173),(867,3547433),(870,217707194990636),(871,222105241501740),(872,224854020571180),(874,1085487370991141009),(876,68727597539398),(878,167681563672652),(879,222657145061452),(880,14094699632682078789685),(881,563003285842878534),(882,9335174029560744943764),(883,7748135512656108416484088805163039),(887,1860048775423770686),(889,68727597834341),(890,9445872508950864920789),(896,3547457),(897,3187015),(898,237501424607311),(900,3318085),(904,3318111),(910,29017724957496355706208286),(912,13909353997715435724841),(913,1878068121400131634),(914,217709342736460),(915,633901773564526867605167014047),(916,66524816048176),(917,222669895254022),(920,1139534415213011077),(923,47757182069759666893062185),(926,76473745654672370307825840),(928,68727597793340),(934,222105711386670),(935,13209345994085242626116),(937,4612104896077579534380),(943,544968543817842708),(945,66524816064572),(946,1477237308465381417),(948,1531274456545263635),(949,3449189),(950,3481957),(953,14020088513050473963580),(955,62129319952471),(956,3481959),(959,37480832969667857997201452),(965,940872212958121493595920220206),(969,3481969),(970,124825723405301818104922116),(976,132506252427473),(980,1860047126156468231),(997,66528037576735),(1004,14021056788619625930829),(1005,292767513970909190),(1007,68727597793372),(1013,76170591758970140204089492),(1014,1080987069898653895),(1022,9076811514592278274198),(1027,36573216069578321876271108),(1029,18790801415),(1032,229256563826773),(1033,37783396483985286208233492),(1059,1612350795918622807),(1061,207266331369573),(1062,74357239914028594649202823),(1075,8892344074404938391697),(1080,1878069770869030957),(1081,210015110283326),(1086,3416421),(1087,34156213174253781957345348),(1090,423386198426435592),(1092,3383639),(1094,3416445),(1095,1179657),(1098,4612235513113774637133),(1100,1720442135448969278),(1102,193522435891277),(1103,3800421139085556785172),(1106,77380587570808037050065044),(1108,117106310848599),(1109,3383679),(1112,169333179719730),(1113,9076784491345179041942),(1115,1157564209166024768),(1117,1153060609405583580),(1118,1612349146651205702),(1120,115154353777909426801123369),(1121,66526963736607),(1129,549490835948273695),(1131,4058747622509366665298),(1133,3416405),(1134,8523409190731657134287),(1135,3514721),(1136,3579091739246523285552),(1137,8523395679932774604932),(1140,210015110414430),(1141,3449173),(1142,1153058409375268966),(1144,227056735150159),(1148,508963388580560913),(1149,210015110414398),(1151,1013430327111753876),(1153,66524816064560),(1154,495447640419844144),(1155,4612194981816908087334),(1158,66527768879149),(1161,1153060608666992819),(1163,3320765255823988736044),(1169,106115557081140),(1173,1720437186975481918),(1184,3136320334185749331972),(1185,544989986912116756),(1186,3383655),(1191,1387137825576951828),(1193,563003285909987388),(1195,9076811516241478590614),(1200,14020088513050473570349),(1201,68727597662268),(1205,549499634189058140),(1206,208915598639164),(1207,14020912673427523215380),(1211,563000535318773820),(1214,563000535318757407),(1221,139101174472756),(1232,596756921412191515098672783505),(1234,77380587593332631518183569),(1238,8412688192243149996164),(1240,4612235510914415722556),(1245,563012082607071326),(1247,1819630178901958702),(1251,3514711),(1256,1531278304836354068),(1262,3579091739246523301948),(1263,209463743840341),(1266,193521630584924),(1267,4612235510914550038588),(1269,1441214007528112169),(1270,123160269267102),(1271,13578406981846893895725),(1275,139103053717710),(1276,972895731307806868),(1277,175930249584688),(1279,14020088513050473668653),(1280,193522435891294),(1282,3514697),(1284,9187586566722210693313),(1285,180325276237865),(1286,18791718920),(1287,1657386792662171745),(1288,1720443782971269151),(1292,186923755470933),(1297,1531349223806246932),(1301,1477242806694608904),(1304,508960090381402120),(1305,180324605132841),(1307,53332018856004),(1308,10603913239),(1309,9335174030110769184952),(1311,9335174023513430990996),(1312,188023401275423),(1314,15301517381),(1315,633901772789642017670159401105),(1318,26391030841364),(1320,8120868905),(1321,8993669139),(1322,1711498158918287452),(1330,436895898468384788),(1333,1121518367771648213),(1334,405366852517249033),(1337,162730942472230),(1341,130307430326404),(1344,9445602263833815277713),(1347,218255138676740),(1348,1720442135448969310),(1352,37783101318059662709833774),(1359,1013428127954141332),(1361,193520556818511),(1367,1441220604597706769),(1368,414377899525832712),(1371,47833453682696),(1372,4095641104608263618604),(1374,62128246087728),(1377,1657386792527913008),(1378,14094924823110016024646),(1380,1788082989532782610),(1382,210015110283311),(1385,138552692973661),(1386,3800484194429417340950),(1388,68727597604924),(1389,68727597678654),(1392,9445872513900143747260),(1393,7121303494547104276567),(1394,9076843046387410083975),(1397,180327490813969),(1402,1612349146651090982),(1406,1121528813736173783),(1413,77379554359465331444252831),(1415,139101174472878),(1417,66524815949855),(1418,16911966269),(1419,1135033556780195901),(1420,210015110176847),(1421,563016478237302832),(1422,1135032458745126981),(1425,4612235513112969232461),(1426,1711436585461653564),(1427,1612345296145604655),(1428,1153058408234655928),(1429,31131979875570177766735876),(1430,1612350795918532659),(1434,18790817797),(1436,99143944944950097314693188),(1437,37480722248671019093557292),(1438,563003286044246078),(1440,544961945942654984),(1441,23623114843),(1442,1139547610023633080),(1444,153937332396051),(1449,1031444175731146949),(1451,27179261958),(1452,233104653271134),(1453,76472970819351584565772492),(1454,1477236208819634217),(1456,544994935452770372),(1457,210013029621791),(1458,180333263233032),(1459,8120352788),(1461,193520556703775),(1463,208915598639163),(1468,210014908588079),(1471,193520556802079),(1477,68725987008577),(1479,563005485268770893),(1481,13209454080476299665487),(1484,84629271890461680395190313),(1487,797216306465923159),(1488,8120336392),(1489,8120352776),(1490,1603340847884836932),(1491,217726925414494),(1492,945814603091556729631719915551),(1493,141295566585920),(1494,1540282755446259743),(1495,3320765255821505380356),(1497,1720568579890094159),(1499,175930249584699),(1501,3173159752745804251140),(1503,1333121018260430853),(1506,216195324518236168),(1508,633901471333126026384050061423),(1509,1878056575655616589),(1510,106114751266832),(1511,6308945927),(1512,1441187618108071967),(1515,33853944789827131569438764),(1518,68727597703255),(1522,208919893876828),(1523,563017030140936257),(1527,544988887064780841),(1528,549490835948290108),(1531,732891332378140449311146688516),(1534,881501563282706316697627066372),(1536,633898146602546530434740592702),(1537,999917878961684551),(1538,153937466695687),(1540,9445872508951535780027),(1543,74357129233564152391516306),(1544,1531279404817883141),(1545,68727597703262),(1546,14020088513050138124341),(1548,563017030879158366),(1550,1657386792662081584),(1555,3800466180030908203016),(1561,4169459609949858037808),(1563,37782510954696409709248534),(1569,9076770979996407218326),(1573,9335174015816044126392),(1574,1139534415213011140),(1576,224855966539780),(1589,68727597809726),(1590,8120885333),(1592,990910679573217413),(1593,18790916118),(1602,9076770979996205965462),(1604,194070312558660),(1611,9076798002144061571207),(1612,1121518367436087431),(1615,9335137996365948010660),(1616,23623114829),(1619,175926222889001),(1621,18790662161),(1623,563016481458937918),(1624,8120352785),(1632,1135039063399170237),(1633,68725315903553),(1636,13577312605486631624745),(1645,68727597662261),(1652,3763397025106856566790),(1658,1837528577726980174),(1672,4706086072895540253909463344054357),(1675,193522435891280),(1681,175926223011871),(1688,1139534415213011092),(1692,77380587593332631719485585),(1693,1121522208880844897),(1694,945823066051981443245023961132),(1695,3800484193329906098217),(1697,887259709831282696),(1706,1612349146651205719),(1708,66526963794000),(1713,732948758531360015135107252228),(1714,68727597703185),(1715,33551012250551835888664620),(1717,7464233777429770628539699872514124),(1719,999917878961823879),(1720,999917878961578119),(1723,1720563081526566943),(1724,3505273228957730586668),(1725,1387155418501308469),(1726,153937466613768),(1727,193520556818509),(1729,16712130662),(1731,9482747966750479745108),(1741,3320796782121629925382),(1742,188022327492639),(1745,18790645777),(1746,1720443784716410942),(1749,13208364209365334671369),(1750,9335083949870810767524),(1753,169328817643556),(1756,1657386790648389669),(1759,1860043277261791294),(1763,1783486482246746156),(1776,508942496047636500),(1779,1612350795918647383),(1780,563010433473847383),(1781,13245325257006199382081),(1783,34156176249234388490338350),(1786,4612194981816908169281),(1787,1531279404348096532),(1789,68727597703221),(1791,1720442134777831503),(1794,1531292599561445461),(1795,188023401308247),(1798,10920927390935567114248),(1799,13134536697925339521029),(1803,210014103412795),(1805,1657386790648668208),(1809,1585329197751713884),(1810,10920756244804012417032),(1812,1711436585126060123),(1817,1720443784716410974),(1818,1657386792661942317),(1821,13909408048608216727629),(1822,180326282944580),(1823,180333128179791),(1824,193522436022369),(1825,222105711403052),(1831,1612345298024652847),(1838,210015110160455),(1841,14020088513049668362285),(1847,8120508436),(1860,37480722248671019093499948),(1865,141304223629408),(1875,106113677393950),(1876,108209708004950944006864902),(1885,1720442135448633391),(1886,886453928234821574578258903046),(1887,309513120556767426532935393301),(1888,1000371018179327175831755169845),(1890,1157557610485874752),(1913,9335119980315754881183),(1922,1112516666678870180),(1933,77380439978843247753199800)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2693899 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x140a8c3791049 0x5c0a5804a82a7 0x1a1412780ab049a 0x110c1f4414b8f5e) (w 0x4ec35784e70e46 0x82422186dc82bb 0x13c427785a10e46 0xd5401e8cab061e)) (q (w 0x1a7c0a580551456 0x1f2c3d58793140a 0x93c00b80ab02ba 0x1ebc3428d7b049a) (w 0xefc06a8611046a 0x17bc3d287ad11be 0x1244323403d800a 0x119c04c414b8af6))) (q (q (w 0x123c25f81530076 0x354308814b007a 0x22243d786850d3e 0x1eb446f87a31156) (w 0xee1df80050bde 0xa2c02583bb06b9 0x93400b87ab0f26 0x1ebc342824f0156)) (q (w 0x28ac2788e88802f 0x1824126801700aa 0x283c24484910b86 0xec2be824704f6) (w 0x1e8c45587af0d0a 0x1eac3c987ad140a 0xee1df80050bde 0x1a1401d8db91b65)))) (q (q (q (w 0x17bc3d587930f5e 0x1b3a01dc005077e 0x6c515403d824e 0xa6c01e401b80b6) (w 0xec33587ad11be 0x17bc1df87ab0f26 0x2ce2025c57d000a 0x4ec1b886af0e06)) (q (w 0x13c42c641279676 0x94400d81270776 0x9ec24484910b86 0x1a140a9803d048e) (w 0x1eb446f8a050f5e 0x1e4c50783bf0cd6 0x1e8c45585e30f56 0x67a00dc0050bde))) (q (q (w 0x6c30488fb04f6 0x1e8c455804b0bc6 0xefc01d866b0f96 0x142f787ab0f26) (w 0x37ec002401b816a 0x6e00d88208077 0x6c025c08d0009 0xccc02a83548037)) (q (w 0x37fc2448016824f 0x35430882351512 0x38d40eb87a31156 0x49c3d587930aea) (w 0x17ac3d68a05077e 0x178c01e4017800a 0x15d40eb8e35002e 0x237c3d188ab077e))))) (q (q (q (q (w 0x17ac3d587930f5a 0x32c5364017800a 0x177c5a180e701e6 0x208201ec005016a) (w 0x6c002808d002e 0xafc11040179036 0x1200dca81056e 0x5e00b80d58b3a)) (q (w 0x49e0f98e251d75 0x52e19583b31415 0x11e002804719b5 0x20920a9c5e7103d) (w 0x3245b380a71a62 0x57621980051886 0xd3c1858c4d1049 0x28140a9815d0652))) (q (q (w 0x5c600285eb0f5a 0x10cc32d818b0fa5 0x5c41e1882502ef 0x1a441a08a5282e3) (w 0xb2402a805b103e 0x1cc405380e701c2 0x17ac3d7869f1a62 0x54c0ae8825000a)) (q (w 0x2baa0aec171102a 0x5c662681770616 0x3fa0aec15d002d 0xf8418286411de6) (w 0x3cc34887e30526 0x1545b387a511b6 0x1a7c05e80e700b6 0x3fe00285eb0f5e)))) (q (q (q (w 0x5de3358db904a9 0x22ac37082470d99 0x1e4c05e81770f46 0x5de3d786850f56) (w 0x128424d8d9b1671 0x2a1c145871302ee 0x47411380ff1692 0x1eb4502865b0fa6)) (q (w 0x16c02a844f16ce 0x1ebc34f80bd01ce 0x14a207fc0050bd6 0x11dc07f83b30772) (w 0x2f4073805500b6 0x1ebc34f8017102e 0x142f587a511b6 0x2340ae8815104a))) (q (q (w 0x205207fc819000a 0x164c40b415d82e2 0x1eb4502801702ba 0x3fc40c80050bd6) (w 0x5de1948c4282bb 0x1ebc0ae82030491 0x209400285eb01fe 0x2d415880f281ff)) (q (w 0xca4138415d800a 0x11cc22f87731886 0x54c2e182370192 0x22c463980e712da) (w 0x1a1434f80b50562 0x28143d2888d0f5e 0xfd400285eb0f5a 0x38430e86cc82f7)))))) (q (q (q (q (q (w 0x1a1434f824501ce 0x5ee219817a8317 0x1b4472e8cf511d1 0x258c38485970b2a) (w 0x305458d8bb703a6 0x1ebc38082a51d82 0x1eb450287a31156 0x1e94446860912c2)) (q (w 0x20620cdc0050bd6 0x2f440b417b82f6 0x1ebc0ae84030316 0x5c0bd87a31156) (w 0x223407f860912c2 0x3fe00285eb0f4a 0x2094348808f0391 0x177c073805500b6))) (q (q (w 0x17ac3d7869f016a 0x214495415d800a 0x7342fd83b30772 0x2163d188ab03ae) (w 0x23433a86ad1b55 0x1e4c3d189450536 0x3cc22785750f56 0x1ebc34f80e700aa)) (q (w 0x3cc09780050bd6 0x2140ae8817017a 0x17ac3d58793096a 0x3c2046c575000a) (w 0x32c067805b0e56 0x1a7c05a8c7301ce 0x142f587af0d0a 0x253c14282548197)))) (q (q (q (w 0x1a1409780b501e3 0x17ac3d587930f5e 0x39a0aec575000a 0x183c287834b0b3e) (w 0x75c20183b90b7e 0x22ac4a287af0d3e 0x15d400285eb0f46 0x2064046815d0196)) (q (w 0x1442046c0ff002e 0x3c2065c50f0b0a 0xd2c59340f1825e 0x3cc152819f03ae) (w 0x1a1434f824501ce 0x32bc3d189450f5e 0x1e94446860912c2 0xd52097c0050bd6))) (q (q (w 0x1c742cf8b1904e2 0x22ac71987ad140a 0x17ac3048e3b0f46 0x142ba84c90a8a) (w 0x3920aec0ab017a 0x2c9c199834b0d22 0x110414e819f03ae 0x2e4055819b02ba)) (q (w 0x1ebc34f812f017a 0x22ac7198caf128a 0x223430489610f46 0x2ae00285eb0f4a) (w 0x23405583ff0009 0x23607f8017096a 0x2ae19981590a29 0x23205cc57501e1))))) (q (q (q (q (w 0x140a8808d81aa 0x67c05486ac81e3 0x1d7c2fd86490bc6 0x2bd43d485c70b7e) (w 0x379c47888470172 0x12d407885751482 0x22243d78685002e 0x1e4c3d188ab128a)) (q (w 0x1404685eb0f56 0x3422580ac802f 0x152c11b87250132 0x258c3a08b25049e) (w 0x22343d786850d3e 0x281445588890f4a 0x1e8c4788c6d0f5a 0x30415880050bd6))) (q (q (w 0x1e9444687a312de 0x17ac3d78685048a 0x1514084400d800a 0x17ac3d2800d00ba) (w 0x31b4023400d800a 0x17ac3d68a050296 0x140068813000a 0x25bc593819e801b)) (q (w 0x22340028245195e 0x25143d786850f4a 0x142f5832f0f46 0x2cb41274047801a) (w 0x1ebc4a28685054a 0x11c00285eb0f46 0x1e8c00b800d096e 0x2d4002808d0bd6)))) (q (q (q (w 0x5e0e38368801b 0x12023c4510fa5 0x37400b405d8d8a 0x360068820802f) (w 0x31aa046ce6f0009 0x25bc55c8917164e 0x22240f18e070db2 0x14122832f128a)) (q (w 0x22343d78685016a 0x142f587a30f4a 0x166c1d986268133 0x1b5469c40a98b32) (w 0x8b439382d908f2 0x27a056c659022e 0x58c4d0409f8782 0x2b400d8b0f05e6))) (q (q (w 0x14c41148659134a 0x16ec2c381c0815b 0x2dac5bf83af08a6 0x14c432c80ad0fc6) (w 0x368c3e9805d0456 0x1eb446f87af0d3e 0x207c05a80050176 0x3440d8819104a)) (q (w 0x172056c0050be6 0x10cc23e804710ce 0x1ad4511405d8d3e 0x205c05e816b08a6) (w 0x209440f8e9300ba 0x164405684b51032 0x1e9446d87af001a 0xd4a056c0050be6))))))) (q (q (q (q (q (q (w 0xd9205cc0e51776 0x54405640bb86be 0x1e52056c0d5000a 0x1afc00240c1847e) (w 0x60c05640d5815a 0x3440a86630236 0x11a06ec04b0fc6 0x19340c140f1823a)) (q (w 0x1ebc34f866301e2 0x2052078c0050bde 0x206406e80f106e6 0x142f780ad001a) (w 0x127c06040dd81aa 0x1ebc34f87a301a2 0x21ca060c0050bde 0x9140cf8c6b072e))) (q (q (w 0x22343d7868512de 0x17bc3d188ab0f4a 0x114c07a40f1800a 0x1a7c158804712c6) (w 0x121400285ef0f5e 0x198c05a80f1159a 0x30406a88150fc6 0x22ac056800d0b22)) (q (w 0x37400285ef0f46 0x18404f40478096 0xb3204fc7ad11be 0x1dfc5b040ad8a6e) (w 0x139445e8b930692 0x1ac42458ba68183 0x1334060813b0d66 0xab414d86911572)))) (q (q (q (w 0x2e84079805500b6 0x2d42ef8ca11686 0x1ebc342800d0b22 0x1eb446f87a3128a) (w 0x206c00280470bd6 0xf415686e680ab 0x15a43d7869f1686 0x35fc24987a31156)) (q (w 0x17ac3d688df092a 0x15440d8047000a 0x76c1c48426807b 0x205c05e816b08a6) (w 0x142f587af00ba 0x2064412800d1d8a 0x11f4139403d807a 0xec01e40558866))) (q (q (w 0x160416a8c6a8077 0x1a144b7818a80bb 0x17ac3d2888d0f5e 0x206a05ec00500ba) (w 0x1e84600403b8076 0x128c21f8e290a86 0x31ac43987110afe 0x1824002819f0d9e)) (q (w 0x171c45840c1896a 0x3042c08c6b1c9e 0x144b782450cc6 0x22343d78685017a) (w 0x1e8c45589450f4a 0x2d411480050bd6 0xf4023800d0076 0x205a006c04b102a))))) (q (q (q (q (w 0x31b404c80051152 0x135c4124005800a 0x11c002800c8077 0x1b7a002c0b5011a) (w 0x32845a1848b1546 0x3840198ba0801b 0xce2f987af0d3e 0x27da01ec0eb0e39)) (q (w 0x153c5d24047990a 0x22ac211404b86de 0x2363d68a050f46 0x266006874d0a49) (w 0x69c05ac0050d31 0x284306863116a6 0x142f384e9080e 0x39400c80168143))) (q (q (w 0x1943b28e6f065e 0x1eb450287af0d3e 0xee42ab40178be6 0x2b9400440199586) (w 0xdfc660813107b2 0x14b406d81470b6a 0x9bc0a285e709d2 0x7411640bd800a)) (q (w 0xe4200ec3d501ea 0x102413540c18cb2 0x1af206ac0050c7e 0x14109816100ce) (w 0x3bc07e80b880cf 0xd7439286a30896 0x1d8c1658ca11686 0x28143d7869f04b6)))) (q (q (q (w 0x23c40a87ad11be 0x28143a780670012 0x1e8c3d687d3128a 0x207c40d85eb013e) (w 0x354149898b0662 0x1774271830b0646 0x327c0a785cf0baa 0x8442ac85370142)) (q (w 0x141f58145001e 0x7d400689be80cf 0x20841df84c10502 0x1eb446f87af0e02) (w 0xee421f803c811f 0x2b141a78b531c7a 0x54c02d8329067a 0x3244268ba10852))) (q (q (w 0xc2c18e80e10012 0x313405380c3043e 0x34c4398847d0866 0x3c1f5808f1036) (w 0x22ac4a287af0d3e 0x17ac3d68a050f46 0x10c201ec0051042 0x32403a84850fda)) (q (w 0x45c03b851b0d4e 0x1f8c3e98b670012 0x36b404f80a7018a 0xcdc1bd826d0f96) (w 0x262c137881b0042 0x281401e881502e2 0x19c41085eb0f5a 0x140a2882507d6)))))) (q (q (q (q (q (w 0x390c3b140678076 0x237c0068ca70e9a 0x1ebc38081750f5a 0x1f4a03ac0670be6) (w 0x69c2c485b9079a 0x27dc04f83a50292 0x244c32085cd0baa 0x85c4c58c0915c2)) (q (w 0x142ac83eb0cb2 0x1dc03a881480ef 0x1a4203ac8250be6 0x358c40588210f96) (w 0x39bc18f86b30122 0x3c2768b35001a 0x1ebc363869f00ca 0x142f987ad11be))) (q (q (w 0x19e033882500ea 0x209403382111035 0xf601e881480eb 0xf440d81711041) (w 0x17cc03387ad140a 0xf601d8075104a 0x1572033c0050181 0x179403ac0050a76)) (q (w 0x3140dc4077886a 0xf403b88228123 0x9e0138d30813f 0x26205cc0cf0fb5) (w 0x1c140be8b431942 0x22ac36186ff0ec2 0x1a6c34e869f128a 0xf441140998d2a)))) (q (q (q (w 0x324023867c807b 0x264073831f014e 0x1940c788611062 0x10d428083eb0bca) (w 0x9c40d40478002 0x27c412803d008e 0xf40fd8c4a804f 0x9e0028825004e)) (q (w 0x51432b85370265 0x18445f84047800a 0x1cac36687db1c86 0x1a7c653817501ce) (w 0x13745d387610e02 0x1942478bcf026e 0x14ec32880fa813f 0x13ea060c0050a72))) (q (q (w 0x1451f8b4504be 0x206c0e2881e819f 0x9c40c80010182 0x306412803d019e) (w 0x35600282b91811 0x1f4c1d782250b79 0x207c0328063184e 0x14d406a881b091e)) (q (w 0x33c00085590ca2 0x9c40c80c1026a 0x9e412803d019e 0x41c0cc811d00d5) (w 0x198c32683a90326 0x51405085370452 0x2ea01ec00504de 0x1412035c4ad094e))))) (q (q (q (q (w 0x186c29680db0d02 0x2ee0028145004e 0xdec0c8820f1245 0x1464b8d711ade) (w 0x2ce059835c8183 0x30e11e80c304d1 0x29c2148b65153d 0x1846558ba10192)) (q (w 0x1404840cf8866 0x1a9c13787d48123 0x6fc0b2819506c2 0x15bc1f88aeb0346) (w 0x16d41bf80210616 0x13a429680db0176 0x16440a280270c36 0x140614021800a))) (q (q (w 0x6dc1b68bd68177 0x11ac68b8b430fbe 0x3da061c6091766 0x35621989570ffa) (w 0x30a06dc54b05b5 0x22ac46f846b13ca 0x1e943d187ad111a 0x206c01384ed0bde)) (q (w 0x11cc48685528187 0x3765db89630e82 0x207c40a860b162a 0x13b441080a1007a) (w 0x1ebc38088190c36 0x9c2f787a31156 0x12ac08c84da807b 0x348c4b187e308a6)))) (q (q (q (w 0x20542fa8665162a 0x17bc3d787010c36 0x2a2424280c08143 0x2f405d881f0012) (w 0xf42c880a104de 0xfac30481450c36 0x22ac40c84330122 0x9c06185ef0f46)) (q (w 0x2de406e403d800a 0x1c0430d89fb162a 0x17bc3d188ab0f5e 0x10c00440bd8c12) (w 0x10e0cc81930752 0x205413782290176 0x13b42c88537017a 0x3060028145004e))) (q (q (w 0x2edc4b1845f0f15 0x186c4fd8b1503ea 0x223406d87af0e02 0x2bd206ec5ef0f4a) (w 0x1b7c59387a9015e 0x381c1978da50aea 0x36c06e8021103e 0x2234060882111e2)) (q (w 0x22ac4a288890f4a 0x17bc3d68a050f46 0x154a010c03d004e 0x2edc4b1874108e6) (w 0x27ec58a81f703e2 0x23fc07b403d8c36 0x39bc3e980a7019e 0x2054331864d023a)))))))) (q (q (q (q (q (q (q (w 0x9c2768591007a 0x1ebc34f87011032 0xf62f887ad140a 0x153422f8b6f033d) (w 0x2a241ff84c90e3a 0x36c3048da50aea 0x54c50680d4815f 0x28409382e3015e)) (q (w 0x2234455803d1042 0x1e943d1869f0d8e 0x1942f8808d0f5e 0x9c40c86090866) (w 0xf601080c3096a 0x3345ab813d17ed 0x7e47378b35180a 0x1ebc363869f1956))) (q (q (w 0x1942f787a5111a 0x743e940a1800a 0x101c0358ae30142 0x20543318017103e) (w 0xfd42768609017a 0x1a7c0328d7d0fc6 0x164401385ef0f5e 0x1a7c5cc4017800a)) (q (w 0x36c3d68a050296 0x17bc3d787a5111a 0x2dbc0db819e803b 0x125c22f887300d7) (w 0x1b1c3048127003a 0x1e8c45587a5111a 0x48c34f80651afa 0x1c0406180171042)))) (q (q (q (w 0x8401e85ef0f5e 0x1ec3924017804e 0x14dc1148042803b 0x8600281450176) (w 0x2aba01ec49511a5 0x48a021c20102aa 0x1ee101817f0df6 0x14c26e80b30671)) (q (w 0x123c0c686e3021e 0x1824197806508d6 0x5e00b882280a7 0x3444f388ab05ad) (w 0x43c50081130eaa 0x1824247818d0dc6 0x1faa050c46b065e 0x39c06480a71166))) (q (q (w 0xf404c87e3063e 0x207c40d8065162a 0x17941f580010c36 0x182400b843500ee) (w 0x2c5439b403d804e 0x2406b881f1042 0x2bf410680f71932 0x4013861b007a)) (q (w 0x10d404880770bca 0x16bc083403d802e 0x140c18e82c51982 0xdec30285cf1e0a) (w 0x51429d853900ea 0x5c00080270c36 0xf440c4091800a 0x17945048814807b))))) (q (q (q (q (w 0x206401e8017086a 0xbec15a8360815f 0x14ec301860506f6 0x83c1b040b3800a) (w 0x2cc1fc82b51246 0x2ec41483a90012 0x51403b853b0a72 0x176a03bc005002e)) (q (w 0x208440a81fb031e 0x5c1f584350bca 0x1401e8077015e 0x40440d403d9032) (w 0x9c0488439103e 0xb8c00b8001007a 0x2fc40948e4280ef 0x1b7c1ae8c51009e))) (q (q (w 0x1b8c08788850b02 0x1942478de9031a 0x1f4a048c609065e 0x197408681190086) (w 0x2adc3f180911036 0x207c197806507ea 0xf401384ed0002 0x2082021c01700ee)) (q (w 0x1dc40f804300f6 0x401383f509da 0x82021c03d002e 0x440f802700a6) (w 0xf400b881503f6 0xf40e280050086 0x8600b8001103e 0x1f8c0ee8b9f1615)))) (q (q (q (w 0x1ddc2e9849f0466 0x172c33088210c02 0x7ec010881b0872 0xf4021881f102a) (w 0x5e00280170002 0x236c46f80a50a46 0x1ebc3d287ad0d3e 0x8600b88170bde)) (q (w 0x236c4468a550719 0xcdc6884027800a 0x140a01ec00504da 0x208a021c5050a56) (w 0x1a4c13640218042 0x2dc0328d4280a7 0x4cc29d850908a6 0x28ec2ac865104ba))) (q (q (w 0x14d400b8817104a 0x3c6a03bc0050042 0x7ec1fb865f0bca 0x8ac3e9407b800a) (w 0x26c416283c1020e 0x14ec304803d0526 0x186c5698001028a 0x8429a807b102e)) (q (w 0xf60028017096a 0x186c56980b70099 0x205c0108001103e 0x208403b803d002e) (w 0x560648014807b 0x136002801700a5 0x10c33980a70685 0x14e402640438eae)))))) (q (q (q (q (q (w 0x13600281450a76 0xcb418980b10709 0x223446d8a310cf2 0xefc23184c30eae) (w 0x1de27e881880a7 0x14244f2830b1911 0x205c01e86330a46 0x5141d085ff009a)) (q (w 0x8429c853b002e 0x10c4f2407b800a 0xa4c03d882515a6 0x51429d8539009a) (w 0x5c40b803d0042 0x14c6b54043800a 0x1d6c19981f30f26 0x30cc18684910912))) (q (q (w 0x75411c89e51462 0xefc0328523016e 0x5c40b84ed1a76 0x440f803d0086) (w 0x1413240218042 0x10e00281fa807b 0x9aa029c0050575 0x14136407b800a)) (q (w 0x296002825e8123 0x4e2057c0050189 0x1411d40b1800a 0x2ee002898a8167) (w 0xcda05ec0050661 0x141a840c1800a 0x31600281968187 0xd9a067c00506b5)))) (q (q (q (w 0x141b540d5800a 0x36e002837481af 0x61206ec0050581 0x141ca40e5800a) (w 0x3be00283d681d7 0xfba078c00507b1 0x145fe40f3800a 0x3de002830881eb)) (q (w 0x88a07dc00506b1 0x1412140fd800a 0x1b6002806c81ff 0x77203ec00500f9) (w 0x141cf4101800a 0x426002855a820f 0x14ea087c0050b69 0x140a2411b800a))) (q (q (w 0x49e002826e8247 0x50a094c0050779 0x1409f412f800a 0x22e002808a8263) (w 0x782008c0050021 0x141e54133800a 0x76c1e48108800b 0x48c32b8047015a)) (q (w 0x2f9401340478a6e 0x9a056c609111a 0x223422d847f0526 0x4260938106804f) (w 0x1d62f2843700e9 0x1840fe808d122d 0x2b209ac7af0e02 0x14dc023882508e2))))) (q (q (q (q (w 0x205c2f787a50246 0x208457e8823002e 0x205a023c0211036 0x208c023801714a2) (w 0x8440d882115fa 0x18bc1b78628808f 0x41c1e287e2815b 0x208c66188150086)) (q (w 0x16c440c85a5104a 0x208400b8817008e 0x15da023c0211036 0xa4c06041378236) (w 0x306446847f0d0e 0x4e61d9857b1991 0x6ca09dc3b31c35 0xe6a09ec6c30c32))) (q (q (w 0x22ac2ba86ef0072 0x69c0a08b148073 0x2cc034819502c6 0xb41bf807b064a) (w 0x13a4296810f0a06 0xa4c3e98039103e 0x7bc10381ff03ea 0x48c58982d11a46)) (q (w 0x17c43d787010f46 0x107a016c017008e 0x38cc71d8ad90566 0x1e8c45586091b4a) (w 0xccc28740398aea 0x36c22984771286 0x209405d803d0bb2 0x207c2ba80b70072)))) (q (q (q (w 0xb440a8127000a 0x236c09180211036 0x17c43d189450f4a 0x5c40b80470b22) (w 0x141c71f86de805b 0x390c06584e30d0e 0x38ec26489ff0a86 0x18246d2860b1c66)) (q (w 0x25143d2888d0246 0x15d470b87ad140a 0x17c43d188ab008e 0x189201cc017102e) (w 0x11741a680a91c6a 0xf843b483fd08de 0xcc5d0805b0d22 0xe404280b701c2))) (q (q (w 0x1a7c27685751c2e 0x22ac3d288db0f5e 0x17c43d587930f46 0xb400b8817008e) (w 0x206c03a8823082a 0x2d409640338042 0xcec1a780a3075e 0x19fc2b9851d0652)) (q (w 0x1f4c01181190106 0xc2c01485d7064a 0x140c087854306fe 0x207c0a984e90a5a) (w 0x1eb450281230066 0x11c2f887ab0f26 0x208c01687e3002e 0xa6010881b00ea))))))) (q (q (q (q (q (q (w 0x23409d80510a29 0x3042ba871d1cba 0x209440f8e330fb2 0x205409380f3000a) (w 0x1e4c01687e30052 0x236c44689451156 0x17c43d287a30f56 0x164409180751046)) (q (w 0x206c00b8817008e 0x2944002c4150042 0xb72014c017102e 0x205410182d1002a) (w 0xa4411843701de 0x19402380211036 0x183c0134015800a 0x4940da89170c4a))) (q (q (w 0x33245a08ac30772 0x13b41018e170272 0x142c2f485410aea 0x1eac3c987a50b22) (w 0x251402388ab02fa 0x1ebc36380650f46 0x1400b88170bde 0x291c7798640804f)) (q (w 0x2ec32d80b708ee 0x206c08c8017102e 0x9fc23f40298042 0x1534046871d033e) (w 0x369471987d90992 0x9c40a8029104a 0x4f4055817d0fa6 0x236c44689451156)))) (q (q (q (w 0x1e943d187ab0d8e 0x10542f485ef0f5e 0x19400b88170042 0x15d400a87e3000a) (w 0x646644015808e 0x1a6c36887930f06 0x39c0ab81b1052e 0x2dc5268de1178a)) (q (w 0x66101857500ca 0x186c05b8b151bc1 0x208c07788150032 0x1402384ed002a) (w 0x8440d8017102e 0x45288822802b 0x205c0028015103e 0xa4c1d14005802e))) (q (q (w 0x208c40b8819009a 0x5600b80050b4a 0x1dc02380950fc5 0x440f88171032) (w 0x5c00285a51046 0x55c3178d788033 0x1143e382a90532 0x9e304889905da)) (q (w 0x3e431080ad0995 0x9c16782cb1522 0x18243bb8abd092e 0x1dc02380650406) (w 0x16944118001103e 0x205c0028819002a 0x81447c4027802e 0x198402181010fa6))))) (q (q (q (q (w 0x5400c8027102a 0x16944118001103e 0x11c40d80051032 0x26a002c0170042) (w 0x390a00ac087079a 0x82c48182cf0a3e 0x2edc7318bb304c2 0x1ebc3808609113a)) (q (w 0x1e8c45587a5111a 0x5e2f787ad11be 0x13cc27a83150161 0x15543a68b790b7e) (w 0x1c0448182eb068a 0x22ac3d2887d0f5e 0x1eb446f8ca10f46 0x663c086b30bde))) (q (q (w 0x2cc30a828f0521 0x54c30680bd034e 0x6ac27184e5103e 0x390c3a681a90e52) (w 0x3400c82c7059e 0x21f446f8017104a 0x20842f787a50f5a 0x141f580c5103a)) (q (w 0x205440c88171046 0x2e469140179036 0x2e8c38081751cde 0x662f787af00ca) (w 0x5c2c8808f0bd5 0x5e40a881b1046 0x1ebc34f82771039 0x1eb446f87a511b6)))) (q (q (q (w 0x5c40d80050bde 0x196400840179046 0xb62010c0bb0452 0x9e03380210262) (w 0x352014c12f0121 0xb1c229864b0c0e 0x22ac46f802116fe 0x1e8c3d688211756)) (q (w 0x1f8c24a85eb0f96 0xa2016c2e3104a 0x3af2014c009015e 0x184c40f81d70aea) (w 0x1e8c4a2881d0062 0x2bc0674031800a 0x3435c80310012 0x12146ac88df08a6))) (q (q (w 0x17ac28d83bf0f5a 0x2ec01380f11042 0x49c1f5802d104a 0x304a006c817002e) (w 0x22013c7e3092a 0x207c16c861300e6 0x45c078805905fe 0xebc1db89451156)) (q (w 0x122414982b3053e 0x212c5e687d3090a 0x304c4b18d590f46 0x11ac40e85eb1aca) (w 0x1409383eb004e 0x2600b800d102e 0x206a006c0f10051 0x206c00280c50012)))))) (q (q (q (q (q (w 0x1584489803c8013 0x196401082d90262 0x1f8a010c0bb024e 0x39440e40279186) (w 0xa64128005024e 0x9c01480210acd 0x206c00b800907ea 0x5e00280c48013)) (q (w 0x8618c89d11c1d 0x206400480171035 0xacc14f86d08013 0x260048822802f) (w 0x9e4a2861905d1 0x1db43ab8b4305d1 0x236c1db89450c32 0x19a453287350e76))) (q (q (w 0x217c4328029816e 0x16440008d87163a 0x1440e402d800a 0x1dac60880f48063) (w 0x13c4b687bb11d6 0x1224275835d0d62 0x1f1c30540338922 0xc44272806d0066)) (q (w 0xe64ef896c8067 0x205c5c78033162e 0x46c000803117ce 0x2054019c60915a6) (w 0x179414685ff005a 0x2064004840b0236 0x1161df8562805b 0x144218b1d02f1)))) (q (q (q (w 0x9441840338066 0xcc416882f106a 0x46c0008b2915a6 0xb43338819000a) (w 0x11c401c402d8012 0x102c14688390556 0x24422884f0236 0x189c1434033800a)) (q (w 0xcb4165845b08da 0x20e429080570622 0x199c2a28df51652 0x2144412803310a6) (w 0xb442788451056 0x14004811b0002 0xc9c06c89ec805b 0x29ac31a800c8067))) (q (q (w 0x3608d8b291932 0x44108045103d 0x121408d85e50b52 0xc40048819001a) (w 0xc34334400d805a 0x1e4c70b85990c4a 0x1d543ad88db1156 0x130c0fa81ff0eae)) (q (w 0x15d41df84651866 0x20b441d885910b6 0x17942d4861b0002 0xa201cc0050236) (w 0xa6430883f0622 0xe401483bf02cd 0x186c08d85e50b52 0xb400680011032))))) (q (q (q (q (w 0x18b2006c81b0012 0x2082014ca6b0906 0x310a016c5e50c6e 0xc9c4f680d90312) (w 0x31c401580fb0616 0x10d41f585e50cfa 0xe60028029090a 0x237c06c81770025)) (q (w 0x388c25987eb01f6 0xe422984830892 0x121421a83eb0bca 0x151460c40138052) (w 0x21644dd88648073 0x401484850026 0x14004800d005a 0x210c58e8a368027))) (q (q (w 0x22ac0e74029800a 0x1d546198017128a 0x12241ae8e410c2e 0x15d4118807108ae) (w 0xa40638609077e 0x40098ad3077e 0x14004800d005a 0x7c01980fa8027)) (q (w 0x19f4638802b14d6 0x142f283eb086a 0x1394012845301da 0x4c4278851104a) (w 0x240068001005a 0x49401e4013800a 0x1194243837d0bb2 0x216c430883f016e)))) (q (q (q (w 0x2ec08d800110a6 0xc0200bc0050caa 0x181c090854300fe 0x46c06b819d0c82) (w 0x45200fc6550176 0x2bac7118c1d039e 0x1e3c3e385470a92 0x21fc38b87570eea)) (q (w 0x139440b831101fe 0x15d400f84530062 0xefc05d82e30236 0x5c40d8001103e) (w 0x179431b80131896 0x206400680090236 0x9a004c005018a 0x1a5434d845d08de))) (q (q (w 0x2440d400d9562 0x429e807c8013 0x208a009c0050bca 0x2200bc00909ee) (w 0x20ca00fc01717ba 0x96304801f17ce 0x9e004848f002e 0x235c3bc85c116b1)) (q (w 0x8ac39e85731aaa 0xbd40d083af0fa6 0x360c40e84e5065e 0x123c20588250b52) (w 0x208400280090236 0x2e2c40a4027804e 0x2382013c0270012 0x123c0fb82a709aa))))))))) (q (q (q (q (q (q (q (w 0x44414b8dc68053 0x7c4482402b93ba 0x116414b8ab90d9a 0xac247846909aa) (w 0x22015c029091e 0x3c41a402d813e 0x9c004802d1066 0x21045f78826801f)) (q (w 0x2401384fd001e 0x242478024801f 0x390c015400f801e 0xa404c872b1592) (w 0x207c0328bcf09ba 0x9c0048001091e 0x359a007c815001e 0x25ac089827f0566))) (q (q (w 0x61c61b8895167a 0x96304848f08d6 0x34413f82b303b1 0x944a9896b167a) (w 0x182400f885d08d6 0x3c171848f002e 0x4a200fc0050012 0x209402180eb080a)) (q (w 0x18dc1c3840b0ba6 0x5645d740259042 0x37c3278b4315aa 0x1a5438a87551472) (w 0xedc3e98dbf0036 0x12346138063058e 0x2ec07e832f0602 0x1942478825103e)))) (q (q (q (w 0xc432f80430002 0x105405f80251042 0x6e004800f003e 0x139450081730141) (w 0x123c31b8d83103a 0x207a012c821000a 0x9403280010142 0x24007801f0036)) (q (w 0x240a68016801f 0xe40184017801e 0x2424780170c12 0xc7a004c81b001e) (w 0x102c302400f819a 0xb8400840178236 0x30c607401180a6 0x22a00dc00507d6))) (q (q (w 0x6bc00fc817148a 0x246918293104a 0x236c3d7869f0e02 0xc42f687a510fa) (w 0x12ac02a4025800a 0x22a013c8170fc6 0x9441280270622 0x236c3d7869f0012)) (q (w 0xc42f687a510fa 0x209200cc019004b 0x9400c8a51004e 0x117c09a40198012) (w 0x74c5db820b08e6 0x186c58a89fb12c6 0x1e8c45587af0e02 0x17b43d2888d1cc6))))) (q (q (q (q (w 0x64012c0310c12 0x74c5db8752804f 0x1940468b1512c6 0x22ac3d787010c36) (w 0x1e944468e630f46 0x9c01886090bda 0x2ec0d740198032 0x2440b8815104a)) (q (w 0xc2e98424804f 0x15c44d681330a62 0x4140738573014e 0x1f4c65880610192) (w 0x193408e8ea70022 0x1a7c25a83eb0866 0x22ac3d2888d0f5e 0x182430d85ed0f46))) (q (q (w 0x49c00481090cc6 0x205440b80050452 0x300c5194003804e 0x27e4206830b098a) (w 0x39bc5d180a70192 0x28141f584330c9a 0x205c03285ed0f5a 0x2400188150cc6)) (q (w 0x223c5d040038032 0x209407b80b7023a 0xf1a013c815024e 0x2f2c0858a1908ba) (w 0xc440328b5d06ae 0x6400484b5004e 0x1eb450287a511b6 0x204400180310bda)))) (q (q (q (w 0xc01885ed0f4a 0x95a001c8211032 0x237407d8c7108ea 0xfac255861311c6) (w 0x86400a40198866 0x47c45d804100f2 0x2f453d838101f6 0x34c423e864d16b6)) (q (w 0xfac0d78731189a 0x10cc0028657000e 0x39c1d3800c800f 0xe2c10083c6801b) (w 0x11bc1a98b5d05ce 0x186437f829308ba 0x1a6c34e81691562 0x2dc34180650622))) (q (q (w 0x209409b8822804f 0xb4401340298012 0x2425a87ef1082 0x291400640278062) (w 0x207c40b80b700ca 0xc400380270002 0xb8c01488250cae 0x2ac2003c0050012)) (q (w 0x2dc2298065148a 0x208c21b8273102e 0xa400384ab00aa 0x1e0028009104a) (w 0x2054006c0ef1045 0x20640048003000e 0x9e0018822800f 0x11c4242801b102d)))))) (q (q (q (q (q (w 0xb4458a897d17e2 0x3bc21b87e3102a 0x186c00480270bca 0x205a00dc0070c12) (w 0x188c229847114d6 0x1f4c55786f9111a 0x87408c8815162a 0x3bc21b865d002e)) (q (w 0x2400d84ab1046 0x1c304861b0006 0x7a2001c8211032 0x284401d40078a7a) (w 0x1e8c45584150fc6 0x6e40a80030bde 0x2054001802509ed 0xa013c127004b))) (q (q (w 0x1745d4402989ee 0x78c43887e3093e 0x223443e84e50096 0x106c30488ab0f4a) (w 0xc42f787a31112 0x14c45e4402b8006 0xac3f1881f1aee 0x17bc3d188ab1112)) (q (w 0x440018a390c36 0x6c11480090cc6 0x2b340054011800a 0x127c6bb8bad16c6) (w 0x1714438400b8006 0x92005cd9d0016 0x13dc0048011020e 0x464118003004e)))) (q (q (q (w 0x201c3a6800f0ced 0x5d434f8c05166a 0xc2f687af0e02 0x2c3f1400f8022) (w 0x22243d28a390056 0xc42f687a31156 0x1a7c00e400b8006 0x1942c1808d0f5e)) (q (w 0x17b43d2887d111a 0x1aa00dc0030062 0x125c22f8adb159a 0x223400581030036) (w 0x17b43d188ab0f4a 0x3c01480030c12 0x202005c8230022 0x35e4323838f0732))) (q (q (w 0x188c22f847306ba 0x1bf4455888d0d16 0x80455786f70df2 0x1b44155860900be) (w 0x33d40448724801f 0x127424b854f0df6 0x2fc416f897705d6 0xaac01886090006)) (q (w 0x6e08d802e8023 0x7647683ed102d 0x10e408d80311472 0x2c32e840b002e) (w 0x34f2012c0090006 0x271c46d87cd1c0a 0x2c8c20c85510e86 0x205c19784f907ba))))) (q (q (q (q (w 0x1824001803111da 0x314433d8ea8804f 0x1c941ae80d30d6e 0x2c8c476801d065e) (w 0x127424b881707ba 0x46c00b8439004e 0x6c304865d0816 0xc400480030016)) (q (w 0x240128109102a 0x8c00a811e802f 0xc9c22a84ad0756 0x104c2af85ad0a7e) (w 0x138426c88a5081a 0x131c06e87a1014a 0x2d1423e86f5007e 0x5600284390cba))) (q (q (w 0x4416782cb001d 0x1f8c08681190fa6 0xe0c032832f156e 0x544128609103e) (w 0x197400080030062 0xb8c00b80090016 0x2c8c04e8ebe801f 0xf741f68d3f113e)) (q (w 0x182440b881f148a 0x1054018800f017e 0x5c00580010006 0x1243f1400f800a) (w 0x10c19781071472 0xc0328815103e 0x5c004800b0002 0xfa001c821001e)))) (q (q (q (w 0x7d45e8400b814a 0x27bc70b80cb010a 0x1ebc380857509ca 0x1e4c4a287a510fa) (w 0x17b43d188ab0f56 0x3e0018009096a 0x29c07d81bd01c1 0x2469883eb0866)) (q (w 0x2094007881f003e 0x1e9434f88db10fa 0x1401885ed0f5e 0x24c04b80e2801f) (w 0x37bc1f3860f0e46 0xc27287211656 0x463d7869f0f4a 0x33a400c8035102d))) (q (q (w 0x7341658011103e 0x4e45398e0d13d6 0x28143c98bbf00ca 0x1eac3f187010d8e) (w 0x17b458987af0f5a 0x12d40078203103a 0x208c00280030012 0xc379881c801f)) (q (w 0x208c0078011800a 0x20940038136801f 0x179400080030b22 0x1e0028009086e) (w 0x15d427282410195 0x207c4a2876b0f26 0xb2c3da87bb0f7a 0xaac16f8b25059e))))))) (q (q (q (q (w 0x400180310a8a 0x5600780070c12 0x54018812b103d 0x3c00380010006) (w 0x10cc01f40079032 0x196c05d8819102e 0x3e0028815104a 0x16c21085c501e9)) (q (w 0x2dc5d08a451bee 0x1e9446d887d001e 0x1c01888230bda 0x209200ac0050012) (w 0x2440c8015026e 0x8401b8940802b 0xd5c1dc80b71bee 0x29140328b5d0d12))) (q (q (w 0x236c43e8a05001e 0x1ebc3d287ad0d3e 0xc400180150bda 0x3e0028009000e) (w 0x5b42f2853d0bf9 0x208c45b80130002 0x164425a800f104a 0x1c00180151032)) (q (w 0x3e00880050012 0x3c00680071029 0x13dc003c8190012 0x46c411400d8022) (w 0x2d14411400f801a 0x34004800f0023 0x4e0068822801f 0x10bc6fa806f0395)))) (q (q (q (w 0x458a881f120e 0xc00788250026 0x2a007c031000e 0x9f421c86e50ca6) (w 0x1400480030b22 0x24171800d0022 0xdbc265400b801e 0x13fc21788c10af2)) (q (w 0x15d42728deb050e 0x15143048001103e 0x80c00588250062 0x208c00780070006) (w 0x57c40b400b801a 0x2d12005c00b000e 0x209441188170236 0x34003800909fa))) (q (q (w 0x240c08814801f 0x2c00780070006 0x2540ad40118026 0x205c40e881f0cc2) (w 0x408d8011102a 0x2425a800f0026 0x1400580070006 0x3a40b784fe801f)) (q (w 0x40218661103e 0x3c4118815103a 0xc00484b50016 0x2800d000e) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h12 h14 h16 h27 h28 h36 h44 h52 h58 h59 h63 h64 h91 h122
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3985 u27 27) u91 91)
  have u81 := (R (R Z3986 u27 27) u91 91)
  have u33 := (R (R Z4051 u27 27) u91 91)
  have u97 := (R (R Z4052 u27 27) u91 91)
  have u53 := (R (R Z4059 u27 27) u91 91)
  have u117 := (R (R Z4060 u27 27) u91 91)
  have good : Claims4 f s2693899 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4030,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z1199,(R (R Z2143 u44 44) u58 58),(R Z3101 u122 122)⟩,⟨(R Z378 u16 16),(R u21 Z1458 21),Z2372,Z3335⟩,⟨(R (R u14 Z697 14) u16 16),Z1654,(R Z2588 u122 122),Z3619⟩,⟨Z1016,(R u101 Z1938 101),(R u63 Z2824 63),Z3816⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4061 u27 27) u91 91),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1222,Z2198,(R (R Z3180 u58 58) u64 64)⟩,⟨(R u65 Z446 65),Z1511,(R u63 Z2402 63),Z3446⟩,⟨(R (R Z825 u76 76) u78 78),Z1757,Z2643,Z3661⟩,⟨(R u85 Z1060 85),(R u101 Z1987 101),(R (R Z2885 u52 52) u64 64),Z3854⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4121,(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R Z1282 u81 81) u91 91),(R u37 Z2278 37),(R Z3210 u122 122)⟩,⟨(R u14 Z478 14),Z1544,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3510⟩,⟨Z922,Z1811,(R Z2698 u100 100),Z3716⟩,⟨(R u85 Z1107 85),(R u36 Z2029 36),(R u57 Z2924 57),Z3879⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),Z4150,(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,Z1328,Z2340,Z3309⟩,⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R (R Z1605 u91 91) u127 127),Z2487,Z3563⟩,⟨Z968,(R u101 Z1891 101),Z2794,Z3764⟩,⟨(R u85 Z1159 85),(R u57 Z2074 57),(R (R u121 Z2945 121) u122 122),Z3964⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4039,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z1203,Z2161,(R u63 (R u57 Z3106 57) 63)⟩,⟨Z403,(R u85 Z1482 85),(R u63 Z2385 63),Z3372⟩,⟨(R Z748 u16 16),Z1658,(R Z2593 u122 122),Z3639⟩,⟨Z1023,Z1958,Z2842,Z3823⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4069,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1226,Z2218,(R (R Z3184 u58 58) u64 64)⟩,⟨(R u14 (R u12 Z460 12) 14),Z1515,Z2413,Z3456⟩,⟨Z895,Z1765,Z2674,Z3668⟩,⟨Z1076,(R u101 Z1998 101),Z2889,Z3861⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4126,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1305,(R u101 Z2304 101),(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨Z512,Z1556,Z2469,Z3517⟩,⟨Z927,(R u36 Z1822 36),Z2766,Z3722⟩,⟨(R u85 Z1111 85),Z2045,(R u57 Z2928 57),Z3883⟩⟩,⟨⟨⟨Z179,Z4163,Z179,Z179⟩,(R Z1338 u122 122),(R u14 Z2344 14),Z3317⟩,⟨(R u14 Z621 14),(R (R Z1628 u28 28) u64 64),(R u121 Z2516 121),Z3569⟩,⟨(R (R Z983 u81 81) u91 91),(R u37 Z1906 37),Z2798,Z3776⟩,⟨(R u85 Z1170 85),(R Z2086 u33 33),Z3052,Z3971⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4046,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1214,(R Z2168 u122 122),(R u63 (R u57 Z3118 57) 63)⟩,⟨(R u1 Z408 1),Z1496,(R u63 Z2390 63),Z3427⟩,⟨Z772,(R u36 Z1726 36),(R (R Z2616 u52 52) u59 59),Z3645⟩,⟨Z1036,(R u37 Z1969 37),Z2859,Z3828⟩⟩,⟨⟨⟨Z88,Z4075,Z88,Z88⟩,Z1230,Z2222,Z3198⟩,⟨(R u14 Z466 14),(R u14 Z1519 14),Z2426,Z3491⟩,⟨Z899,(R u36 Z1774 36),Z2680,Z3689⟩,⟨(R u21 Z1081 21),(R u36 Z2016 36),Z2901,Z3866⟩⟩,⟨⟨⟨Z141,Z4134,Z141,Z141⟩,(R (R Z1312 u28 28) u58 58),Z2325,Z3301⟩,⟨(R u12 Z519 12),(R u63 Z1563 63),Z2475,Z3525⟩,⟨(R Z931 u81 81),(R (R u36 Z1840 36) u44 44),Z2771,Z3755⟩,⟨(R u21 Z1131 21),Z2052,(R u121 Z2937 121),Z3900⟩⟩,⟨⟨(R Z270 u5 5),Z1433,(R u14 Z2348 14),Z3321⟩,⟨Z660,(R (R (R Z1632 u16 16) u28 28) u64 64),Z2560,Z3610⟩,⟨Z989,(R u37 Z1911 37),(R Z2804 u117 117),Z3783⟩,⟨Z1187,(R u121 Z2102 121),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z4055 u27 27) u91 91),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1218,(R (R Z2191 u44 44) u59 59),(R (R Z3155 u117 117) u127 127)⟩,⟨(R u65 Z434 65),Z1504,Z2395,Z3434⟩,⟨Z812,Z1732,Z2636,Z3654⟩,⟨Z1041,(R u37 Z1974 37),(R (R Z2880 u52 52) u64 64),Z3832⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4115,(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R Z1256 u17 17) u27 27),Z2261,(R Z3205 u122 122)⟩,⟨(R u12 Z473 12),Z1533,(R (R Z2456 u44 44) u64 64),Z3505⟩,⟨(R Z904 u17 17),(R Z1791 u33 33),Z2688,Z3710⟩,⟨(R u85 Z1103 85),(R u36 Z2023 36),Z2909,Z3875⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4141,(R u12 Z155 12),(R u12 Z155 12)⟩,Z1316,(R u14 Z2333 14),Z3305⟩,⟨Z556,Z1582,Z2482,Z3547⟩,⟨Z946,(R u37 Z1873 37),Z2790,Z3760⟩,⟨(R u21 Z1144 21),(R Z2060 u100 100),(R u121 Z2941 121),Z3908⟩⟩,⟨⟨Z332,(R (R Z1443 u76 76) u91 91),Z2361,Z3327⟩,⟨(R u14 Z688 14),Z1646,(R (R Z2567 u52 52) u58 58),Z3615⟩,⟨(R Z1010 u28 28),(R u101 Z1933 101),Z2813,Z3789⟩,⟨Z1194,(R (R Z2138 u44 44) u58 58),Z3088,Z4024⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4031,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1200,Z2154,(R Z3102 u122 122)⟩,⟨Z400,(R u21 Z1461 21),(R Z2379 u78 78),Z3337⟩,⟨Z724,Z1655,(R Z2589 u122 122),Z3620⟩,⟨Z1017,(R u101 Z1939 101),(R Z2829 u53 53),Z3817⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4062 u27 27) u91 91),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1223,Z2201,(R (R Z3181 u58 58) u64 64)⟩,⟨(R u65 Z449 65),(R u14 Z1512 14),Z2404,Z3449⟩,⟨(R (R Z829 u76 76) u78 78),Z1758,Z2644,Z3663⟩,⟨(R u85 Z1062 85),(R u101 Z1995 101),Z2886,Z3858⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4122,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1288,(R u37 Z2281 37),(R u63 Z3226 63)⟩,⟨Z495,(R Z1547 u78 78),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3512⟩,⟨Z923,(R (R Z1813 u97 97) u100 100),Z2753,Z3718⟩,⟨(R u85 Z1108 85),(R u36 Z2030 36),(R u57 Z2925 57),Z3880⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4151,(R u36 Z160 36),(R u36 Z160 36)⟩,Z1331,Z2341,Z3310⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),Z1606,Z2488,Z3564⟩,⟨Z969,(R u101 Z1895 101),Z2795,Z3765⟩,⟨(R u85 Z1167 85),(R u57 Z2076 57),(R u121 Z3027 121),(R (R Z3965 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4041,Z35,Z35⟩,Z1205,(R Z2164 u122 122),(R u57 Z3111 57)⟩,⟨Z404,(R u85 Z1487 85),Z2386,Z3395⟩,⟨Z751,Z1712,Z2594,Z3641⟩,⟨Z1024,(R u37 Z1959 37),Z2851,Z3825⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4070,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1227,Z2219,Z3186⟩,⟨(R u12 Z462 12),(R u14 Z1516 14),Z2415,Z3458⟩,⟨Z896,(R u36 Z1770 36),Z2675,Z3670⟩,⟨(R u21 Z1077 21),(R u101 Z1999 101),Z2897,Z3862⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4129,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1309 u28 28),(R u101 Z2310 101),(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨(R u12 Z513 12),(R u63 Z1557 63),Z2471,Z3519⟩,⟨Z928,(R u36 Z1825 36),Z2767,Z3724⟩,⟨(R u85 Z1112 85),Z2046,(R (R (R u57 Z2929 57) u58 58) u59 59),Z3884⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R Z1339 u122 122),(R u14 Z2345 14),Z3318⟩,⟨(R u14 Z622 14),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3570⟩,⟨(R Z985 u81 81),(R u37 Z1907 37),Z2799,Z3778⟩,⟨(R u85 Z1171 85),(R u121 Z2093 121),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3973⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4047,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1215,(R Z2169 u122 122),(R u121 Z3137 121)⟩,⟨(R u1 Z414 1),Z1500,Z2391,Z3430⟩,⟨Z774,(R u36 Z1727 36),(R (R Z2618 u52 52) u59 59),Z3651⟩,⟨Z1037,(R u37 Z1970 37),Z2862,Z3829⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4076,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1235,Z2250,Z3199⟩,⟨(R u14 (R u12 Z470 12) 14),(R u14 Z1520 14),(R Z2432 u127 127),Z3495⟩,⟨Z900,(R u36 Z1775 36),Z2682,Z3697⟩,⟨(R u21 Z1082 21),(R u36 Z2017 36),Z2906,Z3868⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4137,(R u12 Z149 12),(R u12 Z149 12)⟩,(R Z1313 u58 58),Z2329,Z3302⟩,⟨(R u12 Z521 12),(R u63 Z1569 63),Z2477,Z3543⟩,⟨(R Z932 u81 81),(R (R (R u36 Z1842 36) u44 44) u52 52),(R Z2776 u53 53),Z3756⟩,⟨(R u21 Z1133 21),Z2053,(R u121 Z2938 121),(R (R Z3902 u27 27) u91 91)⟩⟩,⟨⟨Z285,Z1435,(R u14 Z2349 14),Z3322⟩,⟨(R (R Z665 u69 69) u78 78),Z1633,(R (R Z2562 u52 52) u58 58),Z3611⟩,⟨Z990,(R u37 Z1913 37),Z2806,Z3784⟩,⟨Z1189,(R u121 Z2106 121),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),(R (R Z4018 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z4056 u27 27) u91 91),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1219,(R (R Z2193 u44 44) u59 59),Z3158⟩,⟨(R u65 Z437 65),(R u14 Z1506 14),(R u63 Z2398 63),Z3436⟩,⟨Z813,(R Z1737 u33 33),Z2639,Z3656⟩,⟨(R u21 Z1044 21),Z1983,(R (R Z2881 u52 52) u64 64),Z3833⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4116,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u121 Z1268 121),(R (R Z2271 u76 76) u100 100),(R Z3206 u122 122)⟩,⟨(R u12 Z474 12),Z1537,(R (R Z2457 u16 16) u44 44),Z3506⟩,⟨(R Z906 u17 17),Z1808,Z2691,Z3712⟩,⟨(R u85 Z1104 85),Z2025,Z2910,Z3876⟩⟩,⟨⟨⟨(R u36 (R u12 Z156 12) 36),Z4144,(R u36 (R u12 Z156 12) 36),(R u36 (R u12 Z156 12) 36)⟩,Z1317,Z2335,Z3306⟩,⟨(R (R Z559 u76 76) u91 91),Z1587,Z2484,Z3550⟩,⟨(R (R Z957 u17 17) u27 27),(R u37 Z1875 37),Z2791,Z3761⟩,⟨Z1154,Z2064,(R u121 Z2942 121),Z3910⟩⟩,⟨⟨Z334,(R (R Z1444 u76 76) u91 91),Z2366,Z3328⟩,⟨(R u14 Z690 14),Z1647,Z2579,Z3616⟩,⟨(R (R Z1013 u28 28) u52 52),(R u101 Z1934 101),(R u63 Z2814 63),Z3791⟩,⟨Z1195,(R (R Z2140 u44 44) u58 58),Z3097,Z4025⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4034 u27 27) u91 91),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1201,Z2156,(R Z3104 u122 122)⟩,⟨Z401,(R u85 Z1478 85),Z2382,Z3339⟩,⟨Z743,Z1656,(R Z2591 u122 122),Z3632⟩,⟨Z1020,(R u101 Z1940 101),Z2838,Z3820⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4063 u27 27) u91 91),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1224,Z2205,(R Z3182 u64 64)⟩,⟨Z455,Z1513,Z2409,Z3452⟩,⟨Z883,(R (R Z1760 u97 97) u100 100),Z2645,Z3665⟩,⟨(R u85 Z1066 85),(R u101 Z1996 101),Z2887,Z3859⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4124,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1293,(R u37 Z2287 37),(R u63 Z3231 63)⟩,⟨Z505,(R Z1550 u78 78),Z2465,Z3514⟩,⟨Z924,(R (R Z1814 u97 97) u100 100),Z2764,Z3719⟩,⟨(R u85 Z1109 85),Z2031,(R u57 Z2926 57),Z3881⟩⟩,⟨⟨⟨(R u36 (R u12 Z161 12) 36),Z4152,(R u36 (R u12 Z161 12) 36),(R u36 (R u12 Z161 12) 36)⟩,(R Z1336 u122 122),(R u14 Z2342 14),(R Z3312 u127 127)⟩,⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),Z1608,(R u57 Z2490 57),Z3566⟩,⟨Z972,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2796,Z3774⟩,⟨(R u85 Z1168 85),(R u57 Z2080 57),(R u121 Z3028 121),Z3966⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4042,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1206,(R Z2166 u122 122),(R u57 Z3112 57)⟩,⟨Z405,(R u85 Z1490 85),Z2387,Z3424⟩,⟨Z752,(R u36 Z1723 36),Z2613,Z3642⟩,⟨Z1026,(R u37 Z1960 37),(R (R Z2856 u117 117) u127 127),Z3826⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4071,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1228,Z2220,Z3193⟩,⟨(R u12 Z463 12),(R u14 Z1517 14),Z2417,Z3460⟩,⟨Z897,(R u36 Z1771 36),Z2677,Z3677⟩,⟨(R u21 Z1078 21),(R u101 Z2000 101),Z2898,Z3863⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4130,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1310 u28 28) u58 58),(R u101 Z2316 101),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨(R u12 Z516 12),Z1561,Z2472,Z3521⟩,⟨Z929,(R u36 Z1831 36),Z2768,Z3733⟩,⟨Z1129,Z2047,(R u121 Z2935 121),Z3885⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R Z1340 u122 122),Z2346,Z3319⟩,⟨(R u14 Z625 14),(R (R Z1630 u16 16) u64 64),Z2541,Z3608⟩,⟨(R (R Z986 u81 81) u91 91),(R u37 Z1908 37),(R Z2802 u117 117),Z3780⟩,⟨Z1180,(R u121 Z2096 121),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z3977⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z4050 u27 27) u91 91),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1216,Z2170,(R u121 Z3138 121)⟩,⟨(R u1 Z417 1),Z1501,(R u63 Z2392 63),Z3432⟩,⟨Z775,(R u36 Z1728 36),(R (R Z2619 u52 52) u59 59),Z3652⟩,⟨Z1038,(R u37 Z1971 37),Z2863,Z3830⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4077,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u57 Z1242 57),Z2252,Z3200⟩,⟨(R u14 (R u12 Z471 12) 14),Z1527,Z2435,Z3500⟩,⟨Z901,Z1782,Z2684,Z3707⟩,⟨(R u21 Z1083 21),Z2019,Z2907,Z3873⟩⟩,⟨⟨⟨(R u36 (R u12 Z150 12) 36),Z4138,(R u36 (R u12 Z150 12) 36),(R u36 (R u12 Z150 12) 36)⟩,(R (R Z1314 u28 28) u58 58),Z2330,Z3303⟩,⟨(R Z538 u27 27),(R u63 Z1573 63),Z2479,Z3545⟩,⟨Z936,(R (R (R u36 Z1843 36) u44 44) u52 52),(R Z2777 u53 53),Z3758⟩,⟨(R u21 Z1140 21),Z2057,(R u121 Z2939 121),Z3903⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z1438,Z2356,Z3323⟩,⟨(R (R Z669 u69 69) u78 78),Z1643,(R (R Z2563 u52 52) u58 58),Z3613⟩,⟨Z992,Z1931,(R u63 Z2811 63),Z3786⟩,⟨Z1191,Z2117,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z4019⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R (R Z4057 u27 27) u91 91),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1220,(R (R Z2194 u44 44) u59 59),Z3166⟩,⟨(R u65 Z440 65),Z1507,(R u63 Z2399 63),Z3437⟩,⟨Z823,Z1755,Z2641,Z3658⟩,⟨(R u21 Z1046 21),(R u101 Z1985 101),(R Z2882 u52 52),Z3835⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4117,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u121 Z1271 121),(R (R Z2274 u76 76) u100 100),(R Z3207 u122 122)⟩,⟨(R u12 Z475 12),Z1539,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3508⟩,⟨(R Z908 u17 17),Z1809,(R Z2696 u100 100),Z3713⟩,⟨(R u85 Z1105 85),Z2026,Z2911,Z3877⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4145,(R u36 Z157 36),(R u36 Z157 36)⟩,Z1325,(R u14 Z2336 14),Z3307⟩,⟨(R u12 Z567 12),(R (R Z1601 u91 91) u127 127),Z2485,Z3551⟩,⟨(R (R Z960 u17 17) u27 27),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2792,Z3762⟩,⟨(R u85 Z1156 85),(R u57 Z2067 57),(R u121 Z2943 121),Z3914⟩⟩,⟨⟨Z335,(R (R Z1445 u76 76) u91 91),Z2367,Z3331⟩,⟨(R (R u14 Z692 14) u16 16),Z1652,Z2580,Z3617⟩,⟨(R (R Z1014 u28 28) u52 52),(R u101 Z1936 101),(R u63 Z2815 63),Z3792⟩,⟨Z1196,(R (R Z2141 u44 44) u58 58),(R Z3099 u122 122),Z4026⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4035,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1202,Z2158,Z3105⟩,⟨Z402,(R u85 Z1481 85),Z2383,Z3341⟩,⟨(R Z747 u16 16),Z1657,(R Z2592 u122 122),Z3635⟩,⟨Z1021,(R u101 Z1941 101),Z2839,Z3821⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4068,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1225,Z2217,(R Z3183 u58 58)⟩,⟨Z459,(R u14 Z1514 14),Z2412,Z3454⟩,⟨Z894,(R (R Z1761 u97 97) u100 100),Z2646,Z3666⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1997 101),Z2888,Z3860⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4125,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1296,Z2299,(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨(R (R Z506 u76 76) u78 78),Z1553,Z2467,Z3515⟩,⟨Z925,(R u36 Z1819 36),Z2765,Z3721⟩,⟨(R u85 Z1110 85),Z2035,(R u57 Z2927 57),Z3882⟩⟩,⟨⟨⟨Z173,Z4162,Z173,Z173⟩,(R Z1337 u122 122),Z2343,(R Z3314 u127 127)⟩,⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R Z1627 u16 16) u28 28),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3568⟩,⟨Z981,Z1905,Z2797,Z3775⟩,⟨(R u85 Z1169 85),(R u57 Z2083 57),(R u121 Z3039 121),Z3970⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4043,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1213,(R Z2167 u122 122),(R u63 (R u57 Z3117 57) 63)⟩,⟨Z406,(R u85 Z1493 85),(R u63 Z2388 63),Z3425⟩,⟨Z753,(R u36 Z1724 36),(R (R Z2615 u52 52) u59 59),Z3644⟩,⟨Z1029,(R u37 Z1961 37),(R (R Z2858 u117 117) u127 127),Z3827⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4072,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1229,Z2221,Z3194⟩,⟨(R u14 Z465 14),Z1518,Z2421,Z3488⟩,⟨Z898,(R u36 Z1773 36),Z2678,Z3680⟩,⟨(R u21 Z1080 21),Z2011,Z2900,Z3864⟩⟩,⟨⟨⟨Z139,Z4133,Z139,Z139⟩,(R (R Z1311 u28 28) u58 58),(R u101 Z2322 101),(R u63 (R Z3237 u59 59) 63)⟩,⟨(R u12 Z517 12),(R u63 Z1562 63),Z2474,Z3524⟩,⟨(R Z930 u81 81),(R (R (R u36 Z1839 36) u44 44) u52 52),Z2770,Z3752⟩,⟨(R u21 Z1130 21),Z2051,(R u121 Z2936 121),Z3886⟩⟩,⟨⟨Z247,Z1431,(R u14 Z2347 14),Z3320⟩,⟨(R Z644 u5 5),(R (R (R Z1631 u16 16) u28 28) u64 64),Z2551,Z3609⟩,⟨(R (R Z988 u81 81) u91 91),(R u37 Z1910 37),(R Z2803 u117 117),Z3782⟩,⟨Z1182,(R u121 Z2100 121),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z3978⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R Z4054 u27 27) u91 91),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1217,Z2188,(R u121 Z3150 121)⟩,⟨(R u1 Z420 1),(R u14 Z1503 14),(R u63 Z2394 63),Z3433⟩,⟨Z811,Z1729,Z2630,Z3653⟩,⟨Z1040,(R u37 Z1972 37),Z2875,Z3831⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4114,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u57 Z1245 57),Z2255,Z3204⟩,⟨(R u14 (R u12 Z472 12) 14),Z1530,Z2437,Z3501⟩,⟨Z903,Z1785,Z2686,Z3708⟩,⟨(R u21 Z1085 21),(R u36 Z2022 36),Z2908,Z3874⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4139,(R u36 Z151 36),(R u36 Z151 36)⟩,Z1315,Z2332,Z3304⟩,⟨Z551,(R Z1574 u27 27),Z2480,Z3546⟩,⟨Z943,(R (R (R u36 Z1844 36) u44 44) u52 52),(R Z2778 u53 53),Z3759⟩,⟨(R u21 Z1142 21),(R Z2058 u100 100),(R u121 Z2940 121),Z3907⟩⟩,⟨⟨Z331,(R (R Z1441 u76 76) u91 91),Z2358,Z3325⟩,⟨(R u14 Z678 14),Z1644,(R (R Z2565 u52 52) u58 58),Z3614⟩,⟨Z1001,(R u101 Z1932 101),Z2812,Z3787⟩,⟨Z1193,Z2126,Z3085,Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R (R Z4058 u27 27) u91 91),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1221,(R (R Z2195 u44 44) u59 59),(R (R Z3179 u58 58) u64 64)⟩,⟨(R u65 Z443 65),(R u14 Z1510 14),(R u63 Z2401 63),Z3439⟩,⟨(R (R Z824 u76 76) u78 78),Z1756,Z2642,Z3660⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1986 101),(R (R Z2884 u52 52) u64 64),Z3837⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4120,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u121 Z1280 121),Z2276,(R Z3209 u122 122)⟩,⟨(R u14 Z476 14),Z1541,(R (R Z2459 u16 16) u64 64),Z3509⟩,⟨Z920,Z1810,(R Z2697 u100 100),Z3715⟩,⟨(R u85 Z1106 85),(R u36 Z2028 36),(R u57 Z2923 57),Z3878⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4146,(R u12 Z158 12),(R u12 Z158 12)⟩,Z1326,(R u14 Z2339 14),Z3308⟩,⟨(R (R (R u12 Z587 12) u16 16) u44 44),(R (R Z1602 u91 91) u127 127),Z2486,Z3557⟩,⟨(R (R Z962 u17 17) u27 27),(R u101 Z1889 101),Z2793,Z3763⟩,⟨(R u85 Z1157 85),(R u57 Z2070 57),(R u121 Z2944 121),Z3963⟩⟩,⟨⟨Z345,(R u21 Z1449 21),Z2369,Z3333⟩,⟨(R (R u14 Z694 14) u16 16),Z1653,Z2586,Z3618⟩,⟨(R (R Z1015 u28 28) u52 52),(R u101 Z1937 101),(R u63 Z2823 63),Z3810⟩,⟨Z1197,(R Z2142 u58 58),(R Z3100 u122 122),Z4027⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
