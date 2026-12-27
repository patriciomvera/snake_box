import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s2753257 : Store4 := (node (node (node (node (node (lf 57349) (lf 100617059360903) (lf 14430150867) (lf 3490073)) (node (lf 113811198713999) (lf 3288719401) (lf 123709890978005) (lf 3424597)) (node (lf 118208171548823) (lf 136901614182553) (lf 66527500755045) (lf 123154966773776)) (node (lf 855771900802187414) (lf 401441) (lf 16712007896) (lf 1835104))) (node (node (lf 11074084997) (lf 6789194545579406164104) (lf 990910679573217428) (lf 3309863)) (node (lf 14161207443) (lf 3959873587) (lf 8265136760400524181660) (lf 3211615)) (node (lf 1261025489527685128) (lf 12819325107) (lf 16980484325) (lf 138548666662936)) (node (lf 2214797329) (lf 56630687883271) (lf 68727732019293) (lf 125359358771296))) (node (node (lf 13355786375) (lf 4094042157) (lf 119311441764505) (lf 3506485)) (node (lf 83417800140907063963435012) (lf 846777897163571364) (lf 1859683) (lf 3309933)) (node (lf 120407194837147) (lf 139100906021045) (lf 16040911055) (lf 1294366)) (node (lf 29139809902597) (lf 5436448837) (lf 1024097) (lf 29139809902597))) (node (node (lf 92919001391241) (lf 4228259887) (lf 14832853147) (lf 3260741)) (node (lf 30238247673875) (lf 101717107859607) (lf 57731273252903) (lf 3506553)) (node (lf 103914654638235) (lf 34638576148511) (lf 1666398940256026674) (lf 1474612)) (node (lf 1026919682362613892) (lf 6375989319) (lf 3178761) (lf 1026919682362613892)))) (node (node (node (lf 1106053) (lf 1035923583082487942) (lf 14430134419) (lf 3391773)) (node (lf 7674566190327676371080) (lf 3288702993) (lf 121510733455517) (lf 3359063)) (node (lf 118208171532435) (lf 1116994424494424216) (lf 15638257893) (lf 85772107743256)) (node (lf 2214846493) (lf 46734412128261) (lf 136904768684216) (lf 2064508))) (node (node (lf 11074183301) (lf 8560118009301034123400) (lf 1761367) (lf 3457321)) (node (lf 46730922074131) (lf 12550840499) (lf 53332690001999) (lf 3514795)) (node (lf 119307280507017) (lf 4094124085) (lf 16980484269) (lf 100066027552796)) (node (lf 88521357631633) (lf 117661570228358) (lf 139105000063196) (lf 126459138850916))) (node (node (lf 13355901063) (lf 7315365933) (lf 136904298930389) (lf 3473719)) (node (lf 117110136283283) (lf 846777897163456660) (lf 15436906723) (lf 3260783)) (node (lf 981886983952621714) (lf 139100905971869) (lf 16040960209) (lf 125354929586206)) (node (lf 10773348923201055662084) (lf 7315628109) (lf 3195139) (lf 10773348923201055662084))) (node (node (lf 9887797121271134789636) (lf 7449600047) (lf 53332555817045) (lf 3211591)) (node (lf 47830836387863) (lf 828762948696850582) (lf 108203214755541699262988326) (lf 3309947)) (node (lf 8117414157133615939724) (lf 12819325111) (lf 1859795) (lf 126455917625396)) (node (lf 56628003282983) (lf 14027448519) (lf 3244301) (lf 56628003282983)))) (node (node (node (lf 872488965) (lf 22542605918217) (lf 51132995510293) (lf 3490079)) (node (lf 7674638256168252833928) (lf 11879702673) (lf 123709890928797) (lf 3359067)) (node (lf 118209782145159) (lf 4228341811) (lf 136904835915945) (lf 100065759117336)) (node (lf 2214846481) (lf 125908377247941) (lf 1702428837122097210) (lf 126458065109076))) (node (node (lf 1543577607) (lf 483375) (lf 1540295949585793046) (lf 3244331)) (node (lf 29139004497941) (lf 1482805) (lf 12913153249393756454942) (lf 3391845)) (node (lf 7969822190145161560200) (lf 4094074925) (lf 1135037413527748780) (lf 123155772080156)) (node (lf 88521223381137) (lf 745549) (lf 16846282943) (lf 88521223381137))) (node (node (lf 22541666164741) (lf 15906250925) (lf 1008925627905638552) (lf 3211583)) (node (lf 117108257235077) (lf 34638307581975) (lf 13134568226422340206628) (lf 3482023)) (node (lf 51131384569883) (lf 1135011022429847708) (lf 130857723297968) (lf 98967321215016)) (node (lf 99517145063557) (lf 15906513101) (lf 3293443) (lf 99517145063557))) (node (node (lf 112710479093893) (lf 16040468655) (lf 53332555767885) (lf 3162443)) (node (lf 47830836371475) (lf 101717107974297) (lf 127008828350631) (lf 3383707)) (node (lf 52231030448159) (lf 12819292319) (lf 8121147495) (lf 117659958689846)) (node (lf 56628540203047) (lf 16040714383) (lf 3178773) (lf 56628540203047)))) (node (node (node (lf 2483200005) (lf 10920940892388331929608) (lf 1531274456545656852) (lf 3309861)) (node (lf 10134659219) (lf 1466419) (lf 139103053717709) (lf 3244381)) (node (lf 18143619768341) (lf 12819341499) (lf 1117020816129425576) (lf 123155503644696)) (node (lf 2214830105) (lf 116561924366468) (lf 2056411) (lf 125358687682646))) (node (node (lf 4765048839) (lf 1532079) (lf 118761685827734) (lf 3309875)) (node (lf 46732801155093) (lf 1387137825643986964) (lf 123709823844512) (lf 3408231)) (node (lf 10404369013426501156891) (lf 8389107741) (lf 16040911023) (lf 138548935098396)) (node (lf 725166411895472272) (lf 1794253) (lf 1949886) (lf 725166411895472272))) (node (node (lf 92918464454791) (lf 15906349229) (lf 6376104027) (lf 3522881)) (node (lf 117110136283269) (lf 11437512780695877238806) (lf 1062977070778040516) (lf 3375481)) (node (lf 85835946946058649289785356) (lf 4228341791) (lf 974899) (lf 125355600674856)) (node (lf 125906229502117) (lf 15906611405) (lf 3416479) (lf 125906229502117))) (node (node (lf 87420906365063) (lf 16040583343) (lf 51132995575837) (lf 3293515)) (node (lf 47832446984199) (lf 136901614297241) (lf 1044962122311188646) (lf 98965710602256)) (node (lf 86441664369572614550798350) (lf 4228259873) (lf 7986798647) (lf 136351656640566)) (node (lf 96218610196615) (lf 14027448465) (lf 3293463) (lf 96218610196615))))) (node (node (node (node (lf 155653) (lf 127005875364007) (lf 14698586323) (lf 3522841)) (node (lf 927837191354310790) (lf 26941189333009) (lf 139103322218715) (lf 3473749)) (node (lf 100615582834823) (lf 833265998702641304) (lf 57731273498665) (lf 125353990062096)) (node (lf 855771900802154638) (lf 1441185969645944864) (lf 16712007864) (lf 1867876))) (node (node (lf 13221568645) (lf 8560118009301034123428) (lf 972894631594852500) (lf 3326247)) (node (lf 14161240211) (lf 3691405331) (lf 9298167940976811278492) (lf 3277151)) (node (lf 1261025489527668744) (lf 12819325083) (lf 15906676941) (lf 86871887822876)) (node (lf 6509830169) (lf 1468229558850871302) (lf 8389369917) (lf 126458870415456))) (node (node (lf 11208351879) (lf 7315267629) (lf 136904298930391) (lf 3522869)) (node (lf 99516071190675) (lf 846777897163571348) (lf 6913040483) (lf 3342701)) (node (lf 120407060603027) (lf 139100906021021) (lf 16040911023) (lf 116558836432926)) (node (lf 55528894308389) (lf 6241755205) (lf 991329) (lf 55528894308389))) (node (node (lf 756688309476966532) (lf 7449485359) (lf 14698569883) (lf 3293509)) (node (lf 47830433718291) (lf 105015642742935) (lf 56631493189671) (lf 3539321)) (node (lf 6936696433977169445004) (lf 34638307647519) (lf 2056419) (lf 116560312827956)) (node (lf 1026919682631049348) (lf 7449731143) (lf 3211529) (lf 1026919682631049348)))) (node (node (node (lf 1204357) (lf 1035927981531652230) (lf 14698569875) (lf 3440925)) (node (lf 7674638247921714299016) (lf 3288670225) (lf 139103053766813) (lf 3473751)) (node (lf 118209782145171) (lf 4228358203) (lf 136904835916005) (lf 86871619387416)) (node (lf 53328528793629) (lf 55531042021381) (lf 8389615707) (lf 117661971955796))) (node (node (lf 13221666949) (lf 8560118009301034107016) (lf 52232641372183) (lf 3522857)) (node (lf 46731190509587) (lf 12148170899) (lf 53332690001951) (lf 3309923)) (node (lf 119307817394325) (lf 4094124061) (lf 15906480301) (lf 1277980)) (node (lf 123705863954589) (lf 126457663250566) (lf 139105000063164) (lf 138553766936676))) (node (node (lf 13356032135) (lf 7315234829) (lf 123709622493337) (lf 3506487)) (node (lf 99516339658901) (lf 1499191) (lf 1876069) (lf 3285391)) (node (lf 1286173) (lf 139100905906333) (lf 16040927409) (lf 126454441230366)) (node (lf 10773348927599370608644) (lf 7315496973) (lf 3227907) (lf 10773348927599370608644))) (node (node (lf 86321394720901) (lf 91277957943850287122137102) (lf 68725718605909) (lf 3227975)) (node (lf 30238247673863) (lf 855785096552431766) (lf 108203214782563847118569510) (lf 3342715)) (node (lf 8117414155484147122316) (lf 12819325087) (lf 1859763) (lf 138550545711156)) (node (lf 30239321546759) (lf 16040730831) (lf 3326223) (lf 30239321546759)))) (node (node (node (lf 1409359877) (lf 57727112224777) (lf 186923151433796) (lf 3522847)) (node (lf 1543675923) (lf 97318390276241) (lf 139103322218701) (lf 3391835)) (node (lf 6715326495144419672198) (lf 4228341787) (lf 16712016101) (lf 1245208)) (node (lf 53328528793617) (lf 117111747289221) (lf 2072827) (lf 136353669906516))) (node (node (lf 4764803079) (lf 163831125229612) (lf 119311441649815) (lf 3309867)) (node (lf 46731190542357) (lf 33538661834773) (lf 1843297) (lf 3457381)) (node (lf 17044376608787) (lf 4094074909) (lf 1957999) (lf 125354795368476)) (node (lf 123705863938201) (lf 745551) (lf 2048238) (lf 123705863938201))) (node (node (lf 22541666230281) (lf 12684992677) (lf 1117012018962530456) (lf 3350935)) (node (lf 117110136316053) (lf 11437260579116744491030) (lf 13134550210374361710628) (lf 3359091)) (node (lf 51129505521685) (lf 1135011022027194524) (lf 130857723101360) (lf 100066832859176)) (node (lf 125906229469349) (lf 14832738501) (lf 3318163) (lf 125906229469349))) (node (node (lf 918828891648401540) (lf 12819226791) (lf 68725987057749) (lf 3195211)) (node (lf 47832446984211) (lf 136901614297269) (lf 131407143297191) (lf 83572547584016)) (node (lf 34636696870935) (lf 12819226783) (lf 8121147479) (lf 123157516910646)) (node (lf 10847144907794660253702) (lf 1071971074416623758) (lf 3211543) (lf 10847144907794660253702)))) (node (node (node (lf 4630683653) (lf 10920940892388331913224) (lf 1531274456545656852) (lf 3326245)) (node (lf 10403094675) (lf 3691421747) (lf 121510330736797) (lf 3277149)) (node (lf 13745439023113) (lf 12685107379) (lf 1941613) (lf 125354526933016)) (node (lf 2214830097) (lf 125358017388676) (lf 2056379) (lf 126458199326806))) (node (node (lf 9597689991) (lf 12483674284) (lf 118211594469526) (lf 3375413)) (node (lf 46731190509573) (lf 1387141674136010772) (lf 123709823778976) (lf 3457383)) (node (lf 10404369013426501148690) (lf 33538661785629) (lf 1958095) (lf 92369580261406)) (node (lf 1351717) (lf 1794255) (lf 16779165886) (lf 1351717))) (node (node (lf 92919001325703) (lf 15906218125) (lf 8255152219) (lf 3547567)) (node (lf 7822230218758660702340) (lf 11437512784544503480342) (lf 1062977070778040484) (lf 3408249)) (node (lf 85837127663781805736280076) (lf 4228309039) (lf 1007715) (lf 126455112319016)) (node (lf 125906229436549) (lf 14832738445) (lf 3514795) (lf 125906229436549))) (node (node (lf 113809185431687) (lf 16040452239) (lf 68725718556701) (lf 3342667)) (node (lf 84022336846697872777953286) (lf 101716973658265) (lf 1071984270166769830) (lf 1179664)) (node (lf 88521357615255) (lf 516129) (lf 7986667575) (lf 138550679928886)) (node (lf 127005338443943) (lf 15101206733) (lf 3375385) (lf 127005338443943))))) (node (node (node (node (lf 155655) (lf 127005875298439) (lf 14295916691) (lf 3244315)) (node (lf 82209907429036952849072140) (lf 3288703017) (lf 123709890977949) (lf 3490133)) (node (lf 118209782161559) (lf 1116994424628740248) (lf 66527500754985) (lf 136349106503696)) (node (lf 1318945) (lf 1613893) (lf 16711876792) (lf 1884262))) (node (node (lf 11074117765) (lf 8560081976655523119240) (lf 990909030104334484) (lf 3375401)) (node (lf 1220629) (lf 11289668611578937106450) (lf 9298154428528259072156) (lf 3318163)) (node (lf 88520954929289) (lf 9224227824150620029082) (lf 15906676909) (lf 92369446043676)) (node (lf 6509830161) (lf 127008023109831) (lf 68726792364093) (lf 136354475212896))) (node (node (lf 13355835527) (lf 4094009381) (lf 123709622509721) (lf 3359031)) (node (lf 99516339626131) (lf 828761849185206420) (lf 194620404039779) (lf 3211631)) (node (lf 120409073885339) (lf 103915996946589) (lf 16040714415) (lf 117658348077086)) (node (lf 55528088969221) (lf 7315497029) (lf 3162371) (lf 55528088969221))) (node (node (lf 24740957921293) (lf 4228243495) (lf 1126020867820241050) (lf 3342661)) (node (lf 17044108140551) (lf 855785096552530086) (lf 108203214782563847118798918) (lf 3187075)) (node (lf 8117288054694580748428) (lf 11732412989545260630046) (lf 2056403) (lf 123157382692916)) (node (lf 1368103) (lf 5302181903) (lf 3227913) (lf 1368103)))) (node (node (node (lf 1204359) (lf 1384489) (lf 981902380739747986) (lf 3490077)) (node (lf 7674638256168252850316) (lf 97318524493969) (lf 123709890928845) (lf 3490135)) (node (lf 100615985488007) (lf 4094124083) (lf 16712016103) (lf 92369177608216)) (node (lf 18144022437905) (lf 1459212463857246212) (lf 8389615675) (lf 123159530176596))) (node (node (lf 13221798021) (lf 385069) (lf 1540295950055694406) (lf 3162411)) (node (lf 46732801122323) (lf 12550856883) (lf 52232909938719) (lf 3342691)) (node (lf 6789122479188201341064) (lf 33539064504349) (lf 139104127590573) (lf 116558702215196)) (node (lf 123705863954585) (lf 126458200121478) (lf 139104999932092) (lf 138553901154406))) (node (node (lf 1122313) (lf 11879686309) (lf 136903762026649) (lf 3522871)) (node (lf 117108525703317) (lf 34638307680279) (lf 55531981545509) (lf 3309935)) (node (lf 33537051025429) (lf 851282596235411612) (lf 15906709713) (lf 136350046027806)) (node (lf 99517413531813) (lf 14027432133) (lf 3252619) (lf 99517413531813))) (node (node (lf 95118293082253) (lf 11879702695) (lf 51133398294557) (lf 3260743)) (node (lf 47830433718279) (lf 855784546461073558) (lf 131407277777095) (lf 3391869)) (node (lf 8117414157133615890572) (lf 105015642808479) (lf 1728691) (lf 1490998)) (node (lf 56628540153895) (lf 16040714439) (lf 3522833) (lf 56628540153895)))) (node (node (node (lf 4630585349) (lf 10920940892388331929636) (lf 186923151433748) (lf 3178789)) (node (lf 3422740499) (lf 11879686313) (lf 123709890863261) (lf 3178845)) (node (lf 7895918115861830975622) (lf 8254906427) (lf 15638241449) (lf 116558433779736)) (node (lf 6509830175) (lf 125907840311429) (lf 16980599003) (lf 138552693194836))) (node (node (lf 2617434119) (lf 1433773) (lf 118761685926086) (lf 3326251)) (node (lf 29138736029701) (lf 1387141674136125476) (lf 6510338141) (lf 3539301)) (node (lf 32437673631771) (lf 8389107765) (lf 201218077605934) (lf 126454307012636)) (node (lf 123705863938193) (lf 181425459019852) (lf 16779165886) (lf 123705863938193))) (node (node (lf 9739988966106397196292) (lf 11611185293) (lf 1117015867454570648) (lf 3375425)) (node (lf 99516339626117) (lf 11437512784544503578662) (lf 13134568226422339960868) (lf 3539315)) (node (lf 51129237020685) (lf 1564735) (lf 130857454665904) (lf 1376296)) (node (lf 125905424130181) (lf 15906480325) (lf 3326211) (lf 125905424130181))) (node (node (lf 25840603766799) (lf 11745419407) (lf 53332555767837) (lf 3244363)) (node (lf 47830836371463) (lf 101717107875993) (lf 1071984270166999238) (lf 85771570872336)) (node (lf 34636696838159) (lf 860289795624386718) (lf 8121147447) (lf 125356540198966)) (node (lf 10847144912193109417990) (lf 15101206735) (lf 3227927) (lf 10847144912193109417990)))) (node (node (node (lf 4630814725) (lf 101716168335525) (lf 121510599237829) (lf 3211559)) (node (lf 14161191059) (lf 3959857203) (lf 139103053717661) (lf 3293533)) (node (lf 1261025489527685140) (lf 12685107355) (lf 68726792429613) (lf 126454038577176)) (node (lf 53328528777233) (lf 1630279) (lf 16846119099) (lf 136353804124246))) (node (node (lf 10134560903) (lf 1417261) (lf 123709622509781) (lf 3391797)) (node (lf 46732801187861) (lf 103916265447589) (lf 123709555343520) (lf 3539303)) (node (lf 87421711769747) (lf 95509714816837451367415836) (lf 1958063) (lf 98966650126366)) (node (lf 29140078370853) (lf 14631420108) (lf 8389599329) (lf 29140078370853))) (node (node (lf 84122371432581) (lf 8707709976289488437388) (lf 8255168603) (lf 3178821)) (node (lf 1237015) (lf 105015777091751) (lf 1044961022799544484) (lf 3449251)) (node (lf 85837127663781805736230924) (lf 4228309023) (lf 1007667) (lf 138549740404776)) (node (lf 810742502202318980) (lf 1695823) (lf 3547567) (lf 810742502202318980))) (node (node (lf 96217938927759) (lf 8781505959783715618958) (lf 68725718491165) (lf 3375445)) (node (lf 100615582834835) (lf 136901614280873) (lf 1071983720075411622) (lf 116557896908816)) (node (lf 105014166282395) (lf 499761) (lf 2039929) (lf 1736788)) (node (lf 100616656707719) (lf 14027432081) (lf 3408153) (lf 100616656707719))))) (node (node (node (node (lf 141838207991812) (lf 819750800968704134) (lf 14698602707) (lf 3326235)) (node (lf 6493974569610265067656) (lf 26941055115281) (lf 139103053766869) (lf 3539285)) (node (lf 100615985488019) (lf 1116994424628641944) (lf 66527500738601) (lf 138548129792016)) (node (lf 18144022470681) (lf 55531042086981) (lf 136904768684216) (lf 2031736))) (node (node (lf 13221601413) (lf 8560118005452542083208) (lf 990910679573102740) (lf 3408169)) (node (lf 15944596496403) (lf 12282405043) (lf 53332690034775) (lf 3342687)) (node (lf 101715631349911) (lf 1548349) (lf 16980484301) (lf 98966515908636)) (node (lf 88521357631641) (lf 127008023044231) (lf 14020088513050138345532) (lf 138553498501216))) (node (node (lf 11208417415) (lf 3020201997) (lf 136903762043033) (lf 3408183)) (node (lf 117108525670547) (lf 846776247694688404) (lf 15504023779) (lf 3244399)) (node (lf 837756402579759250) (lf 139100905971885) (lf 16040960233) (lf 123155906297886)) (node (lf 55528894275589) (lf 5167947789) (lf 3187075) (lf 55528894275589))) (node (node (lf 9887797121270329483268) (lf 3154436111) (lf 1810525) (lf 3162439)) (node (lf 30238650343447) (lf 855785096552530070) (lf 108203214782563847118798886) (lf 3219847)) (node (lf 8117414157133615939732) (lf 105015911309471) (lf 2056371) (lf 125356405981236)) (node (lf 30239724216359) (lf 7449862223) (lf 3326217) (lf 30239724216359)))) (node (node (node (lf 9798992004) (lf 26940786663461) (lf 1744981) (lf 3522845)) (node (lf 7674638256168252850312) (lf 11879702697) (lf 139103322218709) (lf 3539287)) (node (lf 118209782210711) (lf 8254890043) (lf 15638257833) (lf 98966247473176)) (node (lf 2214846489) (lf 1459221259950268420) (lf 8255135803) (lf 125358553464916))) (node (node (lf 1105927) (lf 483373) (lf 1540295950055694358) (lf 3195179)) (node (lf 15944596496389) (lf 837769598330101906) (lf 52232641437727) (lf 3375461)) (node (lf 7969822190145161576584) (lf 68723570860061) (lf 130307497500845) (lf 117658213859356)) (node (lf 123705863954577) (lf 647245) (lf 139104060407996) (lf 138555109113976))) (node (node (lf 22541666164743) (lf 12685025453) (lf 136904298930329) (lf 3244349)) (node (lf 99516071190661) (lf 30239992635415) (lf 13134568226422340206660) (lf 3342703)) (node (lf 51129237069845) (lf 1135011022429913244) (lf 130857723298000) (lf 138549069316126)) (node (lf 125905692598437) (lf 14832771277) (lf 3260675) (lf 125905692598437))) (node (node (lf 112710479126669) (lf 12819243183) (lf 68725718605853) (lf 3342663)) (node (lf 47832447000599) (lf 101717107974313) (lf 128108608413863) (lf 3416479)) (node (lf 1302559) (lf 12819292335) (lf 137454121795762) (lf 116560447045686)) (node (lf 56627600613383) (lf 13893165199) (lf 3490067) (lf 56627600613383)))) (node (node (node (lf 4630618117) (lf 10920940888539839889416) (lf 186922681532436) (lf 3195173)) (node (lf 10109040946669330530323) (lf 11879686289) (lf 139103322218653) (lf 3195229)) (node (lf 1253401) (lf 3959840795) (lf 16712016041) (lf 117657945423896)) (node (lf 18143888220177) (lf 125908377182341) (lf 16980598971) (lf 123159664394326))) (node (node (lf 4764917767) (lf 1532077) (lf 118761685926038) (lf 3522863)) (node (lf 46730922074117) (lf 1387141674136125460) (lf 123709823844560) (lf 3359079)) (node (lf 50029859676187) (lf 4094009373) (lf 1958119) (lf 136349911810076)) (node (lf 123705863905425) (lf 1695949) (lf 2048190) (lf 123705863905425))) (node (node (lf 9740061023700435124228) (lf 15906218149) (lf 1794139) (lf 3408193)) (node (lf 117110136348821) (lf 11437512784544503578646) (lf 130307497435301) (lf 3252619)) (node (lf 51131384569877) (lf 4228341815) (lf 129757943038128) (lf 123156577386536)) (node (lf 99517413499013) (lf 13758931085) (lf 3350935) (lf 99517413499013))) (node (node (lf 9961593105863934074886) (lf 16040452263) (lf 68725718556749) (lf 3260747)) (node (lf 47832447049751) (lf 136901614297257) (lf 1071984270166999206) (lf 86871082516496)) (node (lf 86441664369572614550798358) (lf 4228358177) (lf 7986798679) (lf 126456051843126)) (node (lf 100617059377319) (lf 123709085573265) (lf 3277079) (lf 100617059377319)))) (node (node (node (lf 10000343173) (lf 101716705222823) (lf 990910679573217476) (lf 3260711)) (node (lf 10403111059) (lf 3557187603) (lf 139103053652125) (lf 3342685)) (node (lf 1261021641035644936) (lf 16845873339) (lf 1639378441399271468) (lf 136349643374616)) (node (lf 6509830173) (lf 56630687948871) (lf 2072701) (lf 138552827412566))) (node (node (lf 11208302727) (lf 3288703013) (lf 136903762043093) (lf 3473717)) (node (lf 46732801122309) (lf 103915996881045) (lf 1013430876934635680) (lf 3178861)) (node (lf 102815008792731) (lf 103916399665309) (lf 16040714415) (lf 100066161770526)) (node (lf 55528357437477) (lf 1679437) (lf 1024121) (lf 55528357437477))) (node (node (lf 92919001325701) (lf 3288719399) (lf 12765696389844770185242) (lf 3227973)) (node (lf 17044108140563) (lf 105015777091735) (lf 1062977070777794724) (lf 3473785)) (node (lf 88521223397525) (lf 4228243487) (lf 811059) (lf 100067638165556)) (node (lf 1026915284316102788) (lf 5436465223) (lf 3383707) (lf 1026915284316102788))) (node (node (lf 113810124972175) (lf 1450033) (lf 105181121531399715726917660) (lf 3391829)) (node (lf 100615985504407) (lf 136901614280857) (lf 1908841) (lf 117657408552976)) (node (lf 105014166282391) (lf 499745) (lf 206716307161192) (lf 1753174)) (node (lf 127005875314855) (lf 15101206673) (lf 3473689) (lf 127005875314855))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3540eb83450591 0x1ece15382e68f63 0x1ed606a81d10591 0x1ede129825502c5) (w 0xada358c6ef0d61 0x1a223dcc29b0172 0x1bc432246898de2 0xb5c3dec5fb0f77)) (q (w 0x2e43dfc29b023a 0x1bb637786ec8f83 0x16ca3e1c0ef0239 0xac1cd47c58aca) (w 0x16a420f84210a42 0x51a20fc4030b2a 0x52204dc15f0136 0x57e0b2816d063a))) (q (q (w 0x10bc3e3c6890bf5 0x1f2e2ac842e8f93 0x1f362d485650841 0x1f3e07b829b05ad) (w 0x10da3e8c5930b51 0x3140b147d38202 0xb74105413d827a 0x1b2c30f420b84e6)) (q (w 0x1dac29087668c3f 0x1f5e26184e48fab 0x1c4c3c3844d0ef9 0x1f6e22787808fb3) (w 0x1f7e38987dd8f0e 0x195a304c6ef0c11 0x14843e846578dde 0x1f8e2c985ac8fc3)))) (q (q (q (w 0x1b4e2ef86d30ac1 0x1f962c983470b59 0x1df23f3c3730475 0x1a2a3f4c7810896) (w 0x18ea345c6bb0da2 0xdc417347eb8f76 0x1fbe377867e8fdb 0x195e1c186570c79)) (q (w 0x106430586dd0d01 0x164c2d5460b82ba 0x17ce2f980fa8d03 0x1cb236ec1cd0475) (w 0xb523f8c72701a6 0xa6c15c46458c8a 0x1fd629085ae8fe7 0x18322e9c5d30bf1))) (q (q (w 0x1a9433c45db8bb6 0x17e611983b50c66 0xb22306c0c9001d 0x175c31a47f7839a) (w 0x1bbc36d46358466 0x157c26947f98c7a 0x1ff61a485ac8ff7 0x1d8a2fac6d70be9)) (q (w 0x3363f880cb019a 0x1fc63a882f50ebd 0x1fc417d82f10ea5 0x1ffe377863c8fe3) (w 0x200624f85270b5d 0x1a14401c6a90c81 0x1acc3688682900b 0x20262698417100f))))) (q (q (q (q (w 0xb0a405c5930ff9 0xda411d480d8692 0x1a163548684901f 0x1d1a408c2fd0b05) (w 0x16ba0d3c1b3034e 0x1bc435b48138a36 0x20562ca84648d6f 0x8ca40bc493096d)) (q (w 0x125c3fe46338c66 0x102c0a184649033 0x102e153880c8287 0x1d8a306c0d90c19) (w 0x1c423b1c71505fe 0x1d7a406c70f05e6 0x203640682f905fe 0x15ba40dc5c10f29))) (q (q (w 0x654385459d8b3a 0x207e2c985b2903b 0x172a410c5c10e42 0x1c31888238dae) (w 0xd041a3823a904b 0x1c4118674904f 0x1b741624823876a 0x20a614d82b48dbb)) (q (w 0xb12415c6d70ce9 0x13cc410482d854e 0x20be154823a9043 0x222418c29b05a9) (w 0xd2c11d483380de 0x70c26948358686 0x17562eb85d4906f 0x175e2ec867f0825)))) (q (q (q (w 0x1a3241cc2ad0add 0x20ee325868d8d52 0x1eca41ec2ad0475 0x2036388870f101a) (w 0x105241fc5950add 0x1c82420c475017a 0x14ac1de48438b82 0x14ae2aa855107d2)) (q (w 0x9462aa82510a9d 0x1f3a2a7c43f0b01 0x87c10347cf8af6 0x166c11d484584da) (w 0x212641d82d8908f 0x1c9a301c5dd0c05 0x172c003484b8166 0x177c32245cb8b9a))) (q (q (w 0x15541e885308b9b 0x4fc0c043d18aa2 0x1676203859c8a63 0x18aa2efc2a70581) (w 0x1774326462b8bba 0x1936155800e8c8b 0x8ea426c2c30f6a 0x2e43f9484f83f6)) (q (w 0x17762ee864290a3 0x20b2321c8250465 0x18c4119482585e6 0x19d633a83b48c63) (w 0xcfe1a2833f0475 0x1932416c2fd109a 0x193616482c303a2 0x1b762b3831f0db9)))))) (q (q (q (q (q (w 0xd243fe8567058d 0x16640a08464909b 0x2156279881e90a7 0x14ac42bc5990b65) (w 0xb74103821f07a2 0x21542c185b904e6 0x87e27984ef0096 0xef411d852f09b5)) (q (w 0x81c2cc859b043a 0x16e413982dd0b66 0x13cc277804b0b06 0x17f210ec3a509e2) (w 0x87a1e8c63d0dde 0x2cc395421d843a 0x14be01482c2843f 0x212a31ec2530585))) (q (q (w 0xbcc2ef484b8172 0x216e17987b290b3 0x17f242ec52d09b5 0x1714003485f8fde) (w 0x19fc20a45c58b8e 0xbcc2c145c78bb2 0x18a636886288bb3 0xd542dc45ff8bfe)) (q (w 0x12cc22885808cff 0x87610e840f09de 0x1f0c3e3c7c70861 0x10c2430c57b01de) (w 0x3bc14d88499092 0x217c08e48638af6 0x1052433c41510cb 0x20b4103486990be)))) (q (q (q (w 0x3ae0758120905b 0x21ae2bd835d05b5 0xb4a436c5930b69 0xd54169c2db0ab2) (w 0x15541f483a885b7 0x1094011800e90df 0xb14115856d0556 0x183432681cd049e)) (q (w 0x744202800e90e3 0x20bc30682c50ade 0xeec41684a310e2 0x1b7421f83a9076e) (w 0x7ec17e864d0b0e 0x183427884ef03fe 0xe5c26e44a38096 0x13c62e0877a872f))) (q (q (w 0x21ba2c3c4ef0a9d 0x9b402584f309de 0x176410345878b0e 0x12c25984a30b0e) (w 0x87440d885509de 0x2d409144a390aa 0x215410e881a816b 0x161e036808c843b)) (q (w 0x17663008803056d 0x232306c0e90e81 0xdac2dd464d852e 0x794431877a8dbb) (w 0xb742dc479f8f3e 0x160c3b5879f1007 0x13bc1ce83a50b82 0x128c42a882109e6))))) (q (q (q (q (w 0x128c2a783a88947 0x876277804b043a 0xea442283e90aa9 0x16042c1844705f2) (w 0x87427984ef0096 0x128e2bd8848843b 0x10da3cfc35d1061 0x9d404348218802)) (q (w 0x1b762cd86dc905b 0xd4a417c83b0861 0x16e21a7c34f046e 0x81e025820704e6) (w 0xd4e2cc852b108d 0x16ca41dc7eb056d 0x7ec025884506a6 0x7ee27784f3040e))) (q (q (w 0x7ea103c4430b01 0x13bc2c184f31006 0xd4e1c2842683f7 0x1342277c62b0429) (w 0x20a279c2b90abe 0x11ec20a480384ea 0x21262248584908b 0x17e242ac4430b09)) (q (w 0x160a431c135026e 0x14bc42c486f8a1a 0x101c21a452f854e 0x21ce02986fa90e3) (w 0x8dc15481df0581 0x12402582e890eb 0x21e626384f690ef 0xb1243dc03f025d)))) (q (q (q (w 0x21f606781310042 0x16aa403c807099d 0x1b4435d487f8a36 0x22061fa84bc8d77) (w 0xb9c13681030411 0x201420c488385ca 0x1ace36886b28833 0xb9213ec07d04f9)) (q (w 0x1a2436c46d18406 0x4fe09f8324910b 0x1e12410c43d1041 0x14842d548878a0a) (w 0x4be222812e9113 0xb12445c56b0581 0x1754003488d8ad6 0x223e10282e88bab))) (q (q (w 0x203a448c07d0305 0x76c162480f86de 0x225613b82e49127 0x225e2c9836f0b6a) (w 0xa9c3d9827305d1 0xd0444b823a9133 0x130c273489b868e 0x18f631e82c4913b)) (q (w 0x196218fc31f0add 0x203c3d946598cb6 0x228626184e8913f 0x21a44dc2a71135) (w 0xb92451c03f0086 0x113c2c248a5808e 0x22a62478420914f 0x184a455c0230845))))))) (q (q (q (q (q (q (w 0x14f442346138cb6 0x1caa456c5b90b6e 0x197a19cc7890672 0x197e1c783b51056) (w 0x3fe15380ff0fd9 0x14dc36e87e71159 0x1d3c07b877a8dbb 0x8ec1b585b68fcf)) (q (w 0x9540ef482b908e 0x10c4014025804a 0x3fe17880fe84ab 0x21aa297c2f30a5d) (w 0x1744003480381ee 0x17262e480068ba3 0x25a003c5cf000d 0x18b411940978bde))) (q (q (w 0x8ce31782328b9f 0xa92135c63704d5 0x19c41da42a58c72 0x18b633983b48bdf) (w 0xed2317c6770769 0x19ec1da46378cf2 0x18e6348845e876b 0x131222fc69308bd)) (q (w 0x1aac26246718d5a 0x158636a8560898b 0x1642339c6eb0b21 0x1bc431c45918dd2) (w 0x117e377845e8c73 0x1842300c6a90c01 0x1aa404b46118d52 0x183e32d860e812f)))) (q (q (q (w 0x9aa2f6c65b0bd9 0x1b94333426b8cb6 0x173e37285ce8cb7 0x185a2f7c6e50bdd) (w 0x1b9c34b46178dce 0x172637385c88ccf 0x18b2119c6e70465 0x1b5c2f2462d8dce)) (q (w 0x19ae36b866a8bcb 0x198233bc6cb0d91 0x1b2c33646618d96 0x1e36580068cdb) (w 0x198a317c6cb0c5d 0x1a9434e46638d4a 0x174635285d08cf3 0x17aa31bc6a50c6d))) (q (q (w 0x194c30d45eb8ca6 0x181e32986068c37 0x179a311c6530c45 0xee420f45e78ca6) (w 0x13ce0e184f2883f 0x1f14329c53b0779 0x1a460e184d48cf7 0x1a4e0e187fb0569)) (q (w 0x1f3420185270cf5 0x1ce233dc48f0842 0x1e0a34bc333066a 0x840ef469d8a0e) (w 0x1a4a352c2c50c7a 0x3a349c7ff0d62 0xb5a354c10301fa 0xb5a355c35d01ee))))) (q (q (q (q (w 0x14941a846ad8c8a 0xb2416284db0552 0xd4628a81d3111a 0xb9a364c7f9056d) (w 0xf142fc46cb901e 0x1b5626884d30486 0x207c2db827906e9 0x74416246d78b26)) (q (w 0x10ba373c2a70dcb 0xd743b646e98ae6 0x20ec3e746eb8e82 0xba2377c35d0536) (w 0xa416046f19146 0x5b2014c8750552 0x105a3e6c2c9004a 0x10fc2c247f98fde))) (q (q (w 0x7a40f786428ff7 0x21d62c985b690d7 0xa615480290585 0x48a446c0c5001d) (w 0x7b444e48af815e 0x4fe154813e9163 0x1052459c2a10c85 0xa8c16b48b58166)) (q (w 0x204a070c0e1116f 0x37c08e481388ce 0x165c2d640df8152 0xf54016839a9173) (w 0x22f60f684e89177 0x121c1de48bf8986 0xf6634085ad07b2 0x482053c0a70ba1)))) (q (q (q (w 0x147a072c04f01ca 0x147a460c5ef0d7e 0x175433248c38486 0x9f21c6c01b071a) (w 0x14dc40f427d86da 0x21d2463c777118b 0xe1c2eb48c986e2 0x232e01b84e88baf)) (q (w 0x98e131825f1139 0x233602880b70245 0x15fc26886b30dbd 0x139236fc5710986) (w 0xd446548cf87ce 0x234630186e29197 0xb52469c3710b6d 0x130c26748d586aa))) (q (q (w 0xf0c1e484d491af 0xb1c2b385ac91b3 0xe36208838c91b7 0x56246ec3c9099d) (w 0x15c445048df8656 0x3ae02780ea8ae3 0x16ea450c0a90829 0x14dc27d48e18a6e)) (q (w 0x238e033815a89f7 0x207a472c0e705b1 0x14a434048e78a76 0xa411d4347868e) (w 0x23ae0f282ec91d3 0x23b614082850c65 0x23be29c820309ed 0xd1c478c80f0b6d)))))) (q (q (q (q (q (w 0x23d63d788f38b26 0x207a474c82711d1 0x1ebc1a388e90a7a 0xef2474c8f5060e) (w 0x23a247ac49f0916 0x170c10681170b82 0x23de2bc88b091d3 0x140c45883e309d1)) (q (w 0x23e60f685790986 0xa8415183630c85 0x239607388e505a6 0x6fc10a824309a1) (w 0x191431586b111ca 0x10e2472c6bd0d72 0x1e2247dc0dd073a 0x23fe2e088fd91e6))) (q (q (w 0x108421183d30735 0x22c2480c00b0192 0x130c2bc81ed11ca 0x14cc29b87850a06) (w 0x1d042e08789103e 0x22c63b6804f00a2 0x21d440f82791055 0x17043c488e5868e)) (q (w 0x23fc3c188b11207 0x24162e087889163 0x77a47fc8ff0ed9 0x77e17985df0a5e) (w 0x16aa297c5c10f55 0x177e11d88270a52 0x39406f88cd0b95 0x16cc2b184f681cb)))) (q (q (q (w 0x13d2483c50d0a6e 0x14dc10e85b30ac6 0x1af210ec50d120e 0x242616a89078c8a) (w 0xb4a485c3731159 0x24123dec1210f7a 0x1d02486c35510ea 0x24343de80e71206)) (q (w 0x240e10e878503da 0x23a22e6c5cd0c49 0x22c647f88b11206 0x482474c3491001) (w 0x23fe10c85ff8bfe 0x22f2458c1a31161 0x940b148bd8af2 0xa440464903858e))) (q (q (w 0x21fe193887e811b 0x243629384990fa1 0x243e29e83730b69 0x77e179889b03bd) (w 0x77c2d5825710b1 0x77e17985931136 0x21d2488c8e70779 0x243c415491386aa)) (q (w 0x245e1ea839a922b 0x15e41ad81f105a9 0x246e0fb82e49233 0xb4a48ec4c30e69) (w 0x106a48fc0e706ba 0x13da490c38b016e 0xeaa0fdc4f503f6 0x13b627683ed87da))))) (q (q (q (q (w 0x1612491c09f0291 0x9dc2da4925888e 0x24a62df875c924f 0x16ca495c5210b51) (w 0xf1c0ae492d89da 0x24c602e8130925f 0xe3a499c0f70dd1 0x136a49ac5c50cba)) (q (w 0x160a49bc52503b2 0x131c26c49398a26 0x9b4043450b8a16 0x9e444a493b80fa) (w 0x24f62bb842e912b 0x229615388a510b5 0x13a249fc0470411 0x2254423468b8d16))) (q (q (w 0x250640785b90b6e 0x822138c2710b71 0x201c20b494384da 0x251606a8892900f) (w 0x22ca446c0d51119 0xb4c16b80e103e2 0x251e22c84149167 0x4724a4c0ef0861)) (q (w 0x252e15b86410c02 0x4724a6c0b10239 0x14f42dc494f8346 0x16e413d818292a3) (w 0x255629e85b292a7 0xb224abc3ff0975 0x16ca4acc2fb03a6 0x11043e9495b8a6e)))) (q (q (q (w 0x1c40af47d38802 0x57e29d85b880e3 0x10924aec0bd056d 0x164c40c44d789ae) (w 0x1ab6356868e92bf 0x243a4b0c3270fc5 0x10fc21b49638b26 0x259e17f82c292cb)) (q (w 0x25a6369863b056d 0x108e21083d30845 0x16024b5c44d0b09 0x25be221896d8a26) (w 0x25c621a8049086d 0x25ce263853709e9 0x5f62db817d0971 0x160a4bac1ab0971))) (q (q (w 0x25e617e89778a2e 0x25c24bdc29b056d 0x141c2bf497d8aca 0x25fe2ba857e8a0f) (w 0x141a210c4050841 0x9bc2a945078aea 0x260e2cc84649303 0x16224c2c2ff0b09)) (q (w 0x101c4b849878a2e 0x262e2c988889313 0x263628b83010b05 0x263e2c983491111) (w 0x10d229fc53f0aa1 0x101c21b49918756 0x265622785889327 0xba24cbc48f0fa1)))))))) (q (q (q (q (q (q (q (w 0x34c162499983fe 0x267617c85849337 0xb124cfc2f912d5 0xbb24d0c1d30186) (w 0xbbc16149a386e2 0x1e642bb87a8934b 0x269e05c87c28f33 0x4fa4d4c7cb05b1)) (q (w 0x8ec423833f06d6 0x30c067800e827f 0x125403781649357 0xd5c049864282cb) (w 0x246616a891905b2 0x26b60e982a90581 0x7724d7c4490b01 0x136c26c8253005a))) (q (q (w 0x14843fa85a90ac6 0x94e0d1881c83bb 0x207605680bf0ba9 0x205624184071029) (w 0x21b24d8c5650b6d 0xc6411d49b3901e 0x26d62d685a904b2 0x10e24a6c1871299)) (q (w 0x10c24dbc105088a 0x191434482d90072 0x26e607c86e30db2 0x10ba4ddc3df0745) (w 0x15fa4dec64b0d1a 0x1612468c11d11a2 0x36437249bf85e6 0x74400f822681b3)))) (q (q (q (w 0x21e610188788dcb 0x23a4e0c533103d 0x1a02047c3ff036e 0xd0436b49c38a4e) (w 0x6dc1ff84bc938b 0x272629b886c938f 0xe62492c2ff1249 0xbfc4b549cb87aa)) (q (w 0x145c17b858292d7 0x273e17c88a6939b 0x1af21a9c0a506a5 0x201420a49d18bba) (w 0x27562b185b293a7 0x7ee286853703f6 0xe62286c3271025 0x14a42d7402d805a))) (q (q (w 0x229617988a49027 0x1b9a4b2c40112c9 0x14042b846e785de 0x275e2b9857e8ae3) (w 0x26820b2c1b502c9 0x121c20f49a185f6 0x1aae2bd86aa883f 0x252236fc5010dbd)) (q (w 0x15ec4dc49498af6 0x26a62bd89a89373 0x23da155c2ab1341 0x101448048f78a06) (w 0x175e23b85d69203 0xed20eec51303b9 0x20da234c46908e2 0x2bc05348378986))))) (q (q (q (q (w 0x236c2b284d6814f 0xd2424e85ad0b5e 0x22ec21240af81ae 0x1ff446d85af0aca) (w 0x127624e80d70692 0x1c4a26bc8870ea9 0x1b242bf488790e6 0x24c46586428d93)) (q (w 0xae415a82610616 0x177441882d9042a 0x15e414d86450c56 0x90415a426183da) (w 0x18ac2ee8261042a 0x852120c1ed0536 0x140c13182690b9a 0x98647b81ed0af2))) (q (q (w 0x6c46580930ba1 0x1eec15c84d305b2 0x189c31287ff0d62 0x70c2bc84c30536) (w 0xae2134c1ed0a06 0xa6c2ee82410026 0x230c2c585608483 0x134c26886d5078a)) (q (w 0x85c10a82410d6a 0x18cc2e786bf04d2 0x15e40f6850311f2 0x70c14d82610986) (w 0x9a62c7856084c3 0xf14460858d0ac1 0x1344121826104d2 0x23e412086b509a6)))) (q (q (q (w 0x7b42818217042a 0x14d2120c4c30af2 0x71c15c42438d8e 0x105440282ba838f) (w 0x16a42d58467064e 0x165424587fc84c3 0xc2e1ea85ae84d3 0xf563dd86891351)) (q (w 0x158626d83d30059 0x4722e6c4530971 0x3bc08f45cf8f92 0x120c24983bc8c4f) (w 0x9644da88ac8c87 0x1f8c2d4881f0a7a 0x164c47386430d7f 0x1b5622289c68d8f))) (q (q (w 0x1c843bd80ff0e9d 0xe7c41147c98ed6 0x24f421680e31197 0x18b435084b091b7) (w 0x26a6203843a9343 0x24d41da846b0825 0xa8c16c49c78baa 0x17c406049d981e6)) (q (w 0x8fc0e540c18b8a 0x17c60678930847f 0x3bc28383d50db1 0x221644289d687ab) (w 0xe6c21246e98dd2 0x15cc2ba87708737 0x1de42bd879c8aeb 0x67439145758aea)))))) (q (q (q (q (q (w 0x64c37a419d8dee 0x12ea0c5c19d0316 0x13ca0c9c3fb092a 0x1b8c36d85dd0d62) (w 0x26920cec0b90afe 0x10421c457f854e 0x12b4217403d807a 0x19bc1d1404181d2)) (q (w 0xcc05b87718baa 0x1de606f8121023a 0x172405b8389082d 0xe41d186690c5a) (w 0x1de40b882d301c2 0x180c3f786891292 0x1b6c36c84ad0c8a 0x3a44eb86e90dc6))) (q (q (w 0x3a40c781208713 0x1c7c220879c8cd3 0x10fc22687168883 0x111c38a44418882) (w 0x11062be84410f16 0x20dc26883c50a3d 0x17823bcc1c30986 0x174430c45e18b8a)) (q (w 0x3bc2e7479d8392 0x157c27348378af6 0x269635b82d91263 0xf4c18549db8c8a) (w 0x8a401082228617 0x2e4058872c8453 0x96c12c816c93bb 0x277e178889884b7)))) (q (q (q (w 0x27861f485370755 0x173a2f9c5c90be5 0xd322e7c18f01d2 0x3024f1c2350472) (w 0x129c33a40c18126 0x7dc41e44a78952 0x16ea175c2eb0d96 0xccc4ae483d901e)) (q (w 0x36617780d893cb 0xa6c2bd80ef05ad 0x27a628484f693cf 0x19ae33a866b0745) (w 0x13be28384ef0dc5 0xb4a283c1ed1061 0x482418c1ed01ce 0x7b41ea49eb831a))) (q (q (w 0x27b60f6821887ab 0xb9e172893f05cd 0x21ea49fc02b0731 0xc9c163487b808e) (w 0x27c624884ba93df 0xb4a4f9c2a705c9 0x21aa4fac5710856 0x86a4fbc29d053e)) (q (w 0x178402a49f98382 0x7b44fa83d48bc3 0x1b6435b86e30c8a 0x406080843887ab) (w 0xad24fdc04b0755 0x70c15a49fd8fd6 0x11602283aa93ff 0x27f614d81c313f9))))) (q (q (q (q (w 0x86a500c2a105a9 0x134a501c1bf050a 0x15c20e2c1c50716 0x17520f7c1ef0742) (w 0x1eca502c0e301da 0xcc4a44a0785de 0x282e01c85d49413 0x139a09cc3130271)) (q (w 0x1f2c35543138ab6 0x23aa2adc4ab01ee 0x18ac15a82150532 0x3b408f47cb8bba) (w 0xe410c4a0d809e 0x28461d18033141f 0x1ba421680370181 0x275c36c86890ae6))) (q (q (w 0x63c07488d09427 0x24d42094a158ae6 0x17541d08430942f 0x11642094a19940a) (w 0x286e33283b5071e 0x60c02182750411 0x6ac4d18371143b 0x1cd44af87ac943f)) (q (w 0xc5c31c4a218f46 0x163c26786d3071a 0x1b0c26188db0a3e 0x1a2405480b71432) (w 0xe1c46e8412871b 0x8641c6886a899f 0x1a2449e811b1406 0x1c8a1c6c0a9016e)))) (q (q (q (w 0x1e9a2c7c7291346 0xf8c29a48dd91e6 0x1b7c107889d0ae2 0x98c36186cf1186) (w 0x1a242b98a19041f 0x2a405b86d90d6e 0x1fbc35884c3099e 0x2132131c9d70db6)) (q (w 0x14d42734571892e 0x236c1cf88ce909b 0x233e0d585cc9187 0x15a49ec1af12ad) (w 0x230c33a4a238342 0x230e35b86890b96 0x2896317869b08fd 0x28144a3869f08fd))) (q (q (w 0x1b643448431085a 0x1fbc20a84170786 0xecc23f4a278db6 0x19bc34f8a111453) (w 0x237646e87729457 0x664516c80b0e55 0x119c37186030246 0x275c36d87ef082a)) (q (w 0xffc0d784be945f 0x16fc3c48a2f10e6 0x10a4229841508ce 0x1d0420781170afa) (w 0x1b6c3f78781142a 0x16fc23f4a2f93ae 0x28be2e18a2e9463 0x28ce1da85e700ad))))))) (q (q (q (q (q (q (w 0x1d4c2df88f30eb9 0x194c2dc4a2f945e 0x64c2b8877b06e2 0x232439c46538b7e) (w 0x16fc3298729146b 0x1c8c2b8874e8ca7 0x6ec46e85bf0ca6 0x147c1c186df030a)) (q (w 0xa94188822f061a 0x19641c6845d0da6 0x174405286e30c56 0x10422b8a190d86) (w 0x2a405985bf1186 0x28bc05b86b703de 0x1b6c3f786b1099e 0x1b6434482b10986))) (q (q (w 0x98a188c57313ae 0x98e51783110b7e 0x1754218804f141d 0xcf41c14311940a) (w 0x8640fa823104ca 0x99608c811b1406 0xcf621883e10745 0x193c30e8265085e)) (q (w 0x19bc05985cb0b92 0x99605b80a90622 0x10bc21883e11421 0x3b42df8264871b) (w 0x15cc188866f071a 0x1a24371862b0cb2 0x2a405b89d70db2 0x1eb21c6c2b104cb)))) (q (q (q (w 0x16e222bc7350ae2 0x1d3c327c53706e2 0xdc44e446538ef6 0x15c439487231187) (w 0x1e8a22bc4570ca6 0x1dcc3a387a71186 0x3a410b81bb08ae 0x18ac37484578236)) (q (w 0x2cc05289d70dc6 0xcf405284569187 0x19bc30e81f51186 0x18ac2b985d50b92) (w 0x275c36c86890dc6 0xa0405480b70166 0x13c1c08120867b 0x1b8c301833d01da))) (q (q (w 0x98c2df838d13ae 0x24a2131c5c3145e 0x1c9419ec75712be 0x170c1318a2f0166) (w 0x7b44ec882284c7 0xf0c1c58a090cd6 0x105420b8627128e 0x1fbc37186030c8a)) (q (w 0x10bc4a483e10db6 0x275c36c868901de 0xd6c121438d8ae6 0x7bc1ea88f70b96) (w 0x1dc2121c6d90d6e 0x2a405b83d587c2 0xb4c1bc821888af 0x115c07581eb009e))))) (q (q (q (q (w 0xe3405b80a90486 0x1b8c31586030c8a 0x3bc217894907c2 0x15cc4eb86d90d12) (w 0x6845048a3281d7 0x189c4a383c30716 0xf8420a84170f86 0x15cc077842f1292)) (q (w 0x172c253833c8487 0x1ac426183a1099e 0x15cc077842f1292 0x2cc39280a9016e) (w 0x1fbc36c86890486 0x275c37186030db6 0x252219ec26301d6 0x15cc077842f07aa))) (q (q (w 0x1a2412180a9016e 0x180c36d87ef0db2 0x98c07589d70dc6 0xdec1694243867a) (w 0x90c50480390242 0x1a2413180ef1292 0x1b8c36c86450c06 0x97c0fa424393ae)) (q (w 0x17ba131c2170436 0x11fc513869507c2 0x105420b83c3128e 0x47a19ec6db0fde) (w 0xde650285d5009e 0x10c41eac039042d 0x25a461c0ed009e 0xa8c0cb818d0272)))) (q (q (q (w 0x179c2ea805701c2 0xe2c50483b50c0e 0x1f0c31389470786 0x25241f08415082e) (w 0x3862b980ef085e 0x65e0e5822f0549 0x3b4313c0e31269 0x1ca2494c3c311bb)) (q (w 0x86a4c7c775131e 0x744668a0f8702 0xa9c4d14a11802a 0x24a2513c77b0e9e) (w 0x180c20a84171422 0x1b6c3f786e30c56 0xe0a517c6e913ae 0x8bc116824506ca))) (q (q (w 0x1d1a1b2c23f0396 0xd243f189a3092e 0xd264c782a70b1e 0x7941a485bf144d) (w 0x18642e18365042e 0x46c2e485d10ca2 0x28bc05980b70232 0x18ac32c82430562)) (q (w 0x38c07780dd0dc6 0x275c37480e901da 0x46e31182628233 0x54315801d141d) (w 0x28341e18627119a 0x1b8c3018243082e 0x275c36d87ef082a 0xd961c088cc8693)))))) (q (q (q (q (q (w 0x47c1f080510cbd 0x251c1e183490862 0x90c2b98415082e 0x1b6c3f786e30c06) (w 0x4644eb86d90d12 0x2cc2538a308693 0x2a42e286950b96 0x129e22c80ed016e)) (q (w 0x129c1d784710961 0x1a84074811908b2 0xd2405b80a90b92 0x3a4258447181da) (w 0x170c07685c90d42 0x104c46e83af0762 0x1b6c3f7824308e2 0x2a405b811913ae))) (q (q (w 0x8fc46144718692 0xc4630d83110baa 0x1fbc25883b11435 0x1a9c21883e10db6) (w 0x1a2405b80a90622 0x275c371862b0db2 0xd2423881190ae6 0x85a121c2b10486)) (q (w 0x18640f689ed047e 0x90a188c5d10ee2 0x23f43b642438b86 0x7b440144a78b7e) (w 0x19a40278771094e 0x1b8c30186450486 0xf841a480a9016e 0x1b6434484710862)))) (q (q (q (w 0x46608c857313ae 0x90e10b823f0431 0x1d521a4c0151269 0x5432f41198232) (w 0x11c6218811f07c2 0x105c1e1842f128e 0xec425844a7882a 0xcc43bc4623875e)) (q (w 0x1cf2328c1c30576 0xa64328875f0fda 0x116c3b884c30da6 0x19462b9847f0766) (w 0x6740e185a50575 0x17742df8650833b 0x3b407780dd0d62 0x105420b83c301d2))) (q (q (w 0x1b0c34f86db0fde 0x1a242b9842d06f2 0x180c37480e30db2 0x16960a589d70dc6) (w 0x1fbc20b89290829 0x169437489d70db6 0x1cf4464876a8b4b 0xccc15d48c38ebe)) (q (w 0x230c46ec1c3119b 0x37435885dd0ca2 0x10541e180e901de 0xde4361869f01da) (w 0x1b643448573085a 0x1b8c30186e901c6 0x275c36d87ef082e 0x21140ce872686f3))))) (q (q (q (q (w 0x1b8c2ee857306f2 0x275c36d87ef082a 0x28d439143798b4a 0xde449a45a58e52) (w 0xf0c37480ed01c6 0x1b6c3f78415082e 0x180c20b8a1113ae 0x1b6c3f786e30c56)) (q (w 0x16fc461437993ae 0xc241bc80b90ca3 0x46437480e901de 0x230a1bcc57d022e) (w 0xccc19e438d871a 0x17742b981c30576 0xe3219ec9d70dc6 0x11c219ec33d142a))) (q (q (w 0xe3650686890c4e 0x180c36c8573067a 0x105c1e189470dc6 0x275c36d87ef082a) (w 0x15cc0ce8760867b 0xcf420a86e30bba 0x275c36d87ef06f2 0x251c1c6419d8232)) (q (w 0x67420a84170786 0x1fbc37186030ae6 0xde44eb86d90db6 0x2e407488c2833b) (w 0x104461433d81d6 0x13c33488c2871b 0x15cc1c683b50baa 0x1be40c28956871b)))) (q (q (q (w 0x994027828b0242 0xe3426784c308ae 0x125c19e843107c2 0x1b8c30185730ed6) (w 0x1a2436d86b10fde 0x2a442589d70db2 0x16fc07580b90eca 0x164c3ea85a881d7)) (q (w 0x1d94425876b092e 0xde42df80b901d6 0xd92075c19d0232 0x105c00e821b0c06) (w 0x18ac36d87ef016e 0x3ac02889d70dc6 0xcd436440eb8b86 0x23243f6875d0532))) (q (q (w 0x1d4405c8309033b 0x3bc3a980dd0ae6 0x46437480e90e76 0x996075857d022e) (w 0x47c46880331445 0x15cc2f38a050862 0x10c406e819c867b 0x1d4c19e83b507c2)) (q (w 0x1b842b9838b01c2 0x1a2437186030c8a 0x105420b83c30db2 0x1b6c3f78265128e) (w 0x285439d830913ae 0x1d4405c857d022e 0x1d4a132c0eb0232 0x129c06e80ef033a))))))))) (q (q (q (q (q (q (q (q (w 0xc2450a873b04ca 0x1a2437186030ae6 0x3ac3a880b90db2 0x4644eb86db0fde) (w 0x1c8208cc57d022e 0x1c3c38c870912be 0x1e240658570833b 0x1b7c0dd82658e56)) (q (w 0x1b04152822f0a3e 0x130c36980950ba2 0x194c40585a4867b 0xcf43b88a2101e2) (w 0x10b401b83c308ce 0xcf60ce85730d12 0xd96398880b0f4d 0xd9219ec467067a))) (q (q (w 0x23b410a81bb04ca 0x130c0f686d30542 0xcf407985d10ee2 0x1a24216803708ce) (w 0x11ac3b0819d0ae6 0x4641d9845b08da 0x1b8c31586d90dd2 0x1c2a132c38b13ae)) (q (w 0x3cc07887111192 0x1c44499870a867b 0x150c43689b306e6 0x17541da839f0e3a) (w 0x1f943f18827067a 0xcf62b9842d006e 0x1d021b2c5bf0e41 0x1d1a1bcc76d1192)))) (q (q (q (w 0x1f221c6c77301fe 0x115e07980f106f2 0x10541e183b50baa 0x1fbc20b838b006e) (w 0x1e12238c9d70db6 0x16963c48571918a 0x105c1328471073e 0x1ba436d87ef082a)) (q (w 0x1b64344842d0232 0x209a132c57313ae 0x11c62c985ad121e 0x16fc13245e78e8e) (w 0x119c3f0872084cb 0x1fbc20a85bf0e36 0x102a313c9d70db6 0x24d2205c0cb05e2))) (q (q (w 0x115e1e1803708ae 0x1dea329c2f105d1 0x1d9a364c653131e 0x1b2236fc76b0fc2) (w 0x116c23686d30532 0x218c1ac81788d93 0x11fc07d80770312 0x17e434a85f50bd6)) (q (w 0x1de2f78675076a 0x85c271811b0ce1 0xd6409a81788237 0x174c23f80fb0312) (w 0x187431086670466 0x1dc1f2839f04c6 0xdc06e811b0d92 0xa2c10b81e504be))))) (q (q (q (q (w 0x169203bc21b050a 0x85c36f807703da 0x115c0018015003a 0x1b8c309862b0dd2) (w 0x1a2421683c308ce 0x16fc2b989d70db2 0x1b6c3f78415082e 0x464132862713ae)) (q (w 0x1f843fe873280ef 0x170c03b411b8b26 0x8ce10284f880ef 0x2ec23684791045) (w 0x4c00c821a84bf 0x1c84178877a84cb 0x1dcc40c872888af 0xa9c32944f98b26))) (q (q (w 0x167c0ce84f90b4b 0x17ae0da89568ba7 0x17d638c87090de6 0x16fc313c5a50ef5) (w 0xa2c0f285d30bea 0x4c00c8265042e 0x1ba406e84671426 0x4e4eb86e30c56)) (q (w 0x23b410c808500a9 0x5e41af835903ea 0x97c1ef83e5073e 0x17242e885e30c3a) (w 0x54c0aa814f0be6 0x18ac04980130176 0xdc37185ed0c26 0x275c36c8689085a)))) (q (q (q (w 0x255a009c6e90ae6 0x1c8c37a8055835a 0x67440581558e62 0x15438343df8b3e) (w 0x1bea2e9c74f0f4e 0x1e040d985e392ae 0x99414585f502aa 0x1b8c31584671426)) (q (w 0x1b6434480131266 0x6dc37b415593ae 0x119c2f14667835a 0x19c234ac28b0cce) (w 0x97c31881bf073e 0xb442c882150da6 0xe0c1ab835b059a 0x11ec236815702a6))) (q (q (w 0x2ec2e885cb0baa 0x179a0a9c0370126 0x24cc233833d0d2a 0x54c05d847908da) (w 0x19643158689085a 0x1ba44eb86d90dc6 0x174c39041578ae6 0x11ec0a9828b02ae)) (q (w 0x464009893302aa 0x1964374846700ee 0x1a2421686e30c56 0x4e2b989d70db2) (w 0xaea0abc2830c61 0x147a141c1bd0662 0x13cc15d82498492 0x143434945d38386)))))) (q (q (q (q (q (w 0x24d2286c4130d22 0x24d2348c3c30386 0x1a4415d85a30ba6 0x1b8c2ee85d50d86) (w 0x105420b83c30d62 0x10b401b86db0fde 0x15cc4eb86d90d12 0x23243a445d38dd2)) (q (w 0x1fd434ac7750d23 0xfd41fd83bc8d93 0x16640d684bb0e4f 0x1c843a783710b6e) (w 0x168c36487a70ef6 0xae415b81c3064e 0x168e233829f01e2 0x5415d837d0435))) (q (q (w 0x105c2d185d30382 0x177436d87ef082a 0x1ba44eb86e30c56 0x1a6c330838e8b47) (w 0x1da2e9c3c308fe 0x1e0a2d1c1190b46 0x70c3c486618fc2 0x1dea364c5bf08ce)) (q (w 0xe0c1aa86610f96 0x23b410d85e10322 0x18ac32c829d0566 0x28aa39dc5bf0ba2) (w 0x8544358771075e 0xad41be83310652 0x2b405f80bd0e76 0x275c37185dd0c56)))) (q (q (q (w 0x1cee2df8467103a 0x236426a82490d25 0x1ac406e86c90e76 0x2fc2f989d70db6) (w 0xdc40e86c3015a 0x19d2124c5bf0822 0x55a26ac47708d6 0x125c3994157850e)) (q (w 0x125c39542878f42 0x1e2433086c98f02 0x117a330c5bf017a 0xe7c1c183b502e6) (w 0x8b42f081f50322 0x23b428f821b042a 0x157c14e82b309a2 0x1b8c31586590aba))) (q (q (w 0x187436185d10be6 0x1ac40e180370b92 0x99c04241f58db6 0x1a431885e11376) (w 0xca410d82150ef2 0xad41be837f0662 0x19840e1838703ea 0x177431580bd0b7e)) (q (w 0x19bc35886e30bda 0x172c2f4881d0d86 0x104c05f80ad006e 0x1b64344842d0492) (w 0x1b6c3f786e90ae6 0x1784131406993ae 0x168c08c806883eb 0x119c00986de80d3))))) (q (q (q (q (w 0xe0c0b9815a8493 0x8fc19b824702e7 0x21aa11fc1890396 0x5d41c183370656) (w 0x86c10a85e1010a 0x4d40ad40858312 0x1dc4042837d11da 0x24d41d783c1078e)) (q (w 0x17440c48619047e 0x104c00d80c10be6 0x16fc03481190492 0x18ac32c85a30126) (w 0x1fbc37185ed0c1e 0x1a2421680370db6 0x1ba42b989d70db2 0x1da41aa89c8810b))) (q (q (w 0x1dac1f2839f02f2 0x24c009814f04be 0x10b401b86e30c26 0x15cc4eb86d90d12) (w 0xd7c318414f8dd2 0x178410c417586b2 0x18c40bc807504ce 0x6241c1832b029a)) (q (w 0x238a03ac5cb02ea 0xdf4476828b026a 0x53c209838700ea 0x172c2e881890bd2) (w 0x640df80c10be6 0x24c2df80690232 0x184c31586590b46 0x1b6c3f786e30c1e)))) (q (q (q (w 0x1b64344842d006e 0x214374857313ae 0xa2c04786f88033 0x85c10a804d04fe) (w 0x14dc27e81e504aa 0x130426188e70ed2 0x1d7c3b584d31192 0x4c20887650e1e)) (q (w 0x16fc03485a30232 0x1b6c35886e30c56 0x1b64344842d073a 0x64042857313ae) (w 0xcdc03281728027 0x24c10d80750bc2 0x83c0fa40658312 0x172430e80650516))) (q (q (w 0xe1c06085f30baa 0x6400984130036 0x1adc2168037010a 0x184c30787ef0d12) (w 0x1b6404986590c56 0x275c37486e30db6 0x168c08c85730b7e 0xcbc2d3401380d2)) (q (w 0xebc51440198b1a 0x8540f3863080cb 0xdf4198832900d3 0x24d203ac29b056a) (w 0x21620a84170786 0x285a047c1ed1231 0x1dc4060c3af00ca 0x70c0de8085011e))))))) (q (q (q (q (q (q (w 0x19142df89e500ea 0x1fbc37185dd0c56 0x15cc4eb829b0db6 0x1d62ea869f0b96) (w 0x53e22d830f0ce5 0x1d607c80f300e9 0x5ce05f81c10fe5 0xcc419488ed00d1)) (q (w 0x302034c29b056a 0x1d2060c5d50d3e 0x275c37185dd02e6 0x1ea436e874880eb) (w 0x24d40a9841282eb 0x8540f68771075e 0x3cc2e886190396 0x66c0ad417981f2))) (q (q (w 0xec4188813b0bc2 0x54c2098935075e 0x196407b86d90ae6 0x1fbc371860f0c56) (w 0x172c30289d70db6 0x91412380f901e6 0x10b45098179045e 0x18ac36d87ef0d12)) (q (w 0x275c36c86e30cb2 0x1b4a09dc5730dd2 0x1dc426283b30ce6 0x4ec10a81ed059e) (w 0x18ac32c8179045e 0x10b436d87ef0dc6 0x15cc4eb86d90d12 0x3cc2e885d51426)))) (q (q (q (w 0x92209dc6e901f2 0x1b64344842d00ea 0x4c374857313ae 0xc441d789350826) (w 0x18ac09d828b0bc2 0x1dc36d87ef0dc6 0x1b64344842d00ea 0x464079857313ae)) (q (w 0x4ee00986e901f2 0x8b42d385350625 0x55c10a81cb048a 0xc4400c81ed0bc2) (w 0x24d41d783c50ee2 0x18ac09d847b0826 0x1b6c37687ef0dc6 0x1d403b8a130d6e))) (q (q (w 0x275c36c8689085a 0x175436785cb0ae6 0x46407985d10c32 0x6600986e901f2) (w 0x18e409dc14d0705 0x23c0cd855d059a 0x17840df825f076a 0x130c4f684ef099e)) (q (w 0x5362ea877103da 0xb34167826b0c61 0x190c2f141578542 0x66c3c0878907ba) (w 0xc541878383030a 0x3cc07c85d50ce6 0xcac1c1415b8766 0x79c168819b0c62))))) (q (q (q (q (w 0x133410d82150bc2 0x172c0ab815b0da6 0x640a683e507c6 0x3cc07c86450d62) (w 0x196431581530826 0x1d403b8a130dc6 0x1ba436c8689085a 0x1b6c3f785730232)) (q (w 0xe0a0a6c01313ae 0x8542f082d10336 0x5340df83371406 0x18ac32c80f901e6) (w 0x1dc08c8a130dc6 0x1b64344842d00ea 0x4c374857313ae 0x14d447b414d8032))) (q (q (w 0x54e2ea86cf0ee2 0x178c333833d0e1d 0x1e2432183b3075e 0xa040a9878107ba) (w 0x10b403a86b701ee 0x15cc4eb86d90d12 0x3e40a6828b0032 0x4c37480f30232)) (q (w 0xb5418a86d28033 0x662df8018829b 0x1be43b280550e79 0x17d4233828b02aa) (w 0x2ec20984670516 0x1dc00c801b04ca 0x1fbc344842d00ea 0x1b6c36c80f70c56)))) (q (q (q (w 0x4c4eb86e90dc6 0x27e2009c1190ae6 0x4a00cc9350692 0x233423f40138b86) (w 0x18bc2ea869b0382 0x12bc07880f5076a 0x1e2423387e10d2a 0x1d614e88ec80ab)) (q (w 0xccc4f281890706 0x1a6c43a847f06aa 0x1f8434a86370c5e 0x10c41f0878908ce) (w 0x177432c857300aa 0x251c36c86890dc6 0x1fbc20b84150786 0x1a5202ac9d70db6))) (q (q (w 0x10c10440778fc2 0x6403a82b882a7 0x197c00180010382 0x18ac02a84a90c6e) (w 0xf0c4a386e30bba 0x1b6c3f78417082a 0x20d42d7401993ae 0x12ec02ac53d0a92)) (q (w 0x1ccc14381b3103e 0x1b2203ac7a10e36 0x2f403a87e1017a 0x554255837882ab) (w 0x46400980190f12 0x12a433c80648033 0x147c46083330d82 0x251c14182bb11b2)))))) (q (q (q (q (q (w 0x5560e1841509e6 0xf520abc1ad0e45 0x3d4218815b8066 0x12bc25683b5103a) (w 0x3d60e1838706f2 0x3d435887ef0a19 0x1b8c31586db0ae6 0x3d64eb86d90d12)) (q (w 0x1e220bcc031042d 0x1fbc358815501ea 0x275c37185dd0db6 0xd40bc40f58026) (w 0x620aac15b0862 0x1f8403a401981ea 0x3d6079809680eb 0x5cc3708151010a))) (q (q (w 0x105414d82b71372 0x1b8c2ee86db0fde 0x12a432f415b93ae 0x251c1e1815b0ba6) (w 0x1b6c3f78415082e 0x275c37185dd02e6 0x1a9c06084b082b7 0x23c33886d308ba)) (q (w 0x19143558069037a 0x1b6436d87ef0c56 0x174440e80bd0ae6 0x26e40ad80ad0b96) (w 0x1b8c2ee81730536 0x170c00c801313ae 0x17442e58068811f 0x23c0e187f3015a)))) (q (q (q (w 0x6414d81731372 0x275c37185dd0c56 0x131c29b89e88033 0x662df801880d3) (w 0xf8425780fb0861 0x207400383b50bee 0x13aa003c0ad017e 0xe040ac408f83da)) (q (w 0x86c317869b08fe 0xa9418b830d096a 0xc00e8015002e 0x18dc2f7865d071e) (w 0x251c371860f0c56 0x1fbc20a84170786 0x98a001c9d70db6 0x17dc00e80150c3e))) (q (q (w 0x139404a80fb0be6 0xf841f384af0862 0x1a242af85730006 0x105c371862b0d6e) (w 0xe4eb86db0fde 0xe3a04ac619032d 0x40aa80950cc6 0x105c1e18003000a)) (q (w 0x1b6c31587ef082a 0x1a242b989d70dc6 0xe00c80130232 0xe00186d913ad) (w 0x25609980f1012d 0xa14476886311bd 0x98c10b821b03d2 0x175400e8015002e))))) (q (q (q (q (w 0x1a842588189012a 0x18b41da8a250c42 0x1f2200bc3c30c6e 0x119c00b84af00ee) (w 0x18ac37080190232 0x251c00186e30c1e 0x1fbc20a84170026 0x1862001c9d70db6)) (q (w 0xd4121838f0cc6 0x41f084310062 0xc000865f002f 0x105420b89470786) (w 0x1b6431587ef0d12 0x15cc4eb86e30db6 0x1052000c0190026 0x275c36d87ef096a))) (q (q (w 0x227a000c0130002 0xa9c449863d0d52 0x1c843d5877b08ae 0x124c48840038ed6) (w 0x1d9436f80318906 0xc479876c806b 0x2940018035014a 0x1de1c687188007)) (q (w 0x97a04ac56309b1 0x46400140978156 0x62e180010032 0x200c21881ed0cd5) (w 0x200c0f580f7095e 0x1a2437186450ae6 0x105c1e189470db2 0x275c36d87ef082a)))) (q (q (q (w 0x3062a1881e8007 0x16a412c892b02e9 0x23c078c5930b5a 0x26841f080fb87ce) (w 0x55607988b68267 0x1b6435b85730265 0x7400a82168267 0x4ca0acc9d90baa)) (q (w 0x105c1e18467128e 0x275c36d87ef082a 0x1da2001c7890006 0x1dc2099c76700d2) (w 0x25c08d415b8036 0x4cc0ad841308ce 0x5540f281eb03da 0x1b8c322835d1006))) (q (q (w 0x3dc21886db0fde 0x15cc4eb86d90d12 0x1eb2099c4af0006 0x200c0f281ed00d2) (w 0x1b8c32281330f56 0xcc121413393ae 0x10c20b9c1eb02b7 0x172407c81eb02b6)) (q (w 0x6401a415b8c2e 0x5d60f683a2806b 0x19740b981590cb6 0xec450d838f0c36) (w 0x1b8c31586450ae6 0x6c4eb86db0fde 0x157c46a85b882b3 0x7b404784e90a66)))))))) (q (q (q (q (q (q (q (w 0xd0448a86d6811f 0x6ec0e582c7047a 0xa8416788ed042a 0x23c33886d30532) (w 0x175405286b70596 0x24c2e286150ba2 0x18ac32285930036 0x10c407c80190dc6)) (q (w 0x15cc4eb86d90d12 0x64009845d02b2 0x27640ba8430811f 0x56c336800501e6) (w 0x23c25886a10d46 0x191400c80130ae6 0x1b6434486e30c56 0x24d2002c01b13ae))) (q (q (w 0xf8400b84310126 0x15cc00d8005075e 0x1b6434486e30c56 0x4099800313ae) (w 0x1601a80130032 0xb4c2af835b1099 0x19dc07881ed05b2 0xf8421584b10d46)) (q (w 0x1adc37186450ae6 0x116423389d70db2 0x99414583de802f 0x12c4350815b0176) (w 0x116423386e30c56 0x104c00b84310126 0x1a2409986db0fde 0xc2b989d70db2)))) (q (q (q (w 0x104c233801701f6 0x1b6c3f78573000a 0x4cc4eb86d90d6e 0x46400980190002) (w 0x532000c789006a 0x1dc3b240038542 0x1ca407f8722800b 0xd61ad8632802f)) (q (w 0x8342df85c30001 0x1c2c36e871c8003 0x23e2df878880ef 0x231a049c8f30e21) (w 0x13e405585cb03de 0x10542e186d90d6e 0xe1c25786750716 0x275c36d87ef0826))) (q (q (w 0x83400984ad0002 0x3c631e89408157 0x29405582a705e2 0x275c36d87ef082a) (w 0x83407583790126 0x83400c8761011e 0x164c3f288f08127 0x1c3c39087110157)) (q (w 0xa9c3f2894081f3 0x1db4099c2f101f7 0x24c23380f9011e 0x83407580190b7e) (w 0x6610680190ec2 0x7b4299867f13e9 0x1914009857111ee 0x6436c86b70dc6))))) (q (q (q (q (w 0x8344eb8001011e 0x4e1b9882a8003 0x207a00cc4710e15 0x16a40d684bb0a92) (w 0x1f8c1a086d70b26 0x408c870c8127 0xe1c50c83b481d7 0x248420a84130152)) (q (w 0x1fbc34483890ae6 0x15cc4eb86db0db2 0x53628784fa8233 0x20740acc29b1371) (w 0x73c29284de82b7 0x159c4aa41738a2a 0x25641a882c5067e 0x12b408c417583a6))) (q (q (w 0x5e61b989508233 0x15fa0cbc4c309a1 0xaa436b41bd9136 0x1d7c05c8710837f) (w 0x175401984308383 0xbc417780ea8397 0x3a40e5866883cf 0x10c20e5c5730152)) (q (w 0x3dc40181551416 0x7a64d083b506ba 0xed20f5c4e303e5 0x1d920e5c9a10396) (w 0x1ed20f7c7190172 0x41c0fb800f067e 0xdc43f682e5021a 0x1b6c4eb41f5854e)))) (q (q (q (w 0x29420a820f8fde 0x12bc3eb8076842b 0x1c2a03bc3e107ce 0x1dc0f484ad11ca) (w 0x6c1c385c3068e 0x1a2435b84150826 0x1b6c36c86450fde 0x15cc38889d70dc6)) (q (w 0xb6c2db4077811e 0x1d1a10bc7710072 0x8b61a38593122a 0x1caa117c1a10de9) (w 0xf8408c822d1032 0x1a242c984f91292 0x1fbc20a80b30db2 0x1dc2e189d70db6))) (q (q (w 0x148426f4077811e 0x1fbc20983850a2a 0x1c6c0e989d70db6 0x46603b80eb011e) (w 0x46a10bca19042d 0x2cc2e1808f0d92 0x275c36d87ef082a 0x3c203bc0770232)) (q (w 0x1b6c3f78415014a 0x3c615381e713ae 0x12b40f4407780ee 0x190c0494119895e) (w 0x24e1ee84af045a 0x12b4116c8e50e81 0x1914344809303d2 0x1db44eb86e30db2)))))) (q (q (q (q (q (w 0xe2c2e1808f0ae6 0x104a049c077070e 0x6fa049c093041e 0x6fe162882712c6) (w 0x254a107c1d312b2 0xbec107423d86e6 0x8fe36387a0841f 0x10540528755041e)) (q (w 0x24c4eb86db0fde 0x1dc04780010b86 0x2f4387407781e2 0x1c6a049c84b0e12) (w 0x20d2121c7670172 0x9162c985bb06e6 0xf841f387d703e5 0x16444d082310006))) (q (q (w 0x188435b86d308ba 0xc9c36487e28007 0x15cc00184cd056a 0x1774047859f0002) (w 0x1a9c311814b0db2 0x6c0ac85d102b6 0x1fbc20a80ad0826 0x1db414d86ab0db6)) (q (w 0x170c4eb86e30c8a 0x1a9c3558623071e 0x1d840ad829b0cca 0x104c00d86e30c8a) (w 0x275c36d87ef082a 0xe3b685c300ee 0x1d8400dc0bd0e55 0x1b6c3f784150006)))) (q (q (q (w 0x1cc2001c07713ae 0x204a0abc1a702ae 0x7bc24b880f106a 0x1b6c3f784150126) (w 0x69e43a836f13ae 0xe1c3eb83a1000d 0x14dc3c286c900ea 0x104c05e8379095a)) (q (w 0x1fbc34486b7082a 0x1d844eb86db0db2 0xb2c2b9881f0a66 0xc2e181a7022e) (w 0x1f8a001c08f00ee 0x12d40014007906a 0x1d3c0fa873880eb 0x69e442894880ef))) (q (q (w 0x2dc30186890395 0x275c50a86e30db2 0x72e257800308b2 0x37c05b8a090ba9) (w 0x37e07b87c30242 0x172c05b80e1094d 0x5c40aa82d30072 0x180c3f7868901be)) (q (w 0x1b6c36c86e10c8a 0x15cc0d389d70dc6 0x1d3a06fc0f70002 0x119c2be8429119e) (w 0x27ba070c7390f4e 0xa243d5838303a6 0xa642af88b3099e 0x28241ae86ab0ee2))))) (q (q (q (q (w 0x6140da81210e0e 0x196407781a70ae6 0x1fbc37186030c8a 0x1b6434486db0d62) (w 0x2a407085cd13ae 0x1fbc20b80a5016e 0x275c51286db0786 0x1e9c39c81a707c2)) (q (w 0x103c2df877b0e42 0x1164233857d0852 0x2682070c0eb0006 0x3bc46883e1030e) (w 0x1dec39080b3034e 0x15cc070847b08f2 0x1cfa070c00308b2 0xc23380e108e2))) (q (q (w 0x2dc05482168243 0x19143f78689082e 0x1b6c36c83c30d4e 0x275c51284b10dc6) (w 0x6740d380ef07c2 0x167c00184590ae6 0x69c00c40b78b26 0x2dc23c89a107c2)) (q (w 0xc22c84670242 0x72a00cc07501c2 0x38438884f908f2 0x133c08d40b78006) (w 0x1fbc35886ab0abe 0x275c37186db0c8a 0x1d422c8a250237 0x12bc00184670b3e)))) (q (q (q (w 0x1c6c1c584168243 0x1a2408c87e10176 0x1b6c36c86450fde 0xed406f89d70dc6) (w 0x2dc09084790cea 0x15cc0708019095e 0x1d4001845908ce 0x16fc51687888033)) (q (w 0x1e9a05bc00308ce 0x27143f140df8bce 0x4860d6874f01c3 0x1f8c413823d0e81) (w 0xf8421880dd0f12 0x275c36c86890ae6 0x11e44d080df0242 0x116423380b708f6))) (q (q (w 0x2de00c80750006 0x1e0206fc5bf0f4d 0x3843bd412180ea 0x2dc0b7800308ce) (w 0xe2c3ac40e18b7e 0x46404b84170fc2 0x200c21884790072 0x19143f786890e4a)) (q (w 0x1b8c36d86d90ffa 0x15cc3ae89d70b26 0x12bc00184670002 0x46c39c409781ee) (w 0x1c0a08dc467144a 0xe0c14487070fc2 0x19ac0f885f9066e 0xa8405d84170716))))))) (q (q (q (q (q (w 0x1aac08c84310072 0x19143f786891006 0x1b8c36d86d90cb2 0x46c23c835d13ae) (w 0x15cc0c281b3036e 0x12bc001845908ce 0x83c3c140bb81ee 0x157c05284cf0f12)) (q (w 0x1fbc35886ab082e 0x275c37186db0c8a 0x178a08cca250786 0x17e419b83830512) (w 0xe4150866b03e2 0x1a2440186ab0862 0x1b8c36c86590c8a 0x11e41ae818913ae))) (q (q (w 0x3dc04b80bb0232 0x12bc09085bf01c2 0x119c2b98019016e 0x6603a800308b2) (w 0xd1419f880f1235 0x1fda01cc2a70afe 0x1d61b7880f067e 0x3aa04bc1fd0ca5)) (q (w 0x2de000875d0266 0x1dc50a80a50071 0x1ce201cc14b1016 0x3743f6407781f6) (w 0x15cc50a874f11a2 0x1dc05980fb0332 0xa9c16580f90072 0x1e2201cc0b703ce)))) (q (q (q (w 0x119c2df80390266 0x663b080190006 0x164c2db836f1369 0xe2c01980568073) (w 0x129c218811f031a 0x26842f280e9023a 0x11dc239845909aa 0xa5411d4033882e)) (q (w 0x4e407a4057851e 0x105c00e85cb02aa 0x56414d815b0572 0x177432286e10ae6) (w 0x181c36d87ef0dc6 0x2de074894c80ef 0x105a05dc95b0f45 0x12c41e186a7103a))) (q (q (w 0x1a62070c4591342 0x384032869f00ee 0x1b6c3f7815908b2 0x16fc01c878880cb) (w 0x1de00184670eda 0x19cc30e81eb0da5 0x2fc056815b0b92 0xd8c1b083c3082e)) (q (w 0x1f3c51282d90862 0x16fc03284af01ee 0xc22c80010ae6 0xa6c0ac81210966) (w 0x1b6c3f786e30c8a 0x1dc4bf86d90d12 0x13340e440658032 0x171433986150da6))))) (q (w 0x54419d80f50baa 0xadc20b801d065a 0x19405e847b0fe6 0x1b6437085dd0fde) (w 0x56414d86e30db6 0x15cc00c807712fe 0xe00184590002 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,544992735355641897),(1,544992735892529237),(2,8264573720276410548248),(3,139102986289309),(9,12819202207),(11,6678424000340991131676),(13,85767611654165),(18,125355601207437),(20,8412562077158187901096),(22,116561924366501),(24,16980386013),(25,31243389005768822614982612710007336711311075778580),(26,1819488887966720044),(28,16980345015),(30,118761685328007),(32,12618104421206980812825),(34,126457663250575),(42,1139542112129917085),(43,12483698857),(52,15504023718),(56,4462669916623847844076646281920645),(58,57732997112675917161013396),(66,102762384398875186411126788),(70,7674633752568625479820),(71,2064505),(73,810733705034899477),(74,1130533264413204676),(75,55315034770457620273873031),(77,837758051981418645),(83,1823973793681547270),(85,139102986363061),(87,1139536614101786781),(90,10330415389651463372805),(91,10330568523584068886553),(93,137453986693216),(96,16980435119),(102,689132662241525788),(108,7859137233649826865285),(111,138553498476640),(114,119996218156261733401092121),(117,6198790622437203173461),(120,55315034513716703291695189),(127,100617461948569),(128,972895730300870809),(151,68010010282024888819695752),(157,96716353181625850207100949),(158,56826191963905616159858828),(159,815247201609703581),(161,1126020867819806867),(166,127006881947814),(167,1837536825943236669),(169,1035923583082487951),(171,725163659088871452),(175,1695934),(178,8301958157414907936913),(185,125907236135081),(186,76170776073269245562265748),(188,1433759),(190,9224385467731710042267),(197,711654512695975969),(201,123708816752797),(203,13134568226422474448932),(206,5608368697541545656344),(222,9334881264245931319444),(223,76471531788647556653023380),(224,6715425574331791884309),(226,107598235323386772274356229),(227,11363649242107861958661),(238,9335174023513095176360),(239,9335174022960856342696),(243,55919571480725637013626965),(244,465557787926242529941720410165565314228228),(253,2040039),(259,136904768757975),(261,1035932930072174726),(266,5497674726701137584213),(270,16711999585),(271,85767611424789),(276,8560118009301034123397),(278,16980025374),(279,702640708921819161),(281,8560329705973257527431),(286,96218006151318),(287,139103522553952),(288,7261835529744121302002566739337252),(289,8412526029114077519893),(290,1139541560293318813),(296,130857454665901),(297,86871619936289),(301,8744747577974843482260),(304,76473782525558394936655892),(308,139102919237789),(312,12752134319),(318,71937838568131166416920721),(321,1387137825308483604),(341,1031423831812808851),(361,1396149973036613654),(365,1396220891536605206),(371,69520245219352135872135336),(373,7010591510957923836054),(389,139101979844796),(399,1017928977191755954),(412,16912711741),(415,103915996954781),(423,138551150149788),(425,990910679572062229),(434,138548666638360),(444,16978984990),(459,8560320698775009263749),(461,68916889244808478203216004),(488,2531609),(492,1139548158974083260),(502,131407076188294),(517,1139511323186667673),(524,1391662868097171476),(527,139102919524565),(528,990910679572709523),(529,972894631594926228),(544,1121515609998917656),(559,15385134048311526514714),(564,1837521980522930254),(568,139102986346655),(590,1139536064345972893),(593,3210048751039303434262),(595,56831393532352484135814154036999012372),(619,126455112474729),(630,131407277514886),(632,138550679707702),(633,881506399244266231986032812052),(636,9334872255941459755036),(643,93696104915640006664953897),(645,1121526065091354820),(661,8781695134059420057773),(663,138553766740065),(664,7010605009111549714582),(671,1062977069301235887),(679,136904768676053),(685,12618969115633971027999),(688,71335183677961896854192325),(698,136353804632183),(707,62870636653085369849487502),(711,53803323994527478711566364),(718,1017933926738911410),(722,824258248752439446),(739,229254349103124),(743,4353854987591263395860),(744,222652312633348),(746,224851335888900),(747,1878069770868924493),(748,1265544484197122068),(749,3514653),(750,3547445),(751,1139548157161939118),(757,123709823361169),(760,65288783476248604302254213),(767,1337586683192983560),(768,3514649),(769,3547417),(772,3416349),(773,227806659411204209047674978316),(774,86867257270295),(776,3514655),(787,76169005104757981714546742),(788,3481897),(789,3547433),(790,216060075294796),(794,224854020571180),(798,828761849185280148),(802,3547447),(806,7674624745369370738828),(807,15503646879),(808,810714457004474398),(811,1391646373744869408),(826,217709342736460),(829,1139534415280119956),(832,16980476092),(834,3514709),(836,3383639),(837,103669742931986839857840166),(838,3514711),(840,1139536062332043294),(841,126034354072493372836585513),(843,138548934582325),(846,125352446599209),(850,68915560935102388437680265),(852,100615582834820),(853,1396163716932059167),(854,12654997893409333985302),(856,3416421),(857,3481957),(859,3383655),(861,3481959),(863,16980590812),(867,2072801),(869,828762948696899734),(872,8523251547150365376687),(873,1860053724232958002),(874,123709487784081),(875,139100704653470),(882,70124486754712069675851909),(883,824258248953725061),(884,544992735825420310),(885,12215107647),(887,3210003715043230998548),(888,3732416506929978754610264835981447),(915,15101280465),(945,9187433413538822389784),(972,1035953272983052388),(974,30224768984008543076139012),(975,11437512780696078565407),(984,828761848849604741),(985,855785096552554646),(986,6936804533563372576901),(987,6383316631413488566420),(988,11363577188362450542617),(989,3383607),(990,18740379517029239962648584),(991,292172589650934328110566522900),(992,292179541232660548004851425302),(993,10330568524683647590420),(994,1949907),(995,1265576372316192790),(998,4624934140076169162931527503552660),(999,11437373172956055117855),(1000,16980476124),(1001,118211795476633),(1004,119305065365528),(1005,136903761535072),(1006,119307280253024),(1007,119305065463832),(1008,16980418780),(1009,16980345020),(1010,139102986346669),(1011,9297978755151536250903),(1012,119307280056404),(1013,2548021),(1014,828762948696793238),(1015,3416405),(1016,833250047327371304),(1017,1387138925356941332),(1020,229253879201812),(1021,136903627808952),(1022,1139548159443640477),(1023,3416373),(1024,139101979771037),(1025,1396163716931960863),(1026,2793781),(1027,32644834507279763442794516),(1028,31435797993682745161973780),(1030,75262642718388286111776792),(1031,12819292332),(1032,136904768397481),(1033,139102986404013),(1034,1139534415481462938),(1035,1139534415280079053),(1036,1139548159779184797),(1037,138552692973652),(1039,2072814),(1040,123709488275606),(1042,1121496924677243028),(1043,139100905971886),(1044,1387141674270367780),(1045,11678351519),(1046,53199193175658590463164552),(1047,1400684361137307670),(1048,93695551328666361425813529),(1049,62871706505693199774892168),(1050,139100905914525),(1051,3468379729263694389268),(1052,1126024165750956215),(1053,1400652473018236948),(1054,137454926880940),(1055,1139534965237235890),(1056,1531277205324603421),(1057,138548666441752),(1058,1531292598487195668),(1059,16845750444),(1060,136904298897592),(1063,1040433780048076967),(1064,11363577185613537116185),(1065,990912328638914717),(1066,136904298913976),(1067,1949915),(1068,1121499673590669476),(1069,1121500773102297238),(1070,9335097462319832473764),(1071,2793753),(1072,3210048751038095368212),(1074,1535745066797285396),(1075,3394583733124747935764),(1076,154487558414356),(1078,16980492478),(1079,16711999672),(1080,120411020517574),(1081,79167588868105),(1082,2072766),(1083,896317493198864519),(1084,8781695141208258961583),(1085,7969822193993922060423),(1086,65288783476258500376731781),(1087,139104999022653),(1088,123709555335328),(1089,569509848836932697064733999257),(1091,83572547723273),(1092,139105000005820),(1093,1022420481855627428),(1094,99516339626118),(1095,8523224525002509566087),(1096,7010550965916021211281),(1098,1076461478293684399),(1099,1139511873076871343),(1100,828762948898250902),(1101,1139514621923090613),(1102,108203214782563847118823462),(1103,828762948898226326),(1104,1531274456545304595),(1105,6494006103054195196039),(1106,1121500773102297223),(1107,136904298659993),(1108,9335065929974743187604),(1109,7969952822021810364549),(1110,1556652),(1111,10330320812410021150725),(1112,1026920227352682521),(1114,1531274456545337369),(1116,139102986404027),(1117,130307430326437),(1118,108202698242201285109932073),(1119,886400735277397602011667947561),(1122,2072807),(1124,16980041887),(1125,255042852133805447216663412740),(1129,16778715295),(1131,13134568226422474448964),(1133,56826890399182445634102846235881816068),(1134,11363649242107258052628),(1136,16779108542),(1138,16980025503),(1139,2072783),(1140,139101979713693),(1141,855784546460942375),(1142,222105241526313),(1143,1044962122311065775),(1146,139103053660317),(1147,13208364209366676987945),(1148,13208332683068297371689),(1149,118761684787223),(1151,257506036793998641153001570312),(1152,1026939476591943827),(1153,4624854909797813294788254985568404),(1154,2064481),(1155,2941239),(1156,13245293703768039637030),(1157,11745460383),(1158,16980287693),(1159,16778649759),(1160,16980328652),(1161,2072639),(1163,130307430326404),(1166,1035913682980986908),(1167,1396146123605008409),(1169,981886983952621719),(1170,136903627546777),(1171,137451705589927),(1173,139105000005852),(1174,137454591467654),(1175,703177750449056501326776868884),(1176,108203214782563847118413862),(1178,3689691126247949647876),(1179,1044961022799421613),(1180,16711983288),(1181,52896666541324006669254792),(1182,123709823377553),(1183,116561924366485),(1184,101167352135852),(1185,1035925232349929606),(1186,8449437547608159789189),(1187,1531276106215890964),(1188,1540278906014588953),(1189,18135842874288826065534996),(1191,1261061223655587860),(1197,2048231),(1198,11363577188362316300317),(1200,16980344893),(1201,16979976351),(1202,136903627808918),(1203,9187325324955051303060),(1204,36876591371233337671041044),(1205,136903493329049),(1206,16711983320),(1207,136904567431383),(1208,118761685926023),(1209,127558852845766),(1210,1013430876934234269),(1211,16711614633),(1212,16711590057),(1213,1387141674270367764),(1214,138003206561927),(1216,1071986467646464175),(1217,120960977617050),(1218,136903694655641),(1219,136903694680233),(1220,120411020517511),(1221,16980418748),(1222,16711491737),(1224,8486475169637500305542),(1225,120411020517526),(1226,1121523865665077401),(1227,139104060448981),(1228,8523224525002509721750),(1229,7859141737249454194841),(1230,136903694672025),(1231,136903493345433),(1233,824256599485046934),(1234,8377402724799867251619418779992086),(1235,84628017489329076144701465),(1236,120410953269398),(1237,99516071190662),(1238,8449455565305607004329),(1239,136904768757973),(1240,1728702),(1241,139104194322604),(1242,1139548159443722414),(1243,1013428126947401881),(1246,1400684361607208982),(1247,136903694672053),(1248,2072687),(1249,16980222140),(1251,6896328780477671077391603794493444),(1252,16980435134),(1253,130306356584580),(1254,16711606441),(1255,136904298651801),(1256,2941237),(1257,169880721203220),(1258,1949923),(1259,206716307046487),(1261,8783305932520993448434993025302550),(1262,954848886466486293),(1263,824258249356419222),(1264,131405666902150),(1265,103915929854108),(1266,1387155418031472669),(1267,11437373172956055117849),(1269,10330316306611169271816),(1272,1013427028106674333),(1273,855785096552554662),(1275,31131795439656287464644612),(1277,126457663250599),(1278,11474329710398745780265),(1279,11363649245956354228265),(1280,11437512784544772055078),(1283,855784546662424726),(1286,10330568516986596392967),(1294,69520245147285744533102742),(1295,569520426900938313425690534038),(1298,37480242601799905253621788)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753257,get4 s2753257 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753257 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x661b683670475 0x1ba2032c29b0d55 0x203c175407781de 0x2fe29487d0815b) (w 0x1754266814f0da5 0x105c15c82b7038e 0x227415688ea81c3 0x14cc29e875b0476)) (q (w 0x1d6440789b31392 0x1cfa07ac7e1017e 0x1c443bd80e911ca 0x1d3c074872081f3) (w 0xa9c3f681bd01f7 0x1ba410a80dd01f2 0x3e600180eb0b7e 0x1dda08cc88d0e11))) (q (q (w 0x209c00a80c111b6 0x6642d684170246 0x13e423c846d0166 0x119c388877b0b26) (w 0x3062b9842d006e 0x2b43f687e501f5 0x1fbc34480c1054e 0x1b6c36c80dd0c06)) (q (w 0x16fc4eb86e90dc6 0x170c00180f908ce 0x3a432840f981d6 0x3e438786e901f7) (w 0x162c22f40f98006 0x30445a84f88237 0x79c2df87110ef6 0x1fbc37186030dd2)))) (q (q (q (w 0x275c36c86890db6 0x30407d870e8183 0x170c00180f90dd2 0x16fc47287208183) (w 0x1ba407b870b0e1e 0x30600180c100ee 0x1e2204bc2a7012d 0x1d4a07cc76d037a)) (q (w 0x3e2078c00101e2 0x3a07cc0010fe2 0xa9c17480fb83fa 0x3e406180cf0eda) (w 0x37400087f101e2 0x8b43c440f18dd2 0x1ba407880f981ee 0x1d8400180c10b7e))) (q (q (w 0x22644da87b281e3 0x1d74374859301ba 0x1db208fc0010ea6 0x119c3c4811f037a) (w 0x1fc400185bf01e2 0x189a090c0010182 0x88207dc77b01f6 0x3c02d81f9051e)) (q (w 0x3ec3f182bf104e 0x37409080c3019e 0x43f8811f0dd2 0x3042df80f108ce) (w 0x3e437440c18006 0x1d8400185bf0182 0x21600e80848183 0x212078c5c30f01))))) (q (q (q (q (w 0x105c20a82b901c2 0x3ee24b80be81f3 0x3ec08fc80f10e9 0x2e40e080930e42) (w 0x3042df80f10562 0x7fc273871c81f7 0x26cc176853303ca 0x2fc2af8299101e)) (q (w 0x119c4b082b68243 0x1c840908721082a 0x177406e80eb0e22 0x1b642df86b70dc6) (w 0x119c00186e90ae6 0x1b6c3f780fb082a 0x1d2a090c0c113ae 0x14cc0f281ff09ce))) (q (q (w 0xa6440789b305da 0x1adc07c85290abe 0x3ac3c488c90fa2 0xdc37185dd01ba) (w 0x1b64344842d0b7e 0x1fbc20a84670ae6 0x38c07489d70db6 0x3ec090876d0dd2)) (q (w 0x1a071c0030182 0x3e624b80eb847a 0x6ac06e85bf0e42 0x177414d89e50e12) (w 0x1c2c07889d70dc6 0x1dc06086e901ee 0x3d203bc00301c6 0x1d4c3ae8725092e)))) (q (q (q (w 0x6cc39540e38ae6 0x125c12d87d081eb 0xbd405687890e56 0x407180f50eda) (w 0x275c36c86b701ba 0x2b605e80a50b7e 0x1e2424b80eb0e81 0x3dc0ab80dd0b7e)) (q (w 0xc37480f1015a 0x1dc2e180c1017a 0x1de06080bd0e56 0x119c3c480390ed9) (w 0x1fbc03b85bf082a 0x1e7201cc9d70db6 0xadc070801d0662 0xe414d80f30fe6))) (q (q (w 0x16fc03b8415082e 0x1fbc344842d006e 0x1b8c36d86d90bba 0x15cc06089d70dd2) (w 0x2662000c0030002 0x4340074003854e 0x14c411d401d820e 0x148404a40378032)) (q (w 0x8ea01cc92b0a2a 0x93c407407784ae 0x289204ac2e50442 0x73c42e40ad8786) (w 0x38629c84f68183 0x38e20b885f0f85 0x2112075c68b1291 0xffc25f40f390ca)))))) (q (q (q (q (q (w 0x3ee0cc886681eb 0x1fbc300868d094d 0x8ea090c6470c96 0x209c4d6888b10ba) (w 0x4ce113822b04da 0x16e02f805b001d 0xb2209cc9cb09b5 0xb220a7c0cb067e)) (q (w 0x74c0994151837e 0x2cc0cc80e28267 0x1eec34481e881c7 0x219c2fd839f08da) (w 0x6643e1883710c2 0x272a0aac0ef0af6 0xae26e84db0056 0x5661c383c9100d))) (q (q (w 0x56e24284950779 0x20aa0b8c0010f0d 0x113c4c341879216 0x69e4bc8170831b) (w 0xaac28a805b0265 0x4ce413888880b7 0x1d820dbc2691221 0x213c07041a7834e)) (q (w 0xf8401940e18476 0x6f643b800e8067 0xa6c420880513c9 0x7061b682ec837f) (w 0x6320e3c3fb097d 0x6360b887130602 0x252421780330829 0x190434486010d0a)))) (q (q (q (w 0x15ec07787b90c76 0x273410683350eda 0x6340b881a70172 0x6360c7811c8067) (w 0x72632384670b8d 0x1dda019c0330f11 0x1f020e5c5770af6 0x1e020f2c18f06ba)) (q (w 0xce01981e78b82 0x1e220f4c4ab0b9d 0xe8446540338066 0x7be180871283d7) (w 0x3dc25589bd0d55 0x7c6356842e81ef 0xd2003c497000d 0x243c41a403586ae))) (q (q (w 0x22220f9c5930b5a 0x7d62c9853b048a 0xef20fcc52d0d01 0x7cc24f848b03ea) (w 0x1fe404282ba83e7 0x16da042c7ff0fde 0xf8405641f5936a 0x1a3c2ee87b8815b)) (q (w 0x20dc21781f106ee 0x3bc14d857b0172 0x27941e889a683e3 0x1ee2107c29b0332) (w 0xd6c3ff86350662 0x219c2fe846906ae 0x68c4a784a90f82 0x85e4e6876c842b))))) (q (q (q (q (w 0x5c2074c0e90319 0x7bc2c2418d842e 0x89e00081ef8fbe 0x20d42d585291055) (w 0x1c2c118c593121e 0x3dc4c6823d8e12 0x5c40198227037e 0x69c0c6829b0af6)) (q (w 0x2e42bd821482e3 0x252210ac0ef03e2 0x105c20a8947015a 0x191c32587ef0d1a) (w 0x85443a835513ce 0x5c405c81f1041e 0xcc2cf81a7031a 0x279c0e489b48067))) (q (q (w 0x18ac35b8240815b 0x70c26886b50d5e 0x21420b8c29b0986 0x191c09087ff0386) (w 0x177435984f2831b 0x13420e4c6870d06 0x7243598841123a 0x98415d851b0c7e)) (q (w 0x63416c41f18386 0x63605c80ef0536 0x192431486bb0481 0x632113c29b0386) (w 0x276c33e418d83da 0x632122c4150d0e 0xf4415d418d8aee 0x1a04294811e848f)))) (q (q (q (w 0x5c628181708493 0x146c3c187850eda 0xc0a124c2490d02 0x9562c185810fb6) (w 0x9263b088c50491 0x24c12dc34b023d 0x210439a425f84c2 0x14f432088350d0a)) (q (w 0x1c7405c89b30576 0x14f44d94263864e 0x177415d8093106a 0x140c26184d10d6a) (w 0xc9c28d852904c6 0x164c12f42638386 0x1a4212fc1c304c6 0x1e6438d824303d2))) (q (q (w 0x10a42c182f904be 0x1cac05e81f083d3 0x13fc3c1859304b6 0x65a0f4c32703d2) (w 0x146c35981978a06 0x70c15d82610c7e 0x2e43c2823f03e3 0x7c211fc7df0b26)) (q (w 0x1e0c3c280b90b26 0x8fc2c282f90e26 0x92419388c503d2 0x1d044b1883483d3) (w 0x89c0df86ab0e56 0x1e143c1876d0536 0x1cac0ab80f8847f 0xb6405e874101ba))))))) (q (q (q (q (q (q (w 0x89c0f887130d56 0x164c0c6829b03da 0x1e0c3c2876d0f02 0x7a40e58327047e) (w 0x3e63b08249118a 0x1e1a0abc5471365 0x103c22840f981f2 0xbe40c6c5810852)) (q (w 0x1f7a0f4c5130b06 0x7a4259837901d2 0x180c28985810596 0x77423384150d0e) (w 0x7a405c871283d3 0x7a6289858305f2 0x144c26385610a15 0x8fe0cc873083e3))) (q (q (w 0x1d020f4c1e901f1 0x6fc07b872b03e6 0x72c12a876d0536 0x14840ee81f103d2) (w 0x1d8407c8513081e 0xc601887e081f3 0x3e63aa80f90f0d 0xb20abc52902ad)) (q (w 0x158c26c84db0616 0xb628985211112 0x12ea0eec3430dad 0xc641a641e98a9a) (w 0x70610181c083e3 0x10320f9c54310f1 0x20e419280a308c6 0xa9c06c40a3855a)))) (q (q (q (w 0xe177800281b3 0x16a121c5790a0d 0xbbc03a405b85f6 0x7be2be81ee80eb) (w 0x9020f2c0e703c9 0xbec0ba42418386 0x2be057849c82eb 0x5d207bc57b01ed)) (q (w 0x119c433405b80b6 0x92617f88a682eb 0x203a0bac1751369 0xb9c0ef889b03f2) (w 0x3e415382f3112e 0x9e40ba41f9918a 0x1e8c0d1881f10ea 0xb6a0bac0ef0b26))) (q (q (w 0x9562fd88750f76 0x91212fc0ef129e 0x9160f680ef1382 0x1cc4071838b02a9) (w 0x91423381590ffa 0x97c2c984c30a06 0x14f409940e383da 0x38c3d08593103e)) (q (w 0x72c0ba81ed04be 0x4ce4b186d681c7 0x1cac0cc82550f85 0x38c40c878503da) (w 0x1c4c3b6859301de 0x3e446281f90eaa 0x21b41b585de81c7 0x23dc3a08533121e))))) (q (q (q (q (w 0x19f432286b71006 0x5560f685930d0e 0x119c23a87fd0e55 0x1e0c0aa841482b3) (w 0x1db40ac89390f0a 0xbfc2c287dd0eaa 0x23140fc859301c6 0x13fc01940e381f2)) (q (w 0x38a0acc58302ab 0xc040c64175842e 0x69a0c6c0e30a22 0x8543b4825f09c2) (w 0x2b20e5c1a310c2 0x1d1c43a835506e6 0x72c3b281e50b26 0x3dc11e40ad8af6))) (q (q (w 0x1c3c38c829b037e 0x38c180818d015a 0x258c00340ad82ea 0x83c0f2872b0e82) (w 0x12cc0f7857b0ec2 0x160c0ba80e3015a 0x2042003c0e302aa 0x1e071800702aa)) (q (w 0x902056c7eb0485 0x13a2071c6b70c52 0x203c45640f783d6 0x5d62b382ec82ab) (w 0xda003c0070f0d 0x1da00cc0191122 0x226c16086810052 0x60201bc2f1112e)))) (q (q (q (w 0xa9c01b40778282 0x67c0d18708806f 0x3ac2af84a28283 0x6da075c0ef0af6) (w 0x87c389418191d2 0x3e40038181031b 0xa61a080288303 0xdc2c981330bbd)) (q (w 0xbfc49c82ff0052 0xa63c380f90302 0xdd201bc27300d1 0x4ec0bb40698632) (w 0x192c3dd86110caa 0x2e43b040f98312 0x562003c713000e 0x204401480070602))) (q (q (w 0x1e1c01485170052 0xa634e8754800f 0x4ce3ab85050f45 0x38209dc0f1000d) (w 0x1e12070c0570a56 0x1c00081598a02 0x4ec01888c50f06 0x209c45c823a800f)) (q (w 0x4ee0ac87828063 0x60a0acc9af0f01 0x95c0f1418180fe 0xef20dbc2230452) (w 0x8ea0dfc4870932 0xe441de41cb84de 0x50e0a183bc83c7 0xaea0f5c25b1001)))))) (q (q (q (q (q (w 0x7d20f7c69306a6 0x239c0df41f58b26 0x21d42c989b503f3 0x8562e18786841f) (w 0x156a107c179041d 0x109210bc7bb0d12 0x107c488421f922e 0x87a111c90d089a)) (q (w 0xabc1a6800b018e 0x2fc3e8856f0636 0x13241de84870806 0x164c181886f1272) (w 0x6fc4da4229921a 0x8a412d89e310ea 0x21d20dfc5930446 0x27340ee89e300d2))) (q (q (w 0x1a62c983d9037e 0x6fe294824f0aa5 0x1a610a88e700d1 0xdd20eec4871221) (w 0x1a2111c235046e 0xdcc4da4069841e 0x21fc4ff420f8b26 0x48a114c29b02e2)) (q (w 0x8f619980b1048e 0xccc05885d9129d 0x16540f142418536 0x1c4a01cc92b0072) (w 0x4d447641e392d6 0x184405380f902ee 0x17ec325804f129e 0xd7410b891f0f7a)))) (q (q (q (w 0x1cac0f6822d0956 0x3bc05781a30eaa 0x107426f40f983c6 0x144c4448581057a) (w 0x4d62c987e10a42 0x24e20bbc21d0f09 0x3e40bb4135826a 0x3e40ef876c81f3)) (q (w 0x3e610a8069026a 0x85407c897900d1 0x83c355874680d3 0x1e8c31d89c90f76) (w 0x1dcc14d8171056a 0x2fc3e8851b023e 0xc9c0ee87650386 0x2ea07cc069121a))) (q (q (w 0x14a408f877302e2 0x1e8407c86810a36 0x1a42c987650eae 0x2ec0ee87e08177) (w 0x1e0205dc6c7121a 0x112c33d406980d2 0x32410f40f981a6 0x100c4c181470016)) (q (w 0x265c23888e7077a 0x47e24780af121a 0x100c21288bb02a1 0x243424788e7077a) (w 0x2aa09ac307132e 0xd0408f40ab891e 0x2ec034848f0fc6 0x100c0a38982823f))))) (q (q (q (q (w 0x239c09a83bd0192 0x2bc48688e50156 0x123c3f280310472 0xc605d806901f2) (w 0x1a4018848f0fc1 0x15c29f823a8063 0x14842b185970182 0x24341de40ab8a2a)) (q (w 0x2c064839a8177 0x3062018983028e 0xc140b081e9036d 0x30207cc31d069a) (w 0x16e413980f9015e 0xa3c29e81791366 0x107c0fa831d0896 0x2fc1de84031306))) (q (q (w 0x123c48689970fc6 0x2be473803100d2 0x2bc49580ab0071 0xc60188069091e) (w 0x279a01cc1ed01d5 0x70c11e40ab9076 0x55c4cb40af8332 0x160428b811e817f)) (q (w 0x30601880690892 0x1a40608513135d 0xc6003877d0062 0x8ea034c0ad0451) (w 0x14445740ad8522 0x2d602880b48183 0x214a075c20f1361 0x43417640f98806)))) (q (q (q (w 0xbbc4f9411f840a 0x20b4110413583fe 0x1ac0e8814f051a 0x54617d80610362) (w 0x10d20abc4471339 0xf2c033417187da 0xc740b0814680cf 0x16b40b0c17b013e)) (q (w 0x1654241817c82ef 0x5ec075846482f7 0xeaa075c4830b2a 0x5840a38439001a) (w 0x20544ad85ad063a 0xeec25c81b301d6 0x1c3bf84830b2a 0x6e402a881e828f))) (q (q (w 0xffc0a380eb0972 0x264a02ac483096e 0x120c25c859502ee 0xc43c54147902a) (w 0x119418e809a82c3 0x120c2ca84031152 0x16540a385ad02c2 0x15407584830972)) (q (w 0x21614f808480ab 0x26e0d0818f0ded 0x3e2075c05313d5 0x10cc1d640f98912) (w 0x45c0188440828f 0x17043ca82f90b0a 0x2aa0b0c9cf0f1a 0xeac21d40ab8536)))))))) (q (q (q (q (q (q (q (w 0x16dc2dc85650a76 0x18ec071863e82ef 0x120425c40e38536 0x66087801882f7) (w 0x13d20bec4430869 0x158c2cc859b01c2 0x3864ad85370a1e 0x6c617781fd0441)) (q (w 0x86a04bc103012d 0x148c26c41b78bfe 0x12241de41b98a26 0x12340e341dd8936) (w 0x26404f8162838f 0x78e230814883bf 0x27fa0f4c5130b11 0x153a071c29b01c6))) (q (q (w 0xf1c49a41f58a26 0x57420d88a1009e 0x176c34280c10246 0x1c2027c0b30c02) (w 0x20a038c3b9092a 0x1f1421a408384f6 0x13f2060c3e907d6 0xa2c10c420f93aa)) (q (w 0x25f4276817c842b 0xeaa0bec4430aca 0x20a10bc8711312 0x6a400c408387e2) (w 0x34606888aa8033 0x12da0d4c5930d7d 0xf5c1cc421b93c2 0x166c02b4027804e)))) (q (q (q (w 0x72a02bc5550b66 0x28a0e5c319049e 0x131c1768319101e 0x10142b28237054e) (w 0xb0a10ec0a10812 0x87e153831905ba 0x1ecc15e813909b9 0x159400584c70146)) (q (w 0x28e0508409080a 0x274051821f0439 0x28c423856e8147 0x8dc11c84c7054e) (w 0xb1c064802a8147 0x8ec0ec84db04b2 0x28c15384c70406 0xbb42d8856e8193))) (q (q (w 0x13dc1538099013a 0xb1a04ec4c70192 0x3260ec84db04b2 0x27406481f30475) (w 0x27615384c70146 0xb1c11d840d063d 0xea401585250776 0x3c00481db09b6)) (q (w 0x13dc27a8879040a 0x14dc04e82a7098e 0x76401580c88147 0x3a064c2a7098e) (w 0x4e600781db072e 0x27426384f7040a 0x4e2051c5370146 0x8ca09cc4c7013a))))) (q (q (q (q (w 0x23bc11d41f3874e 0x13741ca83bd0b3a 0xa9c064800f03b6 0x131c0f98139013a) (w 0x2760518973074a 0x1c8a051c407107d 0x40c44740c9831e 0x276284809c8273)) (q (w 0x76e153863d0d95 0x1d1a0f9c6970569 0x62e0c587010322 0x80e240848d0779) (w 0x816077882f05a5 0x51a033c24b00cd 0x2c03841478092 0x8762cc895a80e3))) (q (q (w 0x94207dc0ef01f5 0x13fc29b821d0e4e 0x8ac10585b6843f 0xef40118599044a) (w 0xfd41fd83990012 0x14940b981cf0aae 0x87c26b813b052a 0x40aa802389fe)) (q (w 0xdc4234173881e 0x3844ad85b90052 0x2f439140298a6e 0x1eec34287cf082a) (w 0x12140f9863b0c82 0xde14d800708ce 0xef2070c5bf0fcd 0xfd41fd821f90ae)))) (q (q (q (w 0x8b64e987f28443 0x18ec3dd80e105ad 0x88402b40e183e6 0x8c01484d709fe) (w 0x38202bc40f0002 0x38614d80070ae6 0x3c07080370285 0x6ec0e981d50ec2)) (q (w 0xef43b6813b09ae 0x1bbc3a740e18002 0x2f400386970b7e 0x9c0b541438e56) (w 0x260c2b4802b09ba 0x7ce18c8323090a 0x12f40c287c306c9 0x180c49f84df0a92))) (q (q (w 0x260c23384150d0e 0x29401584530ad2 0x1d844d682c705f6 0x1c21481f30286) (w 0x4ec26b84ff0afa 0x14ec1de81730eda 0xc6419180130052 0x15c29e823b0642)) (q (w 0xae000840f0046 0x5a40b581b301b5 0x50c01b85eb00e6 0x7540708761001a) (w 0xc6401581bb03a6 0x135c1aa80130646 0x8ec0b9876d0276 0x14ec1de853d108e)))))) (q (q (q (q (q (w 0x103c011802900ae 0x103c01188ad0002 0x50c3b040138002 0x4ac02d81b3035a) (w 0x15f425d84b708a6 0xfec0b9876d0852 0xa426b80130276 0xae000840f0046)) (q (w 0x74c3b080bd0459 0xf4c39584df0376 0x148c0158467092a 0x135c09d876d0026) (w 0x103c01181730052 0x18a009c00109fe 0x25d2005c00b001a 0x1d82011c4910892))) (q (q (w 0x31c21040298492 0x39402086748057 0x192c2eb86010d1a 0xffc04640378c8e) (w 0x15e4c287608083 0x16ca02dc44f0971 0x21c44c485990436 0x110c25b80c1077a)) (q (w 0x1ce22184b707f6 0x16e2046c2f910a9 0x12f2060c5b702fa 0x23fa063c4b9079e) (w 0xb6206dc0530342 0x16642db40e1844e 0x4ee4bc87608257 0x346068856d10f9)))) (q (q (q (w 0x109a07ac1b501e9 0x225417341438726 0x2b614b80ac82d3 0x19320b5c8690245) (w 0x9c12e417380da 0x1161f78044804f 0xa6c1998657056d 0x10f40bd40bd817a)) (q (w 0x5f617881da82f7 0x346094812501a1 0x90a070c1ed01c1 0x15e40704125844e) (w 0x4c39640e18536 0xc43cb41298e5e 0x7562e0877283a7 0x1d820f9c2b10605))) (q (q (w 0x1ffc0f7421b924a 0xdbc36841ef8386 0x8b645887608443 0x5b2119c1e302c5) (w 0xc43bf4239867e 0x50a11ec7890063 0x1d820a1c3bd03ba 0x10fc11e41dd92ce)) (q (w 0x4741e8897a848b 0x3bc19a80ab06f6 0x2ae00387890172 0x129208ec2fd0ec1) (w 0xedc25b84bd0366 0x124401542478776 0x8be0cc822e8057 0x14ac2a985250a31))))) (q (q (q (q (w 0x108a124c3e9074a 0x80c25c424b88aa 0x1d82101c4bd07ea 0xfec40b424f81ae) (w 0x94602a88e7077a 0x95629e89810b69 0x164c2da81bf03e1 0x32e0658760837f)) (q (w 0x85a12bc85b0ec1 0x35c11c425f8776 0x8e61b8812a81af 0x1d82130c3450ec1) (w 0x7343b041d783ae 0x98e15882ae839b 0x1d82132c2ff0ec1 0x1ecc3b042678f62))) (q (q (w 0x9ae161876084d3 0x1d82136c2f30ec1 0xb1c3b040d381a6 0x9ce164876084df) (w 0x1d8209ec13d0ec1 0x3543b042798f6a 0x316062876081ab 0x1d82061c0c30ec1)) (q (w 0xbec3b040cf819e 0x7460e8876084f7 0x1d82143c2ef0ec1 0xa9c3b0428985e2) (w 0xa3e1548760851b 0xc220ecc1d90ec1 0xac40f042918562 0xa66158834e83c3)))) (q (q (q (w 0x1d8214ec8590ec1 0x20943b042a1867e 0x3fe07f8760854b 0x1d82153c63d0ec1) (w 0x227c3b042a9904e 0xab637387608557 0x1d82157c6a50ec1 0x22943b042b39202)) (q (w 0xade3e68760856b 0x1d8215ec9030ec1 0x26ac3b042bf928a 0xb0e37287608583) (w 0x1d82162c99b0ec1 0x3643b042c78be2 0xb264ef876081b3 0x1d82166ca070ec1))) (q (q (w 0x16943b042cf8816 0x24e158809285a3 0x1d8208cc1190ec1 0x4fc3b040038006) (w 0x1d603a8760827f 0x1d8200bc0170ec1 0xac40f8414f829e 0x4d609a876083e3)) (q (w 0x1d820a8c1510ec1 0x25c3b042d5937e 0x6c60d88760812f 0x1d820edc1db0ec1) (w 0x2743b042d7926e 0x5f60be8760813b 0x6fa068c0d10ec1 0x35c3b041bf8562))))))) (q (q (q (q (q (q (w 0x1e4c0fd879081af 0xb66222825e8563 0x137a14dc29b12b9 0xb6e2918557079a) (w 0x15e40f6890911ed 0x4d603a813485bb 0x64a175c4850bd5 0x274411441ab8356)) (q (w 0x33c13d82728453 0xbbe003878884f7 0x5b2094c1290e6d 0x72c2a842338466) (w 0x1a1442041cb90da 0x74c06f42f18c82 0x14940ec84de81bf 0x8444fb82b883a7))) (q (q (w 0x1fb4148824e8423 0x92e2b285670496 0x9ba0ebc1d704dd 0x3540b641d983b2) (w 0x110c10b416d80d6 0x3ea10bc1fb0776 0x2ce177847b0166 0x1c5207dc8fb09d5)) (q (w 0xb92049c9dd0126 0x58a127c28d00ea 0x52400f855304b2 0xec00580630106) (w 0xffc03685870122 0x62438c870905d6 0x2b40b7818504a6 0x7e09d87548017)))) (q (q (q (w 0x6a201dc9770ea9 0xe1420c409183f2 0x2e44a5413b8f72 0x7e648388bc8293) (w 0xc9212cc2c70e09 0x159c135428f851e 0x41414482aa84d7 0x15d40fd879a8523)) (q (w 0xa8215cc2cb0af2 0xa1c14682e503ee 0x1ac02e808685e7 0x40c07e8275001e) (w 0x203c179888305ca 0x77415381db0542 0x32c3c485bd0e9a 0xa2400b86f7059e))) (q (q (w 0x77614682cb01fe 0x4fc03580211275 0x41c15282a7001e 0xad412b82e50232) (w 0x41e1b8828d04da 0x60c11a80790411 0x35a00cc3710032 0x1e624d824b124e)) (q (w 0x9f42a284550285 0x170c38f40d781f2 0x94c3798141020e 0x67c0ca81a503ba) (w 0x16fc38f40f9830a 0x13fc0198168820f 0x1c7c13685830b72 0xce1b8828d0026))))) (q (q (q (q (w 0x41c0a1c26d1091 0x43c38b80330e2a 0x3e438c88c90f12 0xb3450e82ec8067) (w 0x61414683710066 0xb2c40681068067 0x1c7c13682e8820f 0x41c1b785bf0412)) (q (w 0x9343784107851a 0x1b438f829d04da 0xa3440785bf04c2 0x1b414b88a282d3) (w 0xffc41983bc83bb 0x8ec147814502be 0x80415081dd108e 0x5a4176803f0086))) (q (q (w 0x10e384828d020e 0x2a083c4910bd5 0x1c7c15a880f06d2 0x1c5c08387150026) (w 0x1bcc02187090222 0x1c2c0c4819d0322 0x61407c87190066 0x1b40ef82328017)) (q (w 0x2502083c23704c2 0x2220a2c28d04da 0x15141f9408987fe 0xa841de814707ee) (w 0x124401581671306 0x51438f80130e2a 0x42c38b809f0142 0x224037806b001e)))) (q (q (q (w 0x9bc02082a08057 0xac031806b0042 0x860838719051a 0x166442380810779) (w 0x106038802b907a 0x3c04f81650055 0x41c01080830082 0x614021800b0232)) (q (w 0x1c2407c819d0e32 0x1c2c0c886f30312 0x27c147400b8066 0x9e4135823b001e) (w 0x9a417981f7020e 0x1c2408c8075049e 0x7340d84021850e 0x164172880f0526))) (q (q (w 0x2c143802103fa 0x1c2c0c481910de6 0x2e0c2828d0066 0x1cbc010c105025d) (w 0xa243968731034e 0x69c01087448057 0xac0c487470e86 0x8ac162814f09fe)) (q (w 0xa3411a8293039a 0x860308289030a 0x2c07f81890e81 0x1cc415281288057) (w 0x33c06c815103a2 0xaac07e802b001e 0x3fc07c80210522 0x8600580970512)))))) (q (q (q (q (q (w 0xb8c17981290315 0x4b41528095020a 0x74406c805f04f6 0x3fc0c2828d019e) (w 0x30c0be40338512 0x25c019800f01fa 0x66c0c486f68067 0x2c07f80210066)) (q (w 0xce07f87408043 0x1bf2020c259001d 0x4c435482c701a2 0x3a021c289019a) (w 0x10c00986ff058e 0x41414482d50082 0x1dfa020c0fd0206 0x1fa2021c00b020a))) (q (q (w 0x10402187dd0026 0x3e401580330322 0xb9a021c00b030a 0x203c44182e5105a) (w 0x32c035810700ba 0x10c3988701001e 0x3fc146810301fa 0xac01981910512)) (q (w 0x61407c800b0042 0x26dc22781288067 0x4b406580d30e62 0x82401f804b10f6) (w 0xac01982c905a2 0x3e400582890042 0x1f40a9400b830a 0x163c1b88183059a)))) (q (q (q (w 0xa34165822f0e46 0x2c0cc818f030a 0xdbc13b85b88043 0x1f1421d402b8412) (w 0x1d140b983f107de 0xef43a183f70026 0x17ac24284950922 0xbb4136880f0e9a)) (q (w 0x26c0c2802b05d2 0x63c1468021143e 0x1ec326402b8016 0x121424a83bd07ee) (w 0xce40785eb00da 0x8040ee88470b6d 0x26c015803305da 0x2c0c2828d143e))) (q (q (w 0x314007402b8042 0xaac03a81fd04ce 0xac14382cd05d2 0x1e32010c28d0042) (w 0x4cc037800100f2 0x643d283bd0f2e 0x1dc12b8181059a 0x1c043a383711346)) (q (w 0x61414680210e62 0x63c0d181a1022e 0x21a00cc00b0332 0x82415f807d055e) (w 0x43414682e11286 0x8600e806b01aa 0x9b406a827101ad 0xae1b8828d05ca))))) (q (q (q (q (w 0xac09f82a103ad 0x1e9409980010f1a 0xa3401082e504da 0x1e5c00e80d506e2) (w 0xbcc13c4001821e 0x741b88001050e 0x639887010e8e 0x57c0d5812b0779)) (q (w 0x66400c8001003b 0x45c0d081a3031e 0x1d041b881850016 0x664395800b031e) (w 0x2e32780018016 0x9ac49182371079 0x53c150802502c6 0xa3414480cb0442))) (q (q (w 0x1241074019813a 0x87400c8115008e 0x2c00081850a6e 0x6f416182ac8033) (w 0xa1c146814d0a1e 0x66000801903fe 0x203c15087b704e5 0x16e2010c2df06de)) (q (w 0xaf4015c2a10a86 0x26404f81350042 0x2740c2828d0032 0x62438540198002) (w 0x32438440218332 0x112c02040338042 0x6140c481910252 0x64019800103f6)))) (q (q (q (w 0x112c163403f8016 0x66c00986f70e86 0x5c3a68745001e 0x3f401f8033030a) (w 0x6401982890272 0x40fd828d0596 0x166c2dd40178016 0x58c0ad81e30a82)) (q (w 0x66015806b02da 0x1c7c015c5bf0339 0x12cc00081fb031e 0x2c00b81050042) (w 0x41c40780188043 0x1c2c007809b01aa 0x42c08880330042 0x6140058017020a))) (q (q (w 0x63c38c400b8002 0x43c00bc2530e8e 0x37c3d24019820a 0x2c00c81fb0346) (w 0x170c00240198002 0x5c0b780190e3e 0x2c00081fb0596 0x23841b481e28033)) (q (w 0x9ac15b802502c6 0x88409a82a1029e 0x3fc14480fd0196 0x2740c2828d0032) (w 0x65439140198002 0x6243984021833e 0x45c07f8021000a 0x1600c800b0596))))))))) (q (q (q (q (q (q (q (w 0x140a0823f0e31 0xca002c00b0032 0xef2005c0010c9e 0x64c14b843b0492) (w 0x14dc0fd81550f8a 0x27c43a14019843a 0xffc00c87450026 0x7ec0c7809b0e9a)) (q (w 0x4002864f0006 0x52c0154003830a 0xc0fd871f0966 0x3a001c00b0002) (w 0x1bcc036813d03ae 0x52c38c8119034a 0xa8400b813f030a 0x3c06a81d68033))) (q (q (w 0x68c380806d027a 0x4fc15080190342 0x5c1b8811f0382 0x614146800b0006) (w 0x76a001c001000a 0xc14481390582 0x61468001000a 0x812001c57b0571)) (q (w 0xc043aa40058af6 0x1d52007c5890017 0xa543aa40178a2e 0x8617b87548033) (w 0x1d52012c1cf0ea9 0x8943aa402b823a 0xfe10681e08067 0x2652020c20d03e5)))) (q (q (q (w 0x44a021c00b002e 0x94019404982fe 0x4430540338032 0x72420a4011802a) (w 0x12e3068712802b 0x3a02cc96d0f41 0x3bc070405d802e 0x1860fc824280bf)) (q (w 0xa1447680351401 0xa7c4fb80f6806b 0x147423585a112d2 0x1acc3428197082a) (w 0x18ec31f86410d6e 0x202415d83870716 0x15dc26185030386 0x1f1c506406385de))) (q (q (w 0x1ae2bb80ed0742 0x16a415483cf04a9 0x1b62c985271386 0x3c2037c3ab1351) (w 0x204c0aa40718d8e 0x1c6038808e80eb 0x264203bc3f5048d 0x39c3a5407992e2)) (q (w 0x5ec0e383bc80f7 0x136a03ec43d1102 0x5c2040c52d004a 0x16dc2dc856512fa) (w 0x21e14c825c8107 0x1dc0d980c70779 0xef203bc44505b2 0x1d203fc17300fe))))) (q (q (q (q (w 0x7ac12d83bd0916 0x1b410f407591ce 0x9840ec406d91ce 0x1b429e82a88113) (w 0x11c21d406d9316 0x85437d404793f6 0x2560108582811f 0x137a04bc4670351)) (q (w 0x642928025004e 0x25e04b8904804f 0x5dc2b2804702e9 0xdc4087815f0b6e) (w 0x15e40f2409983f6 0x1cc04b87808137 0x1dba04bc78708ce 0x276158878f024a))) (q (q (w 0xa6a04fc0e70f7d 0x6640b540a185e2 0x2343d040c38172 0x4ec26f408d8eea) (w 0x9c2928025064e 0x239c05d40278172 0x57c16f89648177 0x7543bd40c58ff6)) (q (w 0x1040628078818f 0x10fc2a787fb002e 0x1ea03cc1fb0802 0x1cd40138241030e) (w 0xeaa03dc7770f22 0xe6406e89a90012 0xb6c26f87bf0942 0x21d400c802506aa)))) (q (q (q (w 0x9629088e7030e 0x943a1835d013d 0x82a012c76f0af2 0x2040198569008e) (w 0xce473818710ea 0xcc43a822303e1 0x171c2fe8123009a 0x20d4049807b004a)) (q (w 0xb429081cb0a7a 0x68c25981fb0352 0x24e4010801700f2 0xce2e087ac804b) (w 0x1d3a013c0271035 0x61c40d85c10136 0x940638033004e 0x12cc0fd89390042))) (q (q (w 0x1ba012c01700f2 0x28c131800d0212 0x14a42ab83cf0942 0x61c11882370032) (w 0x39c120400d91ce 0x1dbc3a188f50e5a 0x9e04d87408033 0x1db2023c06702b9)) (q (w 0x1e140068019004e 0xec47381a90042 0x7ec26480170966 0x3603c8025120a) (w 0x84410985591261 0x190415d828313ca 0x48c3c2872b009e 0x171c2fe86b9016a)))))) (q (q (q (q (q (w 0x72c04985330efa 0xb42908075064e 0x132c03c81a303f6 0x3449c80410a26) (w 0x244c04e4019920a 0x191c121876c8043 0x2e443a83550b8e 0x1e40fd87850042)) (q (w 0x1e1c04b8019001a 0x17a42ed80468043 0x5446e80e50c82 0x1e143c187410a06) (w 0x442e380530bfa 0x1df439583330186 0x8404c80750126 0x3403c81a303f6))) (q (q (w 0x241404b87870032 0x464b78780801b 0x5600b82070f01 0xfc24a83db010d) (w 0x14ec2a58009077a 0x15943e2892d0a8e 0x55416f84370872 0x20c2c282510082)) (q (w 0x110c10b8073040e 0x3400880150f02 0x26389878703f6 0x1f44248127086d) (w 0x1e7a006c401088e 0x7b43a787ab044e 0x13c4008c5c10af2 0x153c05d80170066)))) (q (q (q (w 0x97c4b687d302ae 0x1e1200ac1fb088e 0x284399401983f6 0x8a447b40218f1e) (w 0xc9c0df85330042 0xef41e7849f1386 0x25b447385930352 0x182010c1fb04be)) (q (w 0x404041839d06aa 0x14bc26185030022 0x25b400a81fb0042 0x1db400c844700ba) (w 0xcd44fe82428023 0x1e8c02c877306ba 0x2ec00687470f12 0x1740fd825f0fa6))) (q (q (w 0x1e02006c157088e 0xd5405e40158d8e 0x20c399819b0516 0x23436a80770e06) (w 0x174006878f0f42 0x540fd844712da 0x34071876c801b 0x6400a8789066a)) (q (w 0x111c02e81570022 0x72004c7870012 0x4dc08d400d86e2 0x240184011895a) (w 0x764cf8160802b 0x158c25283d30371 0x234c11c800d127a 0x96004877e8043))))) (q (q (q (q (w 0x1e1c00b82450b01 0x9c0188794804f 0x26ba013c1e70012 0x9c3be8787002e) (w 0x9c055876c804f 0x1e1c00b8095004a 0xb62248202804f 0x1e0a018c0190f0d)) (q (w 0x17c3b640339272 0x1e1c02080250066 0xce0188117004e 0x56201dc3fd0779) (w 0x30a01fc7830a26 0x54482404188f6 0x1cac43980ae802b 0x9c0168023035e))) (q (q (w 0xf4446e40238f0e 0x1bea023c0b1016e 0x7bc2fe80eb01ea 0x12c023872b0922) (w 0x1e2419a80230e82 0x1e0422489af017e 0x9408b803f0a06 0x1e1c0198019004e)) (q (w 0x10200ac77d002a 0x1e0c395802110e6 0x1e143c08063001a 0xcc013878703f6) (w 0xcd405c8007081e 0x5401282ef0b82 0x52404285fc800f 0x1ac031818f01d2)))) (q (q (q (w 0x45c3c287410096 0x1c17783350172 0x9c01281fb002a 0x113400740078f0e) (w 0x340488842801b 0x360038787002e 0x5c38a800b0b05 0x2e3c38007001a)) (q (w 0x1db42c9891300d1 0x1c4c3c182f9120a 0x1e1c4b685850032 0x2e00580070fb2) (w 0x192006c1ad0059 0x1541de400f8fd6 0x1d0200ac90d11ce 0xcd40068829001e))) (q (q (w 0x5c38987890386 0x1dfc2c08015007e 0x1c00587810892 0x1db2005c7870012) (w 0x1c0058713003a 0x16a005c77d0f0e 0x6cc440815b0366 0x1e0038712801b)) (q (w 0x1dfc00581e705dd 0x113c006400f8012 0x1e0c00d8062801b 0x2c17783350086) (w 0x113c4b680090efe 0x1c007800d0062 0x24ba003c0710f0e 0x1c10d400988fa))))))) (q (q (q (q (q (q (w 0x1e24003806c8017 0x1c40fa87ae801b 0x24e2007c00700da 0x8f200bc0070056) (w 0x1c438f400f801e 0x4623780108037 0x25b400ec0710f0d 0x1c00f801c8043)) (q (w 0x8422481e6803f 0x2692007c01d001e 0x15ac04440218f76 0x32011c00705ae) (w 0xbbc3bf400d8b82 0x1d8c22781e8804b 0x9e003800f0e2a 0x1e3401380710f25))) (q (q (w 0x982013c00d001e 0x1c146402b800e 0xc6003829c805b 0xa9a019c00704ad) (w 0x1c159403f800e 0x10e003822c8083 0xa2023c007027d 0x1c1364029800e)) (q (w 0x13e0038264809b 0x74a029c00700ad 0x1c0004055800e 0x1e00381428003) (w 0x6a02bc0710f49 0x343c0401b92de 0x1e1c02781e880b3 0x13e038800d0fba)))) (q (q (q (w 0x34027801b0e31 0x4c4b6871e8037 0x6c38b80130fbe 0x9c006804f0e32) (w 0x1c44b78786801b 0x5e4023401380b2 0x5e00b87868037 0x6c02a893f0045)) (q (w 0x2b2011c00f0356 0x14ec2d985550b36 0xbac4e383bf077a 0x1443f780a907fe) (w 0x4841cf83a110e6 0x20c400287bd0c8e 0x8c3a086eb031e 0x7b43be80b30e56))) (q (q (w 0x3bc001800f0996 0x7ec289877f0f0a 0x1c411e80170f0e 0x1db402c800d0026) (w 0x1c4c0148786800b 0x1adc07d8020801b 0x4e0268938801f 0x5e04583f90075)) (q (w 0x1600e80130009 0xb4a009c1bb0061 0x10d406e839d03f2 0x52010c1ed086e) (w 0x2443c440158892 0x15c011c77d0b82 0x1f640298712804f 0x32013c0270afa))))) (q (q (q (q (w 0x9e013803180e2 0xee00f828b01b5 0x122011c0230f01 0x208403e80c112e2) (w 0x112402085810802 0x21cc0474041800a 0x29c0044047803e 0x1b1436688d70c5a)) (q (w 0xa042a985350a36 0xce4008838304fe 0x11c1ff81b50e56 0x23dc47c83a10a66) (w 0x18a435d8655117e 0x19243dd86090d62 0x1bac0c788030c8e 0x15e40f685030e82))) (q (q (w 0x1400f87830eda 0x6bc01d86fa8013 0x1dfc07782030012 0x1e2428181ed0082) (w 0x1e1c22480150032 0x1e0c013811700e2 0x1400f876d0046 0x24003801c8013)) (q (w 0xda003c77d0046 0x140c01c8831073e 0x1c4a004c01f000e 0x1400f87810086) (w 0xac009400b8016 0x2e005801c8023 0x16e43e283550041 0x143c14013803e)))) (q (q (q (w 0xd44438218800b 0xbc01e85d1002e 0x37421c804509da 0xf6c32281c505a6) (w 0x1af431286af0546 0x23dc00782dd077a 0x4c299853b0a96 0x13fc261857903da)) (q (w 0x1c00f808306aa 0x85c01481fb0f0a 0x110c1038073000a 0x2c42a804d0eda) (w 0x79c012400b803a 0x1dfa007c0070016 0xa400e40138016 0x6ac03f4015801e))) (q (q (w 0x6d41ff82eb0036 0x1bac0c78008802f 0x1cac37d80170e82 0x3407780b30076) (w 0xb2c001800f0afa 0x4c002850303da 0x1c00e800b004a 0x740fd8785003e)) (q (w 0x26018800e8007 0x1db402583710065 0x4c001801501ba 0x29401f400d803a) (w 0xb423388671282 0x4e003801d009a 0xa2c0db80111281 0xb42f588870df6)))))) (q (q (w 0x1db40008013009a 0x7c007801d0006 0x1cac0c680f2801f 0x343b68001001e) (w 0x1428180150012 0x1c001800b004a 0x740fd8785003e 0x0)) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h32 h36 h41 h44 h58 h64 h100 h111 h120 h122 h123 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have good : Claims4 f s2753257 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z979,(R u121 Z2093 121),Z3437⟩,⟨Z336,(R u32 Z1187 32),Z2356,Z3710⟩,⟨Z545,Z1440,Z2649,Z3909⟩,⟨(R Z773 u111 111),(R u64 (R u32 Z1626 32) 64),(R (R (R Z3099 u122 122) u123 123) u128 128),(R (R Z4105 u36 36) u100 100)⟩⟩,⟨⟨(R u65 Z64 65),Z1036,(R Z2166 u122 122),Z3505⟩,⟨(R u65 Z447 65),(R u57 Z1248 57),Z2377,Z3752⟩,⟨(R (R Z590 u28 28) u44 44),(R u85 Z1484 85),(R u120 Z2790 120),Z3938⟩,⟨(R u32 Z794 32),Z1785,Z3166,Z4133⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1078 21),Z2253,Z3569⟩,⟨Z480,(R Z1336 u122 122),Z2488,Z3816⟩,⟨Z648,Z1533,(R u127 Z2849 127),(R (R Z3969 u36 36) u100 100)⟩,⟨Z897,(R u37 Z1906 37),(R u64 (R u32 Z3280 32) 64),Z897⟩⟩,⟨⟨Z184,(R u21 Z1131 21),(R u101 Z2311 101),Z3637⟩,⟨Z515,Z1375,Z2604,Z3863⟩,⟨Z700,Z1565,(R (R u57 (R Z2929 u41 41) 57) u58 58),(R (R Z4038 u36 36) u100 100)⟩,⟨(R Z933 u81 81),(R u37 Z1969 37),Z3351,(R Z933 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R Z985 u81 81),(R u121 Z2106 121),Z3452⟩,⟨Z401,(R u32 Z1196 32),Z2362,Z3716⟩,⟨Z551,(R Z1446 u96 96),(R u120 Z2674 120),Z3918⟩,⟨(R u32 Z780 32),Z1730,(R (R Z3104 u122 122) u128 128),(R (R Z4112 u36 36) u100 100)⟩⟩,⟨⟨(R u65 Z69 65),Z1040,Z2170,Z3512⟩,⟨Z463,(R u121 Z1268 121),Z2387,Z3763⟩,⟨Z600,(R u32 Z1501 32),(R u120 Z2794 120),Z3945⟩,⟨Z805,(R (R Z1813 u97 97) u100 100),(R (R Z3205 u122 122) u128 128),Z4141⟩⟩,⟨⟨(R u65 Z129 65),(R u21 Z1085 21),Z2261,Z3577⟩,⟨Z495,(R Z1340 u122 122),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3822⟩,⟨(R Z670 u69 69),Z1545,(R u120 Z2888 120),Z3973⟩,⟨(R Z906 u17 17),(R u37 Z1913 37),Z3319,(R Z906 u17 17)⟩⟩,⟨⟨(R Z272 u5 5),(R u21 Z1144 21),Z2330,Z3644⟩,⟨Z519,(R Z1391 u123 123),Z2618,Z3871⟩,⟨Z721,(R u127 Z1592 127),(R u121 Z2942 121),Z4043⟩,⟨Z943,(R u101 Z1985 101),Z3375,Z943⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z992,Z2135,Z3465⟩,⟨Z405,(R u120 Z1218 120),Z2368,Z3733⟩,⟨Z558,(R u21 Z1458 21),Z2682,Z3924⟩,⟨(R u32 Z785 32),Z1755,(R (R Z3129 u53 53) u63 63),Z4117⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1050 21),(R (R Z2194 u41 41) u44 44),Z3521⟩,⟨Z471,Z1288,(R Z2406 u63 63),Z3776⟩,⟨Z617,(R u32 Z1511 32),(R Z2804 u117 117),Z3952⟩,⟨Z814,(R u37 Z1875 37),(R u127 Z3252 127),Z814⟩⟩,⟨⟨Z155,(R u85 Z1106 85),(R Z2271 u100 100),Z3608⟩,⟨Z500,Z1358,(R Z2563 u58 58),Z3830⟩,⟨Z681,(R Z1550 u96 96),(R (R u120 Z2907 120) u128 128),Z4017⟩,⟨Z923,(R u101 Z1934 101),Z3325,Z923⟩⟩,⟨⟨Z291,(R u85 Z1159 85),Z2340,Z3661⟩,⟨Z525,Z1423,Z2636,Z3881⟩,⟨Z734,(R u127 Z1598 127),(R u57 Z3001 57),Z4055⟩,⟨Z954,(R u101 Z2000 101),Z3412,Z954⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z1014 u28 28),(R (R Z2142 u41 41) u58 58),Z3495⟩,⟨(R u65 Z434 65),Z1235,Z2372,Z3745⟩,⟨Z566,(R u85 Z1475 85),(R Z2697 u100 100),Z3931⟩,⟨(R u32 Z789 32),(R (R Z1760 u97 97) u100 100),(R u127 (R u121 Z3143 121) 127),Z4125⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1066 85),(R (R Z2221 u111 111) u123 123),Z3560⟩,⟨Z475,(R (R Z1312 u28 28) u58 58),(R (R Z2484 u111 111) u128 128),Z3786⟩,⟨(R Z642 u5 5),(R u32 Z1516 32),(R u120 Z2839 120),Z3959⟩,⟨(R Z824 u96 96),(R u101 Z1891 101),(R (R u127 (R (R Z3262 u111 111) u123 123) 127) u128 128),(R Z824 u96 96)⟩⟩,⟨⟨Z173,(R u85 Z1111 85),(R u37 Z2278 37),Z3619⟩,⟨Z505,(R Z1365 u28 28),(R Z2588 u122 122),Z3858⟩,⟨Z692,(R u32 Z1556 32),(R u57 Z2922 57),Z4026⟩,⟨Z927,(R u101 Z1939 101),Z3331,Z927⟩⟩,⟨⟨Z331,(R u85 Z1170 85),Z2347,Z3668⟩,⟨Z532,Z1430,(R Z2644 u123 123),Z3901⟩,⟨Z748,(R u32 Z1614 32),(R u57 Z3014 57),Z4062⟩,⟨Z968,(R u120 Z2047 120),Z3428,Z968⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z980,(R u121 Z2096 121),Z3439⟩,⟨(R Z352 u69 69),Z1188,Z2358,Z3712⟩,⟨Z546,(R Z1441 u96 96),Z2651,Z3910⟩,⟨(R Z775 u111 111),(R u32 (R Z1627 u28 28) 32),(R (R (R Z3100 u122 122) u123 123) u128 128),(R (R Z4106 u36 36) u100 100)⟩⟩,⟨⟨(R u65 Z65 65),Z1037,(R Z2167 u122 122),Z3506⟩,⟨(R u65 Z450 65),(R u57 Z1251 57),Z2379,Z3754⟩,⟨(R (R Z591 u28 28) u44 44),(R u85 Z1487 85),(R u120 Z2791 120),Z3940⟩,⟨(R u32 Z796 32),(R (R Z1788 u33 33) u36 36),(R u64 Z3174 64),Z4134⟩⟩,⟨⟨(R u65 Z126 65),(R u21 Z1080 21),Z2255,Z3570⟩,⟨Z488,(R Z1337 u122 122),(R u57 Z2490 57),Z3817⟩,⟨Z651,Z1536,(R u127 Z2850 127),Z3970⟩,⟨Z898,(R u37 Z1910 37),(R u64 (R u32 Z3283 32) 64),Z898⟩⟩,⟨⟨(R Z191 u100 100),(R u21 Z1133 21),(R u101 Z2320 101),Z3639⟩,⟨Z516,Z1384,Z2610,Z3864⟩,⟨Z718,Z1570,(R u121 Z2939 121),Z4039⟩,⟨(R Z934 u81 81),(R u37 Z1970 37),Z3352,(R Z934 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R Z988 u81 81),(R u121 Z2109 121),Z3454⟩,⟨Z402,(R u32 Z1199 32),Z2365,Z3721⟩,⟨Z554,(R u21 Z1449 21),Z2675,Z3919⟩,⟨Z781,Z1732,(R u57 Z3111 57),Z4114⟩⟩,⟨⟨(R u65 Z70 65),Z1041,Z2188,Z3515⟩,⟨Z466,(R u121 Z1271 121),Z2389,Z3773⟩,⟨Z604,(R u32 Z1503 32),(R u120 Z2795 120),(R (R Z3949 u36 36) u100 100)⟩,⟨Z807,(R (R Z1814 u97 97) u100 100),(R (R Z3206 u122 122) u128 128),Z4146⟩⟩,⟨⟨(R u65 Z130 65),(R u21 Z1086 21),Z2262,Z3578⟩,⟨Z497,Z1341,Z2541,Z3823⟩,⟨Z671,Z1546,(R u120 Z2892 120),Z3974⟩,⟨(R Z908 u17 17),(R u37 Z1915 37),Z3321,(R Z908 u17 17)⟩⟩,⟨⟨Z284,Z1154,Z2335,Z3645⟩,⟨Z520,(R Z1392 u123 123),Z2619,Z3872⟩,⟨Z722,(R u127 Z1595 127),(R u121 Z2943 121),Z4048⟩,⟨Z944,(R u101 Z1987 101),Z3390,Z944⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1005,(R (R (R Z2138 u41 41) u44 44) u58 58),Z3467⟩,⟨(R u1 Z408 1),Z1220,Z2369,Z3735⟩,⟨Z559,(R u21 Z1461 21),(R u120 Z2684 120),(R (R Z3928 u36 36) u100 100)⟩,⟨Z786,Z1756,(R u127 (R u121 Z3132 121) 127),Z4121⟩⟩,⟨⟨(R u1 Z92 1),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2205,Z3524⟩,⟨Z472,Z1294,Z2435,Z3780⟩,⟨Z619,(R u32 Z1512 32),Z2806,Z3953⟩,⟨Z816,(R u37 Z1879 37),(R (R u127 (R (R Z3258 u111 111) u123 123) 127) u128 128),Z816⟩⟩,⟨⟨Z158,(R u85 Z1107 85),(R Z2273 u100 100),Z3613⟩,⟨Z501,(R Z1362 u28 28),(R Z2565 u58 58),Z3833⟩,⟨Z684,(R Z1552 u96 96),(R (R u120 Z2909 120) u128 128),Z4018⟩,⟨Z924,(R u101 Z1936 101),Z3326,Z924⟩⟩,⟨⟨(R Z296 u69 69),(R u85 Z1166 85),Z2341,Z3663⟩,⟨Z528,Z1424,Z2639,Z3895⟩,⟨Z736,(R u127 Z1599 127),(R u57 Z3002 57),Z4056⟩,⟨(R Z959 u17 17),(R Z2009 u111 111),Z3424,(R Z959 u17 17)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z1015 u28 28),(R (R Z2143 u44 44) u58 58),Z3496⟩,⟨(R u65 Z437 65),(R u57 Z1239 57),Z2373,Z3746⟩,⟨Z567,(R u85 Z1478 85),Z2753,Z3932⟩,⟨(R u32 Z791 32),(R (R Z1761 u97 97) u100 100),(R u127 (R u121 Z3144 121) 127),Z4126⟩⟩,⟨⟨(R u65 Z115 65),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R Z2222 u111 111) u123 123),Z3563⟩,⟨Z477,(R (R Z1314 u28 28) u58 58),(R (R Z2485 u111 111) u128 128),Z3789⟩,⟨(R Z644 u5 5),Z1517,(R u127 (R u120 Z2840 120) 127),Z3963⟩,⟨Z883,(R u101 Z1895 101),(R u127 (R (R Z3263 u111 111) u123 123) 127),Z883⟩⟩,⟨⟨Z175,(R u85 Z1112 85),(R u37 Z2284 37),Z3620⟩,⟨Z509,(R Z1366 u28 28),(R Z2589 u122 122),Z3859⟩,⟨Z695,(R u32 Z1558 32),(R u57 Z2923 57),Z4027⟩,⟨Z929,(R u101 Z1940 101),Z3337,Z929⟩⟩,⟨⟨Z333,(R u85 Z1171 85),Z2348,Z3670⟩,⟨Z533,Z1434,(R Z2645 u123 123),(R (R Z3906 u36 36) u100 100)⟩,⟨Z751,(R u64 (R u32 Z1616 32) 64),(R u57 Z3015 57),Z4063⟩,⟨Z969,(R u120 Z2051 120),Z3432,Z969⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z982,(R u121 Z2100 121),Z3445⟩,⟨Z377,(R u32 Z1193 32),Z2359,Z3713⟩,⟨Z548,(R Z1443 u96 96),Z2656,Z3915⟩,⟨Z777,Z1712,(R (R (R Z3101 u122 122) u123 123) u128 128),(R (R Z4107 u36 36) u100 100)⟩⟩,⟨⟨(R u65 Z67 65),Z1038,(R Z2168 u122 122),Z3508⟩,⟨Z459,(R Z1256 u17 17),Z2380,Z3756⟩,⟨Z596,Z1496,(R u120 Z2792 120),Z3943⟩,⟨(R u32 Z797 32),Z1808,Z3178,Z4138⟩⟩,⟨⟨(R u65 Z127 65),(R u21 Z1081 21),Z2256,Z3572⟩,⟨Z491,(R Z1338 u122 122),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3820⟩,⟨Z654,Z1543,(R u127 Z2852 127),Z3971⟩,⟨Z899,(R u37 Z1911 37),Z3317,Z899⟩⟩,⟨⟨Z261,(R u21 Z1140 21),(R Z2325 u111 111),Z3641⟩,⟨Z517,(R Z1389 u123 123),Z2615,Z3866⟩,⟨Z719,(R Z1579 u63 63),(R u121 Z2940 121),Z4041⟩,⟨Z936,(R u37 Z1971 37),Z3353,Z936⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z989,(R Z2112 u97 97),Z3456⟩,⟨Z403,Z1214,Z2366,Z3722⟩,⟨Z555,(R u21 Z1452 21),(R u120 Z2678 120),Z3922⟩,⟨Z782,(R (R Z1734 u33 33) u36 36),(R u57 Z3112 57),Z4115⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1044 21),(R (R Z2191 u41 41) u44 44),Z3517⟩,⟨Z469,(R u121 Z1274 121),Z2395,Z3774⟩,⟨Z612,Z1506,Z2797,Z3950⟩,⟨Z810,(R (R Z1815 u97 97) u100 100),(R (R Z3207 u122 122) u128 128),Z4152⟩⟩,⟨⟨Z141,(R u85 Z1103 85),Z2265,Z3579⟩,⟨Z498,Z1353,Z2551,Z3824⟩,⟨Z677,(R Z1547 u96 96),(R u120 Z2897 120),Z3978⟩,⟨Z920,(R u101 Z1932 101),Z3322,Z920⟩⟩,⟨⟨Z287,(R u85 Z1156 85),Z2336,Z3647⟩,⟨Z521,(R Z1393 u123 123),Z2626,Z3874⟩,⟨Z723,Z1596,(R u121 Z2944 121),(R (R Z4053 u36 36) u100 100)⟩,⟨Z945,(R u101 Z1996 101),Z3399,Z945⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1011 u28 28),(R (R (R Z2140 u41 41) u44 44) u58 58),Z3488⟩,⟨(R u1 Z420 1),(R u120 Z1221 120),Z2370,Z3742⟩,⟨Z560,(R u21 Z1462 21),(R u120 Z2686 120),Z3929⟩,⟨(R u32 Z787 32),Z1757,(R u121 Z3137 121),Z4122⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1060 85),(R (R Z2217 u111 111) u123 123),Z3525⟩,⟨Z473,(R (R Z1310 u28 28) u58 58),(R u64 Z2438 64),Z3783⟩,⟨Z621,(R u32 Z1513 32),(R (R (R Z2830 u53 53) u56 56) u63 63),Z3954⟩,⟨Z818,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R u127 (R Z3259 u123 123) 127) u128 128),Z818⟩⟩,⟨⟨(R Z163 u36 36),(R u85 Z1108 85),(R Z2274 u100 100),Z3614⟩,⟨Z502,(R Z1363 u28 28),(R Z2567 u58 58),Z3841⟩,⟨Z689,Z1553,(R (R u120 Z2910 120) u128 128),(R (R Z4022 u36 36) u100 100)⟩,⟨Z925,(R u101 Z1937 101),Z3327,Z925⟩⟩,⟨⟨Z308,(R u85 Z1167 85),Z2342,Z3665⟩,⟨Z530,Z1428,(R Z2641 u123 123),Z3896⟩,⟨Z741,(R Z1600 u96 96),(R u57 Z3003 57),Z4057⟩,⟨(R Z962 u17 17),(R u120 Z2045 120),Z3425,(R Z962 u17 17)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1017,Z2154,Z3500⟩,⟨(R u65 Z441 65),(R u57 Z1242 57),Z2374,Z3747⟩,⟨(R (R Z588 u28 28) u44 44),(R u85 Z1481 85),Z2771,Z3933⟩,⟨Z792,Z1765,(R u121 Z3150 121),Z4130⟩⟩,⟨⟨(R u65 Z116 65),Z1076,Z2250,Z3564⟩,⟨Z478,Z1325,(R (R Z2486 u111 111) u128 128),Z3792⟩,⟨Z645,Z1525,(R u127 (R u120 Z2841 120) 127),Z3964⟩,⟨Z894,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u64 Z3276 64),Z894⟩⟩,⟨⟨Z178,Z1128,(R u37 Z2290 37),Z3632⟩,⟨Z512,Z1372,(R Z2591 u122 122),Z3861⟩,⟨Z697,(R u32 Z1559 32),(R u57 Z2925 57),Z4032⟩,⟨(R Z930 u81 81),Z1958,Z3339,(R Z930 u81 81)⟩⟩,⟨⟨Z334,Z1180,Z2349,Z3707⟩,⟨Z541,Z1435,(R Z2646 u123 123),Z3907⟩,⟨Z753,(R u64 (R u32 Z1621 32) 64),Z3052,(R (R Z4103 u36 36) u100 100)⟩,⟨Z970,(R u120 Z2053 120),Z3433,Z970⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R Z983 u81 81),(R u121 Z2102 121),Z3449⟩,⟨Z400,Z1194,Z2361,Z3715⟩,⟨Z550,(R Z1445 u96 96),Z2662,Z3916⟩,⟨Z778,Z1729,(R (R Z3102 u122 122) u123 123),(R (R Z4111 u36 36) u100 100)⟩⟩,⟨⟨(R u65 Z68 65),Z1039,(R Z2169 u122 122),Z3509⟩,⟨Z460,(R u121 Z1265 121),Z2383,Z3757⟩,⟨Z597,Z1500,(R u120 Z2793 120),Z3944⟩,⟨Z804,Z1811,(R Z3183 u58 58),Z4139⟩⟩,⟨⟨(R u65 Z128 65),(R u21 Z1082 21),Z2259,Z3574⟩,⟨Z492,(R Z1339 u122 122),(R u121 Z2516 121),Z3821⟩,⟨(R Z665 u69 69),Z1544,(R u120 Z2886 120),Z3972⟩,⟨Z903,(R u37 Z1912 37),Z3318,Z903⟩⟩,⟨⟨(R Z270 u5 5),(R u21 Z1141 21),Z2329,Z3642⟩,⟨Z518,(R Z1390 u123 123),Z2616,Z3868⟩,⟨Z720,Z1591,(R u121 Z2941 121),Z4042⟩,⟨Z941,(R u37 Z1972 37),Z3359,Z941⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z990,Z2117,Z3458⟩,⟨Z404,(R u120 Z1215 120),Z2367,Z3724⟩,⟨Z557,(R u21 Z1456 21),(R u120 Z2680 120),Z3923⟩,⟨(R u32 Z783 32),(R (R Z1735 u33 33) u36 36),(R u57 Z3124 57),Z4116⟩⟩,⟨⟨Z88,(R u21 Z1046 21),(R (R Z2193 u41 41) u44 44),Z3519⟩,⟨Z470,(R Z1282 u81 81),Z2400,Z3775⟩,⟨Z616,Z1510,Z2798,Z3951⟩,⟨Z812,(R u37 Z1873 37),(R (R Z3210 u122 122) u128 128),Z4165⟩⟩,⟨⟨Z149,(R u85 Z1104 85),Z2268,Z3601⟩,⟨Z499,Z1355,(R Z2562 u58 58),Z3825⟩,⟨Z678,(R Z1549 u96 96),(R (R u120 Z2906 120) u128 128),Z3979⟩,⟨Z922,(R u101 Z1933 101),Z3323,Z922⟩⟩,⟨⟨Z288,(R u85 Z1157 85),Z2339,Z3651⟩,⟨Z522,Z1422,Z2630,Z3875⟩,⟨Z724,(R u127 Z1597 127),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4054⟩,⟨Z946,(R u101 Z1997 101),Z3408,Z946⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z1013 u28 28),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3489⟩,⟨(R Z429 u41 41),(R u120 Z1224 120),Z2371,Z3743⟩,⟨Z565,(R u21 Z1464 21),(R u120 Z2691 120),Z3930⟩,⟨Z788,Z1758,(R u121 Z3138 121),Z4124⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1062 85),(R (R Z2219 u111 111) u123 123),Z3543⟩,⟨Z474,(R (R Z1311 u28 28) u58 58),(R (R Z2482 u111 111) u128 128),Z3784⟩,⟨Z622,(R u32 Z1514 32),(R u127 (R u120 Z2837 120) 127),Z3958⟩,⟨Z821,(R u101 Z1889 101),(R (R u127 (R (R Z3260 u111 111) u123 123) 127) u128 128),Z821⟩⟩,⟨⟨(R Z164 u36 36),(R u85 Z1109 85),Z2276,Z3615⟩,⟨Z504,(R Z1364 u28 28),Z2586,Z3854⟩,⟨Z690,(R u32 Z1554 32),(R (R u120 Z2911 120) u128 128),Z4025⟩,⟨Z926,(R u101 Z1938 101),Z3328,Z926⟩⟩,⟨⟨(R Z323 u5 5),(R u85 Z1168 85),Z2346,Z3666⟩,⟨Z531,Z1429,(R Z2642 u123 123),Z3897⟩,⟨Z747,(R u32 Z1609 32),(R u57 Z3013 57),Z4058⟩,⟨Z967,Z2046,Z3427,Z967⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1020,(R Z2164 u122 122),Z3503⟩,⟨(R u65 Z443 65),(R u57 Z1245 57),Z2375,Z3749⟩,⟨(R (R Z589 u28 28) u44 44),(R u85 Z1482 85),(R (R Z2777 u53 53) u56 56),Z3937⟩,⟨(R u32 Z793 32),Z1782,Z3158,Z4131⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1077 21),Z2252,Z3568⟩,⟨Z479,Z1331,(R Z2487 u128 128),Z3810⟩,⟨Z647,Z1532,(R u120 Z2842 120),Z3965⟩,⟨Z896,Z1905,(R u64 (R u32 Z3277 32) 64),Z896⟩⟩,⟨⟨Z181,(R u21 Z1130 21),(R Z2299 u41 41),Z3635⟩,⟨Z513,Z1373,(R Z2593 u122 122),Z3862⟩,⟨Z698,(R u32 Z1561 32),(R u57 Z2927 57),Z4034⟩,⟨(R Z932 u81 81),(R u37 Z1959 37),Z3341,(R Z932 u81 81)⟩⟩,⟨⟨Z335,Z1182,Z2353,Z3708⟩,⟨Z544,Z1436,Z2647,Z3908⟩,⟨Z756,(R u64 (R u32 Z1622 32) 64),(R (R (R Z3076 u28 28) u44 44) u58 58),(R (R Z4104 u36 36) u100 100)⟩,⟨Z971,(R u120 Z2057 120),Z3436,Z971⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
