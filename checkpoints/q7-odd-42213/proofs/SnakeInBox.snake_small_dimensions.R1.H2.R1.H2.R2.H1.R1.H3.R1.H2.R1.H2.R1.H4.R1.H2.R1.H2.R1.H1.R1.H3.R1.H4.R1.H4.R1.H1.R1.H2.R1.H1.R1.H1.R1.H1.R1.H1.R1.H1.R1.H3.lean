import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2700077 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 125357748158536) (lf 57349) (lf 57349)) (lf 1532077) (lf 13758931085) (lf 62129722499121)) (node (lf 110512261111941) (lf 132504104607917) (lf 6174711890) (lf 141304358772929)) (node (lf 118207768879239) (lf 139101174472877) (lf 9298167940976811344076) (lf 3277119)) (node (lf 55528894308389) (lf 1026932878649892996) (lf 130857387475110) (lf 92369177608216))) (node (node (node (lf 11074084997) (lf 125359358771296) (lf 11074084997) (lf 11074084997)) (lf 8707709976289488437388) (lf 14966989007) (lf 1007715)) (node (lf 1187857) (lf 3557179428) (lf 122060287959190) (lf 3326211)) (node (lf 119307280507017) (lf 106115691405495) (lf 140202833862863) (lf 3195211)) (node (lf 1026915284316102788) (lf 127007486189767) (lf 68727060930661) (lf 1572928))) (node (node (lf 11208302727) (lf 11745419407) (lf 53331750395921) (lf 8389615675)) (node (lf 10403111059) (lf 855785096552431766) (lf 1008925627771322520) (lf 3277083)) (node (lf 10805797013) (lf 4362469408) (lf 141302345441489) (lf 3293535)) (node (lf 100616656707719) (lf 43985364631620) (lf 139104127590605) (lf 126455112319016))) (node (node (lf 40133852274697) (lf 62126769446957) (lf 132506252353741) (lf 69827176546366)) (node (lf 7822230218758660702340) (lf 4228341811) (lf 68725987057741) (lf 3326247)) (node (lf 1297089473536073752) (lf 55531042054213) (lf 59380406452260) (lf 3252619)) (node (lf 26391030841352) (lf 1695949) (lf 13503521126143398363182) (lf 126456051843126)))) (node (node (node (node (lf 1106053) (lf 139651399532616) (lf 1106053) (lf 1106053)) (lf 3288703013) (lf 1695823) (lf 62129789599792)) (node (lf 110512261243017) (lf 132503030800529) (lf 1761367) (lf 141303419248833)) (node (lf 819738705199775878) (lf 16980091053) (lf 53332690001999) (lf 3178821)) (node (lf 55528894275589) (lf 56630151028807) (lf 132506789404873) (lf 109961363914776))) (node (node (node (lf 13221666949) (lf 139653010145376) (lf 13221666949) (lf 13221666949)) (lf 7449485359) (lf 16040714439) (lf 811059)) (node (lf 2951695242168969052172) (lf 12416622741) (lf 119311441764553) (lf 3227913)) (node (lf 7969714099905612644488) (lf 140200686117039) (lf 1144037465621479630) (lf 3342667)) (node (lf 25841275035655) (lf 127007083520135) (lf 68726792429645) (lf 1835104))) (node (node (lf 11208417415) (lf 16040452239) (lf 62128917192721) (lf 68727732019293)) (node (lf 117108257235091) (lf 104465886920854) (lf 6376087635) (lf 3211553)) (node (lf 846764701211852940) (lf 141300197744801) (lf 9445746397716005126304) (lf 3228003)) (node (lf 127005875364007) (lf 114912455614661) (lf 1135037413527748780) (lf 109963242962996))) (node (node (lf 79791760605864921497911300) (lf 62126769446929) (lf 123709085524113) (lf 141304358756543)) (node (lf 30238247673863) (lf 12819341499) (lf 123709890978005) (lf 3260715)) (node (lf 15100813465) (lf 46734412128261) (lf 61029808365607) (lf 1179664)) (node (lf 101716705222793) (lf 1679437) (lf 132507192058031) (lf 109964048269376)))) (node (node (node (node (lf 1089541) (lf 131955623329876) (lf 1089541) (lf 1089541)) (lf 11879686309) (lf 6375989319) (lf 132507192074449)) (node (lf 9731940485) (lf 3691421747) (lf 51682885648454) (lf 3162371)) (node (lf 2147688470) (lf 69823350956091) (lf 69825364418639) (lf 3293509)) (node (lf 99517413531813) (lf 56629748359175) (lf 132506789388457) (lf 125354526933016))) (node (node (node (lf 1543577607) (lf 139653278580836) (lf 1543577607) (lf 1543577607)) (lf 4228243471) (lf 1712209) (lf 2072789)) (node (lf 7674638256168252850312) (lf 30239992635415) (lf 119311441666201) (lf 3162391)) (node (lf 7969822190145161560200) (lf 1144019871287689390) (lf 53332689952801) (lf 3178845)) (node (lf 56627600613383) (lf 963883583378350214) (lf 13429788193594314162220) (lf 2064508))) (node (node (lf 22541666164743) (lf 26941189333009) (lf 123709085573321) (lf 8389492828)) (node (lf 12147957909) (lf 106115288719529) (lf 14967070875) (lf 3178789)) (node (lf 990895282853150860) (lf 9445602264933595545760) (lf 194620404039779) (lf 3195245)) (node (lf 1035927981531652230) (lf 7969930299079227113608) (lf 62129856897071) (lf 138550545711156))) (node (node (lf 92919001325703) (lf 132503030849705) (lf 5839167571) (lf 140754602934462)) (node (lf 47832446984199) (lf 106115557187765) (lf 16980353243) (lf 3211569)) (node (lf 106113677861009) (lf 117111747322053) (lf 60480052543526) (lf 116557896908816)) (node (lf 8560081976655523119240) (lf 6241755205) (lf 140203773452463) (lf 125357211287616)))) (node (node (node (node (lf 4630618117) (lf 125358687682646) (lf 4630618117) (lf 4630618117)) (lf 11611185293) (lf 6375989263) (lf 8892402629997261095088)) (node (lf 112711552868493) (lf 3691405331) (lf 122610110881991) (lf 3252619)) (node (lf 88520954929301) (lf 69823216705591) (lf 123710025195735) (lf 3227975)) (node (lf 125906229469349) (lf 12027664488512367419398) (lf 1049465172316979368) (lf 139648178307096))) (node (node (node (lf 4764917767) (lf 138554572243056) (lf 4764917767) (lf 4764917767)) (lf 12819243183) (lf 53331750412305) (lf 1745077)) (node (lf 3422740499) (lf 30239925518358) (lf 123709622395033) (lf 3293463)) (node (lf 12550627475) (lf 4362584112) (lf 53332622835744) (lf 3293533)) (node (lf 10847144907794660253702) (lf 44535120453701) (lf 132507057823917) (lf 105564391079976))) (node (node (lf 40133315338245) (lf 35737416605737) (lf 123709085573265) (lf 69827243663423)) (node (lf 117110136316053) (lf 106115288703129) (lf 68725987057755) (lf 3326245)) (node (lf 53330676293657) (lf 1613893) (lf 59930162274341) (lf 3211631)) (node (lf 26940786663433) (lf 8560262142083443753096) (lf 69826438291535) (lf 116560447045686))) (node (node (lf 92918464454789) (lf 106114751766697) (lf 5839151123) (lf 141304359002337)) (node (lf 10256777044238822162438) (lf 16980091067) (lf 15101305037) (lf 3227955)) (node (lf 1351717) (lf 117111478853765) (lf 130857454854310) (lf 131951059927056)) (node (lf 385069) (lf 14832771277) (lf 1144046262788145326) (lf 139650862661696))))) (node (node (node (node (node (lf 155653) (lf 126457259802696) (lf 155653) (lf 155653)) (lf 1532079) (lf 15906611405) (lf 62129789829200)) (node (lf 92919001391241) (lf 132503030833297) (lf 5704925252) (lf 141304224686305)) (node (lf 118209782161559) (lf 16980123837) (lf 1826911) (lf 3309887)) (node (lf 55528088969221) (lf 1026937276964839556) (lf 132506789404901) (lf 98966247473176))) (node (node (node (lf 13221568645) (lf 126458870415456) (lf 13221568645) (lf 13221568645)) (lf 1433647) (lf 16040730831) (lf 1007699)) (node (lf 26940249612297) (lf 434226) (lf 118761685827734) (lf 3350935)) (node (lf 101715094446217) (lf 140200686117051) (lf 140202699612375) (lf 3244363)) (node (lf 1026919682631049348) (lf 113812943986823) (lf 62129722662957) (lf 1638472))) (node (node (lf 13355786375) (lf 16040452263) (lf 62128917192777) (lf 8523833435)) (node (lf 84672462880915) (lf 104465954168998) (lf 1794139) (lf 3293467)) (node (lf 12684894363) (lf 106115691421873) (lf 9445746397716005191888) (lf 3318163)) (node (lf 127005875314855) (lf 40136872591368) (lf 139104127590573) (lf 131952670539816))) (node (node (lf 40134926016521) (lf 35737416572945) (lf 123709085556881) (lf 69827176415294)) (node (lf 1237015) (lf 4228341787) (lf 68725718556749) (lf 3162411)) (node (lf 1297089473536073744) (lf 46734143692805) (lf 1062977070777794724) (lf 3187075)) (node (lf 26391030824968) (lf 1794253) (lf 13503584177088541343790) (lf 131953610063926)))) (node (node (node (node (lf 1204357) (lf 117661971955796) (lf 1204357) (lf 1204357)) (lf 7315267629) (lf 5436465223) (lf 62129655382064)) (node (lf 7379454313395251101828) (lf 132504104607889) (lf 52232641470535) (lf 1157564759124345056)) (node (lf 963853893275631750) (lf 9298023808194401697964) (lf 69825498701911) (lf 3195205)) (node (lf 10773132750418941878276) (lf 43435608825863) (lf 132506789404841) (lf 116558433779736))) (node (node (node (lf 13221798021) (lf 126459138850916) (lf 13221798021) (lf 13221798021)) (lf 4228243495) (lf 13893165199) (lf 679987)) (node (lf 6493974569610265067656) (lf 846777897163456660) (lf 119311441764505) (lf 3326217)) (node (lf 7969822190145161576596) (lf 140200551866551) (lf 1843297) (lf 3178833)) (node (lf 56628003282983) (lf 127008023109831) (lf 68726792429613) (lf 1867876))) (node (node (lf 13355901063) (lf 8781505959783715618958) (lf 101553310987325458780586000) (lf 68727664902236)) (node (lf 12147925139) (lf 106115288719541) (lf 4501428942933745877018) (lf 3244321)) (node (lf 990879889287708812) (lf 141300197728433) (lf 9445746397715736690848) (lf 3309923)) (node (lf 127005875298439) (lf 114912455614601) (lf 1957999) (lf 123157382692916))) (node (node (lf 84122371432583) (lf 91880723694654925561987088) (lf 132506252353681) (lf 140203773386943)) (node (lf 47830433718279) (lf 12685107355) (lf 139103322218715) (lf 3309867)) (node (lf 12953329809) (lf 55531042021381) (lf 56631493189671) (lf 100065222246416)) (node (lf 128105521225897) (lf 5436448837) (lf 140203907735759) (lf 116561118134336)))) (node (node (node (node (lf 2483101701) (lf 138552693194836) (lf 2483101701) (lf 2483101701)) (lf 12685025453) (lf 7449731143) (lf 132507057856721)) (node (lf 95117487743109) (lf 3959857203) (lf 51682885648406) (lf 3187075)) (node (lf 1677901832) (lf 35738356211759) (lf 12913153249393756520526) (lf 3342661)) (node (lf 95119098552453) (lf 56630687948871) (lf 128108474212521) (lf 126454038577176))) (node (node (node (lf 2617319431) (lf 131956831289446) (lf 2617319431) (lf 2617319431)) (lf 7449600047) (lf 53331750412361) (lf 2072757)) (node (lf 7674638256168252833928) (lf 34638307581975) (lf 123709622493385) (lf 3211543)) (node (lf 155035032051730) (lf 1144019321196298414) (lf 53332555735073) (lf 3195229)) (node (lf 56628540203047) (lf 1035941177416278150) (lf 13429788191944442740780) (lf 2080894))) (node (node (lf 40133852209159) (lf 62125695688745) (lf 132505178595529) (lf 1153060608667254972)) (node (lf 14295441557) (lf 106115288719513) (lf 122060556427418) (lf 3195173)) (node (lf 1318945) (lf 9445602264933595480224) (lf 1876069) (lf 3244397)) (node (lf 1384489) (lf 8560226109437932765320) (lf 69826572574799) (lf 139650057355316))) (node (node (lf 110511187370119) (lf 106114751783057) (lf 6107603027) (lf 1153061708313116862)) (node (lf 10256632912558071889926) (lf 12953559227) (lf 123709890928845) (lf 3244337)) (node (lf 123705863905425) (lf 125907840344261) (lf 56631426072614) (lf 117657408552976)) (node (lf 8560118005452542083208) (lf 7315497029) (lf 140203773255855) (lf 126456722931776)))) (node (node (node (node (lf 4630814725) (lf 131955757547606) (lf 4630814725) (lf 4630814725)) (lf 15906218149) (lf 7449731087) (lf 9445818464107209818288)) (node (lf 13758472325) (lf 3959840787) (lf 122609976533143) (lf 3260675)) (node (lf 101715094462613) (lf 69823216672815) (lf 140202833862875) (lf 3293511)) (node (lf 99517413499013) (lf 12027736546106405347334) (lf 1080992019110232232) (lf 1376296))) (node (node (node (lf 4765048839) (lf 139654083887216) (lf 4765048839) (lf 4765048839)) (lf 11879702671) (lf 53331750395977) (lf 138553767657652)) (node (lf 5570224147) (lf 34088551759894) (lf 1008925627905638600) (lf 3326231)) (node (lf 14698111123) (lf 4362584096) (lf 53332488618016) (lf 3342685)) (node (lf 10847144912193109417990) (lf 40136939708425) (lf 139104396091597) (lf 109962437656616))) (node (node (lf 22541666164741) (lf 26941055115281) (lf 123709085556937) (lf 69827243532351)) (node (lf 12147925125) (lf 101716973658265) (lf 68725718605909) (lf 3211559)) (node (lf 53330676293649) (lf 46734412161093) (lf 59380406698052) (lf 3285391)) (node (lf 26940786647049) (lf 647245) (lf 69826438291503) (lf 117659958689846))) (node (node (lf 110510650499205) (lf 97318390276241) (lf 1744981) (lf 141304359002305)) (node (lf 100615582834835) (lf 106115557138605) (lf 16980386013) (lf 3309875)) (node (lf 29140078370853) (lf 125907571875973) (lf 1071984270166769830) (lf 138548129792016)) (node (lf 483373) (lf 15906513101) (lf 1144045712428351662) (lf 116561655005256))))) (node (node (node (node (node (lf 155655) (lf 131954818023496) (lf 155655) (lf 155655)) (lf 12483674284) (lf 15906480269) (lf 62129789829168)) (node (lf 110511187435657) (lf 106114751733905) (lf 6174711876) (lf 141304224686273)) (node (lf 118209782145171) (lf 12685058221) (lf 53332690034775) (lf 3326271)) (node (lf 29140078338053) (lf 1630279) (lf 128108608659657) (lf 100065759117336))) (node (node (node (lf 11074117765) (lf 131956428636256) (lf 11074117765) (lf 11074117765)) (lf 3288719399) (lf 14027448463) (lf 1007667)) (node (lf 44533509529617) (lf 3557179428) (lf 122060220711062) (lf 3178761)) (node (lf 119307817394313) (lf 106115691372719) (lf 140202699579599) (lf 3260747)) (node (lf 1368103) (lf 127008023060679) (lf 68727060930637) (lf 1736788))) (node (node (lf 11208351879) (lf 12819226767) (lf 53331750363153) (lf 8523833403)) (node (lf 10268876947) (lf 104465954168982) (lf 6376104027) (lf 3326235)) (node (lf 12684796045) (lf 141300197744829) (lf 8302034753247350751392) (lf 3342687)) (node (lf 127004935774343) (lf 43985364631560) (lf 139104127393965) (lf 100067638165556))) (node (node (lf 40134926082057) (lf 62126769446953) (lf 132505178579089) (lf 69826371108926)) (node (lf 30238247673875) (lf 8254906427) (lf 12839366271999406669900) (lf 3195179)) (node (lf 10805780625) (lf 55530236715013) (lf 1892455) (lf 3219847)) (node (lf 97318121808009) (lf 1794255) (lf 13503584176538181550126) (lf 138550679928886)))) (node (node (node (node (lf 1204359) (lf 123159530176596) (lf 1204359) (lf 1204359)) (lf 7315234853) (lf 6376005711) (lf 132507192107241)) (node (lf 7379454317793297612932) (lf 8855301943827497320616) (lf 52232641470487) (lf 1157564759124345024)) (node (lf 1253401) (lf 1564735) (lf 69825498701903) (lf 3227973)) (node (lf 10773348923201055662084) (lf 56630687899719) (lf 128108608430249) (lf 117657945423896))) (node (node (node (lf 7231862348606289805445) (lf 131956697071716) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 3154436111) (lf 16040845519) (lf 67076786634802)) (node (lf 7674566190327676371080) (lf 1499191) (lf 123709622509769) (lf 3178765)) (node (lf 7969822186296669536392) (lf 140200551833775) (lf 53332690051153) (lf 3211601)) (node (lf 30239321546759) (lf 127007486173319) (lf 13429788193594314358860) (lf 1884262))) (node (node (lf 13356032135) (lf 1450033) (lf 101553901283135817486237712) (lf 8389607532)) (node (lf 14295408787) (lf 101717107974313) (lf 14967087323) (lf 3293473)) (node (lf 990895282853200020) (lf 7121298999747529801888) (lf 9445746396616225063072) (lf 3342691)) (node (lf 819750800968704134) (lf 128106595147913) (lf 69826572574823) (lf 125356405981236))) (node (node (lf 92918464454791) (lf 91882494582086001678942224) (lf 8855446076609906966728) (lf 140754603065566)) (node (lf 47832447000599) (lf 12819325083) (lf 15101305051) (lf 3326251)) (node (lf 15100813457) (lf 11953940561512800755716) (lf 61029808136231) (lf 105562780467216)) (node (lf 6789194545579406164104) (lf 6241787981) (lf 140203907735727) (lf 117660629778496)))) (node (node (node (node (lf 4630585349) (lf 139652204838996) (lf 4630585349) (lf 4630585349)) (lf 15906250925) (lf 5302181903) (lf 9445818464107210014928)) (node (lf 11611021453) (lf 3557187603) (lf 47834259308566) (lf 3195139)) (node (lf 17593863946248) (lf 69823350956087) (lf 12913288357932669026382) (lf 3162439)) (node (lf 125905692598437) (lf 56630151012359) (lf 132506789159081) (lf 131951596797976))) (node (node (node (lf 4764803079) (lf 138553901154406) (lf 4764803079) (lf 4764803079)) (lf 4058562945784431820814) (lf 62127843434569) (lf 1876181)) (node (lf 1204243) (lf 34088551858214) (lf 123709622493337) (lf 3227927)) (node (lf 155037179535378) (lf 1581121) (lf 53332622934096) (lf 3244381)) (node (lf 56628540137479) (lf 1035945575462789254) (lf 139104396091621) (lf 98967321215016))) (node (node (lf 40134925950983) (lf 62126769446959) (lf 114912858284177) (lf 2089087)) (node (lf 99516071190661) (lf 101717107875993) (lf 1810525) (lf 3227941)) (node (lf 35736342700049) (lf 9445602264933327044768) (lf 59930162520133) (lf 3309933)) (node (lf 26940786663461) (lf 8560262138234951729288) (lf 69826572574767) (lf 105565330604086))) (node (node (lf 110512261111943) (lf 132504104607919) (lf 5704933395) (lf 140203706269886)) (node (lf 10256777027746147745798) (lf 139101174472891) (lf 15101305045) (lf 3326257)) (node (lf 123708011454617) (lf 112713432342661) (lf 60480052314150) (lf 125353990062096)) (node (lf 8560118009301034123400) (lf 7315628109) (lf 1144046262788341966) (lf 131954281152576)))) (node (node (node (node (lf 9463472261) (lf 138552827412566) (lf 9463472261) (lf 9463472261)) (lf 15906349229) (lf 4058707078566841466894) (lf 9445818464106941382832)) (node (lf 113809185431687) (lf 11289668611578937106450) (lf 122060287959238) (lf 3293443)) (node (lf 119307280507029) (lf 11732417495893935570990) (lf 123710025162959) (lf 3342663)) (node (lf 125906229502117) (lf 12027736550504854511622) (lf 1080992018976014504) (lf 1474612))) (node (node (node (lf 9597689991) (lf 139654889193596) (lf 9597689991) (lf 9597689991)) (lf 16040468655) (lf 62127843418185) (lf 8523849851)) (node (lf 369322658980085779) (lf 105015777091735) (lf 1008925627905638552) (lf 3162395)) (node (lf 14698373275) (lf 35738289045536) (lf 123710025212121) (lf 3211615)) (node (lf 100617059377319) (lf 44535120453641) (lf 139104396091565) (lf 123156577386536))) (node (node (lf 40133852209157) (lf 62125695672361) (lf 132505178579145) (lf 69826438225983)) (node (lf 14295408773) (lf 106115288604825) (lf 53332555767885) (lf 3227943)) (node (lf 1297071879269580816) (lf 55530505183301) (lf 59380406698020) (lf 3309935)) (node (lf 26391030841380) (lf 745551) (lf 61029808201775) (lf 123157516910646))) (node (node (lf 92919001325701) (lf 132503030833321) (lf 51132995625029) (lf 141304358904033)) (node (lf 118207768879251) (lf 12953559221) (lf 14832804045) (lf 3162431)) (node (lf 55528357437477) (lf 125908377182341) (lf 127558852591782) (lf 139647641436176)) (node (lf 163831125229612) (lf 14027432077) (lf 1974385) (lf 117661166649416))))) (node (node (node (node (node (lf 141838207991812) (lf 138551887888456) (lf 141838207991812) (lf 141838207991812)) (lf 1417261) (lf 8707854109071898083468) (lf 508967238280806448)) (node (lf 110512261177481) (lf 132504104607913) (lf 990910679573102740) (lf 141304224555201)) (node (lf 118209782145159) (lf 16980091061) (lf 69825498701915) (lf 3350935)) (node (lf 55528894341157) (lf 47834058006599) (lf 128108608659625) (lf 105563317338136))) (node (node (node (lf 13221601413) (lf 138553498501216) (lf 13221601413) (lf 13221601413)) (lf 4228259887) (lf 14966972615) (lf 811091)) (node (lf 2951695233922430500872) (lf 434212) (lf 123709622509781) (lf 3211529)) (node (lf 6789122479188201341064) (lf 140200686117047) (lf 1008928926708973774) (lf 3293515)) (node (lf 30239724216359) (lf 118210990497927) (lf 68727060930605) (lf 1753174))) (node (node (lf 13355835527) (lf 16040583343) (lf 62127843385361) (lf 2072701)) (node (lf 99516071190675) (lf 101167352037526) (lf 8255152219) (lf 3178785)) (node (lf 14832279693) (lf 106115691389089) (lf 9445746397716005191840) (lf 3162467)) (node (lf 100617059360903) (lf 43985364615176) (lf 1080994217999302828) (lf 105565196386356))) (node (node (lf 79791760533807327459983364) (lf 62125695639569) (lf 132506252353737) (lf 141304358887615)) (node (lf 47830433718291) (lf 549473243359494170) (lf 12839492374438441861196) (lf 3244331)) (node (lf 12953329817) (lf 55531042086981) (lf 61029808365639) (lf 83572547584016)) (node (lf 101716168319113) (lf 14631420108) (lf 140203907735783) (lf 139650191573046)))) (node (node (node (node (lf 9798992004) (lf 126458065109076) (lf 9798992004) (lf 9798992004)) (lf 486415151055273996) (lf 7449747535) (lf 132507192107217)) (node (lf 1207006484530044932) (lf 8855234388183685070992) (lf 52232641372183) (lf 1157563658807279808)) (node (lf 18143619768329) (lf 35738356244535) (lf 69825364451415) (lf 3260741)) (node (lf 10773348927599370608644) (lf 47833655336967) (lf 132506789388489) (lf 123155503644696))) (node (node (node (lf 1105927) (lf 138553766936676) (lf 1105927) (lf 1105927)) (lf 7449468967) (lf 16040714383) (lf 2072805)) (node (lf 7674638256168252850316) (lf 34638307680279) (lf 123709622509721) (lf 3244301)) (node (lf 7969822190145161576584) (lf 864796144299327662) (lf 53332690051105) (lf 3293521)) (node (lf 56628540153895) (lf 127008023044231) (lf 13429734148748914294828) (lf 1966192))) (node (node (lf 1122313) (lf 35737416622121) (lf 101553901350691461298487312) (lf 8389607516)) (node (lf 10268876933) (lf 101717107974297) (lf 14832853147) (lf 3326241)) (node (lf 990895282853200012) (lf 9445602264933595545776) (lf 6913040483) (lf 3178861)) (node (lf 1035923583082487942) (lf 8560262142083443769540) (lf 62129856897103) (lf 131953475846196))) (node (node (lf 110510650499207) (lf 106114751783081) (lf 8855378520966094717072) (lf 140754603065534)) (node (lf 47832446984211) (lf 104466222637210) (lf 14832853205) (lf 3178801)) (node (lf 15101075617) (lf 11953940565911115702276) (lf 60480052543558) (lf 109960827043856)) (node (lf 8560118009301034123428) (lf 7315529805) (lf 140203773452495) (lf 123158187999296)))) (node (node (node (node (lf 2483134469) (lf 123159664394326) (lf 2483134469) (lf 2483134469)) (lf 12684992677) (lf 7449862223) (lf 9445818464107210014896)) (node (lf 13758505101) (lf 3959873587) (lf 51682885550102) (lf 3227907)) (node (lf 2147688456) (lf 69823350956079) (lf 12913288357382577635406) (lf 3211591)) (node (lf 99517145063557) (lf 56630687883271) (lf 1080992019110461608) (lf 138548666662936))) (node (node (node (lf 2617434119) (lf 139653412798566) (lf 2617434119) (lf 2617434119)) (lf 11879702695) (lf 62128917192783) (lf 1876149)) (node (lf 1812127763) (lf 34088551858198) (lf 119311307448473) (lf 3277079)) (node (lf 155037179789339) (lf 35738356162593) (lf 53332622934048) (lf 3277149)) (node (lf 10846928735012546469894) (lf 1646665) (lf 132507057823949) (lf 100066832859176))) (node (node (lf 13745036271621) (lf 62125695688721) (lf 132506252353743) (lf 69827243663455)) (node (lf 117108257235077) (lf 106115288703145) (lf 53332555817045) (lf 3309861)) (node (lf 53328528744465) (lf 9445602263833815416992) (lf 55531981545509) (lf 3342701)) (node (lf 22542605918217) (lf 8560262142083443769480) (lf 62129856700463) (lf 109963377180726))) (node (node (lf 84122371432581) (lf 132503030849681) (lf 6107619411) (lf 141304359002353)) (node (lf 10256777044238889312262) (lf 12685107381) (lf 139103322218701) (lf 3162419)) (node (lf 123708011454609) (lf 125908377215173) (lf 130857454854342) (lf 126453501706256)) (node (lf 8560118009301034107016) (lf 14027432133) (lf 1080995317645164718) (lf 138551351017536)))) (node (node (node (node (lf 10000343173) (lf 139652339056726) (lf 10000343173) (lf 10000343173)) (lf 15906218125) (lf 14027448519) (lf 9445818463007429755056)) (node (lf 113261375774854) (lf 1482805) (lf 999917878962077846) (lf 3318163)) (node (lf 101715631349911) (lf 11732696719070832541742) (lf 140202833862871) (lf 3162443)) (node (lf 810742502202318980) (lf 118211393167559) (lf 1941613) (lf 1490998))) (node (node (lf 10134560903) (lf 12819226791) (lf 62128917192781) (lf 8389615707)) (node (lf 10134659219) (lf 105015642742935) (lf 977398781112287384) (lf 3195163)) (node (lf 119859250946194) (lf 35738289045536) (lf 141302345474265) (lf 3244383)) (node (lf 127005338443943) (lf 44535120437257) (lf 132507057627309) (lf 125355600674856))) (node (node (lf 22541666230281) (lf 35737416605713) (lf 114912724066449) (lf 69827176546398)) (node (lf 14295670933) (lf 864792845495992488) (lf 68725987057749) (lf 3309863)) (node (lf 1297089471455625232) (lf 42336097181701) (lf 55531914428452) (lf 3342703)) (node (lf 22542538801160) (lf 181425459019852) (lf 69826438094895) (lf 125356540198966))) (node (node (lf 110511187370117) (lf 106114751766673) (lf 50583239802948) (lf 141304358904001)) (node (lf 100615582834823) (lf 12953559213) (lf 16980353229) (lf 3211583)) (node (lf 29139809902597) (lf 954875284611965060) (lf 1071984270166769830) (lf 1245208)) (node (lf 1433773) (lf 15906480325) (lf 62129856946225) (lf 123158724870216))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x124241fc38d0921 0xaaa420c3930a12 0x66e06d819b060a 0x210e06d81970555) (w 0x124a422c63d0cc5 0x8640a4484788e2 0x188c23f4849842e 0xca4102484b8c96)) (q (w 0x188c33143238646 0x213e14882a2909b 0xae2428c5250939 0x125a429c5730c52) (w 0x90c1644855871a 0xc24102832d0cde 0xad242bc65305f2 0x6340fe831b034e))) (q (q (w 0x1a4c34c86d10dce 0x216600386910d2e 0x4fa42dc5cd0cc1 0x21760a5815105d6) (w 0xada42fc625056d 0x11c424048618522 0x219631e864e90c7 0x219e28e839f093d)) (q (w 0x21a616d82d90f71 0x1c82435c54f0add 0x5d43d4486d8eca 0x21c6340854690df) (w 0x21ce3ff84b1102d 0x21cc25784b90ff9 0x21d62f3866e90e7 0x1fc243bc6270abd)))) (q (q (q (w 0x21e63dc87e90b26 0x1f5243dc5930f21 0x1eda43ec7b905aa 0x21f643e82d305ba) (w 0x1e143c082d10f0d 0xe942be478190fa 0x22061d284a290ff 0xa92441c63d0cbd)) (q (w 0x188c32f48858522 0x1fba444c491110f 0x20a2445c7e90972 0x1ea2446c8090972) (w 0x1982447c7a30972 0xc5433148918c7a 0x1afe3b286be9127 0x3d244ac1670f41))) (q (q (w 0x9e410248978d66 0x226e16e879a9133 0xad244ec0131109 0x121a44fc231045a) (w 0xa1c1ab48a186e2 0x2296233854c9147 0x194a453c30d067d 0x1a7c35c48a98b6a)) (q (w 0x1f1c16e87b48d3f 0x1d0c39346b990d2 0x21a60fe83df0dd6 0x105620a841b1111) (w 0x3a20dc287069d 0x6441554889874e 0x7f435186ec9157 0x22b623884828ddb))))) (q (q (q (q (w 0x1ad2457c6290abd 0xb543e246b58ec2 0xb3c3db48b18f6a 0xf5a458c8b105b6) (w 0x1aea459c3d507ee 0x84410246bb8d46 0x13fc2dd8652916b 0x13f40668486916f)) (q (w 0x6f416048b986e2 0x22f619582049177 0x7da45fc5a10f21 0x153c2af48c1850e) (w 0x5a40b387ee9187 0x231e0b487a8918b 0x198a464c59f0ca5 0x18ac24148cb8c86))) (q (q (w 0x1bae37581fc919b 0xcca467c5cd0cc9 0x134a199c2e9047e 0x344098413b8276) (w 0x3f400748d182ce 0x23563d388d38202 0x235e07f80fb001d 0x23660b3830306ad)) (q (w 0x4a246dc4fd1141 0xc5415a48dd810a 0x2386134834091bf 0xa8a471c0cf0261) (w 0x21b43ac48e58c56 0x23a62f088e787be 0x1a5a475c0630ecd 0x1c37388ed8ec2)))) (q (q (q (w 0x1c476872291df 0x1d8439148ed87be 0x23ce310855c91e3 0xad247ac50b0921) (w 0x25c05648f78522 0xbe4184820491f3 0x23ee0c0855e85f3 0x156a350c6a30d41)) (q (w 0x23f623f86a38c4e 0x124247fc18103b9 0x18f4325490188e2 0x241618a88f69207) (w 0x1fa2483c32106a1 0x1f8a484c7f106c2 0x14ea485c7df0b42 0x16fc1f3490d8886))) (q (q (w 0x243e30e8617083e 0x244630e82150c29 0x125a489c6150b92 0x169c326491581da) (w 0x24662ff864c922f 0x120248dc36108fd 0x1a5c003491d8c46 0x18ac24046978d32)) (q (w 0x1941e14699854a 0x1f241b087cc923f 0x2486376875e8f93 0x248e3ef83610fad) (w 0xf12492c3f30c95 0x24a603289278886 0x14ea477c8ef03f9 0x1894151492b888a)))))) (q (q (q (q (q (w 0x7f2497c64f125b 0x18a415a46e78dce 0x1204311864a9263 0x24d6310855a9267) (w 0x812391c72307bd 0xbdc10242f185e2 0x188c3274937860a 0xd841e0493988fe)) (q (w 0x24f646682a49277 0x24fe22184490edd 0x1a4a0c6250cc5 0x125a348c6930d22) (w 0x140c29b469381c6 0x251607481149287 0x8cc2f083111241 0xae24a3c65f0cc6))) (q (q (w 0x168432549498522 0x25360c081de9297 0x1af24a7c095015d 0xdf424346bd8ec6) (w 0x2536032894c86fb 0x1ee63ea81c30f71 0xcc24a8c0770159 0x21b439e49538272)) (q (w 0x145e28b886d87be 0xc2a4a8c09112a1 0x22409842eb85d6 0x255e071849492ab) (w 0xbc24acc2630681 0x18a42ae42f185f6 0x185a4aec2a512b7 0x27a4afc61d07f6)))) (q (q (q (w 0x1940f049618482 0x2596313856e92c7 0x9fc1914967892a 0x25a617e835106ae) (w 0x197a4b5c4470789 0xc94102496d8b9a 0x84c147496f8642 0xa3e1aa8351047a)) (q (w 0x8124b8c51d0939 0xd541a8821305e6 0x25d628c849c92e7 0x19c24bbc1050945) (w 0x25ee19389798a3e 0x25f6032805f0edd 0x25fe17982ff0409 0x15c24c0c9090905))) (q (q (w 0x1d9438549838a9e 0x26160b783568e17 0x261e025804d058d 0x21a24c4c4290bf1) (w 0x15ca4c5c5d90bb6 0x8fc0e7498d8c4e 0x2646020812e931f 0xb1c1628987131d)) (q (w 0xd524c7c1030946 0xc944bf499384ea 0x241a4cac35506ae 0xa0413a820512fe) (w 0x18842b74907932a 0x266622d854c932f 0x14742a5499b89ee 0x13b42a3499d88ae))))) (q (q (q (q (w 0x1fc471499f8a32 0x268e2d0864c9343 0x172c4d2c3850b01 0x26a61868844934f) (w 0xb1a4d5c5a10ac1 0x7c09549ad81c6 0x111c1e349af825e 0x26ce11b83549363)) (q (w 0xc8419282810409 0xb0a4dac35106ae 0xe342b949b78392 0x172c2b749b98a9e) (w 0x26f64c684949377 0xb0a4dfc3210409 0x129c25049c1864e 0x7c01082aa9387))) (q (q (w 0x25ee340897a938b 0x22d24e3c38d0929 0x10c2be48b58472 0x272e2e688829393) (w 0x19ba4e6c5810b35 0xfec2a649cf847a 0x1a86350800693a3 0xbc24e9c519093d)) (q (w 0x111c30549d584ea 0xc944d982c293af 0x27660e582c69367 0xd5c1aa832505e1) (w 0x277623480b093b7 0xb1a45ec32d1179 0xf5a4efc2c5047e 0x147c25049e18752)))) (q (q (q (w 0x69418682c093c7 0x279e2e6860493cb 0x1de24f4c5cb0ce9 0xb024f5c26504c6) (w 0x22f416249ed846e 0x27c62a7857293df 0xf5a4f9c3270589 0x2aa4fac4670b12)) (q (w 0x1dd24fbc041008a 0x8124fcc82d04ce 0x273c4fdc30105ea 0xc944f68354939f) (w 0xea61d489f493db 0xdb41ef88f10e19 0x27d62d085a511e3 0x27564ed89d51369))) (q (q (w 0x276e17d828106ad 0x27f64038361105d 0x68601282190341 0x219a4b0c04512c1) (w 0xb2c4f94867895a 0x234616c88d093ff 0x10524a8c16512a1 0xd2c4e744158a22)) (q (w 0x1a7634e80068697 0x1a34ac695000d 0x1b8c0fe40078d36 0x1b8e37281fc8d37) (w 0xa720fec6e903f9 0x1bec14e46e58df2 0xa7637b829c8dd3 0xf7a37bc71f07bd))))))) (q (q (q (q (q (q (w 0x1c941ef46f98e42 0x1c7e39383de8df7 0x15421efc72907bd 0x1d342a847218e92) (w 0x1c9e3a585508e4b 0x1bf22a8c7470aa1 0x1d8c35846fd8ec6 0x1c563b187148d63)) (q (w 0xa7234dc7630d35 0x1d8c37b429d8ec6 0x15463b185508def 0x1cca369c7650da5) (w 0x1d943a847298eca 0x1a563b286948e67 0x1be2371c7650dc5 0x1d8435446f98eca))) (q (q (w 0x1b563b086d48d53 0x1c3236ec7610db9 0x1d8438c470d8ec2 0x1b963b086e48e33) (w 0x1c3a390c7610e41 0x1d6c003470f8eb6 0x7f63ad81fc800f 0x1b0a37dc75b0df5)) (q (w 0x1d0c36646c38e86 0x1c463a187108d9b 0x1cba38dc7430e35 0x1d0c39c472f8e86) (w 0x1d063a187408e73 0x1c7a34ec7430d39 0x1c1c382471f8e86 0x1b6638386d88e0b)))) (q (q (q (w 0x1b82362c7070d89 0x1c1c35546e18e0e 0x1b3e38386ce8d57 0xd2a37ac7070de9) (w 0x18a415243438686 0x1c1e0c0895c8697 0xf9a3a1c1810ac1 0x1cc1d447478a42)) (q (w 0x1d2e1bc800e8e93 0x1d3614a829311dd 0x1d4615382a302fe 0x1d1a3adc1c30af9) (w 0x35c00747478a36 0x16844eb47618192 0xfcc434476384d2 0x15742af820b0ecb))) (q (q (w 0x19c4123832e92bb 0xe3c34b49cf8cda 0x2806249849708f2 0x280e41883611011) (w 0x3a134c269067d 0x115c2a14a0581fe 0x70c2bc4a078a42 0x6041504a098bce)) (q (w 0x283619483549417 0x26fa1a1c9fb0686 0xd5c1a8827304fe 0x283e1928354937f) (w 0x282a1a1c34306a1 0x2432508c9a30c4a 0x914055490d82b2 0x6840a842458472))))) (q (q (q (q (w 0x11cc4764a138556 0x110c1e34a1588ea 0x286621f853a942f 0xa8a50dc5030949) (w 0x6c44774a1d919a 0x9cc10248ef8356 0x39434b4a1f84fe 0x288e28388ca9443)) (q (w 0x289621b843f07bd 0x3a513c2b30225 0x2dc09a40cb8196 0x4d60d78982816f) (w 0x28a600386b701f1 0x28ae37186ff063d 0x16ca516c2650681 0x1212517c71f0eaa))) (q (q (w 0x3940884a3187e6 0x28d614c82b69467 0x15543164a3781ca 0x28ee0d386e69473) (w 0x14da51ec4d708fd 0x77251fc4d70a0e 0x1eca520c5570376 0x522521c79f064e)) (q (w 0x18ac15b4a45827e 0x29260ac87a0948f 0x15ca50cc4dd1431 0xe7c4284a4b835e) (w 0x293e31282b4949b 0x294615d81ad0d41 0x294e0328361078d 0xc7252ac67b0ce1)))) (q (q (q (w 0x2ca52bc7050c8a 0x24403d83e708aa 0x296e16582c494b3 0x288252ec16b0ed1) (w 0x19408b4a2181d2 0x29862d0855a94bf 0x268a531c4df0a75 0x16844994a658c7a)) (q (w 0x24743274a6789be 0x29ae53387aa94d3 0xc341a94a6d8f62 0x1004013838094df) (w 0x100614b862c804f 0x1982538c6410c9d 0x1992539c2270452 0x1ec253ac2270452))) (q (q (w 0x172c30d4a778c66 0x17c08b4a798cc2 0x29f637c872c94f7 0xd843d14a7f889a) (w 0x1bdc3a785b09503 0x29ca542c20b1507 0x293e1138225149e 0x1272543c69b0ddd)) (q (w 0x82c2d84a89874a 0x2a2e1cf83e68b63 0x19b2546c4a90941 0x2a462f38a8f8cee) (w 0x1eb2549c5e70cd9 0x45a548c7af1522 0x1a8438e4a9580b6 0xb8437286e6952f)))))) (q (q (q (q (q (w 0x2a6e19386709533 0x18a42b94a9d8cfe 0x41c082800e953f 0x1bd637a83de9543) (w 0x23f2551c54f0c59 0x192a552c5a906ce 0x2a9e2d483eb126a 0x260a554c0390ae5)) (q (w 0x1572555c229044a 0xd9c50a4aad8a9e 0x15ba557c481090a 0x2ace2088ab1882e) (w 0x1bca554c0371551 0xc3415a46f38d2e 0x2ade2f3861c956b 0x1f8a55cc54f0ab5))) (q (q (w 0x2aee3f287d50d0a 0x198a55ec6330fc9 0x1fd255fc3110c8a 0x20ea560c6770cf6) (w 0x2b0656087f90d0a 0x20e43fb867f1079 0xfd42ad4ac19582 0x2b162f386729587)) (q (w 0x15da563c6391025 0x179c2c48ac9874a 0x2b362a78aa89597 0x1582567c0650789) (w 0x103c32f45618b56 0x1932568c50d0a72 0xc4419d4ad38b56 0x2b5e49a864c95ab)))) (q (q (q (w 0x45a56cc4330789 0xac0074adb82b2 0x2b7631c87a48057 0x2b8653b8adf89be) (w 0x1942571c445078d 0x179c3474ae58416 0x2202573c6710cea 0x18cc5634ae98952)) (q (w 0x2bae2f3857e958f 0x812576c6330fed 0x137c53b4aef84ea 0x2bce186866295e3) (w 0x23f257ac503093d 0x2bd257bc3eb07de 0x121257ac0e3070a 0x29a453b4af98ab2))) (q (q (w 0x198256ecae115ba 0x17ac3364ae18c8a 0xfac1f7884a95f7 0x1c7c3aa85ae95fb) (w 0x2c063af85e095ff 0x193a581c4df0a6d 0x179c2bc4b058c7e 0x9643754b078b12)) (q (w 0xc5c19f4b09849e 0x2c360e485789617 0xe942524b0f8bd2 0x2c4e26084a09623) (w 0x128a58ac5e70aed 0x2c661d38b17820e 0x21a258dc8bd0ce1 0x11cc23f4b1d957e))))) (q (q (q (q (w 0x2c861918670963f 0xc8c3374b238cfe 0xf0a592c67f0502 0x104c2b94b2786ca) (w 0x4d60d7854f026a 0x127a594c4a91511 0x103429b4b2b870a 0x1434283871e965b)) (q (w 0x14342838722965f 0x28f62398a3c9663 0x182a599c5cb0cc9 0x10a433a4b358b42) (w 0x1106220853a966f 0x14e2577c28115dd 0xe142524b39888a 0x1f9259ec0e31677))) (q (q (w 0x25a43b44b3f89be 0x9dc0574b418f66 0x22cc1c183d484ef 0xf5c01183ce9687) (w 0x19b412385f6968b 0xfc1e84b478ce2 0x127c07182ba9693 0xe9c083849e9697)) (q (w 0x244e2f58912969b 0x2b8a37ac6f504d9 0x104429c4ae380c2 0xcfa5a7c4330782) (w 0x16a42ad4b519556 0x2acc29c435d86ba 0x2d4e01d83989567 0x16bc1b687110ea9)))) (q (q (q (w 0x2cb6596853a96ab 0x28845abc1b50571 0x2d6637586e70d3a 0x2d6e207840b0add) (w 0x1d642f14ab39566 0x2c400e80ae96bb 0x2d7e291849c803b 0x28220c5c20d0315)) (q (w 0xdac2424a098b16 0x19d42e5857096c3 0xeca5b1c64f0c42 0x30409f4b658852) (w 0x1a6c3a785ae96cf 0x1c35b80f296d3 0x1ade0ab8b38800f 0x152a5b5c3150675))) (q (q (w 0x51c0564b6d88a2 0x2dbe039800e828f 0x2dc603f80d50261 0x283a1a1c3270685) (w 0x26d417a89fb15de 0x2dce1b08484936b 0x2dd61b085a115ad 0x25ca5bbc1030255)) (q (w 0x25ce340832713da 0xf0a4f6c5e71649 0x10c1d94b7986c2 0x1284251851d16f7) (w 0x272602089c896fb 0x12825bfc5b70c3d 0x19ec1a14b818206 0x2e0e33d866e8687)))))))) (q (q (q (q (q (q (q (w 0x14e24dac6851369 0x1dc0984b858886 0x2e2608184a2970f 0x12845c5c4270765) (w 0x173c1c4856e971b 0x2e461918350971f 0x54c4a14b9393b6 0x2e561c683c09287)) (q (w 0x2e5e095803f0261 0x2e66348870906d9 0xd325cdc4130735 0x263441f4b9d85fe) (w 0xc3407182c1034a 0x26361c6884510aa 0x3a4d4c9a90699 0x49a5cfc0c5019e))) (q (q (w 0x73a5d0c0cf00ee 0x1240074ba38092 0x2e9e2e9865e974b 0x1a82541c20d1505) (w 0x28045d4c0e701d6 0x1072500c72307be 0x174c1c38415882a 0x2eae36a8722883b)) (q (w 0x73a5d6c3610abd 0x119c30f4baf846e 0x25ae030896a9763 0x32a5d9c6a30905) (w 0x141429b4bb581b6 0x2b941a04bb789b2 0x2eee233854a9773 0x13242404bbd895a)))) (q (q (q (w 0x3b424a44c9898a 0x172c1868890977f 0x228e16b88a29783 0xd5c1a882ed1169) (w 0x2f1631e862c9787 0x18b248cc9190cc1 0x12b42a14bc78522 0xde42434bc988ce)) (q (w 0x11ac2a44bcb81ba 0xaaa5e7c683179b 0x21725e8c2db0332 0x115c1f34bd38136) (w 0x17ac290867297ab 0x2f66181865297af 0x16025edc0890259 0x2f0c1554bdd8bde))) (q (q (w 0x66416b82aa9787 0xdde1bb856297bf 0x128a5f0c4590a95 0x19c25f1c4a1084e) (w 0x18f44494be585da 0x2fa60b7854897cf 0x2fae24e804b0941 0x2f9a5f6c0610229)) (q (w 0x27443294be78a16 0x2fbe22d854493a3 0x150a5f8c5cd1121 0x8e430d4bf38a3e) (w 0x2fde28c84d297eb 0xce25fcc04f0251 0x146c2694bfb862a 0x2ffe03f83d097fb))))) (q (q (q (q (w 0xada2bfc3a50afd 0x1822600c291062a 0x3440954c0384ca 0x119404b80b2980b) (w 0x301e229861c88cb 0x1872604c1d30b31 0xecc24e4c0b8bd6 0x59c068814c981b)) (q (w 0x30460e281f2981f 0xf62609c15b04d1 0x1cc0974c1588ce 0x26d260cc0ff182f) (w 0x8bc2f14c1b85a6 0x2bce57982c0983b 0x2e2260fc1c3058d 0xf8c2944c218086))) (q (q (w 0x3096044812e9847 0x1b740dd4c278972 0x2d141ff83829853 0x115c48943ff879e) (w 0x3a489c67d07c2 0x52a615c0c701aa 0x17e2616c4f9012e 0x9bc44c4c2f847a)) (q (w 0x30c623884949133 0x30ce1fa84c507bd 0x30d618c831b10d1 0x15bc2b9822f036d) (w 0x30e60878538986f 0x56c3b44c3b878a 0x30fe0ac877e987b 0x310618186850ca5)))) (q (q (q (w 0x2fda621c4df1271 0x116c1f34bf789d6 0x22f43374c4588a2 0x13f427783e6988f) (w 0x1d363a682a29893 0x49c09580850975 0xa5400d80069897 0x313615182a70522)) (q (w 0x313e08184af093d 0x19423adc5870eb5 0x10bc2fb4c51841a 0x31441504c538492) (w 0x7fc101830a98a3 0xae401d84948407 0x102c1cd430b81e2 0x315e28f8c4e98ab))) (q (q (w 0x31660e080c10215 0x77a443c8870925 0x30840974c5b80be 0x317e1f983c098bb) (w 0xc8a630c17506a9 0x142c32f4c6385f6 0x137c4314c658c7a 0x31a62d7864c98cf)) (q (w 0x276c17883231325 0x1c409349939726 0x17ac60349db81fe 0x229625c88a49727) (w 0x301e202821f0b8d 0x12ea4aac4b912a9 0x12ee09581270112 0x4a2635c5ed13f5)))))) (q (q (q (q (q (w 0x10842a64c6d8112 0x31be321862c8843 0x2e0a638c4310a71 0x5641a04c73864e) (w 0x31de26f892e98eb 0x311a63cc0fd1101 0x220263dc5bd0bce 0x13dc4e84c7d8962)) (q (w 0x5cc235854a93a3 0x31fe18188b682e7 0x9e2438635004d 0x31e2640c67710e9) (w 0x1a1463f4c798962 0x1d2625c874898ff 0x303a503c67d140d 0x5b46164c0f85fa))) (q (q (w 0x276e16a89da985b 0x2752552c4e31549 0x19fc4c949d58596 0x320e13083409327) (w 0x10724b9c16f12e5 0xfb457b441d8a22 0x2a9e1f68aa695ef 0x107257ec4e315f9)) (q (w 0xa45a1441d886a 0x604442402987aa 0x135c26e83de990b 0x32262a788fa990f) (w 0x23ae4be88eb0f11 0x194c4becc0702a1 0x17bc290866c980f 0x323655581dc9917)))) (q (q (q (w 0xabc35087250c59 0x21141c7838d01de 0xa92647c4910926 0x19e43364c918312) (w 0x2f3633e8bcc9927 0x1d5264ac1af0571 0x39c24a472f8e5e 0x12fa64bc38d08f2)) (q (w 0x32662a3854908ce 0x197c34e85d50dd5 0xa9431282950526 0x15c264dc5a30ab2) (w 0x8a411389319262 0x327e1c6856e993b 0x3b40894ca18a9e 0x13ac27b83e69947))) (q (q (w 0x119c2598542994b 0x147c2578172994f 0x32a6313848082e7 0x1532655c0e70925) (w 0x12cc27a8cad82de 0x23b2657c68908ce 0x12440738cb18726 0x1cf428a4cb3908e)) (q (w 0xa6415c4cb58df2 0x249423f4cb781de 0xb6c25d4cb989c6 0x240420683c49977) (w 0x8240c74901870e 0x2e1e06a8b86997b 0x32fe07e80c70255 0x330625a81750261))))) (q (q (q (q (w 0x268a661c8650f65 0x111440248f391e6 0x10842a34cc58892 0x331e26f85348843) (w 0x1522664c51f0949 0x1822665c46109f2 0x2e9a666c225045e 0x70c4e04ba78c46)) (q (w 0x82c5174ccf85a2 0x3d2668c6030c12 0x3d615b82b5006e 0x334e024804d093d) (w 0x335601f8043093d 0x197a4bac3a512e9 0x198266bc6430a1e 0x1c741cd485f90be))) (q (q (w 0x336e1b4848299b3 0x3376287851110d1 0xf9a66fc2930545 0x14da670c46308b2) (w 0x149a671c53907da 0x3340074527899a 0x1a7436f81b899cb 0x1bee37d873699cf)) (q (w 0x2b22266c4cd0a51 0xe442b94ac98b0a 0x29fc12f886899d3 0x1ff212fc53919c6) (w 0x84430c4ceb8886 0x1a4435242118436 0x6da352c0690c33 0x1992676c6e70dba)))) (q (q (q (w 0x110c3044cef8a22 0x33ce27883e699e3 0xc3c5844cf589fe 0x261267bc33b0682) (w 0x5ac1a9498592fe 0x33ee314857099f3 0x23da67ec1af0572 0x128267fc1b30636)) (q (w 0x31ac5c14d01820a 0x5d4257854c98d7 0x277e16789de9a07 0x34160808cd50251) (w 0x341e37b873109c9 0x1dc50f80930155 0xecc2f3846e8127 0x8541a94d09883e))) (q (q (w 0x1034301421d843a 0x120a685c5d30cbe 0xe1c2484d0d86c2 0x12c446e4d0f8a22) (w 0x1424282872291bb 0x344e11485e09a23 0x23b268ac8bd0ce9 0x12dc2434d1786b6)) (q (w 0x269268cc37901ae 0x3b415b49a5834a 0x137c2404d1b8522 0x347e28588449a3b) (w 0x15e2690c0430761 0x6040f14d238b06 0x349e0328ca29a4b 0x34a639187190735))))))) (q (q (q (q (q (q (w 0xad2695c103058d 0x6bc15a45698ad2 0x34be0d781e09a5b 0x4c2696c2911a59) (w 0x112a698c12f017e 0x169c434444b94fa 0xb0c5d182c49a67 0x330606b8cc09747)) (q (w 0x336269ac0d70261 0xe143494cd98d42 0x18ac5df46938592 0x11e43164d378572) (w 0x34ee390862c9a73 0x49a69ec65b0c59 0x3bc2494d3f819e 0x264602489909a83))) (q (q (w 0x4b25bbc2d316ed 0x4ba6a1c0fd0192 0x3140074d458206 0x5945cf81289a8f) (w 0x352e00384949a93 0xad26a6c4f50a91 0x291c5df4d4f9282 0x123c15d4d5181da)) (q (w 0x355604283d69aa7 0x355e149829511dd 0x2a7e0d78a9f11bd 0x355254bca970731) (w 0xd846444d558962 0x225e34a88969ab3 0x26f230cc61900cd 0xcfa4dec39701e2)))) (q (q (q (w 0x1b543734d5b82b2 0x18fc26d864a9abb 0x358608182c09abf 0x353a6b1c06503c5) (w 0x6bc18a8a9f1aa6 0x359649085e29aa7 0x21a26b3c04d0765 0x18f43264d698ba2)) (q (w 0xe3461d84969ad7 0x142c5c24c3b8886 0x30dc34e86de9adb 0x35c626c898a9adf) (w 0xeca6b9c0d30255 0x28843734d75808e 0x245628589149aef 0x2dca6bcc4d90a69))) (q (q (w 0x142c4c64d7b89be 0x35f605d862c931b 0x62e2af818b0ab5 0x197a6bfc2930541) (w 0x28726c0c50d0bb2 0x136c58f4d8386c2 0xa545144b1f86c2 0x361e2b681de9b0b)) (q (w 0x36260be825903c5 0x44a53eca7d089d 0xdac2af4d8b81ce 0xe5c4f8455f8306) (w 0x14c3794d8d8362 0x2b82379c26d00ba 0x2e9c2484d8f8622 0x1940894d918816))))) (q (q (q (q (w 0x365603283c69b27 0x7826cbc4690a89 0x6b434b4d998456 0x99419c4d9b8dce) (w 0x367e07688469b3b 0x368631f84c50c95 0x14dc29c84d91449 0x3696320864c9b47)) (q (w 0x29826d3c2cd0589 0x180a530c54f06c2 0xcea6d4c6090416 0x137429d4dab82b2) (w 0xd40198d369b5b 0xb8c09b4daf81da 0x1b6a6d8c0bd05c7 0xfb43054db38dc6))) (q (q (w 0x192c1f686029b6b 0x10441e04db78b4a 0x16843014db9881a 0x36ce6d981b89b77) (w 0x36f618b83110dd5 0x216e2e6899710b5 0x32e26dfcacd1861 0x8c2434cb988e2)) (q (w 0x370620983de8047 0x2f6634384fb17b1 0x32ea1bec0dd06f9 0x18842b84dc381a2) (w 0x371e2e6896d1b8b 0x11026e4c0630789 0x6d44de444189c2 0x8ac1198570836b)))) (q (q (q (w 0x372e06b812c937b 0x2f6a674c1b119d1 0xd2c47d4bdb8962 0xf421a5c18106c2) (w 0x12c461248fb8862 0x35ce0b38d72984b 0x31b243bc36110ed 0x5e44424c6d8962)) (q (w 0x373e20986089b9b 0x1a5438b8c550736 0x211c24880e701d6 0x3ac0894dd188e2) (w 0xec0f04dd380a2 0x12546eac39b006a 0x1be41ef87171752 0x105c20686089baf))) (q (q (w 0x375e2648dd71bb3 0x3742134c15504d1 0x120424183f11bae 0x17545204dd188e2) (w 0x2e43218cd70c5a 0x1c7434a86f90dc2 0x290601c8dd50e2e 0x12445208d911b9d)) (q (w 0x364669484949483 0x19c26e7c01b03c5 0xe5c24a4dd58cf2 0xce26ebcba90d42) (w 0x11fa6edc6e905c2 0x178a6eec3671586 0x7544c189f10826 0x1d5c3af85b1155a)))))) (q (q (q (q (q (w 0x143c55f4aab9556 0x260c2ec86eb07be 0x2aac2d88aad03aa 0x9646eb869d0eae) (w 0x18b20eacd8d049e 0x376c27385b1898e 0x377e6eb869d0e76 0x104437dc6fb09cd)) (q (w 0x39c42384950992 0x12041f8829f1bbe 0x153c238848306d6 0xe4c5584ddf9b1a) (w 0x11c46eb83df1966 0x21a42d58aac9563 0x262a6f0c1ab03ae 0x37844c181dd02fa))) (q (q (w 0x153c31e862d0536 0x211c24a8411196a 0x136c55880e71b16 0x377c6c6854f08e2) (w 0x120c1b5848107e2 0x104c4414ddf88e2 0x36fe1cb8dbe9bc3 0x2ab26f1c15500d1)) (q (w 0x76c2648411150a 0x39c6c58847092a 0xdac24083f103aa 0x18b20eac4710906) (w 0x2ab44ae86490536 0x211c24a81db0822 0x136c55880e71b16 0xfc42a78d8d03aa)))) (q (q (q (w 0x11c4241836b0902 0x377c3d641d5849e 0x9940ea87ac83b7 0x1cec27341db83b6) (w 0x12542488ba90992 0x11c4240848307e2 0xf4c23384bc92bb 0x8ac19c4a8587aa)) (q (w 0x1b6c6f2c1bb1bbf 0x44c0f080eb0d2a 0xd026f3c36b1b16 0x2a141c28495021e) (w 0x11ec2c48de7009e 0x120c1ac810d0912 0x1eba6f3c56508e2 0xdac1b08de71ba2))) (q (q (w 0x379e2b284710906 0x1cec27383dd0735 0x44c0758ba90e3a 0x12241c28a85009e) (w 0xd6423d895d021a 0xdac1b0848107e2 0x16242b284710906 0x37ae2ac864c9bd3)) (q (w 0x1bac0dd864103be 0x3ac34a869d0db6 0x9641b58d8b0226 0xb843164ded849e) (w 0x1904326833b0aaa 0x39c087869d0dd6 0x1445428385092a 0x16246f48ded009e))))) (q (q (q (q (w 0xd64086848908f6 0x1594238848306d6 0x9943d7824f04b2 0x120a0edc1db1bce) (w 0x76e0ed84711502 0x344429c8c550921 0xd841f88c7503aa 0x2ea438e86970902)) (q (w 0x56408880eb01ce 0x756238848306d6 0x9946e88841190d 0x5640888ba903aa) (w 0x120c1b583610902 0x104437b41d588e2 0x1e6c0ea81da9503 0x76e26d8b0483ab))) (q (q (w 0x14dc20584d70e45 0x11c429c849119c6 0x321c57b853a99c7 0x1a5c67185091a22) (w 0x2bde0ac80eb1752 0x34a40d78cb711d9 0xfc41b0836b1b5e 0x12042418ca30992)) (q (w 0x211c2388bbf0822 0x7543cd8dd181da 0x120426d8a7683ab 0x157c6ee8ab108e2) (w 0x3ac07384710a9e 0xb843744de7908e 0x37a652d879e85c3 0x1ec444187a11486)))) (q (q (q (w 0xdac66c84130c66 0x12440ea848306c2 0x3ac07380e308e2 0x6ea6f3cde7108e) (w 0x37b60ef81e3044a 0x13b46f7c4f907cd 0xf7c36781629be3 0x44402f84110a5e)) (q (w 0x2ac40738d8b092a 0x379c0ea84810992 0x153c6ee855f1b1a 0x1a041a84ab188e2) (w 0x257454087309b17 0x120c1f884c909ce 0x321a4aec4710902 0x14bc28481111752))) (q (q (w 0x44a540c4710902 0x36365d486a100a2 0x1c5c24a80050735 0xf7c37c8ba91b1a) (w 0x290c0718de89bbb 0x11c42088511092a 0xdac3d08ddd1bd3 0x120c26483f106c2)) (q (w 0x77a6eec4710902 0x2ac46ee4df38076 0x1e6c6e881d51bce 0x28dc14c8db083ab) (w 0x36bc1ef86c50d42 0x328c26483f106d6 0x2efc20884810906 0x2ac6076884708e2))))))))) (q (q (q (q (q (q (q (q (w 0x1ba26d7c73109cd 0x37b4316818f03f6 0x280436d86d7098e 0x1a743928065070e) (w 0x3b45d48b990d2a 0xfc424880eb01ce 0x37463208c689b63 0x136c37b88690e9e)) (q (w 0x99412c87b11bbb 0x6c0ef81e30356 0xe341c98b99002a 0x36942734de787e2) (w 0x16bc1cd86e307ba 0x96439487330e36 0x89436d86df04ca 0x77c6f681e302b2))) (q (q (w 0xd8c00a801b152a 0x1e843198de71b62 0xa7c240848307e2 0x39c07684710922) (w 0x6ea394c84701d6 0x32f40c781e103f2 0x7543944de79bda 0x36c41c68b988e53)) (q (w 0xfc424880eb01ce 0x1a0416587dc9b63 0xbf41a9834d0f66 0x137c4418df59486) (w 0x1b846f64df78f62 0x37dc2b6841307be 0x54c12687b109b6 0x6c54a81df03c6)))) (q (q (q (w 0xfc43198db1002a 0x3b414f84810906 0x11c4248884701d6 0xf7a394c1d50e52) (w 0x2ea45cc8acf081a 0x36ba6fbc48f01ce 0xb9a6d7c6f71bba 0x1d3c35e869b016e)) (q (w 0x18a4310864d0b5e 0x36bc20b856f0f62 0x1e841328259066e 0x894297848f0c66) (w 0x5400d81e303be 0x374c1f88df7152a 0x12040ea84830992 0x29da05bc72908e2))) (q (q (w 0x9642d786e31b4a 0x1b6c39987a104ca 0x89407680b71bda 0x5400d81e303be) (w 0x374c24083f11bee 0x120c0ea87290992 0x96c6d740b788e2 0xf7c367816304ce)) (q (w 0x78c0ef82250a5e 0x14bc0a98df50a22 0x2dc19a81e3049a 0x37dc00a801b152a) (w 0x1ca426481d501da 0x120424183f11ba6 0x16c47840b788e2 0x1254089841100ca))))) (q (q (q (q (w 0x120c26483f1016e 0x1ca40ea84710902 0x7560b787a8816f 0x1a7436d86d71bcd) (w 0xd6c66c42e78d2a 0x354c15d81ad07be 0x1254208850f062a 0xc9c6c546bd88e2)) (q (w 0x20c417e82cb02de 0x782394c7df1042 0x2e6265ec1df197a 0x23c26c5c0150776) (w 0x44c20880150776 0x5408b4df5892a 0x1204540852f1bf3 0x1e6a540c4710906))) (q (q (w 0x13246fa40b7816e 0x120424183f1108e 0x6041534dfb88e2 0x258a6ffc79d1bfb) (w 0x1bac3d08b091bbe 0x139c263862d0526 0x1a743938d8d0e76 0x2e641c68ded02f6)) (q (w 0x39c6c586950db6 0x3b41f8849101d6 0x211c24184811b62 0x136c5004d8d88e2) (w 0x37fc5cc83871b1a 0x124442380eb01ce 0x11c4240848307e2 0x6c153879c9b1b)))) (q (q (q (w 0x11c42418d8d1bbf 0x8b40534d8d816e 0xa4c375825103c2 0x23c0b184c70c5a) (w 0x1c9c6f6817b09ce 0x2e6408b838d0772 0x3b46ff8db11b16 0x2ea439d869d066a)) (q (w 0x1ab434a86db0d92 0x3ac24880e70d22 0x120424183f1108e 0xe1c500422d88e2) (w 0x8b426d8dff1732 0x39c240848307e2 0x11c4248884701d6 0x220c2098868845b))) (q (q (w 0x36c61c988688d5b 0x36341168ddf0905 0x37da116c0b708e2 0x120c1f884c91ba6) (w 0x36366fd84710902 0x36326efc2531bb1 0x8b611680b71bfe 0xf7a374c69d0dd1)) (q (w 0x143c288863d1972 0xa9c05b879c9b1b 0x11c411684830036 0x37de2058538845b) (w 0x32cc2058c391bd9 0x2ea434a8c870db6 0x39c076836b0302 0x120c248884701d6)))))) (q (q (q (q (q (w 0x11c424084dd09ae 0x2e641c383de9873 0x37fe07580e71752 0x37fc700c01b054d) (w 0x120c26b84dd1872 0x211c248879d0902 0x56429d4c3988e2 0x8b45408c389bff)) (q (w 0x61c15340b7816e 0x19942638dc0845b 0x30e634e8dbd0cc6 0xfc41b5822d1752) (w 0x1ab26e0c0eb01ce 0x1ab644188450466 0x378a701c0b70f35 0x12540898111006a))) (q (q (w 0x25726f1c6ab1752 0xe6c14a854f178a 0x125408980350d42 0xf7c3918ba90e32) (w 0x132424083f10a22 0x11c4241836106d6 0x2c2452085e0978b 0x153c1cd871b0eba)) (q (w 0xc5c00380b90c5a 0x2afc3318cd71126 0x29061ee84910072 0x136c5208aed0f8d) (w 0x211c7018471098e 0x29061b0836b07e2 0x1ab2702c6330f2d 0x2afc702863d15a6)))) (q (q (q (w 0xfc424887830f0e 0x1ab623884810906 0x1e7c703c2cf0589 0x104c677830d062a) (w 0xfc407187a10df6 0x33be42384710922 0x1c6405c8aa30735 0x104c1ef87230d42)) (q (w 0x2a8e01c88830c7a 0x1ab45518cef0f39 0x12041f88e031482 0xd841b588470922) (w 0x1e0a356c4710906 0x99455547839c0a 0x2e434e86a11bb6 0x772520c54f0c5a))) (q (q (w 0x37b403382631bca 0x18b437086ab0aae 0x33641cd80b90e3a 0xfc424880391482) (w 0xa5c584833880cf 0x33642a7862d055e 0x2bb403380ef0d3a 0xf9a033c4910072)) (q (w 0x19e40b484211336 0x1f243e887d30972 0x136c3c180670f96 0x11c41ee84c3098e) (w 0x154c26a88471c06 0x1dfa033c36106d6 0xfc437d46ab9c06 0x2aae16789ee9483))))) (q (q (q (q (w 0x2bb62c48467079d 0x1eb2677c2cf1809 0x12e423383cf0b12 0x1e726edc7a30f5e) (w 0x8cc4c14de594ee 0x2c2419c831f0356 0x2e431687a10c82 0xf7c38f87050d42)) (q (w 0x382601c854f0726 0x1f54677c16919dd 0x2bb441d488b9116 0xd644468a03106e) (w 0x229241dc3610aa6 0xc1450948a582d2 0x2aac0b480d11407 0x2292576c7d7059e))) (q (q (w 0x33bc3f14e0b8cfa 0x20ec57684b91c16 0x34a420584131806 0x38c2388e091116) (w 0xe41c283f109aa 0x20ee1b0836b0aa6 0x104c1c98dbb1bb5 0x3bc35083df0816)) (q (w 0xe141f883591076 0x211c23884910072 0x19c3ce836106d6 0x1ab43558de50f52) (w 0x19e23884830902 0x284a356c51b07cd 0xb6441dc0d105fa 0xb64462883a9117)))) (q (q (q (w 0x1dfc3ce883b866a 0x120426a8e0300ce 0x18b2033c4710aa6 0x131c66b839b0ace) (w 0x33be2738aed87ba 0x1c2438687150e6a 0xfc45cc836d0172 0x1c9238ac4910072)) (q (w 0x1b746f347358db2 0x382637b87230da2 0x1b8435080ef1bcd 0xeec1c683df0db2) (w 0x323c6f34e0b870e 0x18f447883bb071a 0x323e1ef86e10db2 0x5400d8d871a51))) (q (q (w 0x220c2098c8f06c6 0xac465e4e0d89b6 0x1b846f34e0f8c5a 0x379e2a887250da2) (w 0x2e41dd838d0c5a 0xe444980070e2a 0x382c38a4e118922 0xe41f88e11098e)) (q (w 0x11c442387a10922 0x382e16782c68e2b 0x2ccc2bd4e11834a 0x6bc3f985851667) (w 0x1fa470887d50566 0xe1407187c70fe2 0x38460d284710922 0x1b940dd8aed1b61))))))) (q (q (q (q (q (q (w 0x1b9637186db0dce 0xc546a98b9b0cc9 0x964584871b0dca 0x77c1128e11157e) (w 0xd8c00a801b03c6 0xe41f887150006 0x383442384710922 0x11c4248803907e2)) (q (w 0x18cc3ce46e5908e 0x18b42638e088e2b 0xb9e17380b91bce 0x1c9436b84c71c1d) (w 0x2e6e34f80f295db 0x208c412858515d5 0x2bae41087ff1052 0x354e3e386370fe1))) (q (q (w 0x7e4115818f03b9 0x19045848339063e 0x1bf42a886d90c5a 0x2e438487130e22) (w 0x23c45cc836d0726 0x36ba37ec03907e2 0x3744371471389b6 0x37b436d87338e66)) (q (w 0x96413287130726 0x6c0f181df044a 0xb9a389c3f1002a 0x1bf41c383bb071a) (w 0xfc42388d530e26 0x77a173c4db0072 0xe340d78b990036 0xe1c47646fd9b16)))) (q (q (q (w 0x376c5754d5386c6 0x77c0d287a11806 0x34a400d840b0826 0x362c37e8d531732) (w 0x379426d82e701de 0x120c1f883590dca 0x124401c83850902 0x19c3bf884708e2)) (q (w 0x1a7457642e79c06 0x11c41b18d530d42 0xe407786fd1b16 0x361c1cd46e587e2) (w 0x323c38c83630036 0xe444184130e46 0x2bae42384710922 0x25ca394c6370e51))) (q (q (w 0x1f2c3e987c505a6 0x223460247298e52 0xd5c6318354911b 0x5d4446868112e7) (w 0x16142be488d85b2 0x20ec44687ff1046 0x1e742388491070a 0x78c0ef824d034a)) (q (w 0x1b9437e8b990036 0x38c575872901de 0x124401c83f109aa 0x379426d884708e2) (w 0x104c44187288dcb 0xeec6c588f101de 0x379426d86e5002a 0x38c701877f05ce))))) (q (q (q (q (w 0xe4240848307e2 0x19c42384710922 0xb9e3508c3880cf 0x21a2372c4df1c09) (w 0x1b9a37ec3930356 0x2bc43ce47299852 0x1aec00180f29077 0x135c1f88c8711e2)) (q (w 0x2bae00a8dce911b 0x27ca445c1671115 0x222c3ce49f385a6 0x135431b888a95db) (w 0x120441d80669117 0x2794467406788e2 0x72c2be49e59b8e 0x30a64b782c4980b))) (q (q (w 0x37b25cdcb9b1611 0x104c3014c398db6 0xe40034c638816 0x211c2388491191f) (w 0x36be12886e69b0f 0xf7a6d8c17b054d 0x199433184130c86 0x374610581e29b9f)) (q (w 0x199432184130df5 0xa541514ddb8cc6 0x232a6c3cd871bcf 0x2e6442c8d530632) (w 0x3bc442818102f6 0x211c24880390522 0x11c4240848307e2 0x5fc15348cb9b0e)))) (q (q (q (w 0x380c03388cb1b0f 0x381631787aa9197 0x306e3ef8c1b1059 0x1862704c5d50cc9) (w 0x5ec42c40a98152 0x1c7a42cc1810522 0x250432f82e10826 0x18bc49142e18c4a)) (q (w 0x20b463d88569c1b 0x383431788311056 0x784117860698f7 0x160c58a460784a6) (w 0xe40bf80068b07 0x545cd81e2962b 0x2c541528293191e 0x27cc3fb4b158072))) (q (q (w 0x31ec41e87e50f2e 0xa4c37386071582 0x131c26d862d0b66 0xe346a983b90e4e) (w 0x362c5cc8757076e 0x5ec35086970d3a 0x1354238817f0302 0x38c58a82a707e2)) (q (w 0x124401c84810906 0x1ec2263c84708e2 0xe1c1b64b159c0a 0x1cc439b86f70e1e) (w 0x1c9a273c3f109ce 0x379c263470f8e3e 0x131e4658e0300ce 0x1b9a398c2d30255)))))) (q (q (q (q (q (w 0x1c8a39bc25d04a6 0x36ba465c4e309b6 0x18640ef425b84b6 0x1a5c373825b044a) (w 0x2a605481e084b7 0x6ea107c5ad041d 0xe1c1c683df0dc2 0x354c39385b08377)) (q (w 0x1204241818107e2 0xe342388291110a 0x16c651d81dc8b5b 0x120424183f11731) (w 0x28ee18183528c33 0x22125cdc4fb0f61 0x16b430c4c7b82fe 0x31ec34e8471190a))) (q (q (w 0x323e1f986508b5b 0x16b607880ef0b59 0xabc15882350dcd 0xb643ce42af852e) (w 0xad4172862c9b5f 0x383e312864a85cb 0x211c24885ad00cd 0x1e42033c471098e)) (q (w 0xaaa263c7f11836 0xe3c6a945ad85b2 0x12e45dd4c1b86b6 0x229627d88a49777) (w 0x77a6f9c0351be5 0x37cc24a80370062 0x384652084829be7 0x31024a9c9530185)))) (q (q (q (w 0x37f458a4e138b6a 0x1bec1fa8db49c2b 0x29526dacdd9098a 0x29563ef87f1064e) (w 0xdac61982950d41 0x12042418707054a 0x10446a547078302 0xa94383836b052a)) (q (w 0x37cc0c084710906 0x3bc05e47078302 0x2e646a98d4a9867 0x138c1518471052a) (w 0x11c424184c90902 0x94c128844e9733 0x1cb40d483c503c2 0x1be4434838f00aa))) (q (q (w 0x1cdc634425191e2 0xdb4388870d0eaa 0xc401b83c503c2 0x944208840d092a) (w 0x37cc0bd86250526 0x138c26f8b990546 0x11c424184c90902 0x179c69142519b0e)) (q (w 0x93c1328ddc889f 0x36f428a473789c6 0x1be439e87370672 0x138c26284df0e3e) (w 0x57c18f833a8a2b 0x1bac0fe86cd0e02 0x16bc39087528e03 0x94239bc62d0c9a))))) (q (q (q (q (w 0x1c1c70a80671c06 0x9460338e0308e2 0x942383c1af0ae9 0x32643ca4251909e) (w 0x1c4436b473d8f1e 0xf1465e836d1733 0x103424a8031006e 0x1252634c0010822)) (q (w 0xe3c02a8cbd006e 0x31a438f88f10dae 0x2a6c3e34c698002 0x379264cc7d30f8a) (w 0x19ec64c4d2384a2 0x28d23e9c7d30f8e 0xa6469e8a3581de 0xe6c15884949933))) (q (q (w 0x6c1b1801503be 0x1c9c64c862d0d42 0x77a393c51108e2 0x32dc350801b002a) (w 0x125401a8cbc9933 0x1b4c34a80f1035a 0x34f6132860a997b 0x172c3148ab50ce5)) (q (w 0x2ad60d787070ae6 0xc5451a8a510d79 0xb9614b82e48d7b 0x2e8a200c6410801) (w 0x2eea4d9c3271366 0x1a244ea4a518cfa 0x1c640d787269747 0x222c3bf47279932)))) (q (q (q (w 0x1c9a445c79d03a6 0x3634465871f18d2 0x1444287825108e2 0x138c31e81d300ce) (w 0x2dc44588628e4f 0x222e0e987a104a2 0x2eee24a84111969 0x1cce07987330d65)) (q (w 0x19040af86cd1611 0xac415987370676 0x93c13187008563 0x57c031836c8567) (w 0x63c36b86cd0e22 0x1ca20c7c1dd03c2 0xce41a0818f0456 0x63e39b86410566))) (q (q (w 0x18c0ec815f0681 0x1b3c388836d078a 0x19342d787570eaa 0x63c2b785750c42) (w 0xdb46e4815e831f 0x1bfc381870b0d9a 0x96419c8341063e 0x2e40c781fb03f2)) (q (w 0x105c24a8c03000e 0x31a465a8411081a 0x132424180b704a2 0x12042718c6700ce) (w 0x63e0e9888b08e2 0x93c12c82650e65 0x5438981e3092a 0x31a463380030036)))))))) (q (q (q (q (q (q (q (w 0x132424084e30906 0x2dc03382511116 0x57a0fcc47103a6 0x8341a081e300c6) (w 0x1b3c28a864d04b2 0x144431e8d8d11e2 0x120c05b81f9031e 0x138c63380670992)) (q (w 0x74c44584710902 0x7e618986ea831f 0x1b24031815f19ed 0x186465e869d1202) (w 0x1254077825118d2 0x120c3938cb50822 0x12042718c670992 0x74c4458067016e))) (q (q (w 0xac20afc18f08e2 0x78c0ef825904c6 0x300c0af801b002a 0x103420b84950e0e) (w 0x120c3938cb50822 0x12042718c670992 0x19c445818f08e2 0x74c69181d3016e)) (q (w 0x63e37e8c8c82bf 0x2242158c4c51969 0x1baa18fc22f0456 0x16ac316829b031e) (w 0x63e2a7855d0c92 0x1e8228ac6491471 0x32d403346499bd2 0x19243ce46cf83a6)))) (q (q (q (w 0x138c03384c50d9e 0x74c128886309be 0x19342ac818e8c93 0x153c31680b9092a) (w 0x2e428a864c8d9f 0x1b3c69486fd892a 0x1b3e38f863d000a 0x1a84380cdeb1be5)) (q (w 0x144431e8d8d0d9e 0x120c1b583610c92 0x11c443184c509c6 0x19260af81d300ce) (w 0x1b3e2ae86210c99 0x1f9c3eb8a510fc5 0x19f439e47038f0a 0x1e72385c7990f2a))) (q (q (w 0x1c0c38587139c0e 0xce41a0830d02a6 0x155c31686410566 0x2e428a86cf02fa) (w 0x12546dd87a901c6 0xac4208840d082e 0x2dc238848908f6 0x2a94033850304a2)) (q (w 0x218c26a8c6703a6 0x9460af83610c92 0x7842ac8da50565 0xdc0188df31b12) (w 0x32d42088495000e 0x2dc238836b04a2 0x1314633815f154a 0x74c033864910c6))))) (q (q (q (q (w 0x34a2128c4710906 0x1bf4002871f031e 0x262c6c8418f8c7a 0x18b4330829b0172) (w 0x63c0be85571b7a 0x1c7c31e847106c2 0x13140af8aa50a22 0x120c00281d300ce)) (q (w 0x1924128886308e2 0xdac3808696831f 0x18f4391818f0906 0x218c26282510a22) (w 0x57c552806708e2 0x30d465a418f83a6 0x9440be856084a3 0x6bc2088d2906c2))) (q (q (w 0x3bc65b8a35092a 0x63c5528471000a 0x19c26284df02be 0x96c157429b83a6) (w 0x15542d585150802 0x105c24a86cf0d2e 0x1a5c46584110832 0x63c03384711be6)) (q (w 0x218c14d81d3016e 0xabe0af836106d6 0xad4158c6250c99 0x69c0b080a9044e) (w 0x1b9c047840d0832 0x1a5c35786cb1196 0x2dc26f8aa500ce 0xdac431829b03a6)))) (q (q (q (w 0x10042ac817d06c2 0x63c0af82af0aae 0x1044128408f88e2 0x3c40d684950576) (w 0x11c4157817d011e 0x137c0af818f154a 0x74c0338863098a 0x16c2047c4710906)) (q (w 0x15542d5840104b6 0x2a62ac8df30d2e 0x105c0d383130469 0x232c3738b090832) (w 0x2eea0b0c6970d3a 0x10040b080f10d7a 0x2a4367817d0aae 0x2dc238836b06c2))) (q (q (w 0x23c0af818f154a 0x74c03384c509be 0x11c424188630536 0x23e3e987d080cf) (w 0x19e03381d31a45 0x2a6340867f1049 0x2de17e816f1145 0xd44078c26f12fd)) (q (w 0xb44193868106aa 0x586033879a82bf 0x2e420c7c2910615 0x25cc137827905e2) (w 0xd5c13c8322835b 0xc41e2425186a2 0xa6e16b879c84b7 0xabe191889906a9)))))) (q (q (q (q (q (w 0x19ec128830105ea 0xd4419088988567 0x226450742f186ae 0xbd617882f513f6) (w 0x18bc649860f180d 0x17da185c5490ca6 0x108c307811d183e 0x4762a485470ca6)) (q (w 0x8141778c590585 0x2aa461b435193de 0x14562ac818c8833 0x1aaa2aac6250541) (w 0x6e22b0c2cf059a 0x155432745b18ad6 0x19ca357c5590c93 0x5943b446bd8b96))) (q (q (w 0x54c29d84490d9f 0xc2e17c830a8dfb 0x2efa380caf110c5 0x1dfc3cf870388e2) (w 0x138c2628cb50822 0x120a385c7b110c6 0x1044708472787e2 0x131423887830e06)) (q (w 0x1e7c323870110c6 0x32d2381c7010e16 0x218c26284710e4e 0x32ec3de470b8e02) (w 0x13c48087a28e4f 0x58416d8955024e 0x122423d80d10e4e 0x30c407188c700ce)))) (q (q (q (w 0x1c0c380870b0822 0x1c2e38087a88e07 0x12e45b888d70255 0x1ca631b8a028e4f) (w 0x24dc53081c90f81 0x18dc3e187bf1426 0x22f458d82c30cfa 0x5a439387bb0e52)) (q (w 0x158403386ab01a2 0x6942ba87ac8e4f 0x30c407182c7183e 0x131465a8411082e) (w 0x1354393886309c6 0x1c9e2b0850310c6 0xcb445e89371155 0x1c2c38087268e67))) (q (q (w 0x210c00747018e06 0xb0c07d81bd126e 0x276c06887331b4e 0x1c0e2b080d102d2) (w 0x4b2385c1c11c15 0x29da393c0890972 0xaba380c79d0e02 0x1a0412882f305fe)) (q (w 0x47433c830a84a3 0x19c41968c9305f2 0x1ea208ec2d50cf2 0x30ca157c86309be) (w 0x6c34b8a3505c6 0x63c14882a50906 0x1dfa171c6c508e2 0x3b46fd430b9502))))) (q (q (q (q (w 0xc2c3d447379562 0x1ec41a187a08617 0x2a421a1c87d112a 0x238439ece051b7e) (w 0x1f0e0b287b10ed2 0xb0c3e9c30d0675 0x379c34b487d8386 0x1e7a445c48306d6)) (q (w 0x321c26e872305c6 0x1c0443184c50a12 0x22ae4458e049147 0xd0c29784710f86) (w 0x1c8c17188a30f62 0x1c042848c8709ba 0xabc1858863098a 0x22aa3e1c0670a06))) (q (q (w 0x1c8c15787b108e2 0x1424262870109ba 0xe5c4ab490190c6 0x21f43b487ad1896) (w 0x1f0c480873d11c2 0x122423d879b05aa 0x1ec41a1852f08e2 0x137439182e31146)) (q (w 0x13143808509190e 0x140c157830b10c6 0xbc45542e380ce 0xb8c06280cf001e) (w 0x137439184710f62 0xc2c43184c50a12 0xabe3d48701055e 0x632171c16f0f41)))) (q (q (q (w 0x1a442ac820d0da2 0xa9c312801b0c9a 0x3ac0738a1d0546 0x30c43bf830b80ce) (w 0x1c042628cb50822 0x218c27182af0a56 0x257470084828687 0xabc295870108e2)) (q (w 0x1fca1a1c3430efe 0x16142b1473d8eb6 0x15643f087d70fbe 0x19342b783c50b3e) (w 0x189431481790062 0xa8c1538359189a 0x103420b84950906 0x13142388cb50822))) (q (q (w 0xabc1a1810d0a56 0x1f0e380886309c6 0x12e42418e0d0fc9 0x1f0c3f286790a8e) (w 0x5a426a850308e2 0x1f0e43182af0686 0x18a460f856f0f59 0x38c3cd82d50546)) (q (w 0x32d42088417092a 0x14ac262806708e2 0x138c3e182af0686 0x1e6a43ec70110c6) (w 0x1f0c43e87b1023a 0x5a426a850300ce 0x47643182af0686 0xabe3ea82b30fc9))))))) (q (q (q (q (q (q (w 0x476380884f0239 0x30da159c5b10c59 0x4743d943438a9e 0xb440b782f4823b) (w 0x158416b87d485eb 0xa1c66785f68b63 0x2e0c1a7842d04de 0x1f44193867b0606)) (q (w 0x2bc404787c50f8e 0x23e43184df0d56 0x16c43e282d10f8d 0x120a047c6ab011e) (w 0x16c62388ba91bf2 0x16c429c840b190d 0x12443c181590e03 0x218c26f808f108e))) (q (q (w 0x2e72047c11d08e2 0xd423e1c9ef04f2 0xc9c1a7826f04f2 0x1e1c3cb867b0606) (w 0x315429c426f8f0a 0x545d48cb30e3a 0x3ac6a98153022e 0x39c238849106a3)) (q (w 0x1e8452187c28f8b 0x38c24187c5055e 0x11c4244826f108e 0x137426f84d70d56) (w 0xd42137c11d10c6 0x11c4248878101ce 0x7a40148c06855f 0xd4c317828703d6)))) (q (q (q (w 0x1f943eb83030cf6 0x23ea0f4ca4305a2 0xd4608b8539009e 0x16341b58cb30fe5) (w 0x1f0e3f4847110f2 0x21c08b81570ed9 0x1fa43e183d5009e 0x306c1c282af03d2)) (q (w 0x39c241849106b2 0x9bc3c0884701d6 0x135426b84df09ba 0x474033847110c6) (w 0x11ec24484bd0d56 0x222c43d41e98a56 0xd641dc8789079e 0x14e46718431115a))) (q (q (w 0x14ac23d8489097a 0x30fc2388491070a 0x11c424880390d56 0x47404781e9108e) (w 0x5643808480811f 0x7a44238491011e 0x1dfa047c11d08e2 0x47404781e99b3e)) (q (w 0x9be214866c811f 0x1db2157c5bd10ad 0x54c0b285390892 0xabe33b82ae879f) (w 0x23da380c83b10c5 0xe462647c5861a 0x124442384830f8f 0x23c086870108e2))))) (q (q (q (q (w 0x18dc410408f823a 0x32c39947cb8f96 0xb1416381c10336 0x38c355879f13de) (w 0x1f463ce811d108e 0x1e7a41dc63f0995 0x7a43e8879d0ac2 0x231c6e147d1823a)) (q (w 0x1ef6244847b0f7a 0x27bc06881690e51 0x161c2bb47b78f6e 0x2f443f089370be2) (w 0x1c0c3eb8923071a 0x19c3db83850e4e 0x11c4458848301a2 0x1c0e26a80e300ce))) (q (q (w 0x1c9c2418d530f45 0x138c01c80e308e2 0x34438180ef09b6 0x934453470382c2) (w 0x1c0c16d879a8f6f 0x124407180670f7a 0x1e74431884708e2 0x19e433e88388e07)) (q (w 0x1f443818a768f7b 0x1c0e3ce811d011e 0x1f46411875b1041 0x186243cc08f0f51) (w 0x6c60d864d0ab2 0xa9c2418625052a 0xe40ed84710546 0x1e7c0ea815e90f7)))) (q (q (q (w 0x21e4355808f0f42 0x20d20afc11d03d2 0x1eb243ec9fd0eb6 0x172c0d281c30ae2) (w 0x18a445e8c470592 0x9542e886049117 0xdac66c869d0dd6 0x81c3d787ab18c6)) (q (w 0xa4c44585bd0b86 0x170e2cf84830546 0xd843d6875b0f55 0x19e442b85c3071a) (w 0xe1407186ab0f62 0x120c248887b0072 0x39c238848109aa 0x57c3bf879f108e))) (q (q (w 0x7a408e870310f2 0xb543cf415f823a 0x1e8c04484b9025e 0x21f43f245c381c6) (w 0xedc1c683611c0a 0x11c424183850b86 0x124443d88c702c2 0x21e40af811d108e)) (q (w 0x213c3818471011e 0x321a047c7b30e06 0x4760ac85370b62 0x57e1898255067d) (w 0x36322d8c0c1001d 0x268c3d745c39752 0x18dc3d487ab1746 0x23c0ea863d0f3e)))))) (q (q (q (q (q (w 0x1cdc3bf46ab8e02 0x3a355c7a10d56 0x1aac3ce4701817e 0xaca355c79d14ee) (w 0xadc15c865b0636 0xbd634382f48567 0x26ac3d78689016d 0x25543d587a306c2)) (q (w 0xaac5ef81790f52 0x23c28582fd10de 0x1ae40b08a7701a2 0x1e743d080670d56) (w 0x1c0e0b386aa816f 0xbf415581e50699 0x211c18680e3024e 0x2dc381808f108a))) (q (q (w 0x58435580670d72 0x1e8435580d114ee 0x12e460c40b78f3a 0x11fc1308db48d57) (w 0x1d7c6c683690bc2 0x1b8437c86950dc6 0xa5c01d81b90db6 0xadc15d856d045e)) (q (w 0xda6238849510be 0x345a35cc3630905 0x336c34a470386c6 0x8bc0dc86db0df2) (w 0x353c32184130ada 0xc5444980ef0cca 0x11c4248803900ce 0x378a42bc08f108e)))) (q (q (q (w 0x37d4033847106d6 0x32e42388d8d0a1e 0x120c05b808f0c7a 0x18dc3d58d0d08e2) (w 0xd0242fc4710efe 0x217c53b486f8412 0x21e631b87de90bf 0x11c42e1848306d6)) (q (w 0x3844431487b811e 0x11c43c2887b10fb 0x23c288850f0a16 0x2b341a1487b90be) (w 0x1eaa1a1c7910f26 0x170c1b5888b8c6e 0x120c6c686e10686 0x123c047806708e2))) (q (q (w 0x217c0718c1f0c6e 0x21f40b0887b0ac2 0x1444287850b08e2 0x19c1b44343811e) (w 0x28d4288850f0a16 0x1dfa1b4c08f062a 0xd0c05b836901da 0x1e4c3ad87908687)) (q (w 0x170e2ea866086d3 0x1e8a42fc3611115 0x217c3d4887b92aa 0x11c424188c705b6) (w 0xd0c0b0808f0a16 0x222e60f87ac90fb 0xd0e1a180d110f9 0x1c9e40087271041))))) (q (q (q (q (w 0x217e238885f0905 0x1c9e16d86370e4d 0xdac53b84db1545 0x11c424880e30e4e) (w 0x97c19e472787e2 0x260a12fc6650bb6 0x6de18b8659036e 0x18b40db88cf04bd)) (q (w 0x3cc44680b90a9e 0x1ad436e8d2909ae 0x54c29c8ce30816 0x1c9c29584d70976) (w 0x11ec431848307e2 0x38c55f80670912 0x211c23884910072 0x43404780b70686))) (q (q (w 0x34442f816105b6 0x1e4c2b08c1e81e7 0x1c9463741b78f0a 0xd8460d8ba90dd2) (w 0x6dc45680e706c6 0x38c55f8161071a 0x211c23884910072 0x3cc04780b70686)) (q (w 0x18b405c82e0836f 0x218c26d8d290ace 0x18f44418cb90826 0x211c23884910072) (w 0x1d3c107425f811e 0x159c316829d1532 0xcdc3218cd712da 0x45c6ed86fb062e)))) (q (q (q (w 0x6444583930efe 0x11c400a836b0036 0x33ba00cc3f1157e 0x1a84374871d0e76) (w 0x11c42488039157e 0x58400c8878841f 0x3cc07184710922 0x218c1f8820f06d6)) (q (w 0xd0c42381b704be 0x66456808f016e 0xe4c4b686430df5 0x642b08abc82c3) (w 0x661a181b704be 0x211c00c80e70efd 0x1a00cc34301e6 0x1e238861915ee))) (q (q (w 0x1c00a8adb0dc9 0x218c00c86e501ce 0xe407981b7115a 0xd0c42384710922) (w 0x2dc1a18857016e 0x5646fb40078f3a 0x662388491023a 0x21ea05bc4c7105d)) (q (w 0x17fc19c40f385aa 0x193448b8dbd0cc2 0x344c19c411d8c7a 0x115c2a441b78cc2) (w 0x8340c6420f8d06 0x241a12fc2a70c9a 0x1a0c3fb429d8d12 0x2e18d12))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,5839167540),(12,29319919505400516070023191),(14,7674638256168252850309),(17,8117540287059636330629),(19,8117540287063126081677),(20,574473094970082794893888102536),(21,108312969494662),(51,5839167529),(71,8456429653),(73,477901076598062975933941399685),(84,1157565304919687264),(91,564549019522214978939099987992),(101,99515802632324),(120,106115557105833),(121,68008829622850176997818440),(122,84023517582450822507331602),(142,1819524076835577921),(154,463926292258414633),(157,122060556427411),(163,66800826099900788803485832),(175,508942495712141344),(176,21104009731681974550029777019897217095),(185,77380661380305078736593041),(197,88255311515560969450618884),(199,391858251249393671),(205,101167217877125),(208,125355601207437),(214,77380661164109754352869536),(218,56630687752199),(219,906210496653181138926179983422),(221,1825632288867770111421064421892102),(234,12953329760),(237,8389353557),(244,684598826245988407),(252,14905261980171605827628),(254,220455974060076),(257,1135012671898681519),(263,76473450434700800018735264),(264,8892402627796626940069),(270,9445800424966601416864),(278,6778429485),(290,7047444454062500708488),(296,9408852893623251181728),(301,360328107061862407),(303,88256197067380490819141636),(308,508942496181723153),(311,1153061707239252167),(315,72845455265533976401526924),(327,5192891141994123632034088530215056),(333,106115288604724),(334,8892344059559383851168),(343,77078356138422375678320790),(344,8389492787),(345,48851704946348715154568486831868002310),(368,1157557610485874752),(369,15100813376),(370,441397847418920998),(371,21103401209868102256751613842127110148),(373,9298023808193998979227),(376,77378373745326616365834400),(378,1139534413736370345),(380,16980091054),(389,4612077878327770292247),(399,69827377356839),(401,140200686117036),(409,1144019321397624999),(421,454910296507981865),(424,534850852799513325921020149785),(430,563005485335814217),(436,59848580340447028599095320),(443,8707908163812835532964),(446,1031445275444158597),(468,72846304040972138493051015),(487,58034379882206806766501952),(495,224306412503116),(511,586853704731496090487578239174),(512,563003834994483255),(522,38387453479846891496267846),(524,88859848212345678522023959),(525,77380144655278989490192553),(526,572019280922140745),(528,9445746396616225054880),(544,563003284902903825),(549,29017540449518823783596048),(551,1148550411634647206),(562,8892253978219376681096),(612,6376087637),(614,1144037465621504206),(627,2515266407878315379145049138307076),(650,88255606532848564664836100),(651,4649007398023202455628),(659,1008928926910300366),(680,213861857525859),(682,8254824484),(687,454917444138770437),(692,4095641109555126394930),(703,8781695141207319584934),(705,1148550411634647238),(726,7121289988698641997972),(728,85222285688964),(737,572024230469156911),(771,4169450593401734242312),(780,30226281806193013062418436),(804,68725651185700),(840,213856219611140),(841,7342659925882056720471),(842,216055242866692),(843,218254266122244),(844,50583239565348),(845,213858904293420),(846,222652312633348),(847,3318039),(848,224851335888900),(849,59380406575172),(850,21762140573662811898560516),(852,3252489),(853,68009493773203469805756551),(854,1148541615004565708),(855,4612176966318283071541),(856,3186967),(858,3252503),(859,436900845800595473),(860,46734747705349),(861,3350807),(862,1153061707239112815),(863,3219739),(865,3318043),(866,3350811),(870,3318049),(871,10805780496),(873,3219749),(874,3252517),(876,3350821),(878,3252519),(880,3350823),(881,216057927548972),(883,217707194990636),(885,222105241501740),(886,224854020571180),(889,18610672678221916912980718385530798089),(890,2271852728392916064217720206721040),(891,213861052039244),(892,216060075294796),(893,4575224926977527496780),(894,725163660230271068),(896,83023128215684),(897,27203967239142594794635270),(898,3350847),(899,495452588557656105),(901,6752323575429251383431),(902,3252549),(903,3763586205431351590988),(904,3318085),(905,855784544783220788),(906,2072628),(908,3252551),(909,3318087),(911,222657145061452),(912,218259904036963),(913,217709342736460),(914,224307217989731),(916,66497709295870381309296788),(919,2990417),(920,65289115526649130328965268),(921,77076068485431715834437780),(922,161085299392611),(923,47834460512281),(924,3318109),(926,69218308948382454345678912),(928,3318111),(929,486444289657053225),(931,140202833862860),(932,8892371098750474723463),(933,959377234770149510),(934,238716071970914308),(936,238716071971201030),(941,1040457421293019305),(944,117108257235078),(945,4612194980715517452305),(946,32946549349750620708782124),(960,833201119059836952),(961,83571205636120),(987,105015239254048),(988,8523260544995784310824),(990,1157565307067269232),(993,174368839231216295766424891032344908624258593647173638),(994,105007051874342),(995,319793510251429911),(996,8412616116498780954676),(997,123152013983796),(1000,67707151633324070153257056),(1001,12818325536),(1053,4612109407376003186714),(1055,463922444504809545),(1056,463924093772251215),(1057,846777897163497605),(1058,69827377741886),(1059,51682885672982),(1060,779213455983067284),(1061,563009333223923780),(1062,69825297276990),(1063,450613),(1064,1148536666665377990),(1065,463909248217432086),(1066,463922444504735766),(1068,2576009637333004807194080471728132),(1069,572019281995808830),(1070,8117549265121833009292),(1072,34088551882774),(1073,6174728277),(1074,8523849820),(1075,1013428127551529110),(1076,3320765255823988736044),(1077,60480052568134),(1078,192970331111500),(1079,35737148104736),(1080,77077323035185857238147232),(1081,977365238222078024),(1082,1153061708514517182),(1083,454910297179234340),(1087,1044962121573015718),(1088,1040450275608436886),(1089,69827377872990),(1090,3691421732),(1091,572017632124526614),(1092,968384434159108228),(1095,119307280056392),(1096,69827377872958),(1098,10805780544),(1099,3172948079714691497988),(1100,106115355779241),(1101,106115288473640),(1102,30240126607365),(1103,30239925592079),(1104,8117540287063462060180),(1106,9445872508951267451033),(1108,9445872508951536042172),(1110,5839167556),(1111,55529901023268),(1113,8560262140434176327816),(1114,105015844151461),(1115,1153060609002676412),(1116,972894631259349139),(1117,7010591510958125162646),(1118,140200551833772),(1119,8412399913481976782872),(1120,72846340790327503502999688),(1121,56631627382820),(1122,88520954478656),(1123,10805780576),(1124,1153060607593250925),(1125,1783494178157273166),(1126,5704810547),(1127,572019281996005438),(1128,972883634532065416),(1129,118207768879236),(1130,84122774044758),(1131,100615582834820),(1132,9445872482560236716185),(1133,972894631259349140),(1134,64987179116064012466552977),(1135,571992890495352870),(1136,62126769307665),(1137,7969822190145161461893),(1138,679989),(1139,201766424133708),(1140,33854018585810625662386222),(1141,900803498021822473),(1142,3320765255821304053764),(1143,31131979875570177766735876),(1144,30226466255621554296102916),(1145,563012083076866084),(1146,572010484829143110),(1147,34088551882790),(1148,7674768860557446594696),(1150,486444291267928132),(1151,454892702644117542),(1153,69827377856604),(1154,571992890495377446),(1155,9445818439364708327584),(1156,8412616123095850721344),(1157,8855464076159572877366),(1158,4169401060404647960601),(1159,633898146676441616215547707565),(1160,9445818464106941382829),(1161,77078319244940828349309135),(1162,4685909891719534927897),(1163,68727664943149),(1164,4686036011753440526385),(1165,454914145604223049),(1166,8255144021),(1167,328801260268757017),(1168,201764276387884),(1169,8412616117598292582454),(1170,563017029805252677),(1171,508960089106333704),(1172,4169401049959085973529),(1173,436899746289025041),(1174,1007669),(1175,8389361717),(1176,495452588020785190),(1177,68726725247061),(1178,67627213692996),(1179,12685058222),(1180,68725651447876),(1181,454910296977907782),(1182,46733808017444),(1183,900799097895395409),(1184,69825297104947),(1185,122606351818844),(1186,247715573369208839),(1187,314473646348514927369418973228),(1188,30240126844950),(1189,563017031214735452),(1190,3726571094801937383449),(1191,7674638263316085088398),(1192,936832844864536709),(1193,76773873955536453468586131),(1196,35736879628305),(1197,59380406312996),(1199,9445818464106941358256),(1200,13825794191),(1201,328789163828887577),(1202,60480052420678),(1203,495452589698629654),(1204,77380661164109754352795793),(1205,508946894765105169),(1206,572024230469492830),(1207,106115691372716),(1208,1013428677844263110),(1210,8523409192380991725769),(1211,972895730301067411),(1212,1153061707440644286),(1213,1148541614467588279),(1214,72544293960510362747142292),(1215,12953559214),(1216,8412616123095850827840),(1217,60480052568102),(1218,9445746381770670342318),(1219,109413756493959),(1220,1144046262788087982),(1221,38387490413869084560539692),(1222,455617247499303311754627047497),(1223,69521204589656107308613785),(1224,7969822193993922060423),(1225,9408924951217289207968),(1226,9445602261634725052576),(1227,67627347927110),(1228,77379554481080115515695264),(1229,77380587521266241387438240),(1230,77380144799408473029337248),(1231,9445746396066469306528),(1232,7969898764533436194949),(1233,68727664943205),(1234,130857386434599),(1235,127004733988935),(1236,477901681466873214311259414622),(1238,101167352037399),(1239,7969822190145161576581),(1240,508946894630821896),(1241,633902377621486703160067424416),(1242,9335137974922451017888),(1243,1040435979876753583),(1244,463926292795432998),(1245,131398552535110),(1246,56631426015279),(1247,77378373745326616365760657),(1248,1148524020201087142),(1249,1013431976379195542),(1250,846777897163235461),(1251,463918595878494230),(1252,127558852092039),(1253,572025879736934494),(1254,72544330876505513857974438),(1255,9445881505702947012790),(1256,77380587521266241387331744),(1257,8302021240249378193558),(1258,9445818439364641202336),(1259,508966136420106257),(1260,1040432681274491015),(1262,68009493737162027396350088),(1263,824258249356419222),(1264,70126220906302428157116551),(1265,1148541614534877334),(1266,55617339886213690410459230),(1267,572019282331623472),(1268,140202632265839),(1269,1080943079768596521),(1270,1148550411634352305),(1271,1148519072331563158),(1272,56631627399206),(1273,1148524020133732502),(1274,309519165997544756919897989124),(1275,6494006103054195196039),(1276,8855464055267173736489),(1277,139101174472878),(1279,1148524020133961878),(1280,232759931426677612220204130308),(1282,824242854582960260),(1283,9408924968811891458255),(1284,1148550411634270377),(1285,55528894382121),(1286,77380661164109754017374368),(1288,563012082606710825),(1289,564567155771016743521914978452),(1290,3136320334185749331972),(1291,508960089106317320),(1292,508960089911697440),(1293,118210788769887),(1294,5704810549),(1295,106115355779217),(1296,1787959290313760772),(1297,69825498669118),(1298,1837530776884428881),(1299,283757015711555592),(1300,3173083187703512612868),(1301,4648863265240792809516),(1302,62126769381408),(1303,37480722248671019093557292),(1304,59929558425677),(1305,30238717452307),(1306,47832917008403),(1307,34088551653395),(1309,9445872482560639369376),(1310,53332421550148),(1311,572010485097603104),(1312,4575224926977527496773),(1313,106115690905654),(1314,65893393982526506367336588),(1315,45633893752854),(1316,105559626096665),(1317,463924642386993193),(1318,1148536666665377993),(1319,69822679752751),(1321,3726625152843020312601),(1322,77078356079876674463203382),(1323,123617351082568498106777646),(1324,65893984345899656381866117),(1325,869299193969549462),(1326,12953329680),(1327,40134926139417),(1328,4612194981816908292169),(1329,563003285440167968),(1330,69827377897573),(1331,563012082607071317),(1332,8389361749),(1333,1026889442101305429),(1334,1135032458007027797),(1335,9445602263833278414911),(1336,8389361723),(1337,69827176046639),(1338,69825296998447),(1340,633898146602546530435076145214),(1341,22542136057873),(1342,33853465129440271045066768),(1343,33853243727977340482420752),(1345,37480832969667857997201445),(1346,4888635183343634662821144357437576),(1347,167679415926828),(1348,1040453574210543817),(1349,981902929958609095),(1350,999917329072070806),(1351,1148557009375576286),(1353,1153061708514517214),(1354,22542136057861),(1355,25994783138088232987705348),(1357,1153061707239137463),(1358,1148550411030372535),(1359,4685936903971114770473),(1360,118209782145156),(1362,68726255427661),(1363,68726255394893),(1364,56631425687559),(1365,9408663735841026416790),(1366,59380540940324),(1367,3726656680789526233092),(1369,463924644199129120),(1370,77380661294669605875671081),(1371,77380661380308928101482672),(1372,59380540940356),(1373,9482446177196128600118),(1375,69825297129531),(1376,1157494381789184064),(1377,454917444675936324),(1378,9445881516150925017278),(1379,12147720276),(1380,1071983720276877513),(1381,1148550411634532553),(1382,56631627014151),(1383,360328107062009881),(1384,572024229395554336),(1385,68727664844845),(1386,69823350923296),(1387,68726725320772),(1388,436892599463755784),(1390,1482849),(1391,99514191716445),(1392,69826370846779),(1393,436889300592959505),(1394,68725651152941),(1395,77078319199900433626169534),(1396,1040449725718405270),(1397,37936372719621),(1398,8412706195643724668980),(1399,132504104681649),(1401,55617339958283929771786334),(1402,972895723387936791),(1404,490947890895298597),(1405,1153061708514443471),(1406,68725181653069),(1407,33853944789827131569438764),(1408,15053047628335000698926),(1409,563003286044188704),(1410,8389361755),(1411,1148550411634417830),(1412,1819489987478298665),(1413,571992890025566240),(1414,1071984270166646959),(1415,1085495069048758447),(1416,1040453574143320214),(1417,67708037221178442364682390),(1418,1015908),(1419,972895730301067399),(1420,972895730502393991),(1421,1153061707239055532),(1422,314465183056012789434441646124),(1423,563005484866117705),(1424,1153061707239137452),(1425,1148550411030372524),(1426,1148550412104114353),(1427,454903699236519941),(1428,1040453574143418569),(1429,999917878961684551),(1430,53332488609824),(1431,1824027674583752780),(1432,1783495277937418316),(1433,70126220825214540153864254),(1434,563012082606932016),(1435,1148539964663324862),(1436,436900845800652817),(1437,122060220317767),(1438,122060219670551),(1439,9297978721614351212598),(1440,77378373727310567045054480),(1441,574473094970082794893887996036),(1442,8560262142083443769477),(1443,9445881515601102094542),(1444,65289669010057028514799751),(1445,67103352950434537419497510),(1446,8191327264457543311495),(1447,436892599463739424),(1448,3800484178484821090336),(1449,12027664488512367419431),(1450,277331515718200808123054522372),(1451,463901001544548359),(1452,2089231806845254059076751080964100),(1453,56631426162767),(1454,14462814868921438027822),(1455,1148538315999994054),(1456,55531511914501),(1457,77077212210553992518533158),(1458,1076486768202145926),(1459,119859250946199),(1460,33853944789819433645621292),(1461,69823350890528),(1462,77379554490087314904653984),(1463,905307647540011140),(1464,65289410679069454651039877),(1465,55531511914569),(1466,563012082606973001),(1467,65289927228437014676447380),(1468,454910296508121096),(1469,1035941177416278153),(1470,69521536635570077278847113),(1471,77380144830940816776732848),(1472,999917878961954969),(1473,1148557009173881022),(1474,508960090515644448),(1475,65288783476248604302254213),(1476,972895730301067417),(1477,1035950523265114246),(1478,69521204589664904475230342),(1479,508963389319012425),(1480,77380661164111953577476256),(1481,77380661380308926490812592),(1482,463918595744276548),(1483,7969822190145161560199),(1484,2662693),(1485,15101304956),(1487,10268876934),(1488,6789122479188201316485),(1490,91819355553924),(1491,572019281391935567),(1492,1842020078028251140),(1493,161084493905996),(1494,454917444139032612),(1495,1035925232349929606),(1496,77380144848956865694474416),(1497,59380406591556),(1498,12147925126),(1499,563003285842878496),(1500,563000535318634528),(1502,77380144799411771564171424),(1503,391858252256043033),(1504,131404458352765),(1505,633883637721715640168799756436),(1506,314467298897634611162333487129),(1507,549493036112338997),(1508,77380144799411771899830473),(1509,990910679573143685),(1510,77077913344508114605703313),(1511,76473450434700800018350225),(1513,66498963782546636447826053),(1514,1085491219885859020),(1515,9445881516150522241214),(1516,139104060448961),(1517,64987179224159199817810068),(1518,1148544912465641638),(1520,77379554490087314904318097),(1521,118761685901462),(1522,1153061707239088283),(1523,4686035998007800373303),(1524,9445746397716005126337),(1525,122060287959175),(1526,328780366661992465),(1527,68010268698602297154412704),(1528,572025879736934462),(1529,77380661308244735987212496),(1530,77380144857966262831538351),(1531,1139534415481462938),(1532,7969714099905612644361),(1533,69823350890544),(1534,1148541614803345562),(1535,65289669010057028514816133),(1536,571992890495377430),(1537,508967236401635369),(1538,1044962120432017543),(1540,1049465172316979241),(1541,77380661380308926557970608),(1542,69521425955105635424600198),(1543,990898033041555609),(1544,70126220762165797121491079),(1545,508960088569397265),(1546,72846340934460285912645768),(1547,65289410679057909309161607),(1550,13503584177088541343783),(1551,1040432681274646678),(1552,7969961814377993674887),(1553,1144037465621381325),(1554,64987179224159200287596694),(1555,68009493773195773224362134),(1556,869295895434592406),(1557,99516071190662),(1558,1013422626436186257),(1559,1144046262788145329),(1562,38386715538020300621275180),(1563,88859848212345678522023942),(1564,118478493701241618152095750),(1565,34155954870293305093595161),(1566,79171347292193),(1567,83569393803297),(1568,1139543212715376833),(1569,68725986992196),(1570,123709689569481),(1571,1153061708312797356),(1572,14832804046),(1574,310777512957501446),(1575,8302034750497363517593),(1576,563000534513369133),(1577,131957436235919),(1579,9408852905718818726041),(1581,184668477859242001),(1582,534855083523314630902685024391),(1583,490936345016475718),(1584,77379554359468630516039833),(1585,62129655373895),(1586,572025879535558743),(1589,9408979020801700774077),(1590,64987179156600257604927636),(1592,114905475432480),(1593,1148557009173881015),(1594,53330676416537),(1595,68725986992181),(1596,1040449724912705683),(1597,30240126869509),(1598,1040449724912705686),(1599,139104395829441),(1600,1148557009375518910),(1601,62126769414176),(1602,55529028624425),(1603,1837521980522930254),(1604,463926291520200745),(1605,1153061707843379407),(1607,68725651382341),(1608,55528894382085),(1609,1148557009174143198),(1610,463901001544704022),(1611,463918595274121235),(1613,2576145827059595889961264136372228),(1614,463901001477644326),(1615,495452590436966473),(1616,495452590638293065),(1617,47832447000584),(1618,139103322218702),(1619,77380144799411771899814089),(1620,6644531285),(1621,423386199231766547),(1622,9445746396616225063105),(1623,1085491219550249153),(1624,255042852133805447216663412740),(1625,17115717215089039464917264092310323204),(1626,4649011904371877331020),(1631,65289927187903518518485139),(1632,68009936535594184767242373),(1633,17046675548),(1634,1080973868241920017),(1635,563003286044188752),(1636,1148541614467629206),(1637,9445818456959444689056),(1638,62127776063527),(1640,307043285955912527111399260236),(1641,999917878961823879),(1642,999917878961578119),(1643,69826371084375),(1644,30830486416546749686530052),(1646,38386900045993434027507756),(1647,483381),(1648,123709689569425),(1650,117107988676740),(1651,30829305680793252013326340),(1652,463924642588205063),(1653,7896107245602079424593),(1654,17531416839961858464342022),(1656,508967237542551600),(1657,139103053660364),(1658,16980353230),(1660,9445602264933595480209),(1661,60480052158502),(1662,495452587550908438),(1663,572013781216305199),(1664,999917878961954963),(1665,77379554481079565961142425),(1666,67103352950413652806238343),(1667,3542193746401240399948),(1668,631421661064923781390836826246),(1669,572024230469533775),(1670,55531042127945),(1671,572004986935435337),(1672,1783478785128718412),(1674,1148548761762848940),(1676,990909029500002437),(1677,391847256133115929),(1678,68725986992210),(1679,572025878663061566),(1680,963883583378350217),(1682,454892702644117512),(1683,391853303446970393),(1684,30830929165428868883472390),(1685,968375087236694169),(1686,463904850171043881),(1687,463901001410486280),(1688,7969822190145161552008),(1689,309519165997544756920166334510),(1690,65289853400915678338285701),(1691,3210048751038498021398),(1692,549493036447842323),(1693,14647264289761727758386),(1694,508966136890007593),(1695,6789122479188201242757),(1696,423386199232012307),(1697,65289927318509556509859976),(1698,65289927187904618030112904),(1699,84122639843460),(1700,7969682573058617966726),(1702,9445746397715535364256),(1703,572008833883758630),(1704,391851654649405465),(1706,70125630574459423940616337),(1707,31131795439656287464644612),(1708,3800484189480675614761),(1709,436884902143983641),(1710,161082346160172),(1711,68726725238869),(1712,7932955736791659626649),(1713,328789163828871193),(1714,38085295888475773427105836),(1715,1035941177416278183),(1716,279808000370424894123485380652),(1717,8523849836),(1718,4685981954812271992864),(1719,255045269358156281734655688708),(1720,2576175538225075449395465706487852),(1721,7969952812678377578646),(1722,1035941177416278159),(1723,17531453733450004876681220),(1724,563003286044237904),(1725,563005485268770889),(1726,549493033964593171),(1727,3959857188),(1728,572024229798355023),(1729,55531042054197),(1730,25993897608793307228454916),(1733,30225949715258441121996806),(1735,69826370871355),(1737,40134926082070),(1738,360328106927792153),(1739,68010268698602296885641361),(1740,283753167957860360),(1741,143617668984422448746939432964),(1742,62126769553449),(1744,68726725271643),(1745,15053106176229332729888),(1746,8389492795),(1747,855784546662424726),(1748,62129789599789),(1749,53330676531225),(1750,436895898468458528),(1751,106115288473652),(1752,3557138473),(1753,30829748429675369062522886),(1755,563017031214809165),(1756,52232104517700),(1758,1819524072808636460),(1760,1416234809803246058619917554695154723790725143),(1762,67627347927078),(1763,572019281996005414),(1765,65289853400911829846261893),(1766,11073413173),(1767,15053115172981817532478),(1768,490917101146767368),(1769,47831507476487),(1770,1148557008301703358),(1771,123616465476733266517180420),(1772,62128782958640),(1773,314474250221092894978391728190),(1775,508958989997170729),(1776,572025878461669447),(1778,1015860),(1779,434195),(1782,88859811120683203371794438),(1783,123709890969806),(1784,15101305038),(1789,450407797197316118),(1790,6778429481),(1791,436899746759057433),(1792,4630945797),(1793,92364815900697),(1794,2072676),(1796,572019281391763503),(1797,824258248752439446),(1799,68726725247027),(1801,1139543212245614785),(1802,8321933353)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2700077,get4 s2700077 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2700077 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19c1b1836104bd 0x97e047863d000e 0x309c35589a10e01 0x97c3d1888f01e6) (w 0x1b6416a850b118e 0x144428783f107be 0x29cc19c40f3811e 0xfc407986fa84bf)) (q (w 0x23c288850f0a16 0x142c3d48863115a 0x1452079c79f011e 0x1934153820d0036) (w 0xd0e2ea8604867b 0x1dfc5e2830b1bf5 0x1c04780f30a16 0x143c2858a4081e7))) (q (q (w 0x3cc456808f0a22 0x3ce033879b10c6 0x18f446586d50679 0x124444184130906) (w 0x19c238848108e2 0xc2e0798007011e 0x70c3f982f51069 0xe40868c4c867b)) (q (w 0x2bca25dc4710922 0x14ac273833d0c86 0x1c25d8846898f 0x335a25dc8ad01e6) (w 0x139c18b8ba91602 0xd8c1f88ddb0f8e 0x182a273c38d06c2 0xb9c19b82a7041a)))) (q (q (q (w 0x1f1c27380e7022e 0xee468783bb1bb6 0xe41f8808f06c6 0x3cc42384710922) (w 0x380430c42e7800e 0x11c46e080e70773 0xb9c3bf83bb8072 0x12442958007011e)) (q (w 0xb9e079884708e2 0x131a273c73d1301 0xd841c684e705a2 0xe1407183b706c6) (w 0x241a263c4710922 0xbd441c82e305c2 0x3362273c7a105a2 0x1fc41b58c9b18c6))) (q (q (w 0x1e1c07387f30eb6 0xe41c28007011e 0x145642384710922 0x175432282070dd9) (w 0x19943318dcf040a 0xb041868321064a 0x58419e851505a2 0x14ac1f8808f09ce)) (q (w 0x11c4248884701c6 0xf7c1158a5682c3 0x233c1c98dc712da 0x22b41f8808f0a2a) (w 0xcf607984710922 0x139e37186ff0639 0x211c17384c702c1 0x22b418580f3011e))))) (q (q (q (q (w 0x63415241618976 0xe4626800685cf 0x3cc2388491108e 0x54c29c8822898f) (w 0x197a28ac9b5183e 0x28041b44561925a 0xe141c687d109ae 0xd8423884911a1e)) (q (w 0x1e3a1b4c3f106c6 0x6462643bb8776 0x11c424880390776 0x102c28a4019908e) (w 0x34a43f988351066 0x55c043876c8777 0x1fd43e18351150a 0xd64244847b0f0e))) (q (q (w 0x11c42488039070a 0x54c6384351908e 0x16544da85b507fe 0xffe3cb87951882) (w 0xa4c4a089bd0639 0x32cc00d82a50c52 0xe4c643870507fe 0x38c26a8c1f0776)) (q (w 0x135c3d183510072 0x11c424883850f52 0xda41858019108e 0x11ec24484bd011e) (w 0x22b41f884bb02c2 0xb44033800701e6 0xfc403387a306a2 0x135c23d8489097a)))) (q (q (q (w 0x22b41b480190f52 0x3cc0b084bb000e 0x27ec345430b811e 0x93445d8355069a) (w 0x19943048153061a 0x34a420584130a72 0x17f419e82d113ca 0x643d484d70616)) (q (w 0xe407183f10caa 0xda442384710922 0x22b40b084bb000e 0x218c3cf808f01e6) (w 0x3ce22985fa8033 0x11c470184c70905 0x313424140198032 0x18b4686872482c3))) (q (q (w 0xacc15b86e10cb6 0xa44238848f071a 0xcf61f683c08617 0x3bc350870307be) (w 0x19c18584950d72 0x1c00c8471031e 0xc2e04785110a1e 0x1c6c316856b0735)) (q (w 0xae415b86df0cb6 0xace288848f0566 0xa941f8801b11d9 0xacc24a80ef0906) (w 0x19c28785110616 0x23c238818f0522 0x211a033c019000e 0x63c086806702c2)))))) (q (q (q (q (q (w 0x1e00c800708e2 0x64003806703d1 0x2652003c4710902 0x15e200cc2f101e2) (w 0x84c45e40679312 0x21a2047c2c303da 0x56c49540ef840e 0x5861f783c081e3)) (q (w 0x30420c7c5cd132d 0x5ac1a641e98b1a 0xbc649a894a8567 0xc2e06889370555) (w 0x2f21a8ca730685 0x1d40f44369826e 0x17440d9857083d3 0xfb62d28d328777))) (q (q (w 0xffe4d08d31001d 0xbe2229cccd19cd 0x5545f64247848e 0x660b780188977) (w 0x158a25ec5ef1925 0x97a263c5b706e6 0x9541a1425f862e 0x16d602981128a2b)) (q (w 0xec232cc5cb0af5 0x6c50e43b18bde 0x1aae4c3800e8cb7 0x182211bc23703a1) (w 0x136c43446b9849a 0x155c24146e589c6 0x1bee0aa88e08dd3 0x187a37fc4610a99)))) (q (q (q (w 0xb4400c470188ba 0x4bc6988a048033 0x9460b782508e4f 0x1cf60b3897f06ad) (w 0x19623adc3971961 0x18843314659870a 0x1f0e6ae818c8edb 0x2ea20fcc30f03f1)) (q (w 0x11841f347c780ae 0x2872423c4570fa3 0x25bc1a743b98772 0x215e16882870b7a) (w 0x216242fc4450789 0x18c493485982fe 0x19bc216867090c7 0x21e60ab8a7a885b))) (q (q (w 0x7d21e9c38307a5 0x17c45c1487b9132 0x222e11e85f690fb 0x15f2446c23d1619) (w 0xe842bd406780ce 0xc04191887c8743 0xa5430c487d93f6 0x228e09e84d29127)) (q (w 0xbe418485ed188d 0x19660d286588613 0x198c32f83111315 0x22ae2fb866e914f) (w 0x452456c71f1b79 0xa4c43448b180a2 0x22ae21688aa9177 0xbe410285c50ca5))))) (q (q (q (q (w 0x23b62e78d6891c3 0x13fc22f8097080d 0xa822e0c5c106e6 0x134409f42a182f6) (w 0x240602a81e091f7 0x1292495c4ad12e9 0x12ac5c049358a46 0x255e1668c1e92ab)) (q (w 0x5ca263c58f098d 0x12ac6a141738cfa 0x229634188a492bb 0xa720d6c2d70359) (w 0x19dc184429d82de 0x25ce16589b28613 0x215a399c2cd0e65 0x6cc64e48578d0a))) (q (q (w 0x6ee1c781ba92eb 0x362a1e7c3cf1189 0x5c40494981806a 0xf3e0b383ce8127) (w 0x45a4c4c37f0ac5 0x26ce0aa89ab80c2 0xa922f2c9210bc9 0x1dc094492182fe)) (q (w 0x353c32c866493b7 0x15f24f2c50b11ea 0xa9247ac8f5070a 0x6243a649fd852a) (w 0x10b2116c22d054e 0x17a430e442d864e 0x281600387a49407 0x38c1624a0f8c62)))) (q (q (q (w 0x290631887a49473 0x37b2528c24f1615 0x3740a84a5782fe 0x18d43d54a778122) (w 0x834104860a94f7 0x8e611c82049503 0x215e14388570c3d 0x15ea542c2611b79)) (q (w 0x197c18685cb0d26 0x142c47a8623109a 0x23d60ac8d6c8d27 0x2a1619d8a850681) (w 0x6246488365115d 0x2a461fb8380915f 0x45c3d180610ed1 0x2a8e35f81369533))) (q (q (w 0x221a558c5cb0b01 0xa9a443c497134e 0x21344f2486f90de 0x5b45e749a78a16) (w 0x2af634a8c3893cb 0x2c22458c0eb1161 0x2b6e1a0833b0622 0x22da578c13b07cd)) (q (w 0x11dc2494af38612 0x350257bc50f0927 0x69c47b4b0b88f2 0x1bb45804b0d8636) (w 0x5e00b818c9603 0x1eaa5c1c2911929 0xb5c1a74b9d990a 0xc8c63542d7850e))))))) (q (q (q (q (q (q (w 0x18ac41f4ba38602 0x7fc100832e9777 0x2f3e030885e978b 0x1eaa5e8c51b1525) (w 0x20b25efc79b0302 0xc3435e4c079bfa 0x1af60768d5112ce 0x12f24b3c5fb0c35)) (q (w 0x140c24b44bd8a42 0x171a35ec0ed0d7a 0x934537421d843a 0x30460d78dc694df) (w 0xd0419d826103f1 0x36606c879c83f3 0x297a130c05b1751 0x8cc2f04c1982b2))) (q (q (w 0x188c42685e18cbe 0x2dbe5b783d0909b 0x335a60dcb850f45 0x235c0964c1f8b9a) (w 0x5943b54c2781a6 0x22ee45d82a29863 0x2d7231cc6390f39 0x32844dc86f9045e)) (q (w 0xf0400a836e96bb 0x1c346884c33878a 0xe3435e470d9866 0x21ec19082c28d7b) (w 0x30e61c6891e90f7 0x282a3e7cc070f9d 0x18a44de4c079aae 0x291e52389c69897)))) (q (q (q (w 0x125a593c05d164d 0x32aa626c0eb072e 0x325c6b74c5588f2 0x5b46cb4c59871a) (w 0x6660cc879c98c7 0xb0a633c3170671 0x2ce2634c1c3059a 0x40c63e4b3982b6)) (q (w 0x147c256849c98d7 0x31c633f887498df 0xb0263ec16d0a91 0x1fc6e54c8d9ace) (w 0x326626f864e992b 0x256264dc4a70939 0x38c089495982b6 0x2fa2655c4a5193b))) (q (q (w 0x2d140074be98d12 0x239647284809963 0xf8422e85fb0421 0x69c6cd421183fe) (w 0x32ce2cf864c834f 0x124265bc3f30b5d 0x32e65ad840d0c4e 0x2d1a65dc5a10c09)) (q (w 0x5040164cbd8cf2 0xf2c007821f0436 0x12745f585c70792 0x3040a186530c5e) (w 0x13ac0b48546805b 0xf2600387a68283 0xf245fb802d0941 0x150c233854707c6))))) (q (q (q (q (w 0x2fac1d9402d89d6 0x1e344d587fc999f 0x2c3c1024cd78ee6 0x12745f581090766) (w 0x194c2de86130942 0xf945fb813d0286 0x13ac09d85430a8e 0x50c0038cd68287)) (q (w 0x504016854702a6 0x506275854308d6 0xb40a0816d08dd 0x151c2a183e307ca) (w 0xf12016ca4109d6 0x2aa0a0c115167a 0xa446c24143813e 0x45c151803100ba))) (q (q (w 0xc408b46138222 0x1f245d987cc961f 0x18ac14a83b88f93 0x1f360aa87688773) (w 0x1341644bb38f42 0x16f4180865299af 0x16f44b783528603 0x240a14cd995de)) (q (w 0x287c070801f064a 0x25f410e85c7012a 0x4f43178cd908de 0xf9409d830317b2) (w 0x12bc5fb863307c6 0x152401684ad094e 0x5bc28c84eb0d0e 0x127200fca0f0f4e)))) (q (q (q (w 0x25dc00740e1873e 0x50e1b08ab8827b 0x290210ecdc50cc1 0x12b4070446f8792) (w 0x172c4e640e18a3a 0x340465845c7870a 0x12b4228839f169a 0x360c3df44518a3a)) (q (w 0x275a3dac7b50f76 0x1f3c22c877513f2 0x1a1c28e820f0a92 0x15dc4f3882a841f) (w 0xd4c24c824d185e 0x1f3c2ce896f0a92 0x22dc2e283fb13a2 0x20c4400820f07ce))) (q (q (w 0x167c181816f003e 0x13ec31987b517b2 0x290417a846f12f6 0x37f43e4420f8d0e) (w 0x18cc52087b5041e 0x18bc5ec859f05ea 0x12b428e8b6c841f 0x1a1c0b7899b07ce)) (q (w 0x11bc10784ad003e 0xc0c4e883e6803f 0x151c28c86870842 0x13ec3438175095e) (w 0xf9c28e8be0841f 0xfee4e983e685eb 0x126628685d30cc9 0x17162f783ab0aed)))))) (q (q (q (q (q (w 0x2ee4343ca710dcd 0x1eee28f8dd48f6b 0x44408b8031155d 0x5dc05847bf96c2) (w 0x1e8c04287688f93 0x13422747cf8262 0x13641ef45838b06 0xc400a8a1492fb)) (q (w 0x44408b84850902 0xcc01a85729337 0x30a4e6cacd022a 0x1c3ec49d1820a) (w 0x1c3f649d38fb6 0x1bb43ab85b293f3 0x11dc287883e8b67 0x18946598562943f))) (q (q (w 0x2abe15382a302f2 0x1c5b0c6311019 0x1c5c17286e296db 0x2f661cc8a1505cb) (w 0x1d6415c82970dc5 0x1c5ec85e31552 0xd405c8a9697b3 0x26f469782bb056a)) (q (w 0x152a05cc1af12ea 0x13d42a24975895e 0x11dc2628490952f 0xcf61f8833c97c3) (w 0x18062d086011865 0x324a436c86d0a25 0x99465d4bf78a3e 0x121c26a8650985f)))) (q (q (q (w 0x25545c584a29867 0x30ca5c5c4ab0206 0xf02619c3590ab2 0x2fba659cb5b0712) (w 0x10444344bef89f2 0x4ac63682de9977 0x336623a848098db 0xeca66dc3b30949)) (q (w 0x13cc4cc4ce3883e 0x1a0428f89749333 0x2a1e543826a92eb 0x212a677c31915c1) (w 0x15ba425c35b0b4a 0x24ca5a9c57116a6 0x256c6484cf789be 0x13d4243495b8312))) (q (q (w 0x344e28f89c29a1f 0x151a68bc1090941 0x2fea691c51909d2 0x246631e83151232) (w 0x345c21483270ce5 0x345e340851f0766 0x212a019c0330225 0x18f44a5484b89c6)) (q (w 0x1c8c38c8b529297 0x15dc0e1859c9a53 0x12d46874d318b02 0x34ce28e8bea9a1f) (w 0x21c26a0c51917d5 0x188c24a487182ea 0xb633c802c892b 0x350e6ec85d31105))))) (q (q (q (q (w 0x27026a5c6231235 0x27fe16589ff0092 0x2d42385c0ff0e15 0x11fa5a8c54f137a) (w 0x14c62c447f90ee 0x138429d487780ba 0x2aa6a7c43b18b3 0x5ac212c0b3084a)) (q (w 0x9ce139897e9aa3 0x268a6a9c26503b9 0xdc08a4d5d8c4a 0xeac4b84d6980a6) (w 0x35b643383e692e3 0x15cc435822f1ac9 0x13cc37f4d658a9e 0x1bfc69183e68dff))) (q (q (w 0x82c1a04d23933a 0x251602989449adf 0x5226c2c30d10c1 0x4fa6c3c0bf0182) (w 0xbac0a84d89899e 0xfac1b742eb8296 0x31761698c5c9b17 0x343a6c6c5190941)) (q (w 0x8241534d0f81a6 0x365e33e8ab69b23 0x366e26f8afd0a75 0x2f4a380c5bf0e01) (w 0x4a25e9c3e309f2 0x92404f4d9f819e 0xa3e147866e8493 0x25b26dac5d30dc9)))) (q (q (q (w 0x1c6437c8b310c86 0x2acc6944dbb8e2e 0x14bc19f4ab39432 0x98c0f04d298cca) (w 0x348e2538d229b7f 0x17ee30a82750bf5 0x168c4f382091559 0x2c5e1d78b168b47)) (q (w 0x222e337888b069d 0x69a6e0c97f06a5 0x283439e4dc3852e 0x352c325473d82ce) (w 0x17ee2fd861e941b 0x26fa12ec25d0c15 0x2f62139c99504e6 0x11745bf40b98172))) (q (q (w 0x26fe6678b5e932b 0x1a5a124c42f0491 0xe02217c05d00a6 0x12ac24e43818c6a) (w 0x2f6620f885096ff 0x121a6a5c3150cc1 0x2aa45ab43818702 0x1614121857c96af)) (q (w 0x17d62fa85f9074a 0x2aca65ec51f1979 0xf846114ab3947e 0xdd404d84069847) (w 0xdd61458cf88137 0x101e2f58525151d 0xf022f0c5e10cc5 0x1434219865f0826)))))))) (q (q (q (q (q (q (q (w 0xf1c01a839c951f 0x10cc29a4cf98782 0x128a6e4c50d1b8f 0x4141634dcf875e) (w 0x8e06b80229bab 0x35e0b8828b0165 0x1982145c0dd19c9 0x29d419f4ddb937a)) (q (w 0x55c5f6433f9b7a 0x2b1633f8ac497db 0x1c8a6dec16d0a89 0x2a845744ddd885e) (w 0x33c5e9437986f2 0x32e25e9c1690016 0x84c11c4cb98816 0xf345bd423985d2))) (q (q (w 0xa821e6cbe30946 0x45a5bdc9170c4a 0x189c20c4de3913a 0x301220cc4970922) (w 0x37540074c05875e 0x276607f89d89bd3 0x29a26f5c3c90f49 0x1d5c65b4a6989be)) (q (w 0x72c1d68bdc996f 0x23f61b088fc875b 0x20ee23984db1075 0x17fc20b84c511d1) (w 0xce433186610452 0x219431e864d07ea 0x325625b8c9497bb 0xdc41ecc45d07b1)))) (q (q (q (w 0x89c1f788689bdb 0x29c41a0833b0ca2 0xfd44734df39772 0x18f4432864d036e) (w 0x105c31e864f098a 0x21aa0dbc891108a 0x31f2473c9f1183a 0x5b45e64c1d88d6)) (q (w 0x18844dd8674979b 0x240c1af81609377 0x262c375833d0d3a 0x15a420041618bb6) (w 0x143c0b0848d052e 0xe344228a35148e 0x11dc0b0435f836a 0xc6432e8b0b107e))) (q (q (w 0x5861c681b506be 0x103c2d783650781 0x317a0dac71f083a 0xcf619e890307de) (w 0x6d4207825b0d2d 0x124423b847910d2 0x33743ab8883092e 0x6d637586ed0dce)) (q (w 0x96e42282331105 0xb21afc67b0859 0x804049402d8a36 0xd9627d89e48127) (w 0x2652200c17512e9 0x7c3d8441d8b1e 0x11e627f88e0885b 0x11fa246c0ff18b9))))) (q (q (q (q (w 0x1a1442b447f86c2 0x15a62588c6c892f 0xed242bc06510ed 0x33445043b59a2e) (w 0x2b411d809e90ef 0xb6c3ce423b8166 0x238633e8bd085b7 0xb0a4bac4ed17d1)) (q (w 0x27b46cb4995917a 0x1c3e387862c93cb 0x291e6b5820d1109 0x2c2e31f84c50c9d) (w 0x36b25e8c51f0939 0x28cc3504be98876 0x28ce08b805d00a6 0x3176006810519b5))) (q (q (w 0x236005800d0119 0x21fa4fcc9f90fd5 0x147c5f5487f8b0a 0x9de235827698bf) (w 0x3782636c4c910d9 0x10344414c7d8822 0x8cc2ba4d17881e 0x362c1e14d978456)) (q (w 0x333c24e4d8b878a 0x367e03f8d9e999f 0x214a6d6c4f51795 0x2fbc5454853835e) (w 0xa3e193828e9bc3 0x3a517cdb1145d 0x19fc55b4df5972e 0x24ac6228b44956f)))) (q (q (q (w 0x2a7c1c28b4a9bef 0x35406386aa953f 0x11cc23a87029697 0x305a6fcc4850902) (w 0x3a60bc1010962 0x32fc0074dfb8042 0x3f44f14e03982e 0x138c53e4e07895e)) (q (w 0x189c48d4e0d89b6 0x21ea708c35d09c6 0x98408b487b8386 0x289462c42618222) (w 0x368c284850507be 0x368e069813098b3 0x87e10f84050b91 0x96a202c5ab1ad5))) (q (q (w 0x305c1ff4e178a16 0x19f465343ff8962 0x38661df81e0994f 0x298a70dc8d30941) (w 0xe1c56c4e1d82b2 0xe9c0428d4895b3 0x140224fc49f010b 0x32da6a4c3e107ca)) (q (w 0x16bc6af4cb78dda 0x313a70fc75707be 0x127a627c3ab0a3a 0x33c4ed449f8962) (w 0x37ce6f9853a93b7 0x138429a83ef0c95 0x388e04b80ae9c43 0x1a041288273051d)))))) (q (q (q (q (q (w 0xae459e857284a3 0x2892147c62b0c4e 0x14ec64186ed0992 0x9720afc15f0a6e) (w 0x141c1f6425d8b4e 0x320e2848534967b 0x2a7a49dcb3b1275 0xf1a54fc315035e)) (q (w 0x3a42da4e2580ba 0x36f627a8dbc8b6b 0x2d1a713c5a50c99 0x12b46f04e2987ca) (w 0x18241058a869bc3 0x10ac6ba4a878c06 0x1e7416c89929aeb 0x119c2c489e485b3))) (q (q (w 0x18de31b879c93cb 0x1ec2492c3f11249 0x34cc1f34e2b8c62 0x9fc1a94d339a82) (w 0x110c6634e2d85f6 0x2d3403d800e998f 0x11a4256897707a2 0xde41ea407b874a)) (q (w 0xf466e7800e86f3 0x1d0a0c7c18f12d9 0x4046e747438b42 0x370e14c8dc2969b) (w 0x2c02717c5231c51 0x3cc30b4e319316 0x216444240f38c3e 0x2e0c18c80e501d2)))) (q (q (q (w 0x8d2072c1af11ee 0x1c40840e9949e 0x4ec44442358c62 0xfcc5aa413b8a46) (w 0x2d52527c55907e7 0x24cc242801b0ab2 0xe945b74b55910a 0x12825b7c4b118f2)) (q (w 0x13cc4504e338a46 0x2dc65b88e029143 0x2f6a3dfcb2d0f7d 0x263a596c0c701fa) (w 0x30944d7800f18f2 0x263e08184b1182e 0x34e25edc2cb0f39 0x147c58d4c17852a))) (q (q (w 0x34e620185c8984b 0x2d162c483a51689 0x267c4ce8def0a99 0x1e62701c68902de) (w 0x12b470147998226 0xa043804e0388ce 0x38d62598dac8e03 0x207c71bc0071029)) (q (w 0x380c71a8dea903f 0x163c5d84e038f5e 0x27564ea879c9c73 0x1ebc71dccaf1bd5) (w 0x25dc6c68a8a9c7b 0x35b271fc4ad020a 0x350625681071a82 0x38f46a08e3f001d))))) (q (q (q (q (w 0x12b458c4d419c06 0x2bbc2df89669adb 0xf84190896f064a 0x1074657863a92cf) (w 0x296c164801f175e 0x119c25689e312ce 0x35b400781050d12 0x259c16282d10aca)) (q (w 0x35b4007810513c6 0x12b423386890aca 0x663448018883b 0x9043e48c5b0eed) (w 0xb240d281cf175e 0x6044f183cd12ce 0x20ac6b687c10f26 0x119c344858f0b12))) (q (q (w 0xb2c3ce82d3095a 0x32b200cc019053a 0xf8423385fb0806 0x643808c25095a) (w 0x2a8425688810d12 0x12cc4504019883a 0x350400c8e3a879b 0x663d187af1c06)) (q (w 0x1214492847315fd 0x5246c481508807 0x21a22fdc2ff083b 0xb4420d47c19b4a) (w 0x1f2610682a68837 0x1cbc2d748a19ad6 0x2192397c3ef089a 0x259e3d8879d15be)))) (q (q (q (w 0x1ea24f1c4d510c9 0x2eba4b3c01912ce 0x27041a782d713da 0x1ecc193867f13fe) (w 0xb2c3d7896705fa 0xb2e3ce86330f3a 0x18bc3d28bdf0d31 0x194c31882cb09aa)) (q (w 0x1ebc342896f0b7a 0x70c1e5857c85af 0x165424b80f310f6 0x2bbc2de82d705a2) (w 0x1ebc34287a312de 0xc944fd83250642 0xb5e5b6881681e7 0xb2c3cd8dfd0f55))) (q (q (w 0x1ebc34280f30836 0x35c2079c3030c5e 0x108c236432189c2 0xf2e2d08a0c864b) (w 0x120a20dcb2f1509 0x1f7c49186a31246 0xc961fe832488db 0xa8a1fec4630a99)) (q (w 0x5bc12842b18562 0x1fac1a587e884a3 0xcb44db44838fe2 0xf4655083d0892f) (w 0x23ca319cadd0f39 0x24dc0a846a38b42 0x23ce6b48abc90f7 0x6d64a383870369))))))) (q (q (q (q (q (q (w 0x124a1c3caa11101 0x168417844938a0a 0x1f0648b87c085e3 0x220660080e30949) (w 0x259e15b8dc30575 0x37d24dbcdf10a8d 0x34417e8cbf138a 0x1a8a4f6c16711a2)) (q (w 0x27ee2d08ad71866 0x21724e4c9c913c1 0x5b41fe49e189fe 0xff44cf82f487fb) (w 0x137c48642f582da 0x2836321886c93ff 0x35e252dccc50ef1 0x174c1f64ad78a0a))) (q (q (w 0x2b7e231854895bb 0xff42a384210d59 0x12741378cce87fb 0x10861ac8aae84df) (w 0xa8a577c1690a95 0x6bc6a94bdf9aba 0x316e17e879c9867 0x2d1e526851f168d)) (q (w 0x1662656c23d0039 0xeac487861b0b72 0x34c46d4599883e 0x13f42548876921f) (w 0xbf4427879c90ef 0x32be12480aa85fb 0x15fa662c05d0225 0x1444683457f8b12)))) (q (q (q (w 0x189c37482a4999f 0x29d430446e98c52 0x10c6714a758baa 0x35d404a894f0156) (w 0x354e31e8c989a83 0x19ba6aec641182d 0x37725fac5ed17ea 0x3443ce4d69992e)) (q (w 0xf9429189be81a3 0x89c43788ba87cb 0x14da45dc33b0682 0x37c43d49bf89b2) (w 0x1754539860881bf 0xda614a836890f7 0x1a9a180c6850601 0x8344f346a79546))) (q (q (w 0x1934104855493cf 0xf1a2aacd6f0682 0x1002551c925087a 0xc143ce4d6d97b2) (w 0x6460c8879c860b 0x1e720cdc19b0f39 0xaac3ce42fb85f6 0x210e421879c8557)) (q (w 0x1e7206dc0db0f39 0x3543ce40c7818e 0x18ee14f863a81ab 0x1e72154c2a90f39) (w 0xb343ce4197832e 0xb3e167879c859b 0x1e7217bc2f70f39 0xa7c16f419d833a))))) (q (q (q (q (w 0x67e14f819e85bf 0x1e720d1c29f0345 0x23443ce4307860e 0x24de49b879c91a3) (w 0x1e724e2c9c50f39 0x2d043ce4ac7958e 0x284e509879c9683 0x1e724c9c9930f39)) (q (w 0x2f0c3ce4bb5976a 0x30ae615879c9787 0x1e72101c29f0405 0x32fc3ce4c0f981e) (w 0x2e1e5c3879c997f 0x1e724efc9df0f39 0x2aac3ce4d6f9b4e 0x35c6705879c9557))) (q (q (w 0x1e724b9c9730f39 0x6b43ce495792ae 0x1ca6394879c835b 0x1e72399c7330f39) (w 0x32c3ce430b8616 0x31a6634879c8197 0x15a22d6c5ad0f39 0xa7c1754569853e)) (q (w 0xbae385879c853f 0x1e72385cb4b0f39 0x38b43ce4b4b96e2 0x2cb6596879c96e3) (w 0x1e724f6c9ed0f39 0x37c3ce496992d2 0xdac4668c9081bf 0x54009893c86d7)))) (q (q (q (w 0x324625783e48f3b 0x1f026bcc26703c5 0x16846858d5f06a2 0x21b23e0caa50c7a) (w 0x18f43308845082e 0x370e51081129b4f 0x158a32dc65b054d 0x18241e281a50b8e)) (q (w 0x7841ac81790b3e 0x26c46bc89d7088e 0xedc2fe826700c6 0x26941e2406383a6) (w 0x23ec71445c783c2 0x2c346bb49a5827e 0x21626bbc2910572 0xfdc2b148598632))) (q (q (w 0x35da1fbc5b70c3e 0x5fc0bd88f70632 0x19e42568b468b6f 0x21a41b382f08c3f) (w 0xbc62d08d5f0dca 0x2e921b3c73318d1 0x35bc16188430182 0x38a2421c733059a)) (q (w 0x152c5de8c451256 0x2ffc5b74b478a3e 0x13b45e64b6f874a 0x12a45264ba58a36) (w 0x2ffe5e58ce4949b 0x12b458c8dad001d 0x339443b8e3e99cb 0x2d265a484a290ef)))))) (q (q (q (q (q (w 0x2ffc1e64ce5874e 0x12b422d837119ca 0x363454584a288b7 0x12b4699810919cb) (w 0x12b443383fa9aef 0x3240078101074e 0x35da1fdc45b1a32 0x116c43b83fb019a)) (q (w 0x34cc3a5848687f7 0xfee256845b07f6 0x146425080c109a5 0x116c07083fb07ce) (w 0x2a2a070c4f5095a 0x292a1fdc4eb09ee 0xaaa22dc2b50c52 0x19d2269c0d505b6))) (q (q (w 0x19b21a4c66d0692 0x135463144eb8a46 0x1e7c00f87a089ef 0xc5c18d87b10f52) (w 0x24cc5188b5490ef 0xae45ab88969463 0x116a44bc62b08ea 0x8042fd445b835e)) (q (w 0x292e0bd8dd08bf7 0x147c20083f910e1 0x112461e853a8803 0x4a2438c7a10f52) (w 0x2d5603984b10202 0x1934699c3f50b5d 0x2b444344d778c9e 0x19fc13a834e95a3)))) (q (q (q (w 0x2cf643d8b3c9af3 0x8e633782390c2d 0x8ce117823311ed 0x4c230bcceb0a75) (w 0x6046994ceb81a2 0x34ce0fd8d7f1b4a 0x335a6d6ca151a19 0x25942484cd78096)) (q (w 0x259628485cf0726 0x2f5a6e8cbab0319 0x11941f34bd78cfa 0x82c56a8ad088cb) (w 0x97c1a084e109b2 0x18f4432864d02b2 0x2b4611986608417 0x33b22a1cc450a85))) (q (q (w 0x1b94582403b8076 0x108450e4b0590d2 0x377618b8e088843 0x37d66b585a71609) (w 0x380e04880db02a1 0x2a22104c2091109 0x180a704c51f095a 0x10d43014e0b8886)) (q (w 0x38ee2578b809c5b 0x173443d8ccd1b89 0x188438b8b529c7b 0x2b8657086610dc6) (w 0x89653982251b89 0x37e271fc19d1635 0x176c4484e41805e 0x391608284a49c87))))) (q (q (q (q (w 0x634239835b1755 0x1a6424084850036 0x23dc01b88609757 0x39261ad84849c8f) (w 0x266e24283eb1335 0x137c32886af1885 0x22dc5fa82f88d5f 0xbe61f3845d0b76)) (q (w 0x2aca22ec5e316a5 0x342c17845e38b9a 0x18f448b8da50a2a 0x91c3294ab38b42) (w 0x13ec33c8bf70f76 0x2fd66dc8dc6848f 0x4009839d16f1 0x1be436c87170316))) (q (q (w 0x189c5d6847307be 0xf1c2058b788317 0x19e40168542873b 0x36b2016c4ad0a3e) (w 0x1ba40c484851586 0x213c38a440b86c2 0xa6c0cb82aa8a87 0x2214659840a9587)) (q (w 0xa442a78b5706c2 0x2b4618d8ad08817 0x2b6e54a869d15b5 0x36dc6c7831719b9) (w 0x245c2e68bf11396 0x144420a4b798c7a 0x318a20acd170bb2 0xc545ee4bad895a)))) (q (q (q (w 0x2cfe59f87d89b5b 0x1ec46dcc4df0f49 0xb7616e88c09b8f 0xec62bc83b10af9) (w 0x1dc63b880070ee5 0x1dce2a1801f0fb5 0x1e6a460c1011ae5 0x316c4e241f783ee)) (q (w 0x5d42578131138b 0x1e9c6d780d50f52 0x5d465f800e9ae7 0x35cc3d484af1b5e) (w 0x6643cd4d738f4e 0x1a2413a83568333 0x392e69787ac84eb 0x12bc726c0d1172d))) (q (q (w 0x36bc6b987a902ea 0x36bc7264d738f4e 0x3c03b877c9c9b 0x14dc29a8865014a) (w 0x32fc72686391b72 0x271400740a59b5e 0x32fc052850319aa 0x18dc41840a59b5e)) (q (w 0x1df640a88091af6 0x12ac3be8db910c9 0x336a052c167014a 0x6942bc8d49001a) (w 0x77c2ce8aed0bf6 0x12ac090819d0432 0xc8c334866702f2 0xb641a682ab13da))))))))) (q (q (q (q (q (q (q (q (w 0x59c0688c5b0e7a 0x191c2958daf014a 0x296126879b009e 0x2942588daf13d9) (w 0x1e92052cd730f4e 0x316c2d64121960a 0x78c0bc819d81a2 0x296052804f0f36)) (q (w 0x234210ccc79001d 0x29605287a70962 0x1e9216cc1010b61 0x18dc3d545ad8c72) (w 0x17ee3d18d7b0b63 0x24fc52d477d8b5a 0x1f5c22187e291a3 0x23440b881270206))) (q (q (w 0x35cc052877c82e3 0xb6409340a59bca 0xd3444c81e505de 0x67456181910646) (w 0x36bc0688c5b02ce 0x65c4448b4283cb 0x2242ca82dd0c6e 0xb666d78b2d0962)) (q (w 0x79605281e50f4d 0x1e8c3d2847f0f55 0xb6431b819d02f2 0x2963d380a50c72) (w 0x18e405287151b8d 0x2f0c60740a59ae6 0x1a2c0688c5b02ce 0x1c5426a852b1b5e)))) (q (q (q (w 0x29438a87b11986 0x277a052cd7303ca 0x2d9433a419d8206 0x18e450280a483cb) (w 0x2e5c6fd8130814b 0xb7631c8a0485b3 0x6b634081ad12e5 0x340a038c0710f35)) (q (w 0x1f7a177c4f908c2 0x16e430d434d8c6a 0x2574460800e8efb 0x7ce0f9879a9133) (w 0x15e41c281a51a6d 0x15de2f380ed0aee 0x19be33787b712bd 0xf9a3dbc2d31ac1))) (q (q (w 0x40c55548b39166 0xc4412c86ec9183 0x24fe528833b0682 0x2c024b9c4af1ad9) (w 0x21dc2e149c5882e 0xb0c0de893693db 0x138c6d34a5b859a 0x1ec4003886509b6)) (q (w 0x12c43e74ac38f66 0x1c6bd87a70f46 0x18e431b87a50f56 0x1c543d880d1059e) (w 0x1f3e0a9815b187e 0x19d2576c4631c45 0x116423185f70e8e 0x2544fb80ad0506))))) (q (q (q (q (w 0xf9a231c0450082 0x17de5eb846b11f2 0xc1404a8d870839 0xafc52d441d8402) (w 0x1f42698127011e 0xb3c0a980d5032e 0x35bc0638732811f 0xbac047800f01f6)) (q (w 0x12d46f5408f8efe 0x73c026899118ae 0x13616789df1ae2 0x223c4e384710f49) (w 0x36fa063c7a9096a 0x2e1c0988769009e 0x22f416181a5018e 0x3ec3d3800f0336))) (q (q (w 0x344071810301fe 0xb3c3d487ad009a 0x1f3c3bf808f0f36 0x13c4ee404d82a6) (w 0x9944b181e10f46 0x23e339867d0f5e 0x146c2908aed07cd 0xcb41208243011e)) (q (w 0x1e6c0d281cf175e 0x13e406f87a4811f 0x14843d383e7000e 0xcb40a9851f0a36) (w 0x31e3e688bd012a 0x291207fcbb502a1 0xc140568bb5011a 0x10ac664408d812a)))) (q (q (q (w 0x1c3d38867011a 0x13d41f387a508b2 0x25407f84ed09f2 0xb2445e832b060a) (w 0x1f340868153011e 0x158c3d5408d809a 0xdfc3d7859b0796 0x22d410a82830f46)) (q (w 0x2740a380af00de 0xf9c3d2814908b2 0x13b427c84f51b12 0x2400684d51736) (w 0x2b2037c095060a 0x24d42a08043008e 0x38a400387a717d6 0x1e9447d813f179a))) (q (q (w 0x25403780df029e 0x22f4195832d060a 0xa340584047801a 0x24d433885410bee) (w 0x1c3d3851f19a6 0x71c31c87a508c6 0xb2466b8041008a 0xcd43e6808d008e)) (q (w 0x32a020c04d02a6 0x27bc39981c10336 0x1041668d6f058e 0x10602681590f52) (w 0x32b2023c2dd0f4d 0xf9433a85410492 0x217449b82f7134a 0x380c5d68bcd0296)))))) (q (q (q (q (q (w 0x1be04880db0a3e 0x23628f85f31a29 0x210c124828d0039 0x23449b81490cea) (w 0x13b46f88ce117ae 0x24420e88bd00de 0x414083800f01b6 0x1ea43e680470a3e)) (q (w 0x54c02681590082 0x2ac4617401d866a 0x1e9c3d78a0f0f62 0x1e6c00e86370f56) (w 0x106085804b0092 0x81429e853f17c9 0xb640128a130292 0x3c18589370336))) (q (q (w 0xb3c4ec80d1092e 0x7431b81530082 0x2d9c1008c46804b 0xc2c49b81a10292) (w 0x18dc16780d1092e 0x12402585808083 0x238433e80410216 0x740a980250bce)) (q (w 0x19ac33389b6804b 0x7a469884bf075a 0x2ed406881910d56 0x1ccc45e863901b6) (w 0x941668c691412 0x9600e863702a6 0x22f449b88490555 0x19d2020c2bd065a)))) (q (q (q (w 0x5346f885ef0a42 0x30b45d9877e809b 0x19d428d852107ce 0x10402689370be2) (w 0x9405f80fb0182 0x9600e8153066a 0x380c6f885ef0ce9 0x24dc2f886748083)) (q (w 0x36c20e88bd0082 0x41c3bf800f0f9a 0x94081851f020a 0x1ea2012c01d02a6) (w 0x1360818041987e 0x3622037c0250081 0x149c0a48ae70656 0xc2c5098d490342))) (q (q (w 0x125c1b389370c72 0xb3c07d871501a2 0x18dc0a9833500de 0x96012804d003a) (w 0x23f43d38e090f45 0x135427a87a5000e 0x380c09c800e809b 0x5340a88095040a)) (q (w 0x1c543d885a1009a 0x72c0e48bb5126e 0x1363d786370f56 0xe0c3d3807b0f45) (w 0x1e94005800711fa 0x13e427a8d890b42 0x5240a887b109aa 0xaa431b87ab0e2a))))) (q (q (q (q (w 0x22f40638937012a 0xb1c164832b065a 0x943e687af009a 0xf9a026c01d02a6) (w 0x332c1418cc90b32 0x179c28f8c251596 0x134023867d11c2 0x7401289570f9a)) (q (w 0x136020877f02a6 0x253c037cc3d0f51 0x133c4b0850107f2 0x1ca445a88491a92) (w 0x1c5406886390616 0x35c44ef895702a6 0x2aac10082cf058a 0x1ee00e8025009a))) (q (q (w 0x4ac29f8c8b1be1 0xb3c4ab80d10e52 0x94026807b1556 0x37aa012c153003a) (w 0x54c09584b5095e 0x11a026c0d1059e 0x13602680478206 0x49c01089df0615)) (q (w 0x11c167815301aa 0xb144a9800e80f7 0xb3c093806b13be 0x940a980d100de) (w 0x1ec023804d066a 0xc3450d8844808f 0x1ecc0838987058a 0x14ac1868ac2809b)))) (q (q (q (w 0x1ae0128de50c8e 0x90413b8ab30f5d 0x278c701407b8f56 0x18dc048807b126e) (w 0xb141618105001e 0x1c3d3804d00d6 0x1dfc6f287cd02a6 0x13601287b3008e)) (q (w 0x16b2035c50f199d 0x2f84683404d809a 0x35ac1c683f5082a 0x134020407b90ca) (w 0x249455c404d808e 0x11c3bf408d8b52 0x2c7c5d687a2811f 0x1e9c4228da70a06))) (q (q (w 0x4f204ecaa5000e 0x26c2bf81cb074a 0x229c1f385cb0f5a 0x2eb428185190cbe) (w 0x345c52987a3095a 0x76c582859f0812 0x27418b83111ad6 0x1c3d387cd08d6)) (q (w 0x278c552863d15a6 0x27626485128137 0xb343cd809b0b61 0x13401287b3187e) (w 0x23c02380410f5e 0x2acc2d840478b5a 0x1ecc02386390f4a 0x22dc1f34025804a))))))) (q (q (q (q (q (q (w 0xd9434185190a3a 0x960128de4808f 0x274a026c0e10f49 0x2aa4089408f8c62) (w 0x1c8c6fc842f0137 0x13245c7847506b6 0x2b66548481090a 0x2fe00381590c25)) (q (w 0x2782060cdff0f09 0x391c6fc40c787c6 0x12144d98e0c8197 0x42e33e8bf281bf) (w 0x1e6a098cb0b137d 0x5944ed413d8b2a 0x51e0b28ba0827f 0x2a220a6c4b31331))) (q (q (w 0x12b45a3419b8a4a 0x71e25784008343 0x9ca0e4c3291af1 0xb3c38541cb82d6) (w 0x8562588b4a83d3 0x2dba120c67d1849 0x12c404242498962 0x9ce0b683fc810b)) (q (w 0x2b72112c2290449 0x137c70642298baa 0x97e31e825e84ef 0x105211cc6770471) (w 0x169430042838726 0xaa62a789cc851b 0x1e6a13cc2790f35 0x9f43cd427b84f6)))) (q (q (q (w 0x64e0c9879a84fb 0x1e6a0c8c1910f35 0xa1c3cd4285850a 0xaf62c8879a850f) (w 0x1e6a15fc5870f35 0x162c3cd42d98b26 0xbae2c6879a85bb 0x1e6a168c2d10f35)) (q (w 0xa243cd429b8536 0x9c6138879a8513 0x1e6a0f5c1eb0f35 0x21c3cd40838106) (w 0x226044879a810f 0x1e6a03ec07d0f35 0x1b43cd407980f2 0x1d603a879a80db))) (q (q (w 0x1e6a0cbc1970f35 0xb343cd42d585aa 0x6f60de879a859b 0x1e6a0dfc1bf0f35) (w 0x70c3cd41c5838a 0x6560ca879a8387 0x1e6a040c0810f35 0x7043cd41e783ce)) (q (w 0xb6e16d879a8383 0x1e6a0f7c1ef0f35 0x7d43cd41ed83da 0x7c60f8879a83eb) (w 0x73a0e6c1d30399 0x74c0cf41cf83a6 0xca60e9859c833f 0x22a1b2c1d30b2d))))) (q (q (q (q (w 0x74c16f408b83a6 0xb7e5258d6a83a7 0x15f21b3c28703e9 0x2241ea437f8386) (w 0x176c6ed43838962 0xf2e0e0800e875b 0xa1c1eac89b0e79 0x8fc0e643e38cfe)) (q (w 0xa9c2ac8a1c839b 0x147c1da8c9a87fb 0xd521dac4a701c2 0x139a200c28705a2) (w 0x22c456d44159142 0x10345858df2883b 0x1d7a22cc5370a76 0x2d7447384771bae))) (q (q (w 0x1fda231cc97071a 0xa92238c8391806 0x7c224bc1130026 0x37a2267c27d032a) (w 0x37a2010c02103ce 0xd9a0f3c2d500fa 0x18ac449436785a2 0x14060408aa089a7)) (q (w 0x7cc161819312dd 0x2b34019451985a2 0x147616a8d2a8a37 0xd3a290ccd90d39) (w 0x21ec43445278536 0x18f4270850d0a5a 0x9f413882048a7b 0x9f633b8af2840b)))) (q (q (q (w 0x14fe0e182d11381 0x2ba2a0c5cf1c59 0x252201ec0b3007a 0x189c0768bbf0ad6) (w 0x1e945328a7a8ad7 0x160600387b10f5e 0x33022c3c0c90e61 0x3ec2c3458b80fa)) (q (w 0x163631482a28b0f 0x221a2c8c1c30585 0x3a2c9c1c3135a 0x16022cac72700e2) (w 0x1fea2c0c5fd141e 0x337c37145978c62 0x26bc2468d468b33 0x40c169816716ee))) (q (q (w 0x70408382c08b37 0x128c5f18c8c8b3b 0x108c4e48cb08b5b 0xe9456485850bea) (w 0x355c01b8abc8b0b 0x282c4578113052a 0x17ce4a680650302 0x17d601a80390225)) (q (w 0x4ea2fbcc491795 0x29342fb8b5f09de 0xb1419681ce8277 0x1cc0078c791baa) (w 0x40c096807f0112 0x54c46e806e865b 0x2d7c45944ef8206 0x4e406146018336)))))) (q (q (q (q (q (w 0x38c42987dc8187 0x21445f18b81070a 0x208c1f283e70a4a 0x73a09cc8170f1e) (w 0x173c178466799a6 0x1684556857102fa 0xc3c18981af0a9e 0x16b608185ac85e3)) (q (w 0x362339c30d15cd 0x3664fd89a3125a 0x1a0e0bc824d03d9 0x128a355c07d1b95) (w 0xe941bc470b971a 0x308444c437985d6 0x67a394c2d30012 0x14640d1419f8422))) (q (q (w 0x70c0fa81f304f2 0x22245c4421185d6 0xdcc2c783d88a33 0xf6663c858486e7) (w 0x359a398cd350e4d 0x10c2514427884e 0x70c0f34733807e 0xb1411f81ce8e7b)) (q (w 0x209a11fc1051baa 0x1c45cf479b96da 0x7ca421c12b025e 0x7d20f9c1f7046e) (w 0x221211bc1c305ba 0x179430148498036 0x3ec4f945e584ba 0x70c15f857c90a3)))) (q (q (q (w 0x219e18b8e4290a7 0x10ba002c0050e99 0x26f465d4887992e 0x262c330886b1106) (w 0x1572447c63d0a9e 0x23620c3c5ab030e 0x73a2aec2871136 0xa044ca8c290092)) (q (w 0xc9c1a781c9050e 0x13c445189ce8093 0x8e432941cf8a46 0xb7427583e70b76) (w 0x12211cc4070bce 0x31fc3d0404985a2 0x2c8c27883008b77 0x1e842dd83e70a46))) (q (q (w 0x32cc54144f1880e 0x16ee2a781431186 0xa4427f8a0b0471 0x1c543f8827d0faa) (w 0x13fe0c883228473 0x2c8c01f85b907a5 0x22241f38523126a 0x183c306800d0012)) (q (w 0xc9c168859c801b 0x68e10b81a2807f 0x187210bc4eb07cd 0xd221e9c5eb17b2) (w 0xa6c4c985eb0a4a 0x16760de82c28693 0x7b2306c4ab1c35 0x109c68041ed9b9a))))) (q (q (q (q (w 0x4940f3800f12ee 0x24c2092c07100fa 0x150c52a41e7835e 0x183e3138aa8884f) (w 0x224e2a1801f0fad 0x1fac2a1801f0fb1 0x2403c8cae9133 0xb41fd8c6e914f)) (q (w 0x22be6c187de87f7 0x37e2458c7d70c5e 0x19408984810c1e 0x42c50387d08c1f) (w 0x2bba085c4af1922 0x317c60647d188ae 0x2a2c63748b38a3e 0x147c5e484f909da))) (q (q (w 0xf1465c8462916b 0xe3442b835d164e 0x5dc4b444638a9e 0x5de0bb8b7090af) (w 0x22de44d817506ad 0x3182128c2d104a1 0x22bc3ec48bd9136 0x23660b78cca915f)) (q (w 0x23764b98c9107cd 0x10c43584cf0f21 0x342430885cb070a 0x2e944ba84eb126a) (w 0xd6450e40438a3e 0xaf40ca85b90ac6 0x23720cac7d9115e 0x1df460441c7838e)))) (q (q (q (w 0x133e22b85eb0c3a 0xe142b1c0e31991 0x147c0d78ab50576 0x1df60b78dc08c23) (w 0xa1c55b895f17a9 0x1f662f388e105ba 0x186a46ec51f1525 0x162c2ca48e78b7e)) (q (w 0x12d40ba858705a6 0x1656168829c8b0f 0x18ac23b89211401 0xfdc1f3483f907e) (w 0x267c17783e691f3 0x22f2177c175133a 0x22dc2c381ef0666 0xcce16e82871136))) (q (q (w 0x152c2a384e91889 0x5360a687470966 0x25e40e8834703dd 0x2c8c380821b001a) (w 0x2e4c5d889e50a3e 0x119c143861d0bda 0xc94055400d827a 0x314c304824d0162)) (q (w 0x1f400740ab8b96 0xf2a038c0710437 0x1eaa0c9c2c70326 0x19a4252838513e2) (w 0x18bc28e82c5034a 0x1eb434782d50206 0x1e8a192cdeb0f3e 0x1e843d2877f017e)))))))) (q (q (q (q (q (q (q (w 0xc9619280bf8f52 0x41e0e08107058d 0xc9438a4347859a 0x1f4c45543258d1e) (w 0x10941f343cb83fe 0x11e4041827b012a 0x8040ff815300de 0x40c4f787a10796)) (q (w 0xc94717879f05aa 0x31dc3d842019bd6 0x1ea410087a504f7 0x6740c8830a8797) (w 0xf2c3cf82db1182 0x137c30b881a8323 0x943d487a5000e 0x6444fc89d30617))) (q (q (w 0x6461e582010f62 0x140c13740bf817e 0x943d884df0a6e 0x8063d087150f4a) (w 0x20944138a610f95 0x80440688230ffe 0x1e7c05f87150982 0x27e20c8c3250322)) (q (w 0x1c540c887b10616 0x213c05fc79f017e 0x20c055866c8323 0x14ec28181530ed2) (w 0x137c0788443198e 0x3794323868f0f5e 0x1e840c887a50f46 0x6446f240f18f52)))) (q (q (q (w 0x9be18686708403 0x387a185c9ff0efd 0x2ee4206848506c2 0x28cc5818e1d17d2) (w 0x137c185879502b2 0x1e8c05f80f10402 0x21a4208886a8403 0x180c6d483f50b66)) (q (w 0xc3c18986750b96 0xc2e2628503061a 0x1504146871103f1 0x1af428b8dd90822) (w 0x2b1c32384e10d1e 0x24340ac8b85098a 0x1fec3c5880f1022 0x3c405f86550402))) (q (q (w 0x2fe3d487a10322 0x664144808303ed 0x3c63ef876b057a 0x1f7c4918a3d0b75) (w 0x191c2fe87e10c5e 0x40c3e982c48323 0x2fa40c841f985aa 0x20620fcc1f90fae)) (q (w 0x7e43fe862f1b06 0x137c22c41f9800e 0x7e4146c7b10403 0x7e438a828c83f3) (w 0x35ec07841f9817e 0x9f467982ae81e3 0x1e7c16a810313de 0x1d4a157c7a7080e))))) (q (q (q (q (w 0x1e8a192c18d0daa 0x1ec416d87cf01e2 0x7e40ad82af04f6 0x1192078c0bf000e) (w 0xa320fcc2890106 0x1192157c0f10a86 0x1ddc02781cf0512 0x137429985bb078e)) (q (w 0x19dc32381530bfa 0x28f45b98361080e 0x56c15687ab06c2 0x1c05f87a70c5e) (w 0x7e2144c0f1055e 0x1ff43b78407039e 0xab405f82890cee 0x56c0a9800701e2))) (q (q (w 0x7e613d80f1855e 0x3c40fc85fb0f61 0xfa413e819081e3 0x64413e87d68323) (w 0x1e9c20383e507ce 0x130405f884f000e 0xa3205fc71501e2 0x1e9405f80f10082)) (q (w 0x38c595885e817f 0x1adc5f680610a06 0x9b42cc86f081e3 0x36ac1a08555044e) (w 0x2fc3d0419182b2 0x18bc3d840bf8f52 0xa2616a8d4483f3 0x1c425781690f3e)))) (q (q (q (w 0x2fc1e4884f1c0e 0xabe42787d4851b 0x15221e3c8b10fc9 0x32f45fb84fb0846) (w 0x20b21e5c51f0cf2 0x50c3ba879104d2 0xf2c186859f02da 0x7e43d887bb048e)) (q (w 0x108e3d680bf051a 0x1dc433c84fb04e5 0x12fc3c687b11366 0xa3405f80070846) (w 0x1d5c5c78d7684e7 0x63436886d90dee 0xa9c271820d0c52 0x24bc158892d0546))) (q (q (w 0xa366c181db0cb6 0x10d412a85d70c11 0x63436886f70d36 0x337c15882a7041a) (w 0x76c4198b751096 0x9ce139865b051a 0x18bc2cf8143084d 0x50e3f9851f048e)) (q (w 0x18a448b8b8f1ba1 0x76c15182a70c4a 0x2984146c84b0cb6 0x1fcc3fa81430fee) (w 0x50e05f827313f2 0x10a4295887317a1 0x1ff44038cbd17ee 0x5b41e54273800e)))))) (q (q (q (q (q (w 0x9cc3c482690ede 0x1eec18688050fd2 0x9a600387fd100e 0xee447683950add) (w 0x138c10689f50c52 0x287415882a3054e 0x2f7c32d8cdf125e 0x9a440181db100a)) (q (w 0x37940a1c0bf0286 0x1ebc5ba85b084d3 0x2c1421a860884e7 0x76e42581db11da) (w 0x26ec302856d0571 0x76c48b85a70c4a 0x76e189830f061a 0x1e8c134814304e5))) (q (q (w 0x147c71d41438f4a 0x1a44029809a84d3 0x18a414a818d0da2 0x1dfc6c182a3054e) (w 0x904103865b04d2 0x213c1e3409b8f5a 0x1e8c05f81430136 0x37ba04dc0070f4e)) (q (w 0x12bc648810b0fa2 0x2aba085c51f0cfa 0x28744578359057a 0x35da139c09b0286) (w 0x360c153892d064a 0x17f412082070cb6 0xc9605f809b0286 0x9ce192884f04e5)))) (q (q (q (w 0x196c15883fd07e5 0x1f5c1208207143a 0x50c2fe8273109e 0x1c3d3809b017e) (w 0x50a139cde50137 0x19c2085c0bf0216 0xcba192c51f0cfa 0x13ac5fe85ed17ca)) (q (w 0xcbe28f867d09da 0xfdc1f384571815 0xe5633e82bd0332 0x158a1dcc30d0649) (w 0x19b42f581110766 0xd1c28f867d0efe 0x50c05f879f004a 0x186a1fbc10b0136))) (q (q (w 0x1dfa1fec5c90bd6 0xff41f3410b8216 0x934665846b072a 0xcec19c81530f9a) (w 0x19f4338830d065e 0x2f14192432f8a3e 0x2fc04d8143065e 0x9cc1fb82ad0c8e)) (q (w 0x2bec1f3409b8216 0x1e9404d83c8817f 0x42e1178cec8137 0x2e4204dc09b0f41) (w 0x1c469f414384f2 0xfc4288103001e 0x9ce3cf81671136 0x26c139884f0149))))) (q (q (q (q (w 0xd7c181888a84e7 0xcbe3d883270cf6 0xd7e04d879f05a2 0x1e8c1cac40b1629) (w 0xd7e1af87ad1bca 0x2b626f80ad198d 0x1dfc3d487a30f5e 0x9ce1af82730f5a)) (q (w 0x7da1afc09b07c6 0x1220c9c9ef0326 0x19fc3cf87b11746 0x1eb41ca8de487c7) (w 0x25fa1cac7a307c6 0xc9c02483e38b3a 0x19fc19a87810f0a 0xb4452e89068093))) (q (q (w 0x19fc024879f01e2 0x102415e88f887ef 0x22145d587ab02f2 0xa1c1488c511af6) (w 0xfdc26f867f07ca 0x9cc1af84c1072a 0x66447c43f78136 0xa1c3c88349057a)) (q (w 0x2d020ccc3e50cfe 0x35ec0cc80f114ba 0x19fc32a83f70536 0x9cc1af84c1072a) (w 0x3c63d487a30136 0x195452187bb0f61 0x360c14687e28333 0x9443f0427384a2)))) (q (q (q (w 0xd5a0ccc19904e6 0x1a040b78c5b0286 0x6660cc81438536 0x26c2139c5430f61) (w 0x213c0a1405980b2 0x1e8c04d80f10332 0xa362ca87e48333 0x1a040ca83270ef9)) (q (w 0x147c59181ff050e 0x65604d80f10332 0x38c0d28043017d 0x1df4186886111ee) (w 0xa1c340879311b2 0x71c28f8b2303fe 0xaf42dc89888087 0x23645ac87ab0022))) (q (q (w 0x23dc3d681b31b06 0x337c338830d146e 0xa44021888502f2 0x2c8c1038681032a) (w 0x26c07881990a3e 0x10e0a1809a8023 0x3c402180110f45 0x227450b40118f4a)) (q (w 0x59c47140439092 0x1e9400883c88137 0xf144928d688023 0xe342218965172a) (w 0x101c0e782f881e3 0x33c28c41958cee 0xb541968199818a 0x6ce3cf80110962))))))) (q (q (q (q (q (q (w 0x31406788890945 0x4662588119038f 0x21c4224830b0a71 0x38c43086cf039f) (w 0x54c2588119025a 0x8043d783ff02ca 0x1e843d683ff02a6 0x12c408d81c68233)) (q (w 0x73e0e787688237 0x10c42e586b9114d 0xe7c24d823b0cea 0x11540f58d5483ff) (w 0x7fc5af83e714b2 0x12c40448091018e 0x73a063c0fd16aa 0x218418680c700de))) (q (q (w 0x46c2b480e311aa 0xab42448c770f62 0x440d980890232 0x304a063c7a10f5e) (w 0x54c10086cf039e 0x140c250411b8f5e 0x59408d87f5079e 0x46425880c7023e)) (q (w 0x1eb400880890366 0x314451840c78f52 0x9ea08cc4df0522 0x6cc00882ad032a) (w 0x28a2063c7a9018e 0x1e74018811b9bce 0x1dfc08fc111022e 0x31c3d084890082)))) (q (q (q (w 0x148c2de8b1a818f 0x101c67a83e70ca6 0x59613e83090cee 0x632063c84f018d) (w 0x15640cac36d1732 0xa9c50e84e3041a 0x1ec449782b10cb6 0x37c20d9c3fb076e)) (q (w 0x19f445a41cf88a2 0x440d980c683d7 0x2da415840c78f4a 0x9b422081b399be) (w 0xcec11385990de2 0x7fe0ac855518ea 0xf22106c75f08b9 0x268439340c7818e))) (q (q (w 0x12e40b4808905aa 0x31e06387a48477 0x337c1518c4b1455 0x1ec4063871484db) (w 0x14ec2248c3084fb 0x54c32387dd167e 0xd1c615832c857b 0x12c416d8215057a)) (q (w 0x2c0c206899a857b 0xc260ac8a6305f3 0x191c3c287dd167e 0x1ea401282008617) (w 0x4413e82bd0616 0x65c0074201818e 0xb6c08080fd03e6 0x7cc068812c83e7))))) (q (q (q (q (w 0xaf604484b105b6 0x1e14060815905f1 0x191c3ee8b3f057a 0xcb40f480288183) (w 0xb3404484b10c6e 0x10344cd877e83d3 0x9426f853b0a6e 0x4f406081e90f52)) (q (w 0x31c008827d0f5e 0x230a060c7a10402 0x1bf410a41e9802a 0x57a100c4df05b6) (w 0x80402084df14e2 0x31c008827d0f52 0x18dc416415f8182 0x10342648afe8403))) (q (q (w 0x14dc29d8bb919ee 0x7cc09781531b36 0xab404484b105b6 0x80409e877f09be) (w 0x1282100c4df0612 0x9f604484b103e6 0x1ed437687190419 0x9f43c9854f16a2)) (q (w 0x14ec5dc8503081a 0x29c400383b70a6e 0x1ebc09e865509be 0x7cc097420d855a) (w 0x10404484b105b6 0x1ebc09e820d02a6 0x1efa0f9c201055a 0x137c10081f302b2)))) (q (q (q (w 0x440af87a91bca 0xf243d080c1018e 0x57e30f80108183 0x14ac16d88c70429) (w 0xf5c2768de083e7 0x11a40438c6302da 0x7cc3bf4087895a 0x31e06380c10022)) (q (w 0x1da20b6c4f70ca1 0x21e16c80870df6 0x1eac3b485a102d9 0x21c256851f0df6) (w 0x4428f80c70f62 0x1e8406085fd02be 0x21c0f587ae810f 0x33aa043c0c10022))) (q (q (w 0x21c1e440c182d2 0x234c42140878f4a 0x226c04481670136 0x29b43d740c78962) (w 0x5b6533879082bf 0xaca0f9c84f0f3d 0x29a41974201850a 0x21c0f987a905a2)) (q (w 0xf240f9808712f6 0x1ea210ac637041b 0x83410a871502be 0x1e94043820d0286) (w 0x57e51c81108287 0x83608887c7022d 0x19fc14383d50efd 0x74210ac0870286)))))) (q (q (q (q (q (w 0x7240fb81ef00ea 0x13c20e4c287027a 0x4643d841d1866a 0x1ea42fe83b703a2) (w 0x21c0a180110f3e 0x1e9c39b89d28233 0x64a08cc2150232 0xb4404488510206)) (q (w 0xab4143813d0092 0x4640a180110792 0xd540a9815f010e 0xa1c08c832705a2) (w 0x12604381430cfe 0xf2400c800d0341 0x17f400883b70092 0x1e9404381430cfe))) (q (q (w 0x149c27f81c8801b 0xb2c14d867f050e 0x3462d83b70bfa 0x3600880870286) (w 0x1e12008c1c30a39 0x2f7c3d84049909e 0x10843d840878f56 0x466006862f057e)) (q (w 0x1e8c08c8d830f55 0xe0c1bd82188233 0x21fc0e283a505d6 0x22425886008287) (w 0x7ca0afc3a505d6 0x4641d282eb06fe 0x85a08cc3c9001a 0x1fdc56084070472)))) (q (q (q (w 0x64e2f385fd0caa 0xcac0388205046d 0xb5416382c301f6 0x70c58341a18386) (w 0x72633e88dc838b 0x746021844308a5 0x19fc27585c507cd 0x329446442158bce)) (q (w 0x1f9423684bd10fa 0x2dd43c842178d02 0x1eaa10cc7950f12 0x1e8c3d7823796ea) (w 0x9f608c8de48473 0x1d603a8081001d 0x246c1b08bf50315 0x29ac402882d1c22))) (q (q (w 0x266a0c5c4df0912 0x5b40ac8e1d086e 0x62c0af87af09be 0x46400685650c6e) (w 0x18dc53387f082bf 0x9f408c815f0fea 0x2b2c2fd415f8f52 0x340af81191bca)) (q (w 0x9c40df81f482bf 0x57c3d4416d85ba 0x18dc535415f8792 0x62e08c87af04fa) (w 0x179c16e895f0429 0x1ea210ac2870cfe 0x340af82150316 0x382411c415f8792))))) (q (q (q (q (w 0x464006827d0c6e 0x62e00387a702be 0x27e43378153029d 0x87c17682e90cfa) (w 0x18541028d3910ea 0xf9c230895f1222 0x72438a86371226 0x179c16e88e10cfa)) (q (w 0x57c08c800d0316 0x1ec454c8218829f 0x9e417d835702a6 0x1c5433886370646) (w 0x1f6442b851f1c12 0x29414d86810792 0x3408c815f029e 0x337c376400d8f4a))) (q (q (w 0x31d462c855504aa 0x34445c2411982b2 0x12c163414f9a9e 0x70c15f857d0762) (w 0x19d41868d9c8097 0x57e1328cf10b96 0x13746ac85cf145d 0x140c29a87ad09ae)) (q (w 0x110c678860b02be 0x1ebc3d1864704ca 0xd020afc00d0f52 0x40c006849f13d6) (w 0x1be081849f00de 0x2142e083650051 0x13bc61e898f0246 0x14941f38a2d02a6)))) (q (q (w 0x1e7c0818e3300de 0xa60af84b1001a 0x3401480411459 0x28ba014c7a90f5e) (w 0x1e9a037c4d709ba 0x1ea413d80070052 0x2161378d2c8053 0x28ea014c84f0051)) (w 0x1edc3bf887914ba 0x31cc455823d0486 0x1e843cf867b1486 0xa600680290caa))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,238716071971020804),(3,712789),(6,17114497064),(8,1040449723704746024),(11,10773348923201055662093),(12,1013416031312281672),(14,9408875406115842981921),(15,139103321989303),(16,64986515060305552884154408),(17,8117540287059971874949),(18,100609676443681),(19,8117540287063126081677),(20,347130055963071755699373812339860759298101),(21,108312969494662),(22,9408979012007419896009),(25,21442154643463),(29,21460573363691889757585447),(30,7674638256168252833927),(31,9408807857626910089256),(32,123155503390753),(33,4169401049958079438853),(35,9335137992516717478033),(36,100065759109144),(37,631419243951199351076136869928),(38,123709488177236),(44,508946894630821893),(49,1031386441974095889),(51,9372026980913873535142),(53,38386936975519726260879436),(54,79723788034088),(55,2515288692008095923066916013776937),(56,84122438541352),(58,110510717607976),(60,79723788017704),(61,38388006922706447701278793),(62,84121834528808),(64,110510113595432),(65,84122371432488),(66,77380661294669604869021737),(67,138553766846517),(68,110511187370024),(69,7379346223155702169641),(70,563017030543646797),(71,139102583701558),(73,7121222419309793493125),(77,7969862735735947329669),(78,12913153249393488076878),(82,12953264180),(84,1157565304919687264),(85,39881687938962874232937166036769054800),(86,37783101291041913706192921),(91,564549019522214978939099987992),(92,6328005190341552690588798599800251839134675065161369608568836),(95,9445881516150321004748),(96,8302007711854148780084),(97,102814404739219),(99,968384433756512296),(101,27808430148949908912529461),(104,10268876852),(106,84122639835188),(107,72845455346594921403482248),(108,7969952790684185272421),(109,10000310324),(111,20771459301725099706393151908239384601),(112,123709488275657),(114,4685936895723972141081),(116,38387453335714109019439118),(119,6382978816356022435886),(120,2535603291981999306071587867402265),(121,9372085506265330876488),(122,84023517582450822507331602),(127,8117414157132474925108),(131,968375087236440104),(133,33549831559837081724575750),(140,37783101264014817041489945),(141,3173083204196522573828),(142,1819524076835577921),(143,3173222816336740352025),(144,64077680476916329916776492),(146,569517405213601089508321861672),(152,68725987041312),(154,463926292258414633),(156,42373807874515460454288265825774542872),(157,9408825884671951413449),(158,132506789158952),(159,972861642219069573),(160,67103315448891718815129608),(161,8523427204579470811176),(163,828746454143213701),(166,9445881507353623863456),(167,119688268336826805729697824),(176,314474553005990649944881946668),(178,1148557009375387831),(182,8892371076208741384232),(184,326706799303447465740655227091819147436086),(185,9408924968811555397777),(187,77379554359468629777588276),(195,563005485335617581),(199,572019281996005446),(200,309518863323255391756847620112),(201,631422266339598422585568624704),(202,247610980104290652114548727812),(203,90718635196456),(204,7969961824275611721877),(205,9408879927867479810249),(206,968374536943902772),(207,42207877501359258044382718646785843241),(208,9408924972107942797352),(209,1026924629963341877),(211,17531453724441157293981700),(214,77077507516122547593936948),(217,37783064384031420385181740),(218,95044101807844200755873942023685154646499299877568556),(219,4686036006255144214590),(221,222855504012178968679329153063),(222,100617059360808),(223,127005338427432),(224,100616522227752),(225,127005875298344),(226,9408924972109151002664),(227,7969961824273598431381),(228,1148550411634614487),(229,1153027619828457617),(230,860287595594170409),(231,8560302681627855233207),(232,18777414486423941722101818540110790662),(233,864792845494951977),(234,12953329760),(237,2843647204325959845367223169266507733323350038),(242,77077507502615598076510342),(243,495452588020785193),(244,463926289372356613),(245,1148550411231879369),(246,55617081703859196424265768),(247,8560118009300832780328),(248,8560081975006121230376),(249,1490997),(250,8560118009300832550952),(251,8560118009300698333224),(252,1876092),(254,220455974060076),(255,309518863434079977985123090457),(256,7121298999747529547816),(257,1135012671898640437),(258,132503634845736),(260,30240126935085),(261,572025878662881305),(262,1842020078498029585),(263,1139534415212847257),(264,4685801179857093708947682840977448),(266,9408924972110090608680),(267,42373828166831304355730434382344396854),(269,689131016531525672),(270,572017632728301606),(274,69825900978223),(276,38388006967750691788636218),(278,55528894349318),(281,61026586763311),(282,139104327958615),(283,1026889442101207113),(285,1013420429359128616),(287,69521167556555819269013545),(288,9408924968811555643564),(290,7047444454062500708488),(291,1148557009039925463),(292,8523364150336397279385),(296,9408920465210451877928),(301,69827377741871),(302,563012081197359145),(303,69827377504303),(304,1842020079102066713),(308,1148541614467506329),(310,4649043411974666756140),(311,140754602934335),(313,1015863),(314,72846082535912671599255712),(315,37783064352511172675223568),(317,138544975355957),(321,572025879065714767),(322,106114751537192),(323,132504104607784),(324,65289927183388373549121576),(325,14295408774),(326,76171218979781193362751528),(327,8191322699277344890918),(333,106115287646248),(334,1085491218207932599),(335,623988277804234894565006475317),(336,29140413947945),(340,463926289104052231),(341,846777896022474804),(343,105565330604085),(344,8389492789),(351,128108608659496),(358,101717106917416),(359,101717107744820),(360,106115288719400),(362,101717107744808),(363,139103255052384),(364,128108474212392),(365,101715093651496),(366,132506789404712),(367,4686035973815725793288),(368,1157557610485874752),(369,15100813376),(370,98833301684659791205859366),(371,88255274419400942658322436),(373,128108608430120),(375,77380144799408473029222553),(376,2535581006038903779156830873641001),(378,9445746396616225120401),(379,12685107252),(382,12953559095),(384,1139543211641413805),(386,12684992564),(387,16980090932),(399,69827377356839),(400,314474553005990655443782287404),(401,140200686117036),(402,1148550411231879358),(404,1080992018976014377),(409,42540448193913558160839751870822162472),(414,572025877320769606),(415,122106193677446371126640672),(417,572019282331172911),(419,968374534258720808),(421,454910296507981865),(422,117110202990646),(424,572024230469533743),(430,563005485335814217),(435,72846340790326953545629736),(436,85232591066091683374612499),(437,55531041890309),(441,8892362086603686486152),(442,9445818439365111021713),(443,8707908163812835532964),(444,571993588077164205907767263272),(446,1031445275444158597),(447,1044962120432017448),(448,66498890031623331374071940),(451,8523368657784315240580),(462,3726625152293264719880),(464,8781695141206782714022),(468,72846304040972138493051015),(470,572024229798363183),(474,5172583969359257645680422563233926),(476,1148550411231879231),(477,508963389318815791),(483,7379517352791427694645),(484,1753173),(485,77078356133924276428005536),(486,1013427027905683604),(488,8523368657783106977924),(489,633902378027490730761478856880),(490,9445881489758954397736),(492,628946084029577262529404018841),(495,224306412503116),(497,7121299000297285673000),(502,37783101318059662709833774),(505,33853944789817235360546820),(512,77380144655278989154451496),(513,20771662165442471736186579746395111468),(514,69827377799213),(522,314474551271816547086895587374),(524,88859848194340626935234600),(525,38387564173826530413649952),(526,38386604798989819674042386),(528,1044961016020639797),(534,123708011634812),(535,1787969185918369801),(544,563003284902903825),(549,29017540449518823783596048),(551,1148550411634647206),(557,463909248687333417),(561,2555893128923655251886275522117657),(567,2072790),(568,76171181937636324149952553),(575,454914145604149284),(577,68916594038346598693904425),(582,65289927228437014676447367),(585,53332421566486),(586,67625804152854),(587,238718269719232517),(588,572019281593229374),(605,328798508603850769),(606,1148557008704381135),(611,1085493418036633764),(612,6376087637),(614,1144037465621504206),(615,42540468476322859581028254412111716393),(617,30226281761146573642842116),(627,2361467000100808409132),(640,7933005275835657166888),(650,572019282331312175),(651,4649007398023202455628),(653,463926289573814279),(654,968374536339922984),(656,1824008432324231172),(670,2576175538829316989266697464004652),(671,1148544911525994536),(673,2072631),(680,213861857525859),(682,562985691106353184),(686,9445872508949119574056),(687,454917444138770437),(688,69826371108917),(693,3800475183379724541977),(699,77077913376038250873282585),(703,8892402627247341117606),(704,8523751511),(705,1148550411634647175),(706,628946084029577262529404018834),(707,8301994206005082398760),(709,68009936535594184767217704),(710,811061),(712,1040435979876753448),(713,69822255308792517060386856),(714,1085491218207924264),(715,139101643374664),(716,216057592004652),(717,972895729965523097),(721,572019281996062765),(726,569517707998534892515566739609),(730,40135865606151),(731,38385424153325907137044505),(737,572024230469156911),(739,71939609023160595293478920),(752,110621398517234025747955790),(753,2576145825246096493595024995975200),(754,20937876514619975096159613612529664041),(761,30528070413127668145135641),(762,4764934151),(763,972894631326457989),(771,4169450593401734242312),(774,999917329071677572),(775,31133234438835117985439769),(776,633902377437118297076432035881),(777,387349703685308441),(780,30226281806193013062418436),(793,794676),(795,1876020),(796,1744948),(797,138553767657525),(804,68725651185700),(812,1044962114592628775),(813,5704687621),(819,69521425955105633276846121),(823,633902378027517761154663850016),(825,77078319199900433626169407),(833,6789149491433337847845),(835,1783494178089844780),(840,213856219611140),(841,70126220757660545743331415),(842,216055242866692),(843,218254266122244),(844,50583239565348),(845,213858904293420),(846,222652312633348),(847,3318039),(848,224851335888900),(849,68727060865060),(850,21762140573662811898560516),(851,145691330953243),(852,3252489),(853,65289853400911829846237224),(854,1148541615004565708),(855,563005485268770869),(856,3186967),(858,3252503),(859,436900845800595473),(861,3350807),(863,3219739),(865,3318043),(866,3350811),(870,3318049),(871,10805780496),(873,3219749),(874,3252517),(878,3252519),(880,3350823),(881,216057927548972),(882,37782363340203724858834988),(883,217707194990636),(884,55531981676597),(885,222105241501740),(886,224854020571180),(889,18610672678221916912980718385530798089),(890,2271852728392916064217720206721040),(891,213861052039244),(892,216060075294796),(893,62126769250321),(895,77380144799408472895103136),(897,27203967239142594794635270),(898,3350847),(899,495452588557656105),(901,8486475169636828758150),(902,2028481149447986733830678185058374),(903,302088200883787143912926838834),(904,3318085),(905,855784544783220788),(906,2072628),(908,3252551),(909,3318087),(911,222657145061452),(912,218259904036963),(913,217709342736460),(914,224307217989731),(916,65289927318514506325500039),(919,277331515718223329419927584784),(920,65289853400928323191906440),(921,118761685328007),(922,161085299392611),(924,3318109),(926,69823399006939383589814312),(928,3318111),(929,4612194980715181809705),(932,8892371098750474723463),(933,959377234770149510),(934,238716071970914308),(936,238716071971201030),(941,31133160660864922755940356),(944,117108257235078),(945,4612194980715517452305),(946,32946549349750620708782124),(950,69825632911422),(953,1139534415145738326),(958,9445746381771072995502),(960,833201119059836952),(961,83571205636120),(972,1143997876691714056),(973,123153624596567),(974,46732801024005),(988,8523260544995784310824),(989,1148557008301646014),(990,1157565307067269232),(992,572025879736918101),(993,30225285519868054475153412),(994,105007051874342),(996,7315300397),(998,79169199546393),(1039,139652339761278),(1053,563001636575420442),(1055,2089320948200522316165638569402393),(1056,463924093772251215),(1057,7969822190145161576488),(1058,69827377741886),(1059,132506252427473),(1060,37936842579973),(1061,563012081533165641),(1062,110621398472192531379150926),(1063,450613),(1065,1040457421293019176),(1066,463922444504735766),(1068,314455812589526081664652034054),(1069,572019281995808830),(1070,8117549265121833009292),(1072,34088551882774),(1073,4169401049959085973521),(1074,8523849820),(1075,572025879065534511),(1076,3320765255823988736044),(1078,3542202753600629358668),(1079,35737685041184),(1082,1153061708514517182),(1083,572025328839942191),(1085,572024230469304367),(1088,67103315980346163873636405),(1089,69827377872990),(1090,3691421732),(1091,14647178713120658104329),(1092,968384434159108228),(1094,1044962119425335471),(1095,314474552710833739215743172652),(1096,69827377872958),(1097,1139534414206214216),(1098,10805780544),(1099,2089330851418863430236513182613508),(1100,1139534415010627648),(1101,106115288473640),(1103,30239925592079),(1104,69827377405997),(1105,122060556427451),(1106,1139543211977023641),(1108,9445872508951536042172),(1110,38386715538020300755558444),(1112,9334953321283770040373),(1113,77077507516135194125517000),(1115,77379554359467530467352616),(1116,972894631259349139),(1117,3320765255824458555424),(1119,8412399913481976782872),(1122,88520954478656),(1123,10805780576),(1125,1783494178157273166),(1126,5704810547),(1127,572019281996005438),(1128,1080973871396167761),(1129,118207768879236),(1131,100615582834820),(1133,972894631259349140),(1134,9445881516150925041879),(1135,571992890495352870),(1136,1148550411634614491),(1138,6174711861),(1139,77380144857950869467300013),(1140,33854018585810625662386222),(1141,900803498021822473),(1143,31131979875570177766735876),(1144,30226466255621554296102916),(1145,138847336004556071919163742092154506379268),(1146,38387564173822132165812249),(1147,34088551882790),(1149,122608030015634),(1151,454892702644117542),(1152,328789163828887559),(1153,69827377856604),(1154,571992890495377446),(1156,8412616123095850721344),(1157,8855464076159572877366),(1158,4169401060404647960601),(1159,972894631259349145),(1161,77078319244940828349309135),(1162,4685909891719534927897),(1163,68727664943149),(1164,572025879736623159),(1166,8255144021),(1167,328801260268757017),(1168,29140413915141),(1169,8412616117598292582454),(1170,68727664648261),(1171,508960089106333704),(1172,4169401049959085973529),(1173,1040455223679312073),(1174,1007669),(1175,8389361717),(1177,68726725247061),(1178,1148538315932745878),(1179,12685000756),(1180,68725651447876),(1181,67103315764159089451073609),(1182,46733808017444),(1183,1842042070945308704),(1184,69825297104947),(1185,122606351818844),(1186,328793011515498503),(1187,314473646348514927369418973228),(1188,30240126844950),(1189,572025879736918108),(1190,3726571094801937383449),(1191,7674638263316085088398),(1192,936832844864536709),(1194,999917329071923353),(1196,53330676359185),(1197,59380406329349),(1198,7933059319581075726472),(1200,13825794191),(1201,328789163828887577),(1202,508963389251969103),(1203,2287643987311497232388),(1205,508946894765105169),(1206,572024230469492830),(1207,106115691372716),(1208,1040455223477985487),(1211,972895730301067411),(1212,1153061707440644286),(1213,1148541614467588279),(1214,15053106167432971141196),(1215,12953559214),(1216,3689691127350883926025),(1217,60480052568102),(1218,9445746381770670342318),(1221,38387490413869084560539692),(1222,455617247499303311754627047497),(1227,67627347927110),(1233,68727664943205),(1235,70126220505421030774784055),(1236,477901681466873214311259414622),(1237,40134322102289),(1239,7969822190145161576581),(1242,9335137974922451017888),(1244,463926292795432998),(1246,56631426015279),(1247,563003286044237856),(1249,1013431976379195542),(1250,33854018585813373099032620),(1251,463918595878494230),(1253,572025879736934494),(1256,968374535534575763),(1257,117661972742198),(1258,9445818439364641030196),(1259,508966136420106257),(1267,4685981958108189401125),(1268,140202632265839),(1270,4686031508153813434415),(1272,56631627399206),(1276,117661972824128),(1277,7969952787935406202981),(1278,3557064723),(1281,77380144830941916288123055),(1282,1736791),(1283,9408924968811891458255),(1285,55528894382121),(1286,38387933104204405648506956),(1287,2072663),(1288,563012082606710825),(1290,3136320334185749331972),(1291,508960089106317320),(1292,508960089911697440),(1294,5704810549),(1295,572013783632502857),(1296,1787959290313760772),(1297,69825498669118),(1298,1837530776884428881),(1299,283757015711555592),(1300,3173083187703512612868),(1301,4648863265240792809516),(1302,62126769381408),(1306,47832917008403),(1310,53332421550148),(1311,572010485097603104),(1312,2072660),(1313,106115690905654),(1315,572025875844210733),(1316,105559626096665),(1318,1148536116775346377),(1319,33853944663714794848952324),(1320,571992889958408224),(1321,3726625152843020312601),(1323,727939572700690847966047551493),(1326,12953329680),(1327,40134926139417),(1330,69827377897573),(1332,8389402709),(1335,9445602263832203878449),(1336,8389361723),(1337,69827176046639),(1338,572019281391910959),(1339,8117526762517664243845),(1340,633898146602546530435076145214),(1341,1744996),(1342,33853465129440271045066768),(1343,33853243727977340482420752),(1344,62127776047141),(1346,1819524076029878304),(1347,279807697290302658488111005712),(1349,981902929958609095),(1350,999917329072070806),(1351,4686022487208381456452),(1352,1026935627428962436),(1353,1153061708514517214),(1354,22542136057861),(1355,8302034751048126169248),(1357,1153061707239137463),(1358,1148550411030372535),(1359,549710667369639997507639894057),(1360,118209782145156),(1361,4612235519709502054408),(1362,68726255427661),(1363,68726255394893),(1364,56631425687559),(1366,59380540940324),(1370,77380661294669605875671081),(1373,9482446177196128600118),(1375,69825297129531),(1376,1157494381789184064),(1378,9408924972110560370878),(1380,1071983720276877513),(1383,360328107062009881),(1384,572024226576769071),(1385,68727664844845),(1386,69823350923296),(1387,563003285842878544),(1388,436896997912944648),(1391,77379554490089513793355921),(1392,2576138397605417973879515526840364),(1393,436889300592959505),(1394,68725651152941),(1395,77078319199900433626169534),(1396,1040449725718405270),(1397,37936372719621),(1400,999920077381402771),(1402,972895723387936791),(1403,69825095983126),(1404,490947890895298597),(1406,68725181653069),(1407,33853944789827131569438764),(1412,1819489987478298665),(1414,571987392802971689),(1415,17593863954439),(1416,1040453574143320214),(1417,67708037221178442364682390),(1419,1040450275608289415),(1420,972895730502393991),(1422,314465183056012789434441646124),(1423,563005484866117705),(1424,1153061707239137452),(1425,1148550411030372524),(1426,1148550412104114353),(1428,1040453574143418569),(1431,1824027674583752780),(1432,1783495277937418316),(1433,70126220825214540153864254),(1434,563012082606932016),(1435,1148539964663324862),(1436,436900845800923153),(1437,122060220317767),(1438,21104030036377521703014940302641840186),(1441,574473094970082794893887996036),(1442,72846304000439192561197189),(1444,65289927296000907242143879),(1446,1040450275608043655),(1447,436892599463739424),(1449,98531513046213137300832328),(1451,463924641380319239),(1452,2089231806845254059076751080964100),(1453,56631426162767),(1454,2555860939762476901350322098241609),(1456,139103254085716),(1457,77077212210553992518533158),(1460,33853944789819433645621292),(1461,69823350890528),(1465,55531511914569),(1466,563012082606973001),(1468,4686036006804967317569),(1469,563012079385419817),(1470,69521536635570077278847113),(1471,999917329072046233),(1472,999917878961954969),(1473,463901001746030614),(1474,508960090515644448),(1477,69521167687169556727668870),(1486,125348016988201),(1487,10268876934),(1490,1148550411231912081),(1491,572019281391935567),(1492,1842020078028251140),(1494,8302034753247283585169),(1498,10000318516),(1499,563003285842878496),(1500,563000535318634528),(1501,463922444504735795),(1502,77380144799411771564171424),(1504,131404458352765),(1507,549493036112338997),(1510,9408924968812025708689),(1511,436889300727177233),(1513,123708816695429),(1517,106115288719412),(1518,572025878998425662),(1519,68727060865077),(1520,51133398310982),(1521,118761685901462),(1523,4686035998007800373303),(1524,436895898267099168),(1525,122060287959175),(1526,436889297707253777),(1527,8302034751047589240992),(1528,572025879736934462),(1532,7969714099905612644361),(1533,69823350890544),(1535,8117540287063193198726),(1536,571992890495377430),(1537,508967236401635369),(1538,1044962121572868231),(1539,31133566336094562836340740),(1540,1049465172316979241),(1544,4685981958111276490793),(1546,72846340934460285912645768),(1547,549493036447866899),(1548,436889300391763993),(1549,900782054391398432),(1550,9445818456959444811921),(1551,572019281995980887),(1553,139653010940109),(1555,65289853400928322722005124),(1556,869295895434592406),(1561,4169428067157797052452),(1562,38386715538020300621275180),(1563,88859848212345678522023942),(1564,3800421132488487018521),(1565,34155954870293305093595161),(1566,79171347292193),(1568,1139543212715376833),(1569,68725986992196),(1570,123709689569481),(1572,14832804046),(1574,463922444504342535),(1575,8523409190181364228249),(1578,51682885181459),(1580,15053106176229332672544),(1581,12953559092),(1582,69521425950597087592112275),(1586,572025879535558743),(1587,69823350833199),(1589,1040449724912951449),(1590,3542202751401538994252),(1592,1148550411634352318),(1594,53330676416537),(1595,68725986992181),(1596,1040449724912705683),(1597,30240126869509),(1598,69827377619015),(1600,1148557009375518910),(1601,436899747228942415),(1602,55529028624425),(1603,1837521980522930254),(1604,463926291520200745),(1607,68725651382341),(1609,1148557009174143198),(1610,7859218300090709098629),(1611,463918595274121235),(1612,68727664812117),(1613,1013431976379195590),(1614,10133643272),(1615,495452590436966473),(1616,495452590638293065),(1617,47832447000584),(1618,139103322218702),(1619,77077913344508114606137545),(1621,999917328063995912),(1626,4649011904371877331020),(1627,33853944789815585354924076),(1628,56630687965263),(1631,65289927187891973176582196),(1634,40133852315653),(1635,4612194978517903646793),(1636,1148541614467629206),(1638,62127776063527),(1640,307043285955912527111399260236),(1644,6174711827),(1645,69521425950597087591841926),(1646,38386900045993434027507756),(1647,483381),(1648,123709689569425),(1649,1035942826683719814),(1650,8302007728900002095254),(1651,30829305680793252013326340),(1652,463924642588205063),(1654,17531416839961858464342022),(1655,69826370822199),(1656,508967237542551600),(1659,68726725288021),(1660,98531217821736868141146180),(1661,60480052158502),(1662,495452587550908438),(1663,572013781216305199),(1666,67103352950413652806238343),(1667,3542193746401240399948),(1669,572024230469533775),(1670,55531042127945),(1671,123709353918617),(1673,1148541614467752086),(1675,69827377635407),(1676,990909029500002437),(1677,391847256133115929),(1678,68725986992210),(1679,572025878663061566),(1680,963883583378350217),(1681,9445818456958974992544),(1682,454892702644117512),(1683,391853303446970393),(1684,38387453493360987906490416),(1686,463904850171043881),(1687,463901001410486280),(1689,110016861775403971802210345),(1693,14647264289761727758386),(1694,508966136890007593),(1696,69520614221783755847368849),(1697,572025879736737840),(1699,84122639843460),(1701,572024230267854903),(1702,9445746397715535364256),(1703,563003284903239712),(1704,7637821338010592051336),(1705,69827377766485),(1708,3800484189480675614761),(1709,436884902143983641),(1710,4612127419023585878035),(1711,68726725238869),(1713,328789163828871193),(1714,311994743623349224523654709292),(1717,8523849836),(1722,126457260597391),(1723,13429792702691701194796),(1726,549493033964593171),(1727,3959857188),(1728,572024229798355023),(1730,105007051874326),(1732,121508518387858),(1733,97926681115942210632744964),(1734,1013430327178879126),(1735,69826370871355),(1736,3557171245),(1737,40134926082070),(1738,360328106927792153),(1739,56629546967087),(1740,283753167957860360),(1741,563003285440143392),(1742,62126769553449),(1743,7969898751338826875013),(1744,68726725271643),(1745,7969952807728964640904),(1746,8389492795),(1747,38388006891177951707627582),(1748,62129789599789),(1749,53330676531225),(1750,572025878998425655),(1752,3557138473),(1753,30829748429675369062522886),(1754,2576175538829833489089161882615852),(1755,563017031214809165),(1757,98834371735454046510235724),(1758,8302034751048126169233),(1761,1787959290313637892),(1762,67627347927078),(1764,572010485164662857),(1767,1040450275608019079),(1769,47831507476487),(1770,968375087236694163),(1774,572019281391788079),(1775,508958989997170729),(1777,247727118711201797),(1778,1015860),(1779,434195),(1781,1753300),(1782,72846340893926240267346056),(1784,15101305038),(1785,37782510945688110338940960),(1786,314474553079696556498826510382),(1787,574474001996506921287833665669),(1788,414377900197355526),(1790,6778429481),(1792,4630945797),(1794,2072676),(1795,1148541614467260563),(1796,1148544913673740489),(1797,508967238280945737),(1799,68726725247027),(1801,1139543212245614785),(1802,8321933353),(1803,572025878663061551),(1804,2988701340650118127654),(1805,999917878961709188),(1808,563017030140936269),(1810,360328106927661061),(1811,68727664943181),(1813,1745020),(1815,9445881515601102069975),(1816,2576143351783574328584661903982636),(1817,1148538315999994006),(1818,123709353959557),(1819,139652204838999),(1820,77380144848955216427032752),(1821,1013431976378949785),(1822,572019281995890735),(1823,77380661326260231793319988),(1824,608036532934787145),(1826,999917328065290387),(1827,34088551882759),(1828,50583239761993),(1829,1035858154086539272)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2700077 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa4091cc851c09 0xa600680070f4e 0x1ec43d180ad0efd 0x1ea4014827a815b) (w 0x147c71d879e8053 0x18142cf824682bf 0x1ec428f8c930b96 0xa43d0800d04ca)) (q (w 0x2dec1368d9c8317 0x340c587a10caa 0x62c4bd80288317 0x1282014c84f0f3e) (w 0x8665c1818b81c6 0xf243d680290f5d 0x87e1a587aa8053 0xe2c1e242398c5e))) (q (q (w 0x221211ec43500aa 0xebc007424383ae 0x91e1f38af1126a 0x1a1a138c6411931) (w 0x1ec213cccd90d2e 0x1045c241238246 0x9f66fe8e0484f7 0x1ea463b8e150019)) (q (w 0x38cc5e983e68567 0x7cc2578c4f0206 0x147c01484af1c36 0x150c10b42bd8566) (w 0x18bc6ce848312f6 0x1eec652830d005a 0x341598029097a 0x258c3d140298f62)))) (q (q (q (w 0x13545158bad0456 0x1dfc3e6892f19be 0x9945bd8d9d145a 0xb6006851f0caa) (w 0x1e7c3d086811535 0xacc28f8029005a 0x1e9c3d7884f057a 0xb941cc4029800e)) (q (w 0x60c1dd8897006a 0x5f42a7813513e2 0x1eac6198d2f035e 0x27a2016c2650f5a) (w 0x6bc15d8cfd061a 0xae414c8618806b 0x258c02d8051021e 0x347209ac1af1a5e))) (q (q (w 0x1e820bec1af051e 0xa43194183814a 0xbc409a42178f52 0x19d209ac2651b3a) (w 0x37c46c485ef05da 0x2428f80ff0292 0x91433a40ff8122 0x24407f89370be2)) (q (w 0x354703851f00ee 0x24ac0cd83e680ef 0x5260af821681ab 0x1284071851f0069) (w 0x76c6ce415f8a3e 0x1eb43d187a104ca 0x52405284a101c6 0xa438a87b1001a))))) (q (q (q (q (w 0x66e10b851f095e 0x1da43b180630f55 0x66c3d087a300ee 0x1c543d8800d014a) (w 0xa40688d05001e 0x85c703851f095e 0x122431b802c80ef 0x2fbc3d080d5076e)) (q (w 0x43428f800d00ee 0x85c2578149014a 0xb610b81690052 0x35203bc3ab1991) (w 0x28b206ac4ad17de 0x34014879f004a 0x1e7c0d687a08293 0x52610b80290292))) (q (q (w 0x18dc3d182370f61 0x52470480290e2a 0x9bc3084149842e 0x1a04006851f0f26) (w 0x6b6016877e8337 0x20d440380651a5d 0x9940328e4a83b7 0x8de0d6800d0292)) (q (w 0x200c0d7828f0269 0x9940ed8a2d046e 0xf2c00681490a3e 0x4d63d081ad042e) (w 0x6bc3088a6f12c5 0x66c34087ad0f46 0xb4014813518b6 0x4d610b800d0292)))) (q (q (q (w 0x4d4256815f0f59 0x4d600682170292 0x1dc6f88adf048d 0x289c6ce40778a3e) (w 0x9940a4806512c6 0x1e840d687a3001a 0x275c03188be82bf 0x36c07f419b84ce)) (q (w 0xd8c46640db8016 0x1dc0718967056e 0x5dc186820701b6 0x1e243c1819b0ece) (w 0x196207fcc5b0d02 0x258c56786090652 0x5de133844700c6 0x1da406d8c9d00ed))) (q (q (w 0x316c340806502ee 0x1a0459080ff0f46 0x524016851f02be 0xa410b8135001a) (w 0x4d410b851f01aa 0xb8c0a98a2c8053 0x1ebc00682170052 0xb60c580348053)) (q (w 0xd84529839d01bd 0x1b94307403580ca 0x116c15a8413052e 0x96452f833703ce) (w 0x1de0d78963049e 0x300a014c0290791 0x19421a83c50826 0xa601487a481ab)))))) (q (q (q (q (q (w 0x110c6668ad70375 0x15446ae869081b7 0x5fc1b787090d36 0x25344b181df04a6) (w 0x110c12e806501b6 0x179206dc38f071a 0x36c2d28da50c0e 0x24a46ca8ad9071a)) (q (w 0x24f206dc44300ca 0x1e7a06fc17f15d6 0x1e9c3d880ff82ca 0xa209ac0070052) (w 0x4d207fc7b101fe 0x57e3d4814998ee 0x357c00983bf149d 0x145c0ee81e1147a))) (q (q (w 0x14dc515840d0456 0x9429d8bb91b36 0x17f432a8a710f3e 0x122426f800d0052) (w 0x1ea41e4813502be 0x2a744a189d482bf 0x1c4a0b2c0290cfe 0x5943d0418b8206)) (q (w 0x57c0a4819b8f3e 0x5263d4813509be 0x57e3d68c810f61 0x33dc62182a1196d) (w 0x5220d6c2910d5e 0x48e6f2800d0246 0x33da0a4caeb0909 0x48a0ddc4df15f2)))) (q (q (q (w 0x138c5b4412394d2 0x1ea20edc64f0c9a 0xc3401483250246 0x25e43d341238792) (w 0x776014867d000e 0x15ca10bc1230671 0x188c31389251302 0x23fc0f08481090a)) (q (w 0x336406f827111de 0x85c3d0423789be 0x3411b87ac848b 0x1e7a11bc029158a) (w 0x137c11b816582ca 0x8de07f82450f52 0x23bc0c08e1907e5 0x9c434c84851266))) (q (q (w 0xa42fe87ad01be 0x137c006853519b2 0xa433f88750a06 0x9143d484df02ca) (w 0x1eb206fc0ff046e 0x27a40f341659a5a 0x34696815e846f 0x69a0afcde50052)) (q (w 0x137c47b827119b2 0x1fcc33f8670834f 0x2b1457342458052 0x340148237048a) (w 0x37c10b815f0c8e 0x69c3d442378246 0xef405c424598f6 0x79c22d840f0ace))))) (q (q (q (q (w 0x2e60038d2f035e 0x79e3d68c710f41 0x137c0a485350172 0x48c01485fd0caa) (w 0xf9c1f48503001a 0x8dc3d485230a4a 0x48c06f821702be 0x195452187a08173)) (q (w 0x8de02a870281bf 0x37e091833901bd 0x160c0e642478172 0x59400641cd889e) (w 0x17f432a8ac11526 0x201a0b2cde50052 0xfe4180882f0696 0xc8c59285bf0c36))) (q (q (w 0x1eb40e6857f0326 0xab469688f7034a 0x17f432a8ac1001a 0x19ac1f38de50052) (w 0x5960b285250a46 0x1212052c0a51625 0x73458880a51212 0xab4014817d0f5a)) (q (w 0x34091816509be 0x10c447340a581c6 0x14d41f38323164a 0x1494291866b0f42) (w 0x259c05285030cd2 0x59426f82450292 0x3405c81230052 0x1e9c3d48217048e)))) (q (q (q (w 0x137c32440a5800e 0x2e6006817b026a 0x4d405c84df0335 0x2e605282170f52) (w 0x57a0a4c3230f41 0x57e00387a702ca 0x6bc0a481e70051 0x137c3278625056a)) (q (w 0x294103812302be 0x1ea405c800d042e 0x2e606f81dd014b 0x2e430888dd0f59) (w 0x1c052867d0f4e 0x2960918029001a 0x76c3a6862119d1 0x196c12c824f19be))) (q (q (w 0x3fc53487a88173 0x3206fc0070f4e 0x7e46f280ff973a 0x89c0d6412381be) (w 0x2b9463d8271034e 0xa42fe863309be 0x48c3d4800d014a 0xd8449c40df81be)) (q (w 0x5266e186e68247 0x4d431780ff0e29 0x7ac3eb40ff8f62 0xa42fe87e10172) (w 0x3406f80ff014a 0x57e6f88c1c826b 0x934006876f099e 0x147c014867d014a))))))) (q (q (q (q (q (q (w 0x57c3bb416581be 0x17f426781650172 0x98c014867d049a 0x3406f851f014a) (w 0x4d412081eb01fe 0x2fa05cc0df0052 0x1dac60e8ba509f2 0x1d9a05fc51f0cfa)) (q (w 0xc14110809514be 0x147c71f801d04d2 0x2e405f82410b72 0x294126867d04c6) (w 0x7600680df0052 0x294006826302c9 0x16e471c801d0173 0x98c05f82410cfa))) (q (q (w 0x29412680df001a 0x1d9a00ec7ab0052 0x48c01a84d5179a 0x98c29580290bfa) (w 0x3406f80ff014a 0xd40f580b8806b 0xa405f824104d2 0x147c052800d04c6)) (q (w 0x37a00ec01d01be 0x7600e80290392 0x5cc257802d0eed 0xb628f800d0052) (w 0xc3c1c486e516c5 0x6bc3088ab5061a 0x147c12c824f0f26 0xd403b87ac806b)))) (q (q (q (w 0xb407f80290cfa 0x2940068263003a 0xa40f587a301be 0x37c01481c901be) (w 0x2a743d0401d8792 0x1c3d3851f0f3e 0x7601480df003a 0x19f43d683b90c21)) (q (w 0xa43d3800d003a 0x1e9a006c0df000e 0x37c00380290392 0x792006c7a5001a) (w 0x762558b7f17d6 0x32016c0e31b09 0xb425040358c62 0x7cc31c402d8ce2))) (q (q (w 0x1843794077801a 0x1b403c800e80c3 0x1e64aa877e80db 0xb542d640a5801a) (w 0x9ec3c440b98956 0x29403b40bf8f2a 0x1ccc069812c81bf 0x2e2c25582d50206)) (q (w 0x140c05f80ff801a 0x3fc3c7807701be 0x122430940bf80ee 0x18e43d1815901ff) (w 0x306a05fc0bf001a 0x48e3d781590a06 0x2fe3d080bf0f51 0x2a3409ac5f71541))))) (q (q (q (q (w 0x57e0068a4d0952 0x3254251895d1111 0x12a416a81030112 0x13545ff848682cb) (w 0xdc42548b190a6e 0x140c3d081650082 0x1a3c71783e702be 0x1dc05f8631149a)) (q (w 0x1e7a03bc7a9001a 0x89c6a78869061e 0x155419d81310f46 0x254461e40bf8682) (w 0x3c20487b1017e 0x35d467180fd0766 0x12ac5bf84a117d6 0x18c4024815f801a))) (q (q (w 0x1ea40068639001a 0x1403041658f42 0x10cc5a78141002a 0x5642787e4800b) (w 0x36942ac8ae30321 0x1f5c51581ff1afe 0xd046d582270aaa 0x195400a884f02b2)) (q (w 0x3431887a90bfa 0x1ec200ac16500ee 0x18e40064035806a 0xd3200ac01500c3) (w 0x129c3f1878501b2 0x324c3d8800d109e 0x1e40068c9b0852 0xc3433a40d9801a)))) (q (q (q (w 0x364459414190c2 0x1dc31c800d094e 0x1f404d40d9801a 0x596255889b0c1a) (w 0x5ce038809b001d 0x3643bf81650019 0x2ae055867481b3 0x344c07181410f3d)) (q (w 0x129c4598c9b0852 0x1dea0a0c00d00ee 0x5963fb84bb1b7a 0x3741be89fb0ee9) (w 0x1e8425d84f51b7a 0x1e8c07184a702ca 0x3640a08aa10f5e 0x10a4649841f1a26))) (q (q (w 0x3425388b31936 0x506006863900ee 0x29743b4806d0155 0x38c3d4844317da) (w 0xc9c06c8c5d19b6 0x2ae0a081f3007e 0xa1403680911aa1 0x3c0718bed0ed2)) (q (w 0x36459b8e45094a 0x7cc0a0803f064e 0x1e8c3d787a90156 0xfc1628105076a) (w 0x340f9832705a2 0x1840a080d9021a 0x42445c83e680db 0x293425480c70276)))))) (q (q (q (q (q (w 0x12a45f58a8d001a 0x1b400680e100ee 0x12a45268a8d026a 0x28aa036c00d00da) (w 0x1e40f940ab99be 0x19cc6d54079801a 0x1e84323807900da 0x1b429f80350f52)) (q (w 0x3744fd406d83e6 0x18d401a87af0f56 0x1b42538d131542 0x1b6030800d03e6) (w 0x2a2a00ac0150f41 0x17dc09d88891172 0x127403cca4d0952 0x3400a80c78952))) (q (q (w 0x1da452e8d40802b 0xa1c1ea877f179e 0x218206cc3850cfe 0x36425280e304de) (w 0x2c8c33f879f0f46 0x543d480c700da 0x6942bc4015801a 0x12ac25080e31292)) (q (w 0xc4c00240d9801a 0x36ac1a080bf0aaa 0x1dfc3d087a302b2 0x17f43d8879f01b2) (w 0x85416e85e70c62 0x1ea40068b2900da 0x28844a44015802a 0x5600a8060817f)))) (q (q (q (w 0x1428b8b390321 0x1b42fe86550912 0x15541a0833b044e 0x25543bf8d4f0262) (w 0x255402087a3001a 0x1600a8035001a 0xc9c16882ff069d 0x1e84143867f1646)) (q (w 0x1ea400a806d000a 0x3431c800d018e 0x22cc27a8a06800b 0x1407084a70392) (w 0xb2002c00d00da 0x34255879f0d1e 0x1daa00ac0350c8e 0x24c3f187d710c6))) (q (q (w 0x74186832310c2 0x3c0718385002a 0x12ac5f584a101fa 0x345bf8d75000a) (w 0x12241d983e10272 0x2fac5bf810d000a 0x2dfc03c800d0956 0xe146554015801a)) (q (w 0x1e1400ec92900ca 0x1442787e30fae 0x3406380150f52 0x1f8c50887de802b) (w 0x33c40ec8926805b 0x172c3d78a111002 0x1ec4016894901b2 0x38c5bf83850c62))))) (q (q (q (q (w 0x12ac31a83290942 0x3400a8b29000a 0x20945088826805b 0x18c431a802d1042) (w 0x743bf8005001a 0x3459487a3000a 0x563d487af002a 0x54052801d0f45)) (q (w 0x3406387af000a 0x57c3f940158f52 0x864430830d15ce 0x38c00286310f3e) (w 0x7600684ab0942 0x2a4c1d98c0907a5 0x7433f8b230502 0x12ac5bf8beb0c6a))) (q (q (w 0x12400a8005001a 0x1e8460c8004803b 0xb442787d6805b 0x1e7c04287ac8093) (w 0x1e7a036c67f000a 0x1b456281cd173a 0x5400e8049000a 0x1dfa00ec00d018e)) (q (w 0x3400e8955005a 0x7400a8a9d0f46 0x1843d4800d018e 0x54c2188a96802b) (w 0x37c0328115159e 0x344c07184a7000a 0x540068c9b070a 0x3400a80e10f46)))) (q (q (q (w 0x2e40e182c0800b 0xf4200ac2d50206 0x40c0e186ab1baa 0x1dfc03b84ab05aa) (w 0x76002851f001a 0x21744bf81bd1ba9 0x1dfa016c0970402 0x3400e8327002a)) (q (w 0x1e8200ac1f3076e 0x1400a83b70246 0x21744b08dd4803b 0xa1404b816b015e) (w 0x1adc29c87790862 0x140c5c28c490516 0x14292852307ce 0x12601f82d1001a))) (q (q (w 0x1da4624828b0059 0xc9c024815302ae 0x3400e82d1007e 0x14292852307ce) (w 0x147c3d4801503e6 0x6845c54015800a 0x343bf82d5020e 0x7600a81f3076e)) (q (w 0x26fc11384330de9 0x36ac1a085550a72 0xfa428f87a10082 0xd4292852307ce) (w 0x1adc08680150bfa 0x1ea400e80050a06 0xd3a00ec0050a3e 0xc9c143867f07c6)))))))) (q (q (q (q (q (q (q (w 0x7cc00a801d05a2 0x1eaa00ac00d0c72 0x29ea00ec6351422 0x3400a802d9bfa) (w 0x243a00ac00d0c72 0x343d1877f0952 0x14292852307ce 0x543d14035802a)) (q (w 0x38c03c84a2807f 0xfc25480350222 0x117c5a4403f801a 0x13f403c88db17fe) (w 0x1e8c3b484a906e2 0x149429183e702ae 0x140068035007e 0x1428f87a9002a))) (q (q (w 0x40c49d8cd0800b 0x33bc6d48868802b 0x1eb450c85cd1c7a 0x110c3d9850d0f4a) (w 0x143d94035970a 0x445e3879e807f 0xd8466887210cae 0x2cc438c8cf908fa)) (q (w 0x159424487a509ba 0x3912024c50d0886 0x13c03883c5070a 0x173400a879e80c3) (w 0x131428187ad006a 0x14ec5c284dd09be 0x143402480050886 0x14ec26f8b850a0e)))) (q (q (q (w 0x1e9401f877f0886 0x563d180ff0f5e 0xd65f48a3f1175 0x1ec4024c6850ab9) (w 0xd403bc7a100db 0xd629d84df0a1a 0x2dcc437818d0d31 0xb54081812680f3)) (q (w 0x436a8078810b 0x14345f48b311bf2 0x1b203cc0350a5a 0x1e8424086230c9e) (w 0x1dfc01a852d00f2 0x2c7201ac03f002a 0x10cc437871f067e 0x1b65f48a3f0a72))) (q (q (w 0x1144b781ed1575 0x514007820106ae 0x2544698127018a 0x20c06b80b10122) (w 0xa1c0b380490ef6 0x1e84022c5fd1136 0x156a024c5390862 0x1e4418683610eda)) (q (w 0x310445483750b3e 0x1d9c3cb86850606 0x9dc03680490f0e 0x14dc222843309aa) (w 0x542fe80350a72 0x1e8c07f87a5007e 0xd67208b9e802b 0x126093809111a5))))) (q (q (q (q (w 0x20c0a38d470109 0x70428e407985aa 0x1da43cf810300f2 0x24e16a82c480f3) (w 0x56c0a9884f00f1 0x10600a852b0082 0x12642ea80ef12dd 0x199432287af0f42)) (q (w 0x40c049830d0cc6 0x14bc26e84d70f3e 0x213c01f8041002a 0x10426f807680f3) (w 0x184042407980f2 0x54c28185310f3e 0x1fd4041817080c3 0x2194022408591a2))) (q (q (w 0x111422180850f42 0xd403085350862 0x11601f8dc90f02 0x30d4051835b142d) (w 0xc6c6d48609150e 0x32c32e87af0632 0x1866e485310a0e 0xa1444d80490165)) (q (w 0x110c46887f50106 0x54c03085350862 0xfc6e48035008a 0xd44328076806b) (w 0x10400a8079007e 0x1a5201ac7a30efe 0x3d435984851092 0x10666c82911c8e)))) (q (q (q (w 0x1c1418e89410545 0x174c53a8cdf190e 0x11666f8a75150e 0xf1c16889b50f61) (w 0x14bc26f80450f5e 0x5640ab87b30a66 0x1400a8153006a 0xd400a8a4911ca)) (q (w 0x155c67c4015909e 0x18b4152871b0e4a 0x6e405d86df0dc2 0x191467785cd03a2) (w 0x1e9201acccd0522 0xb4c0564015802a 0x18c238877b0396 0x20d441c85cd0886))) (q (q (w 0x18bc3f2868b100e 0xfc00a80050a56 0x110c59e8cc6808b 0x240c6e487af0c7a) (w 0x1e8c024c4df04e2 0x20c2022c03f008a 0x18640488371ab2 0x20aa03bcd590f55)) (q (w 0x260a03bc0770696 0x17342d1836b180e 0x1dc40288031002 0x1400a804500c2) (w 0x57413285c6808b 0x37e42e586c700aa 0x39242838cd10dee 0x154c6e4853b0a6a)))))) (q (q (q (q (q (w 0x34f42e9806f0886 0x18c2a987f708e2 0xb4c0e540618886 0x18c3bd810d00c2) (w 0xe41b1811a80c3 0x364c49480639b2a 0x1243f280610f2e 0x14221862f0d16)) (q (w 0x11424480150a56 0x87c3d187af007e 0x321a022c7a3002a 0x126286852f127e) (w 0x137426b8db11315 0x1860248abf0ac2 0x10ec298893f07bd 0x8dc1e2406f8a0e))) (q (q (w 0x18447240778782 0x2160c0847e80f3 0x240438180f70179 0x33e4434822f0c4a) (w 0x36c42b085e1109a 0x1d745848717026e 0x1c7c37c86c50d76 0x2afc26e84d7190e)) (q (w 0x24e024806d0a66 0x1b0c34b80f706d1 0xd8c23e80550d3e 0xf041e286eb0dce) (w 0x36c42b084130bbe 0x1b455f85330126 0x1da024c4d70092 0x140c283806f1676)))) (q (q (q (w 0x5ec58e406f8206 0x240402a81a903c6 0x2afc38f8b091bf2 0xefc0bd81e280ab) (w 0x288c51e8947066e 0x14d421d80550c86 0x33646e4806f00da 0x122400a80790092)) (q (w 0x43401f80450bfa 0xe244cb40558f3e 0x1ec2036cd810bb2 0x1be00a84df0472) (w 0x225443281f9016d 0x43401f80450bfa 0x54037808500aa 0x1e44709878680ab))) (q (q (w 0xa54381406f8f2e 0x2b3c6ca82a30722 0x1b40378a5f0a66 0x135c26f84d500c2) (w 0x12660c804880c3 0x297c2998063159d 0x184024806f1b26 0x17f426a84df0696)) (q (w 0x5401f805511ca 0x213c3d180450912 0x12666f8414808b 0x2bfc388836f151d) (w 0x35fc505875502fe 0x7ec1498da51a66 0x15626c84e10c7a 0x3e2030c1030efd))))) (q (q (q (q (w 0x95c30440639552 0xbcc47d814a80db 0x2c0b58a770122 0xd8c712406f81ba) (w 0x1e61c4851280ef 0xbba042c5d51b69 0x3a2048c4af0d12 0x24e18d889f199a)) (q (w 0x192c315892107e5 0x25e48e8481090a 0x3052052c4ad19c9 0x3c04081f70056) (w 0xe946fb402b827a 0x2b606480708103 0xdcc263807f033d 0x8940f040b18b1e))) (q (q (w 0x96c27340b38356 0x15e205bc50f108a 0x2d6205cc1c3057e 0x280c3be40c7982e) (w 0x13d465340c98d12 0x35e02b869c8197 0x164a06cc4b71b45 0x70c16340dd85aa)) (q (w 0x1a040a640df85aa 0x3be2f783a081d3 0x27a038c0fb00e1 0x84c04a894f007a) (w 0xf60a8829f0406 0x245424b84930eb5 0x142c62a829101da 0x27e12f8750812b)))) (q (q (q (w 0x2d7207ac52d0e19 0x35da07bc5050a12 0x2fa07dc63d1b62 0x24a05fc6e71b66) (w 0x36ca049c2910466 0x17d407c40ff9c8e 0x10bc2858113078a 0x110c15182951282)) (q (w 0x337c37384e70d6a 0x174c286865e820f 0x41c496887a8213 0x2a0415341158886) (w 0xf1208ac443022a 0x1eba08dc0530bea 0x33e208ac84f022a 0x106c286871b07e2))) (q (q (w 0x243447a8b85150a 0x4543d781590886 0x14c1e241158f66 0x38f408341238722) (w 0x1ebc22185cd1b52 0x382c1fa841a820f 0x5642e6890d170a 0x4543d981070f5e)) (q (w 0x41e3bf87a9109e 0x1d42022c0450f49 0x170a08ac963006e 0x37d2093c2531b32) (w 0x1b8c364816301aa 0x49c551891719be 0xa206ac0650c7a 0x41c098c7b10c62))))))) (q (q (q (q (q (q (w 0x4de00287a6826b 0x4643d6853f0f41 0x7cc09a8107026e 0x36c3ed41198f5e) (w 0x36c3d34139909e 0x195409a8139055a 0x41c002802908f6 0x125206dc7af0232)) (q (w 0x221c078814f021e 0x110c61d83c50a0a 0x4d43d387af071a 0x36e06d8107000a) (w 0x3c600180f91989 0x36e3bf80db0f51 0x1e9450e83611c09 0x1fb2083ce2b0f62))) (q (q (w 0x337c05f410f8ee6 0x245c4a28de315a2 0x13cc03741198c7a 0x2d41f3800f0ed2) (w 0x28a44e18d8d1b9e 0x444029805d01c6 0x129c4b889ab022e 0x10c42818a9680df)) (q (w 0x18f42ea887b1106 0x46403787ac826b 0xbd43b4406f8f66 0x1a3437d84a709ea) (w 0x1be323806f0f42 0x1b34424805902c5 0x337c2da86eb017e 0x1ecc31e8ad1148e)))) (q (q (q (w 0xe1464d40598a56 0x21140b1850312d6 0x14ac37584e70d9a 0x18f448b813519be) (w 0x129c037805902a6 0xbd43e640598f66 0x1a343d9886509aa 0x129c3238059066a)) (q (w 0x18b202cc7a700de 0x27f423a818d0e6a 0x14c02e8a29052a 0x245c5ba8111022e) (w 0x16408c87a50c7a 0x1082037c10701b6 0x20545ba8831057e 0x16403780bf906e))) (q (q (w 0x9e2037c0db020e 0x21ec08d8c7d0dca 0x245c223896b00ee 0x220a03bccdf0c7a) (w 0x29cc2ea8d4318da 0x1dc0b186c90b32 0x1e9431e89171096 0x36c295806f00b2)) (q (w 0x350c0904119820e 0x389c12f83370622 0x18f448b811917ba 0x1bc06d810700b2) (w 0x36c0838059017e 0x1be66f814880b3 0x16205fc2911242 0x35200ec107003a))))) (q (q (q (q (w 0x36c29587a500ee 0x1b346ce816280ef 0x34ea06ac6eb1456 0x232c50a892d052a) (w 0xdc21a8df91452 0x358c4b1817f199a 0xedc0bb80d504a6 0x337c6d88b751096)) (q (w 0x20dc40a8799109e 0x14ac52f801d00ee 0x164032810701b6 0x58c1328114803b) (w 0x337c08986eb0d9a 0x2834467405980ca 0x21dc4f68435087a 0x279c15340779c7a))) (q (q (w 0x226440940d59b22 0x337c3e182a6822b 0xa4c27386608233 0x173442782a30c4a) (w 0x216c32180788237 0x1e62e683151a96 0xee2b7803b0ae1 0x1bac3a080790b1a)) (q (w 0x46c03ccd8f0ac2 0x35429580770b9a 0x1e62e680788237 0x46e00e811b01b5) (w 0xa8c31482930075 0x43e087881c8243 0x4d62a1801f0fcd 0x63208dc11b0f65)))) (q (q (q (w 0x1b4c35880f181e2 0x58c15286c90d8e 0x365c22386290722 0x213c2738e3d137a) (w 0x168431e891717e2 0x4e666f86131ad6 0x18f448b886700f1 0x46c29587b30272)) (q (w 0x15d203cc01d01b6 0x1d4208dc3910362 0x1dc2e6811b01aa 0x7406d87b30a56) (w 0x554273407780f2 0x49c52f8cdf00b2 0x2fc4072863d122e 0x1e403b87b300ca))) (q (q (w 0x7600e80db0a56 0xce412a85ff0075 0xa8c2d3862904da 0x7609b801c80b3) (w 0x1de36e8a570d2d 0x122440f86311079 0x36e2c087b280f3 0x2fc44508d9709cd)) (q (w 0x36c00e411b99be 0x1eaa06dc131003b 0x74014863517be 0x188c686401d81b6) (w 0x7600e87ae8053 0x224206dcb0d017d 0x4c62738845138a 0x16bc07380770ea5)))))) (q (q (q (q (q (w 0xac408985f307ea 0x1946e9892f1b62 0x365c44841379a4e 0xcf4450898b10d2) (w 0x337c1c68283143e 0x7600e877e8273 0x245c6fa823d0ea1 0x4ee66f884b0c7a)) (q (w 0x50640680151015 0x820a2c03f0f4d 0xb441b381ef180a 0x860e182dd050e) (w 0x1440e41478f42 0x70c3494149907a 0x19454a88f28297 0x5360c089fd129a))) (q (q (w 0x82c3d681470f4d 0x41c00e81f30f52 0x19416f80da828f 0x36e0a381070f3e) (w 0x18f4539831f03c1 0x29c41388054829f 0x53c16f820b0262 0x337c098405580ca)) (q (w 0x1940a782df02a3 0x1543d4415b8bfa 0x742fe8107055a 0x1f1202ac14701b6) (w 0x337c2da83531b66 0x75469140db85fa 0x51e29587a10d12 0x291c344828701b5)))) (q (q (q (w 0xb8c3d0863d15a2 0x7408380551b5a 0x18745e080c881b7 0x36c3cf40c98d12) (w 0x57e2ca87a081b7 0x15606d8055003a 0xa54164842f1939 0xc4445082a30dce)) (q (w 0x1eb40e18bdd061a 0x17d41e1416584be 0xa542ac842f045a 0xa8c15386e716d2) (w 0x19341fa825f1142 0x1520b5c8650c7a 0x15608380db02ca 0xb7c2fe80bf02a1))) (q (q (w 0x194083801d029e 0xcdc0a640bf80aa 0xfd41888b691a4a 0x2fc3268bdd10ca) (w 0xb7c0a781f3055a 0x742fe805500ca 0x164a02ac1070c7a 0x2fe3d487ad0a16)) (q (w 0x1fbc3dc82dd0d25 0x2fa06dc2ad0fe6 0x7402a80db05a2 0x740f9815f03e6) (w 0x2fc693815a817f 0x15600e8055020e 0x5aa05fccdf02d5 0x1542fe8bdd0622))))) (q (q (q (q (w 0x1fb202ac107003a 0x51206dc7f9000a 0x14fc0f9414d80aa 0x5463d687a10f66) (w 0x15e202ac0550f65 0x179c2bb879f0386 0x743d682dd00aa 0x41c0a68137029a)) (q (w 0x5202ac01d0bfa 0x1ec43d387a90c62 0x22c408a4137876e 0xa341db801f0c62) (w 0x1e8409b801d109e 0x16a409180f0803f 0xc8459789030876 0x1a7c36a8891108a))) (q (q (w 0x337c37586e709ce 0x18c08940f19142 0x1bac373869f085e 0x27f41528629075a) (w 0x3c42c683ac80c7 0x337c427863d00c6 0x1ea400f80551142 0x167c4238a7880c7)) (q (w 0x176428984c31b42 0x1bac44888450e82 0x3c6295863d09ce 0x176c448858d1379) (w 0x228466f868901e2 0x74031884f050e 0x27200fc01f00aa 0x224442287410bb2)))) (q (q (q (w 0x1e82031c4e70dd6 0x356a00fc145003e 0x2aa204ec225062e 0x29043d840f18b1a) (w 0x9e25380268247 0x17f400f80bf020d 0x1f9200fc145003a 0x4e4091408f811e)) (q (w 0x14c6c540bf800e 0x1b4436b86910e22 0x271c01b810a80a7 0x18a43158c9f0ae6) (w 0xde1c6818d054a 0xe3402e8e010785 0x41e3e482b080bb 0x118c02e8053006e))) (q (q (w 0x1c1c68cdf109e 0x1c2fe8123192e 0x15400e801f017e 0xde0788750803f) (w 0x14e0bd8d911ac5 0x2cc02980370225 0x7c02a814500ca 0xb846a68114806f)) (q (w 0x9843cd815302aa 0x142c1ef813914fa 0x10c400385fd143e 0x30e41f5883f0a06) (w 0x14e1c68acf1972 0x1e43de8d4d1025 0x2f8449787a91482 0x297c0a98531196a))))))))) (q (q (q (q (q (q (q (q (w 0x20fc2818431000e 0x2b3c65c8c3907d6 0xdc2fe8053071a 0x1dfc00e8055003e) (w 0x7e1048bfa803b 0xde31e8cdd0369 0x2eea029c1051851 0xe3449782a301ea)) (q (w 0x323c1e04055800e 0x1ea02ec43b09c2 0xc7c47f4065800e 0xda03cc63d14e6) (w 0x219412f831107ea 0x1f7a01bc1b71ad6 0x1f5c3f087db1592 0x1ec05c87aa80f7))) (q (q (w 0x2fe07c849680f7 0x3c647b8e4719cd 0x44207aca250c15 0x43c40b410b961e) (w 0x48e08a880c821f 0x3e2036c44900d9 0x24b42e141378006 0x45c08580688273)) (q (w 0x53659885310d52 0x43c00281351051 0x3fc48241358292 0x379c07c40ff862a) (w 0xc05f41498d3e 0x1fa401087d6817f 0x1e7c07987a082b7 0x1fbc01087dc82bf)))) (q (q (q (w 0x59607087a88043 0x2cca0b5c9770b09 0x241444081a50a06 0x743d14171862a) (w 0x13c1bc879e82ef 0x2ba407184a90226 0xbac1bf879e809f 0x213c0bb87ad074a)) (q (w 0x5de13e87b108de 0x5f63ef80f30fe1 0x328a0bbc1770f61 0x5fe07689490486) (w 0x142c0ac8c550839 0x64e002815e8323 0x4862e680d50241 0x36ec6cb85f50731))) (q (q (w 0x38f421f84370272 0x4e60bb801d0242 0x64a0bec62f02f9 0x514427801d0272) (w 0x178a09cca0f0f4e 0x14bc4b641938b1a 0x64c15188e50c4a 0x5dc2448a410327)) (q (w 0x37f40be419b803a 0x18c4427800d0336 0x202a09cc01d0272 0x24b44b6417d8326) (w 0x5120bec17d0a16 0x3ca09cc4890272 0x27e4047881f02fa 0x18c4006884f0272))))) (q (q (q (q (w 0x1baa079c177003a 0x21bc088810b0292 0x122404e815919be 0x2760bb80f3109e) (w 0x274318811f1029 0x5642448005109e 0x1c3fd409d81e6 0x27423740f38ffa)) (q (w 0x18c4006881e813b 0x1fa444987fe823f 0x134c151413982ca 0x2d6c1f78c6c8293) (w 0x38f41a186650c42 0x484112887713da 0x122432a815f0b9a 0x17d428d89f08243))) (q (q (w 0x48c427812082cb 0x18c408a41218272 0x43e16b810f000e 0xf6c1b641158242) (w 0x1bac273871115c2 0x6ac6e289ec8243 0x16c059875082fb 0x28720c9c0d50002)) (q (w 0x17340be41218242 0x5f466f812082fb 0x57c2e680d50326 0x4e409180e50caa) (w 0x3560878489022a 0x176c0d588770439 0x4546fe80d481cb 0x35409a80da81ab)))) (q (q (q (w 0xe6206ac10f0912 0xee01d8c370bb2 0x407c84970c52 0x1bac38d869f0006) (w 0x36e66f86e30db6 0x17d455480330ae5 0x18a414a869d0067 0x337c37580db0546)) (q (w 0x28a4352811281b7 0x18a414a81850066 0x21bc0aa82a3054e 0x1c6c01d403381b6) (w 0xee37186db0dd6 0x354244884f0065 0xee0b2803a8067 0x740bb809d0065))) (q (q (w 0x144c38c873e8067 0x190c2b7841116a6 0xc5c33086650c42 0x35424480330bb6) (w 0xce0bb801d013a 0x45c08580e701ad 0xcc23740d58222 0x1e7401881488067)) (q (w 0x165a06bc111022e 0x1a7206dcb61009a 0x153c2af816513fa 0x36c43758e050302) (w 0x11bc07280db19be 0x740bb809d0066 0x20a407088148067 0x36e08f80051012)))))) (q (q (q (q (q (w 0xcc06d80070289 0xce3d8801d013a 0x1eb4027c04f0f4d 0x27600e87a3109e) (w 0x288c114853d1205 0x4da06dc891108a 0x53408581110d6a 0x220c03685311662)) (q (w 0x139c2ea887b1b6e 0x228466f863d01b6 0xfcc2868ba680db 0x6ec492801b11e2) (w 0x33dc1538473090a 0x2743d28d1d09be 0xcc31e801d1142 0x2ba428083788037))) (q (q (w 0x1eb43d3879f0952 0x211204ec01d0f46 0x213c2858e170092 0xcc10580330036) (w 0x2052072c1510037 0x7143d7410b801a 0x89c42780aa821f 0x5646d58c750aaa)) (q (w 0xcc00d80e5022b 0x1eac31a87a48037 0x47e16c837681cb 0xea036c84f00d9) (w 0x18d43d5854f075a 0x18f442788a119be 0xee00e80330036 0x33dc15381bb0805)))) (q (q (q (w 0x1b43d28d1d09be 0x18f46c0801d1142 0x51400d803b0066 0x89c10580aa8077) (w 0x36ac63a8555109e 0xee019803b02b2 0x211471080950091 0x18f470b850b0416)) (q (w 0x2ea400982a680db 0x25662c8111022e 0x4ca055c4e112f9 0x11dc31f84cb18aa) (w 0xfb407a41218a0a 0x1bbc13580ab0242 0x1bb4375869b0d86 0x333467d82a281eb))) (q (q (w 0x3d449785d10a66 0x2544b28cdf02ae 0x256019801b0076 0xcc04a85a70561) (w 0x142465c8538812b 0x123c3148c3681eb 0x11340098539054a 0x1b841068ba90e56)) (q (w 0x138426c80ab0dee 0x3d408880eb022e 0x1cbc70782a48247 0xf7a009c0570026) (w 0x4c5d486a50882 0x14ec282848f1aca 0x1b407a81230a6e 0x39c075811719be))))) (q (q (q (q (w 0xa9a009c84f0222 0x2ac3508a7b0312 0x15bc2ee86e280af 0x210420c86270db6) (w 0x313462a80570726 0x1c036810b0a5e 0x41c0098cdf109e 0x2ae0c481e880af)) (q (w 0x1a414a86a70179 0x122c08980ab0d4a 0x1a61cb8505091e 0x113409086bf0e59) (w 0x1a429a8aa714fe 0x41c66f806d1aca 0x1a45ad8c8280d3 0x42c02b8a7b0a9e))) (q (q (w 0x4c0ab800700da 0x740198095020e 0x1b408a801b0076 0x4e019801b0076) (w 0x1e8a00dc6e50f49 0xee00e87ad009e 0x1ba451482951af9 0xec3d280d70f3a)) (q (w 0x44408b8031109e 0x740a280330c7a 0xee427809c8063 0x345c0538017054d) (w 0x220c11884c90a26 0x29cc2ea85c302c6 0x1b4c37187450d96 0x3e435986bb0d6a)))) (q (q (q (w 0x41b5879d0226 0x337c083863d0006 0x88c2fc807a8003 0x220c43680490812) (w 0x136c04284e31122 0x1f0466f81070caa 0xe2fe87ad028a 0x1a6424285a50329)) (q (w 0x43e080031206 0x41c01d884f0f4a 0x7400981450066 0x56c40140018062) (w 0xa1c06440038ffa 0xc01084670f42 0x1eb43d382dd109e 0x51401980010f5e))) (q (q (w 0x1fea000c01d0026 0x1343d34003828e 0x1aec05f818c802f 0x1c5c38e82a50da6) (w 0x17d44de83990c52 0x213c08d804918fa 0x35ac2d08bf1020e 0x1340014021828a)) (q (w 0x73c3ea40038f52 0x12b45de85450d12 0x1ea43d1813d08ce 0x140c4c180d702a6) (w 0x176c44888830456 0x337c001884f00c6 0x843d787a7020e 0xcc00e8001028a))))))) (q (q (q (q (q (q (w 0x39c34b40018026 0x354051811301d6 0x2a9c377860b04d6 0x341c37586e70d36) (w 0x252c4ad8d0b06a2 0x18f466f81070b42 0x337c42780b701ca 0x1f72001c007020e)) (q (w 0x208c3f788290a7e 0x202412887d68043 0x3a43d940318fd2 0xc601887a103aa) (w 0xc01080070216 0x1f5a001c84f0bfa 0x1e7a010c7e90032 0x13e3d0803b8032))) (q (q (w 0xc42780578f52 0x40098033003a 0xc6424b80c68007 0x3b42b58cff148e) (w 0x1a631e82911a36 0x123c314849705cd 0x1b54376811b137a 0x168439183df19be)) (q (w 0x272c48b8d6b1b6e 0x18f45f88c1f0b9a 0x1a402b80690506 0x42c01887a880af) (w 0x15c42785fd000e 0x1a601087fe8063 0x290c0ea80a90801 0x13c3f788290fba)))) (q (q (q (w 0x15c42780310f5e 0xcc00e80010006 0x3ac1cd40018026 0x143c23b8af70922) (w 0x196c08c400387ba 0x1c6c39c800309ca 0x35ac08e89170b4a 0x18f412f886514ca)) (q (w 0x5e408f87aa8063 0xac4153859f0b42 0xc43d180070216 0xac466f80588063) (w 0xc6427803116f2 0x1c7439d800309c9 0x1c66f81070dda 0x21946b583f504be))) (q (q (w 0x1eb408787b28007 0xc42787a30f3e 0xcc00980010062 0x31343a64003803a) (w 0x2da40c488690a1e 0x219c66f8107054e 0x21946b583f50506 0x281c35640578062)) (q (w 0x12cc27a87b30196 0x228a02cc7af079a 0x12441f382050a06 0x7041c283a303e2) (w 0x1d40078ded07ae 0x1ebc066813d08ce 0x1643cf84b31c6a 0x135431581790f46))))) (q (q (q (q (w 0x213c49782a3054e 0x15c3d480070216 0x400980310006 0x1e8a001c01d0066) (w 0x3843d34017802e 0x156412f81188063 0x41c1588a1d054e 0x7400180170cb6)) (q (w 0x4c3d480330002 0x1e8a000c003028a 0x350a001c01d0062 0x6040d986e504ca) (w 0x41c66f82a704be 0x1e94009c92f09c6 0xc61d2816a802f 0x31b2027c01d009d))) (q (q (w 0x272c0318db71bbe 0x337c083863d0b9a 0x1eac01887ac80af 0x1e7c2fe84ad0caa) (w 0x14ac02787c100ae 0xc3d280170f4e 0x16da00bc0330002 0xc6442806f03ae)) (q (w 0x41c00b8c7b15a2 0x5e01980010c7a 0x1d0426485d30a25 0x139c37588451122) (w 0x220c6db8c6c809f 0x13c12985d51a86 0x337c083863d00d2 0x31ec5868030809f)))) (q (q (q (w 0x4c0278031820e 0x14ac00180170ff6 0xe0198001003a 0xa5405d811b0e1d) (w 0x1c6434b81110732 0x36dc2838b310a62 0x21ec02d80511106 0x36c273814f0baa)) (q (w 0x4245088cdf020e 0x288c3b240138c7a 0x139c6c08c89155a 0x1e42028d7f0262) (w 0x25a00bc63d0302 0x5c3d284df020e 0x1ea410580130416 0xcc00e8001005a))) (q (q (w 0xcc00080310006 0x1f7c00c87f08007 0x41c0d940138c6a 0x2194326825f07ea) (w 0x4e31e8dfd0026 0x305c34e805b00ed 0x1bb43738bf10e4a 0x27c66f80490dd6)) (q (w 0x5e31e89171ba6 0x144402f8db70895 0x96c09385d510f6 0x337c04f80b7002e) (w 0x284431e89171ba6 0x28140bf852b0026 0x7401980010006 0xc40248d1e8027)))))) (q (q (q (q (q (w 0x4c3d48e170322 0xe00080330006 0xb40854013828a 0x40018013000e) (w 0x10e471840018efe 0x14d4441883b02ba 0x1b1c3758b2f0a6e 0xea43a540038d36)) (q (w 0x12cc09e8075182a 0x2e0c57a87068027 0x4040b940179822 0x6644d884301fa) (w 0x162c45b81a30665 0xf0200ec2870d12 0x2016cc7d1a2e 0x1e9c3d6879f0022))) (q (q (w 0xb540254011909e 0x6600c80008063 0x1e7c00088d701bd 0x1642005c0130016) (w 0xda009c00105aa 0x4c3ef87d7080a 0x1ea40058bdd061a 0x1ebc31887b10022)) (q (w 0x2e00880070f4a 0x235c03e88c50e61 0x12d4086878101be 0x1f52009c0010f52) (w 0x19543d48013003a 0x4e000810d0f02 0x4c3f185870fe9 0xd9a009c0010f52)))) (q (q (q (w 0xb740e180df00e2 0x4c40889d313f2 0x400384890016 0x1e82005c84f0022) (w 0x4e3cf80010b0e 0x2e00585810021 0x7600081a10f65 0xf9c37f81530cdd)) (q (w 0x238433e85e71226 0x12d416e801d0fce 0x213c3d780010216 0x1c005810b0c62) (w 0x1e8a019c0110f52 0x1da43d887ab0ec6 0x18c404380328093 0x44003800b0216))) (q (q (w 0x2c003810b0026 0x2e42780110f52 0x10a4690888d03e9 0x70c05c885300ce) (w 0x1f8a019c2bf05aa 0xc4019404b8b02 0x4ac056812e8063 0x18d400540338002)) (q (w 0x1eb400880070f4a 0x40c39e812c8017 0x2d343b0879f05aa 0x4600087a70956) (w 0x1e7c000801d0061 0x1e7a018c0110912 0xafc018804f8296 0xc600885650016))))) (q (q (q (q (w 0x1a8c04186831669 0x1eac3d780490886 0x70c00087b10f46 0x43cf82d5003a) (w 0xc431885650016 0x10145328036803b 0x3743ef87d7011e 0x4018801d0a16)) (q (w 0x442b2800b0912 0x34640778c48803b 0x70c16388d70f66 0xbac000879f05aa) (w 0x74175804f003a 0x213c2b2800b0022 0x1e9c25580188023 0x7600887a08033))) (q (q (w 0x1eca018c16701b1 0x213c00e879f0a7e 0x142c2c987d4806f 0x1e042b2800b006e) (w 0x40868011109e 0xdc28589a88093 0x443c085650016 0x59c4278287021a)) (q (w 0x1872027c0490002 0x10ac20f824b068a 0x17a40df857b1a42 0x1224027897f02da) (w 0x434008884f0f02 0x12414382dd0002 0x13c2c9804a809f 0x159400580370a16)))) (q (q (q (w 0x434008884f0f02 0x8443cf404b8002 0x1e0402586350112 0x40868011109e) (w 0x164c3f240498092 0x142c42787810092 0x2c000810d0c62 0x4601b80110aca)) (q (w 0x440b380190001 0x1faa008c001003a 0x3471b8be7000e 0x442b2800b0f4e) (w 0x2b4401488188033 0x50466f80ff0c5e 0x207c18a801f134e 0x643d880f313f2))) (q (q (w 0x2c295800d05ba 0x3c200ec0110aca 0x142c51a80431bba 0xa618a800b046a) (w 0xd426e809310d1 0x206c02084430932 0x391c51180290282 0xc5400f8c0111be)) (q (w 0x643d880f3103e 0x4086801d13f2 0x2c2958291001a 0x34a200cc0110aca) (w 0x7c407f824d045e 0x2214020817919be 0x237c4d381a51016 0x27e440f8315003e)))))))) (q (q (q (q (q (w 0x43400c808905d6 0x342b2800b0002 0xfc006c2910022 0xe940b887a08033) (w 0x44006801505d6 0x3600c85650016 0x2d0a00cc0111bd5 0x22417583a50136)) (q (w 0x6400a84b10286 0x2c000800d1136 0x1e7a006c0110aca 0x3400c801518d6) (w 0x42b2800b0022 0x4644d8030801b 0x439880710065 0x7600687ac8033))) (q (q (w 0x215424a89a301ed 0xa4c676401f871a 0x8bc00f8aa90546 0x61c65089b906ba) (w 0x15200fc7a30a9e 0x1e8c014c38d00ba 0x7e427801d003e 0xb54018c1690031)) (q (w 0x1ea400084b50f3e 0x18c43d8884f003e 0x37cc27088ba803f 0x14e421c86ce806b) (w 0x54c5db80350a12 0x416a84b70032 0xde11d87a8806b 0x7cc00f87a1006a)))) (q (q (q (w 0x42020ce2b0002 0x4020801f0112 0x291c0b0401f8f4e 0x31943f987d50fd2) (w 0x16ac50f88688083 0x2afc3eb80290506 0x1045f3801d0c9a 0x342858e171c42)) (q (w 0x1aa014c01f0c7a 0x35ac432884507ea 0xabc23d8041862a 0x10c03287d68087) (w 0x1ec400f80290016 0x287c37c400b8c62 0x176419e84190db6 0x1f843eb8883071a))) (q (q (w 0xa6006850b109e 0xa43d4884f0025 0x1ec40058335003e 0xc84432400b8c62) (w 0x1f541a68abf080a 0x142c632884f0fc2 0x1043d04013801a 0x1e7c00f801308f6)) (q (w 0x400580890022 0x1e8a005c6310f62 0x4600082d5131a 0x416a84b50061) (w 0x7c00e80110f52 0xd444a40118016 0x416a84b70032 0x40058011006e))))) (q (q (q (q (w 0x37ac3d386310f62 0x4625787a88017 0x12c404481990259 0x7cc009c10305aa) (w 0x309a00cc00b0002 0x12ac01986ab024a 0x40c16a800d002a 0x56005800103e6)) (q (w 0x30c16281bd0661 0x345be401d9baa 0x2c00081f30206 0x6400a87a8801b) (w 0x344638288803f 0x2c00081f3003e 0x540088019002a 0x2e00580010032))) (q (q (w 0x112006cc010f3d 0x2222008c4ab0962 0x13342688d1913a2 0x2c643b089550a52) (w 0x40c5f184a3000a 0x34c1c040158002 0x140008c23099a 0x40c5f1870b0012)) (q (w 0x2600a800112aa 0x4fc00cc9590ed1 0x13341c0800b0002 0x2458b87611846) (w 0x2f8c4aa8005002a 0x1e840f980010206 0x5600c800a8013 0x4a400a80a10d9d)))) (q (q (q (w 0x13444e8800f00fe 0x145c08be30a52 0x7cc58c80010206 0x540e38000802b) (w 0x1e840f980010206 0x263d48009008a 0x56005824f18cd 0x1ea400480110001)) (q (w 0x36c400a87508013 0x340a240118016 0x2c0e9812b01c6 0x240b484af0912) (w 0xf4045400d8002 0x2f8c01380231522 0x13d468786310e66 0x4a400580e10c6a))) (q (q (w 0x660008169095e 0x434680b10c75 0x63c3d7401f8016 0xe1400f88a50f5a) (w 0x1534281897718f2 0x31145f784f9001e 0x1405280731b3e 0x5a425781291b1a)) (w 0x3400081030032 0x1f8012 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1245237),(1,11602063195351569213409574393212530584490365632536),(2,2089175),(3,712789),(4,123159732289589),(5,434216),(6,7932964742889053102133),(8,69823350874118),(9,968384433085423656),(10,69823350874159),(11,4381532826993217757468535107788841),(12,68010010412646869998141493),(13,64077680544471423838961708),(14,5152264411579645568763339065155624),(15,64987179260176450219155509),(16,8301935614672255844406),(17,8117540287059971874949),(18,100609676443681),(21,4888617852787141672361697098121256),(22,572025877454987332),(29,1013416026547224630),(31,1761406),(34,968390481539768373),(35,9335137992516717478033),(38,123709488177236),(41,7932969247590541787283),(48,118209782145048),(64,70126220946839223790018693),(69,7379346223155702169641),(70,563017030543646797),(72,1085491219684401305),(89,572013780679335944),(96,8302007711854148780084),(104,10268876852),(125,110016935620937509908160553),(133,14228111444),(157,314474553079696553748503838761),(162,1032278),(193,10268180532),(197,968378385771470900),(203,90718635196456),(206,968374536943902772),(219,4686036006255144214590),(234,12953329760),(249,1490997),(254,220455974060076),(258,132503634845736),(263,1139534415212847257),(269,689131016531525672),(287,69521167556555819269013545),(292,8523364150336397279385),(313,1015863),(314,72846082535912671599255712),(323,132504104607784),(333,106115287646248),(334,1085491218207932599),(340,463926289104052231),(341,846777896022474804),(358,101717106917416),(359,101717107744820),(365,101715093651496),(379,12685107252),(387,16980090932),(419,968374534258720808),(442,9445818439365111021713),(448,66498890031623331374071940),(451,8523368657784315240580),(492,628946084029577262529404018841),(514,69827377799213),(534,123708011634812),(582,65289927228437014676447367),(614,1144037465621504206),(650,572019282331312175),(656,1824008432324231172),(717,972895729965523097),(752,110621398517234025747955790),(795,1876020),(796,1744948),(819,69521425955105633276846121),(845,213858904293420),(885,222105241501740),(886,224854020571180),(892,216060075294796),(899,495452588557656105),(906,2072628),(916,65289927318514506325500039),(929,4612194980715181809705),(932,8892371098750474723463),(944,117108257235078),(998,79169199546393),(1058,69827377741886),(1068,314455812589526081664652034054),(1074,8523849820),(1076,3320765255823988736044),(1078,3542202753600629358668),(1089,69827377872990),(1095,314474552710833739215743172652),(1096,69827377872958),(1110,38386715538020300755558444),(1140,33854018585810625662386222),(1141,900803498021822473),(1157,8855464076159572877366),(1163,68727664943149),(1164,572025879736623159),(1167,328801260268757017),(1169,8412616117598292582454),(1173,1040455223679312073),(1188,30240126844950),(1189,572025879736918108),(1194,999917329071923353),(1200,13825794191),(1211,972895730301067411),(1218,9445746381770670342318),(1239,7969822190145161576581),(1282,1736791),(1320,571992889958408224),(1330,69827377897573),(1354,22542136057861),(1359,549710667369639997507639894057),(1362,68726255427661),(1385,68727664844845),(1386,69823350923296),(1406,68725181653069),(1423,563005484866117705),(1442,72846304000439192561197189),(1451,463924641380319239),(1461,69823350890528),(1473,463901001746030614),(1486,125348016988201),(1498,10000318516),(1517,106115288719412),(1521,118761685901462),(1532,7969714099905612644361),(1553,139653010940109),(1570,123709689569481),(1581,12953559092),(1590,3542202751401538994252),(1596,1040449724912705683),(1603,1837521980522930254),(1631,65289927187891973176582196),(1647,483381),(1648,123709689569425),(1666,67103352950413652806238343),(1669,572024230469533775),(1686,463904850171043881),(1705,69827377766485),(1717,8523849836),(1728,572024229798355023),(1734,1013430327178879126),(1743,7969898751338826875013),(1747,38388006891177951707627582),(1752,3557138473),(1770,968375087236694163),(1790,6778429481),(1794,2072676)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2700077 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x1e943d8813b01f5 0x1d3c15381810f46 0x337c6d880150d36 0xa9c0c08e050016) (w 0x40c00c801f0016 0xfc004800d0002 0x3c01780108013 0x400480c5019e)) (q (w 0x263d08489028a 0x12c41d381010945 0x2bf4001400d8002 0x197464387b10a6a) (w 0x1c1c0998d810c5e 0x2d5c01c86c10c42 0x21640fe86ed0f4a 0x34b40ef831902f6))) (q (q (w 0x4341488b83035e 0x17f400483350002 0x2fe2001c00b0166 0x3c05a8003018a) (w 0x1e7c5c180e31b3e 0x2c258800902ce 0x2a001c0010c6a 0xe001879f173a)) (q (w 0x462e680170015 0x12c400187af0f3e 0x1eb424481450002 0x15f2001c7a9001a) (w 0x128c0718949034a 0x425883a50b12 0x12c41ec8b9c801b 0x340058001000a)))) (q (q (q (w 0x244001c0030f3e 0x1eb2006c0010012 0x343d784b10022 0x12240a2879f0002) (w 0x1d245a2800e801b 0x31140008c790962 0x1d0c3d840119256 0xf6412483590f56)) (q (w 0x1425880110f5e 0x24000820f0016 0xc006892b188a 0x24258859a8007) (w 0x4b2001c0030002 0x13343b083810046 0x25543948be31846 0x11408182d30956))) (q (q (w 0x2400280010a56 0x163d481f30006 0x25841f38099015d 0x14c6ea83ab04fe) (w 0x3c6708977047e 0x26bc097848d0116 0x140ba84af1b1a 0x2416980030016)) (q (w 0x600081f30206 0x1e9a001cdfd0015 0xc3d540018002 0x400387a50c6a) (w 0xe2818a9e8003 0x1c52002c0010c6d 0x431c40098002 0x3600487b08017))))) (q (q (q (q (w 0x2112008c0010305 0x2f6a001c3150006 0x415540158002 0x6600082f6802f) (w 0x32fa00fc001060d 0x45da40238002 0xa600082ce804f 0x316a017c00101a1)) (q (w 0x416d40318002 0xd6000829a8067 0x9201bc001032d 0x416640258002) (w 0xf6000819c8073 0xd1a01fc0010181 0x40c540418002 0x23ac12681e08003))) (q (q (w 0x5bc018837506a6 0x243fb40438d12 0x13540ea854c808b 0x21b447488828093) (w 0x1e92025c4e309b6 0x2a946d3404f8016 0x143d54051963e 0x13c6a9800c80a7)) (q (w 0x2c50240558f52 0x3414011821a80af 0xcc0178169007e 0x1544228503095e) (w 0xc340284023862a 0x1e9400982c50f46 0xcc295879f00c2 0x2c029802300aa)))) (q (q (q (w 0x6da009c7a7001a 0xe00683150006 0x6dc28185650ccd 0xf4163830d108a) (w 0x12bc08180290002 0x12bc001879f00aa 0x1e9c009800d00aa 0x63bf80110efe)) (q (w 0x7c5b580470f99 0xe02a80010f62 0x1542958aa518d9 0x14c4488845082e) (w 0xe001804f062a 0x5a008c04d00a9 0x3c10280370032 0x72007c0270056))) (q (q (w 0x1954013800f020a 0x10401c8055095a 0x22b2007c3350f3e 0x248c0288b1f005a) (w 0x2b4c02a852b0fae 0x4e0028aa50c7a 0x2c7c18b802d10d1 0x14ac3d1805106c2)) (q (w 0x2a9431e8ad300aa 0x13c009802515aa 0x34029800f0027 0x136c290400f8006) (w 0x5e55282a9111e 0x12b42c48081070d 0x6400b87ac8033 0x2b545288a950dd6)))))) (q (q (q (q (w 0x154008879f004a 0x3c009863d15a6 0x3400180530002 0x1a2402488648007) (w 0x119c256852b0f42 0x3e001827300aa 0x14ac6d38319111d 0x101431e808d00aa)) (q (w 0x4402588648023 0xd8458f831b005a 0x15429587a300a2 0x3c139804f00a6) (w 0x2600487e4801f 0x11400480150539 0x26007800300aa 0x2612008c0030f41))) (q (q (w 0x1a240b7803104ea 0x4402a8287006a 0x1541db803a8027 0x17842b68042802b) (w 0x144436830d1106 0xb448f86f90eb2 0x540108361163e 0x18f455280110026)) (q (w 0x154295804f0012 0xc0298001021a 0x15c3d787a7001e 0x17f44858d6a8003) (w 0x246400040038002 0x140014009801a 0x6a001c00d0012 0x16844a58d0b0a2a)))) (q (q (w 0x2c56a891700a6 0x18f400180250002 0x9cc3cf4003801a 0x1421687a0800b) (w 0x14a001c00300aa 0x6001800114ca 0x2c0854003828a 0x8003000e)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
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
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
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
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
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
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h14 h15 h28 h30 h44 h52 h58 h59 h60 h64 h79 h122 h188
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u60 Z3052 60)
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
  have u78 := (R (R (R Z3940 u14 14) u15 15) u79 79)
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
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
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2700077 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4106,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1062 85),(R u101 Z1938 101),Z2875⟩,⟨Z183,Z1223,(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),Z3300⟩,⟨Z547,Z1541,Z2376,Z3610⟩,⟨Z898,(R Z1761 u97 97),(R (R Z2646 u113 113) u123 123),Z3922⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4133,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1128,(R u101 Z1986 101),(R u57 Z2923 57)⟩,⟨Z353,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R Z2219 u105 105) u123 123),Z3327⟩,⟨Z600,Z1580,Z2416,Z3663⟩,⟨(R Z932 u81 81),Z1797,Z2764,(R (R Z3966 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1167 85),Z2026,(R u57 Z3112 57)⟩,⟨(R u65 Z443 65),(R Z1388 u89 89),(R Z2275 u124 124),Z3446⟩,⟨(R u78 Z698 78),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2478,Z3755⟩,⟨Z970,(R (R (R Z1839 u44 44) u52 52) u164 164),Z2796,Z4027⟩⟩,⟨⟨Z159,Z1197,Z2051,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z509,(R u21 Z1458 21),Z2343,Z3506⟩,⟨(R (R Z800 u14 14) u15 15),Z1726,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3854⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z1889 101),(R Z2829 u53 53),Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4113,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1077 21),Z1958,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨Z187,Z1227,Z2170,Z3310⟩,⟨(R Z559 u79 79),(R u78 Z1546 78),Z2387,Z3632⟩,⟨Z903,Z1771,Z2679,Z3928⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4140,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1133 21),(R u101 Z1996 101),(R u57 Z2927 57)⟩,⟨(R Z377 u136 136),(R u122 Z1330 122),Z2251,Z3353⟩,⟨Z613,Z1588,(R Z2432 u79 79),Z3670⟩,⟨Z942,Z1801,Z2770,(R (R Z3972 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1171 85),Z2031,Z3166⟩,⟨Z489,(R (R Z1393 u89 89) u123 123),(R u37 Z2287 37),Z3470⟩,⟨(R u78 Z718 78),Z1642,Z2485,Z3769⟩,⟨Z980,Z1845,(R Z2804 u117 117),Z4038⟩⟩,⟨⟨Z164,Z1202,Z2055,Z3247⟩,⟨Z520,(R u85 Z1475 85),Z2356,Z3522⟩,⟨(R u78 Z816 78),Z1730,Z2607,(R (R Z3897 u15 15) u79 79)⟩,⟨Z1032,Z1905,Z2839,Z4067⟩⟩⟩,⟨⟨⟨⟨Z35,Z4120,Z35,Z35⟩,(R u85 Z1103 85),(R u37 Z1969 37),Z2891⟩,⟨(R u78 Z284 78),(R u57 Z1239 57),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3317⟩,⟨(R (R (R (R Z588 u10 10) u28 28) u44 44) u140 140),Z1557,Z2399,Z3639⟩,⟨Z920,Z1775,Z2686,Z3932⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4147,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1143 21),Z2011,(R u122 (R u121 Z2978 121) 122)⟩,⟨Z404,Z1355,Z2258,Z3422⟩,⟨Z617,(R Z1603 u79 79),Z2444,Z3742⟩,⟨Z946,(R Z1813 u97 97),(R Z2777 u53 53),(R (R Z3979 u15 15) u79 79)⟩⟩,⟨⟨Z149,Z1188,Z2042,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u78 Z497 78),Z1425,(R u101 Z2317 101),Z3488⟩,⟨(R u78 Z723 78),Z1655,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3811⟩,⟨(R Z988 u81 81),Z1866,Z2813,Z4048⟩⟩,⟨⟨Z175,Z1215,(R u57 Z2067 57),(R (R Z3260 u123 123) u125 125)⟩,⟨Z532,Z1527,(R u78 Z2365 78),Z3546⟩,⟨Z820,Z1749,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3907⟩,⟨Z1038,(R u37 Z1910 37),Z2850,Z4071⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4125,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u85 Z1108 85),(R u37 Z1973 37),Z2908⟩,⟨Z289,(R u57 Z1251 57),Z2201,Z3322⟩,⟨Z592,Z1566,Z2409,Z3645⟩,⟨Z924,(R Z1787 u33 33),(R Z2697 u124 124),Z3939⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4163,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1157 85),Z2020,(R u122 (R u121 Z2982 121) 122)⟩,⟨(R u1 Z420 1),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2267,Z3428⟩,⟨(R u78 Z650 78),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3747⟩,⟨(R Z959 u17 17),Z1819,Z2792,Z4019⟩⟩,⟨⟨Z154,Z1193,Z2046,Z3226⟩,⟨Z501,Z1432,Z2332,Z3496⟩,⟨Z796,Z1712,Z2560,Z3820⟩,⟨Z995,Z1870,Z2823,Z4054⟩⟩,⟨⟨Z179,Z1219,(R u57 Z2080 57),Z3293⟩,⟨(R Z538 u15 15),(R u78 Z1536 78),(R u78 Z2370 78),Z3557⟩,⟨Z883,Z1753,(R (R Z2642 u113 113) u123 123),Z3914⟩,⟨(R u21 Z1044 21),(R u101 Z1933 101),(R Z2856 u117 117),Z4078⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4107,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1066 85),(R u101 Z1939 101),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨Z184,Z1224,(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),Z3304⟩,⟨Z548,(R u78 Z1542 78),Z2382,Z3611⟩,⟨Z899,(R Z1763 u97 97),Z2674,Z3923⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4134,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1129,(R u101 Z1987 101),(R u57 Z2924 57)⟩,⟨Z370,(R (R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58) u154 154),(R (R Z2220 u105 105) u123 123),Z3328⟩,⟨Z605,Z1583,Z2420,Z3665⟩,⟨(R Z934 u81 81),Z1798,Z2766,(R (R Z3969 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1168 85),Z2028,(R u57 Z3117 57)⟩,⟨(R (R Z455 u89 89) u105 105),(R (R Z1389 u89 89) u123 123),Z2276,Z3447⟩,⟨(R u78 Z700 78),Z1634,Z2482,Z3756⟩,⟨Z971,(R (R (R Z1842 u44 44) u52 52) u164 164),Z2797,Z4030⟩⟩,⟨⟨Z160,Z1199,Z2052,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z512,(R u21 Z1461 21),Z2346,Z3517⟩,⟨(R (R Z801 u14 14) u15 15),Z1727,(R Z2590 u113 113),Z3866⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1891 101),(R Z2830 u53 53),Z4061⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4114,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1080 21),(R u37 Z1959 37),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨Z190,Z1228,Z2181,(R Z3311 u124 124)⟩,⟨(R Z560 u79 79),Z1548,Z2388,Z3633⟩,⟨(R Z904 u17 17),Z1772,Z2680,Z3929⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4141,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1140 21),(R u101 Z1997 101),(R u57 Z2928 57)⟩,⟨Z400,(R Z1335 u89 89),Z2253,Z3359⟩,⟨Z614,Z1592,Z2435,Z3689⟩,⟨Z943,Z1808,Z2771,(R (R Z3973 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z129 65),Z1180,Z2033,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u78 Z491 78),Z1421,(R Z2299 u173 173),Z3471⟩,⟨(R u78 Z719 78),Z1647,Z2486,Z3773⟩,⟨Z982,Z1851,Z2806,Z4041⟩⟩,⟨⟨Z172,Z1203,Z2057,Z3257⟩,⟨Z521,(R u85 Z1481 85),Z2358,Z3524⟩,⟨(R u78 Z817 78),Z1732,Z2610,Z3902⟩,⟨Z1033,(R u37 Z1906 37),Z2840,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4122,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1104 85),(R u37 Z1970 37),Z2897⟩,⟨Z285,(R u57 Z1242 57),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3318⟩,⟨(R (R (R (R Z589 u10 10) u28 28) u44 44) u140 140),Z1558,(R Z2404 u15 15),Z3641⟩,⟨Z921,Z1782,Z2689,Z3933⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4150,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1144 21),Z2016,(R u122 (R u121 Z2979 121) 122)⟩,⟨Z405,Z1358,Z2260,Z3424⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R Z1605 u79 79),Z2450,Z3743⟩,⟨Z954,(R Z1814 u97 97),(R Z2778 u53 53),(R (R Z3980 u15 15) u79 79)⟩⟩,⟨⟨Z150,Z1189,Z2043,(R Z3208 u125 125)⟩,⟨(R u78 Z498 78),Z1426,(R (R Z2325 u105 105) u125 125),Z3489⟩,⟨Z777,Z1656,Z2541,Z3813⟩,⟨Z989,Z1867,Z2814,Z4049⟩⟩,⟨⟨Z176,Z1216,(R u57 Z2070 57),(R Z3261 u125 125)⟩,⟨(R Z533 u15 15),(R u78 Z1529 78),Z2366,Z3547⟩,⟨Z821,Z1750,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3908⟩,⟨Z1039,(R u37 Z1911 37),Z2852,Z4072⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4129,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1109 85),(R u37 Z1974 37),Z2909⟩,⟨(R u78 Z291 78),(R u57 Z1254 57),Z2214,Z3323⟩,⟨Z594,Z1571,Z2411,Z3649⟩,⟨Z926,(R Z1788 u33 33),(R Z2698 u124 124),(R (R Z3963 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4164,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1158 85),Z2022,(R (R u122 Z2998 122) u124 124)⟩,⟨(R u1 Z421 1),(R (R (R Z1366 u28 28) u59 59) u155 155),(R Z2270 u124 124),Z3430⟩,⟨(R u78 Z651 78),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3749⟩,⟨(R Z962 u17 17),Z1822,Z2793,Z4022⟩⟩,⟨⟨Z155,Z1194,Z2048,Z3227⟩,⟨(R u78 Z502 78),Z1434,Z2335,Z3500⟩,⟨Z797,Z1723,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3823⟩,⟨Z1001,(R u37 Z1873 37),Z2824,Z4055⟩⟩,⟨⟨Z180,Z1220,Z2117,Z3294⟩,⟨Z541,Z1537,(R u78 Z2371 78),Z3560⟩,⟨Z894,Z1754,(R Z2643 u113 113),Z3916⟩,⟨(R u21 Z1046 21),(R u101 Z1934 101),(R Z2858 u117 117),Z4103⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4110,(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1941 101),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨Z185,Z1225,(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),Z3305⟩,⟨Z554,(R u78 Z1543 78),Z2383,Z3612⟩,⟨Z900,Z1765,Z2676,Z3924⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4137,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1130 21),(R u101 Z1988 101),(R u57 Z2925 57)⟩,⟨Z373,(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R (R Z2222 u105 105) u123 123),Z3351⟩,⟨Z609,Z1584,Z2425,Z3666⟩,⟨Z936,Z1799,Z2767,(R (R Z3970 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1169 85),Z2029,(R u57 Z3118 57)⟩,⟨(R u78 Z486 78),(R (R Z1390 u89 89) u123 123),(R u37 Z2278 37),Z3449⟩,⟨(R u78 Z714 78),Z1636,Z2483,Z3757⟩,⟨Z972,(R (R (R Z1843 u44 44) u52 52) u164 164),Z2799,Z4034⟩⟩,⟨⟨Z161,Z1200,Z2053,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z515,(R u21 Z1462 21),(R Z2351 u14 14),Z3519⟩,⟨(R u78 Z814 78),Z1728,Z2594,Z3868⟩,⟨Z1027,(R u101 Z1895 101),(R Z2832 u53 53),Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4115,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1083 21),(R u37 Z1960 37),Z2886⟩,⟨Z191,Z1230,Z2183,(R Z3312 u124 124)⟩,⟨Z565,Z1553,Z2390,Z3635⟩,⟨(R Z906 u17 17),Z1773,Z2683,Z3930⟩⟩,⟨⟨⟨Z87,Z4144,Z87,Z87⟩,(R u21 Z1141 21),(R u101 Z1998 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z401,Z1341,Z2254,Z3372⟩,⟨Z615,Z1597,Z2437,Z3690⟩,⟨Z944,Z1810,(R Z2774 u53 53),(R (R Z3974 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z130 65),Z1182,Z2034,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u78 Z492 78),Z1422,(R u101 Z2304 101),Z3473⟩,⟨(R u78 Z720 78),Z1653,Z2487,Z3774⟩,⟨(R Z983 u81 81),Z1854,Z2811,Z4042⟩⟩,⟨⟨Z173,Z1205,Z2058,(R (R Z3258 u123 123) u125 125)⟩,⟨Z522,(R u85 Z1487 85),(R u78 Z2359 78),Z3525⟩,⟨(R u78 Z818 78),(R Z1735 u33 33),Z2613,Z3903⟩,⟨Z1036,(R u37 Z1907 37),Z2841,Z4069⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4123,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1106 85),(R u37 Z1971 37),Z2906⟩,⟨(R u78 Z287 78),(R u57 Z1245 57),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3319⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1560,(R Z2406 u15 15),Z3642⟩,⟨Z922,Z1784,Z2692,Z3936⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4152,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1154 u151 151),Z2017,(R u122 (R u121 Z2980 121) 122)⟩,⟨Z406,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2262,Z3425⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z1606,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3745⟩,⟨Z956,(R Z1815 u97 97),Z2790,Z4017⟩⟩,⟨⟨Z151,Z1191,Z2044,Z3211⟩,⟨Z499,Z1428,Z2329,Z3491⟩,⟨Z794,Z1657,Z2547,Z3816⟩,⟨Z990,Z1868,Z2815,Z4050⟩⟩,⟨⟨Z177,Z1217,(R u57 Z2074 57),(R (R Z3263 u123 123) u125 125)⟩,⟨(R Z534 u15 15),Z1530,(R u78 Z2368 78),Z3551⟩,⟨Z822,Z1751,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3910⟩,⟨Z1040,(R u37 Z1913 37),(R Z2853 u117 117),Z4075⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4131,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1111 85),(R Z1983 u167 167),Z2910⟩,⟨Z333,(R Z1256 u17 17),(R (R Z2217 u105 105) u123 123),Z3325⟩,⟨Z595,(R Z1574 u15 15),Z2413,Z3651⟩,⟨Z927,(R Z1791 u33 33),(R Z2699 u124 124),(R (R Z3964 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4167,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1159 85),Z2023,(R u57 Z3106 57)⟩,⟨(R (R Z429 u10 10) u137 137),Z1373,(R Z2272 u124 124),Z3441⟩,⟨(R u78 Z654 78),(R (R (R Z1630 u30 30) u64 64) u160 160),Z2462,Z3752⟩,⟨Z967,Z1825,Z2794,Z4025⟩⟩,⟨⟨Z156,Z1195,Z2049,Z3231⟩,⟨(R u78 Z503 78),Z1437,Z2340,Z3501⟩,⟨(R (R Z798 u14 14) u15 15),Z1724,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3824⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u37 Z1879 37),Z2825,Z4056⟩⟩,⟨⟨Z181,Z1221,Z2122,Z3298⟩,⟨Z542,(R u78 Z1538 78),(R u78 Z2373 78),Z3606⟩,⟨Z896,Z1758,(R (R Z2644 u113 113) u123 123),Z3917⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1935 101),Z2859,Z4104⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4112,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z1076,Z1957,(R (R Z2882 u52 52) u184 184)⟩,⟨Z186,Z1226,(R Z2165 u105 105),Z3306⟩,⟨Z558,(R u78 Z1545 78),Z2385,Z3613⟩,⟨Z901,Z1770,Z2677,Z3925⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4139,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1131 21),(R u101 Z1995 101),(R u57 Z2926 57)⟩,⟨(R Z376 u136 136),(R (R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58) u154 154),Z2250,Z3352⟩,⟨Z612,Z1586,(R Z2430 u79 79),Z3668⟩,⟨Z941,Z1800,Z2768,(R (R Z3971 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1170 85),Z2030,Z3158⟩,⟨Z488,(R (R Z1391 u89 89) u123 123),(R u37 Z2284 37),Z3469⟩,⟨(R u78 Z715 78),Z1638,Z2484,Z3765⟩,⟨Z979,(R (R (R Z1844 u44 44) u52 52) u164 164),(R Z2802 u117 117),Z4035⟩⟩,⟨⟨Z163,Z1201,Z2054,Z3246⟩,⟨Z516,(R (R Z1470 u30 30) u157 157),(R Z2353 u14 14),Z3521⟩,⟨(R u78 Z815 78),Z1729,Z2606,Z3895⟩,⟨Z1029,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2837,Z4064⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4117,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R (R Z1102 u30 30) u150 150),(R u37 Z1961 37),Z2888⟩,⟨(R (R Z272 u5 5) u14 14),Z1231,Z2188,(R Z3316 u124 124)⟩,⟨Z570,Z1554,Z2394,Z3637⟩,⟨(R Z908 u17 17),Z1774,Z2685,Z3931⟩⟩,⟨⟨⟨Z88,Z4146,Z88,Z88⟩,(R u21 Z1142 21),(R u101 Z2000 101),(R u122 (R u121 Z2977 121) 122)⟩,⟨Z403,Z1353,Z2256,Z3375⟩,⟨Z616,(R Z1600 u79 79),Z2439,Z3694⟩,⟨Z945,Z1811,(R Z2776 u53 53),(R (R Z3977 u15 15) u79 79)⟩⟩,⟨⟨Z141,Z1187,Z2035,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u78 Z496 78),Z1423,(R u101 Z2311 101),Z3475⟩,⟨(R u78 Z721 78),Z1654,(R u57 Z2490 57),Z3810⟩,⟨(R Z985 u81 81),Z1865,Z2812,Z4046⟩⟩,⟨⟨Z174,Z1213,Z2060,(R (R Z3259 u123 123) u125 125)⟩,⟨Z528,(R (R Z1496 u89 89) u125 125),(R u78 Z2362 78),Z3545⟩,⟨(R u78 Z819 78),(R Z1737 u33 33),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3906⟩,⟨Z1037,(R u37 Z1908 37),Z2849,Z4070⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4124,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u85 Z1107 85),(R u37 Z1972 37),Z2907⟩,⟨(R u78 Z288 78),(R u57 Z1248 57),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3321⟩,⟨(R (R (R (R Z591 u10 10) u28 28) u44 44) u140 140),Z1562,(R Z2408 u15 15),Z3644⟩,⟨Z923,Z1785,(R Z2695 u124 124),Z3938⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4153,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1156 85),Z2019,(R u122 (R u121 Z2981 121) 122)⟩,⟨(R u1 Z417 1),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2264,Z3427⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z1614,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3746⟩,⟨(R Z957 u17 17),Z1818,Z2791,Z4018⟩⟩,⟨⟨Z152,Z1192,Z2045,Z3225⟩,⟨Z500,Z1431,Z2330,Z3495⟩,⟨Z795,Z1658,Z2551,Z3817⟩,⟨Z992,Z1869,Z2816,Z4053⟩⟩,⟨⟨Z178,Z1218,(R u57 Z2076 57),Z3292⟩,⟨(R Z537 u15 15),(R u78 Z1532 78),Z2369,Z3553⟩,⟨Z823,Z1752,(R (R Z2641 u113 113) u123 123),Z3911⟩,⟨Z1041,(R u101 Z1932 101),(R Z2855 u117 117),Z4077⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4132,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1112 85),(R u101 Z1985 101),Z2911⟩,⟨(R (R Z352 u69 69) u79 79),Z1288,(R Z2218 u105 105),Z3326⟩,⟨Z597,(R Z1579 u15 15),Z2414,Z3661⟩,⟨(R Z930 u81 81),Z1796,Z2753,(R (R Z3965 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1166 85),Z2025,(R u57 Z3111 57)⟩,⟨(R u65 Z434 65),Z1384,(R Z2273 u124 124),Z3443⟩,⟨(R (R Z670 u69 69) u79 79),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2473,Z3753⟩,⟨Z969,Z1831,Z2795,Z4026⟩⟩,⟨⟨Z158,Z1196,Z2050,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u78 Z504 78),(R Z1442 u124 124),Z2341,Z3505⟩,⟨(R (R Z799 u14 14) u15 15),Z1725,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3825⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2826,Z4057⟩⟩,⟨⟨Z182,Z1222,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3299⟩,⟨Z546,(R u78 Z1540 78),(R u78 Z2375 78),Z3608⟩,⟨Z897,(R Z1760 u97 97),(R Z2645 u123 123),(R (R Z3919 u15 15) u79 79)⟩,⟨(R u85 Z1060 85),(R u101 Z1937 101),Z2863,Z4105⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
