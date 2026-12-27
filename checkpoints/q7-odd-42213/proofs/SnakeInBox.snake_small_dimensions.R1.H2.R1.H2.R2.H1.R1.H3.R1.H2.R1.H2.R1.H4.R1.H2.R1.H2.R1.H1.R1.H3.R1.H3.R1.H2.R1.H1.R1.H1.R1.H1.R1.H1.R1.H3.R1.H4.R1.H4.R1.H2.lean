import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1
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
private def s2579598 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136353804124246) (lf 57349) (lf 57349)) (lf 127005338443943) (lf 15906513101) (lf 1908913)) (node (lf 92918464454789) (lf 26941189333009) (lf 121510599237781) (lf 2040001)) (node (lf 99516339626131) (lf 16845856923) (lf 6241820749) (lf 3211631)) (node (lf 6936696433977169445004) (lf 47833655336967) (lf 1099008067021340836) (lf 17046986878))) (node (node (lf 2483200005) (lf 128104984289447) (lf 14966972615) (lf 2023603)) (node (lf 918828892453707908) (lf 12953460881) (lf 135804250415255) (lf 3227925)) (node (lf 1677910035) (lf 864795044787617948) (lf 53332690034775) (lf 123154966773776)) (node (lf 6509830169) (lf 7896134315035445444742) (lf 1908841) (lf 116560312827956))) (node (node (lf 4764803079) (lf 3288703013) (lf 123709085573265) (lf 2056315)) (node (lf 1543675923) (lf 32988905898004) (lf 136903762026697) (lf 3178801)) (node (lf 83573018345606) (lf 12953559217) (lf 123710025195735) (lf 15771828248)) (node (lf 303139) (lf 119311039013001) (lf 15638012073) (lf 13423370312))) (node (node (lf 40133852209159) (lf 3154436111) (lf 6107619411) (lf 7248511036)) (node (lf 15944596496389) (lf 4161060886) (lf 16846151899) (lf 3178833)) (node (lf 7969714099905612644488) (lf 46734412128261) (lf 53332622835744) (lf 139648446742556)) (node (lf 99517145063557) (lf 1695939) (lf 69826438291535) (lf 126457259802696)))) (node (node (node (node (lf 1335429) (lf 15772418144) (lf 1335429) (lf 1335429)) (lf 1035923583015338118) (lf 15906611405) (lf 1007667)) (node (lf 92919001391241) (lf 11879702697) (lf 9002984002601856041108) (lf 3162371)) (node (lf 99516339658901) (lf 4094124061) (lf 123709890978005) (lf 3309935)) (node (lf 2214813719) (lf 98531217785703672605851654) (lf 56631493189671) (lf 13087604776))) (node (node (lf 10000343173) (lf 8560118005452542083208) (lf 16040714383) (lf 1859795)) (node (lf 113261375774854) (lf 3557187603) (lf 9076798002144061571222) (lf 3227941)) (node (lf 5838675991) (lf 8523341883) (lf 69825498701911) (lf 139647641436176)) (node (lf 53328528777233) (lf 40136939708425) (lf 66527500509225) (lf 139650057355316))) (node (node (lf 10134560903) (lf 7315234853) (lf 114912724066449) (lf 8523833435)) (node (lf 10134659219) (lf 134702322458773) (lf 9150593986187843240088) (lf 3178821)) (node (lf 17593863946260) (lf 1597507) (lf 140202833862863) (lf 92369446043676)) (node (lf 1351843) (lf 8560262138234951729288) (lf 876643) (lf 15033172035))) (node (node (lf 40134925950981) (lf 4058562945784431820814) (lf 14698586323) (lf 69827176546398)) (node (lf 46730922074117) (lf 106115288604825) (lf 1810525) (lf 3342685)) (node (lf 7969822190145161560200) (lf 13758963909) (lf 8302034753247350751392) (lf 1573027)) (node (lf 12148056197) (lf 1925339) (lf 17114718439) (lf 139651399532616)))) (node (node (node (node (lf 1597575) (lf 15772467302) (lf 1597575) (lf 1597575)) (lf 216195324652584968) (lf 5436465223) (lf 67076786634802)) (node (lf 6198790635083801870468) (lf 106114751766697) (lf 52232641372183) (lf 3252619)) (node (lf 117110136316053) (lf 4094009373) (lf 123709890928797) (lf 3219847)) (node (lf 6375858209) (lf 113812943986823) (lf 468430992672604198) (lf 123156577386536))) (node (node (lf 13221601413) (lf 10994736881380318609442) (lf 53331750412305) (lf 2040053)) (node (lf 2951695242168969052172) (lf 12148170899) (lf 123709622509781) (lf 3211559)) (node (lf 188435) (lf 8523341871) (lf 8523620447) (lf 12886147096)) (node (lf 123705863938201) (lf 468418346611163204) (lf 15638257833) (lf 14228652116))) (node (node (lf 13355835527) (lf 11611185293) (lf 123709085524113) (lf 16846119099)) (node (lf 7748434236364146507923) (lf 9002839869819446395028) (lf 1794139) (lf 3211591)) (node (lf 88520954929289) (lf 811075) (lf 1144037465621479630) (lf 109961632350236)) (node (lf 1351717) (lf 745549) (lf 1925347) (lf 1597547))) (node (node (lf 40134926082057) (lf 12819226791) (lf 14698569875) (lf 17114587327)) (node (lf 46732801187861) (lf 4228358203) (lf 6241869909) (lf 3228003)) (node (lf 119859250954395) (lf 14295867589) (lf 15235326117) (lf 14228414548)) (node (lf 56628003282983) (lf 6241787981) (lf 17114718383) (lf 14227955796)))) (node (node (node (node (lf 1089541) (lf 17046683755) (lf 1089541) (lf 1089541)) (lf 468400752277356552) (lf 7449731143) (lf 2007251)) (node (lf 95118293082253) (lf 11879686289) (lf 51682885550102) (lf 3350935)) (node (lf 6641530511650192507012) (lf 106115557138605) (lf 1008927827197329564) (lf 12886081552)) (node (lf 1318945) (lf 127008023109831) (lf 8781695141208057757862) (lf 139649252048936))) (node (node (lf 7231862348606289805445) (lf 1925295) (lf 12396576851988690042896) (lf 17114783975)) (node (lf 7674638256168252850316) (lf 33538661720085) (lf 123709622509721) (lf 3195179)) (node (lf 712727) (lf 139650796044462) (lf 69825364418639) (lf 117657945423896)) (node (lf 123705863905425) (lf 468418346611146760) (lf 2040041) (lf 1572971))) (node (node (lf 7305658333200028598407) (lf 3288719399) (lf 1728595) (lf 8188166236)) (node (lf 46730922074131) (lf 4228177943) (lf 14967087323) (lf 3195211)) (node (lf 101715094446217) (lf 1859779) (lf 53332689952801) (lf 126454307012636)) (node (lf 10773096719422698307588) (lf 1695949) (lf 1941709) (lf 17047249022))) (node (node (lf 92919001325703) (lf 16040583343) (lf 50583239802900) (lf 2089185)) (node (lf 83418980840616371454885892) (lf 12685107355) (lf 53332555767837) (lf 3178861)) (node (lf 51129505521685) (lf 1630279) (lf 1099008067021586596) (lf 1335403)) (node (lf 6912598055) (lf 5167947789) (lf 1958121) (lf 123159664394326))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 139652339056726) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127004935774343) (lf 14832738501) (lf 1071986469257216176)) (node (lf 92919001325701) (lf 26941055115281) (lf 9003002018649834406084) (lf 16711950529)) (node (lf 117108525670547) (lf 1548349) (lf 51132995575837) (lf 3244399)) (node (lf 8117288054694580748428) (lf 56629748359175) (lf 1892455) (lf 98967321215016))) (node (node (lf 4630683653) (lf 6789194545579406164104) (lf 16040714439) (lf 2056419)) (node (lf 113811198713999) (lf 1466419) (lf 122609976533143) (lf 3277077)) (node (lf 47830433718291) (lf 1564735) (lf 69825498701915) (lf 126453501706256)) (node (lf 6509830161) (lf 8486430125394151096454) (lf 66527500755017) (lf 123157382692916))) (node (node (lf 2617434119) (lf 4094042157) (lf 14027448465) (lf 1040507)) (node (lf 5570207763) (lf 103915996995749) (lf 119311307448473) (lf 3178813)) (node (lf 117657878806662) (lf 12953559201) (lf 140202833862875) (lf 136349643374616)) (node (lf 319523) (lf 8560262142083443769540) (lf 1925227) (lf 14228676692))) (node (node (lf 40134925950983) (lf 7449468967) (lf 5839151123) (lf 2089087)) (node (lf 29139004497941) (lf 106115288703145) (lf 14967070875) (lf 3227987)) (node (lf 7969822190145161576596) (lf 11953832472922519257092) (lf 53332488618016) (lf 11275624488)) (node (lf 12148088997) (lf 1794255) (lf 69826438291503) (lf 13422649416)))) (node (node (node (node (lf 1597573) (lf 136354475212896) (lf 1597573) (lf 1597573)) (lf 1384489) (lf 15906480269) (lf 811091)) (node (lf 110511187435657) (lf 106114751783057) (lf 9003002017000365523092) (lf 3187075)) (node (lf 117108525703317) (lf 33538661785629) (lf 123709890977949) (lf 3342703)) (node (lf 4228128795) (lf 98531217821735768159698950) (lf 61029808136231) (lf 109962437656616))) (node (node (lf 11074084997) (lf 8560118009301034123400) (lf 8781650092566125265038) (lf 1859763)) (node (lf 1187857) (lf 483379) (lf 9076770979996205891734) (lf 3260709)) (node (lf 1677910023) (lf 516143) (lf 6510338135) (lf 85772107743256)) (node (lf 53328528744465) (lf 44535120453641) (lf 1621353597059530792) (lf 1572931))) (node (node (lf 11208302727) (lf 7315365933) (lf 123709085556881) (lf 8523833403)) (node (lf 12013707411) (lf 6936804533563976614036) (lf 9150562459341049888920) (lf 3227973)) (node (lf 13745371906056) (lf 565315) (lf 140202699612375) (lf 98966515908636)) (node (lf 1368227) (lf 8560262142083443769480) (lf 1007723) (lf 15033983072))) (node (node (lf 22541666230281) (lf 11879702695) (lf 14295916691) (lf 69827176546366)) (node (lf 46732801155093) (lf 1116998273120764072) (lf 53332555817045) (lf 3318163)) (node (lf 1269787) (lf 14295834821) (lf 1859683) (lf 1335363)) (node (lf 6641602578041397330052) (lf 1053962173398220994) (lf 16040911055) (lf 117661971955796)))) (node (node (node (node (lf 1335443) (lf 136354877866086) (lf 1335443) (lf 1335443)) (lf 468400752277372964) (lf 6376005711) (lf 2023669)) (node (lf 7379454313395251101828) (lf 11879686313) (lf 51682885648454) (lf 3260675)) (node (lf 117108525670533) (lf 11658617006051033448476) (lf 123709890863261) (lf 83572547584016)) (node (lf 6375858203) (lf 127008023060679) (lf 495453140528185382) (lf 126455112319016))) (node (node (lf 11074183301) (lf 1433773) (lf 53331750395977) (lf 2007253)) (node (lf 6493974569610265067656) (lf 12550824083) (lf 119311441764553) (lf 3227943)) (node (lf 5838659603) (lf 140200686117051) (lf 69825364451415) (lf 13087473688)) (node (lf 106113677893777) (lf 360328107062231048) (lf 15638257865) (lf 14362869846))) (node (node (lf 11208417415) (lf 15906218149) (lf 14027399313) (lf 1144052309766652090)) (node (lf 1220629) (lf 9002857884217955877012) (lf 6376104027) (lf 3227975)) (node (lf 101715094462601) (lf 1614019) (lf 1843297) (lf 116558702215196)) (node (lf 29140078370853) (lf 876621) (lf 2056427) (lf 1925315))) (node (node (lf 79791760533807327459983364) (lf 11745419407) (lf 1744981) (lf 140204578824383)) (node (lf 46732801122309) (lf 4094124083) (lf 6241869853) (lf 3309923)) (node (lf 119859250946194) (lf 13758931077) (lf 15637979301) (lf 14362632278)) (node (lf 2751782919) (lf 7315529805) (lf 140203773452495) (lf 15772319828)))) (node (node (node (node (lf 1409359877) (lf 17047576702) (lf 1409359877) (lf 1409359877)) (lf 97318121824421) (lf 7449862223) (lf 2007219)) (node (lf 112710479126669) (lf 106114751733905) (lf 122610110881991) (lf 3178761)) (node (lf 7822230220957683957892) (lf 106115557138589) (lf 1008927827197264028) (lf 13087408144)) (node (lf 2214830105) (lf 118211393151111) (lf 9076843046387410583718) (lf 12886376500))) (node (node (lf 1105927) (lf 1925307) (lf 12396644407632502292496) (lf 17114783959)) (node (lf 7674638256168252850312) (lf 32988906012708) (lf 119311441666201) (lf 3244331)) (node (lf 5838659591) (lf 12953575613) (lf 6376054863) (lf 123155503644696)) (node (lf 123708011454617) (lf 114912455614661) (lf 1908937) (lf 1925312))) (node (node (lf 1122313) (lf 4228259887) (lf 5839167571) (lf 8188166204)) (node (lf 29139004465171) (lf 4161159206) (lf 16846135515) (lf 3244363)) (node (lf 119307280490633) (lf 1613893) (lf 53332555735073) (lf 10469859356)) (node (lf 10773132750418740527108) (lf 1679555) (lf 1941677) (lf 116561655005256))) (node (node (lf 110511187370119) (lf 16040452239) (lf 46734747664404) (lf 2089153)) (node (lf 86321931657363) (lf 12819325083) (lf 6510321741) (lf 3244397)) (node (lf 51131384602653) (lf 47834058006599) (lf 1062977070576468132) (lf 1925283)) (node (lf 6912532487) (lf 7315628109) (lf 1941713) (lf 126458199326806))))) (node (node (node (node (node (lf 1106053) (lf 126458870415456) (lf 1106053) (lf 1106053)) (lf 127005338427527) (lf 15906480325) (lf 1007715)) (node (lf 110511187370117) (lf 1369121227842879504) (lf 8117540287063797563540) (lf 1843393)) (node (lf 117110136283283) (lf 33539064504349) (lf 6241820701) (lf 3260783)) (node (lf 8117414157133615939732) (lf 56630687948871) (lf 61029942616135) (lf 12886278184))) (node (node (lf 4630814725) (lf 8560118009301034123428) (lf 13893165199) (lf 2056403)) (node (lf 95667176464518) (lf 434227) (lf 9076798002144061571270) (lf 3178789)) (node (lf 1677910023) (lf 516155) (lf 6510338139) (lf 9664552976)) (node (lf 18143888220177) (lf 8486466157489704943750) (lf 66527500754985) (lf 12080472116))) (node (node (lf 4764917767) (lf 7315267629) (lf 123709085556937) (lf 1007707)) (node (lf 3422740499) (lf 99517816152213) (lf 123709622395033) (lf 3277117)) (node (lf 1253401) (lf 12953526449) (lf 123710025162959) (lf 139648178307096)) (node (lf 417827) (lf 7969930299079227113608) (lf 893035) (lf 14362001475))) (node (node (lf 22541666164741) (lf 4228243471) (lf 102157552558725185994768402) (lf 69827243532351)) (node (lf 46731190542357) (lf 106115288703129) (lf 16846119067) (lf 3277139)) (node (lf 7969822186296669536392) (lf 11953868503918561476612) (lf 123710025179297) (lf 12080930868)) (node (lf 11342749829) (lf 1925327) (lf 13503516619794991923246) (lf 15772221512)))) (node (node (node (node (lf 1204359) (lf 139653010145376) (lf 1204359) (lf 1204359)) (lf 22542605918217) (lf 8707854109071898083468) (lf 811059)) (node (lf 110512261177481) (lf 12953460911) (lf 9003002018649834291348) (lf 3195139)) (node (lf 99516071190661) (lf 4094074925) (lf 121510733455517) (lf 3252619)) (node (lf 4228128791) (lf 118211393167559) (lf 495453140528414790) (lf 116559507521576))) (node (node (lf 13221568645) (lf 8560118009301034107016) (lf 1712209) (lf 1728691)) (node (lf 26940249612297) (lf 417811) (lf 9076798002144061472918) (lf 3309861)) (node (lf 47830433718279) (lf 8523341871) (lf 69825498701903) (lf 10939990040)) (node (lf 88521223381137) (lf 44535120437257) (lf 1908967) (lf 1597632))) (node (node (lf 13355786375) (lf 15906250925) (lf 14027432081) (lf 17114816731)) (node (lf 12013723795) (lf 9002857885867424759972) (lf 9150593986187843141784) (lf 3293509)) (node (lf 17593863946248) (lf 581699) (lf 140202699579599) (lf 12886179868)) (node (lf 1466531) (lf 8560262142083443753096) (lf 1941739) (lf 15436636262))) (node (node (lf 40133852274697) (lf 12819243183) (lf 14698602707) (lf 69827176415294)) (node (lf 29139004465157) (lf 1116998273120764056) (lf 6510321755) (lf 3162467)) (node (lf 3959660571) (lf 117111478853765) (lf 13060772241828601151522) (lf 1597603)) (node (lf 1368103) (lf 1679437) (lf 16040911023) (lf 123159530176596)))) (node (node (node (node (lf 1597587) (lf 139653412798566) (lf 1597587) (lf 1597587)) (lf 468396903785332744) (lf 7449747535) (lf 2056437)) (node (lf 7379454317793297612932) (lf 106114751766673) (lf 51682885648406) (lf 3293443)) (node (lf 117110136348821) (lf 106115557187765) (lf 121510330736797) (lf 85771570872336)) (node (lf 6375858199) (lf 118210990497927) (lf 9076870068535266394310) (lf 11275165736))) (node (node (lf 13221666949) (lf 1532077) (lf 53331750395921) (lf 2007221)) (node (lf 7674566190327676371080) (lf 1482805) (lf 119311441764505) (lf 3309863)) (node (lf 188423) (lf 140200686117039) (lf 6376087639) (lf 109961363914776)) (node (lf 123705863938193) (lf 468414498119122952) (lf 15638257833) (lf 15033958496))) (node (node (lf 13355901063) (lf 15906218125) (lf 15101206673) (lf 8255152189)) (node (lf 15944596496403) (lf 9002857885867424645268) (lf 6376087635) (lf 3342663)) (node (lf 119307280507017) (lf 1630403) (lf 53332690051153) (lf 117658213859356)) (node (lf 29139809902597) (lf 876635) (lf 1941613) (lf 16644595832))) (node (node (lf 84122371432583) (lf 16040452263) (lf 51132995510293) (lf 9408965512754617893054)) (node (lf 83417800140907063963435012) (lf 4228341787) (lf 53332555767885) (lf 3342691)) (node (lf 1286173) (lf 14295801989) (lf 15906414757) (lf 15033720928)) (node (lf 6912548903) (lf 6241755205) (lf 140203773452463) (lf 136353669906516)))) (node (node (node (node (lf 2483101701) (lf 139654620758136) (lf 2483101701) (lf 2483101701)) (lf 101716168335525) (lf 14027448519) (lf 2023651)) (node (lf 918828891648401540) (lf 12953460905) (lf 135804653084887) (lf 3326217)) (node (lf 1237015) (lf 103915996946589) (lf 1008927826794610844) (lf 116557896908816)) (node (lf 6509830173) (lf 127007486173319) (lf 9076870068535266164902) (lf 12080144436))) (node (node (lf 1543577607) (lf 1053944579064430754) (lf 123709085573321) (lf 16577781975)) (node (lf 7674638256168252833928) (lf 32988906012692) (lf 123709622493385) (lf 3309867)) (node (lf 118207768879251) (lf 12953575601) (lf 8523604055) (lf 126454038577176)) (node (lf 123708011454609) (lf 119311039013063) (lf 1908905) (lf 16644571256))) (node (node (lf 13745036271623) (lf 7449485359) (lf 6107603027) (lf 8188035132)) (node (lf 46731190509587) (lf 4161159190) (lf 14832853147) (lf 3293515)) (node (lf 119307817394313) (lf 46734412161093) (lf 53332622934096) (lf 15771861020)) (node (lf 99517413531813) (lf 1794253) (lf 15906480301) (lf 117661166649416))) (node (node (lf 110512261111943) (lf 8781505959783715618958) (lf 50583239688212) (lf 17114603713)) (node (lf 99516071190675) (lf 16845889723) (lf 53332555702301) (lf 3309933)) (node (lf 3394471143134332141580) (lf 56630151028807) (lf 1099005867595432100) (lf 16644333688)) (node (lf 88859811084653856798556166) (lf 14027432133) (lf 1941681) (lf 14362173526))))) (node (node (node (node (node (lf 1204357) (lf 15033262176) (lf 1204357) (lf 1204357)) (lf 783718705347707014) (lf 13758931085) (lf 1007699)) (node (lf 110512261111941) (lf 106114751783081) (lf 9003002018649834406036) (lf 139654621561024)) (node (lf 86321931657349) (lf 4094124085) (lf 105180088500219139439820828) (lf 3285391)) (node (lf 8117414157133615890572) (lf 56630687883271) (lf 61029808365607) (lf 11274838056))) (node (node (lf 9463472261) (lf 8560081976655523119240) (lf 16040845519) (lf 2056371)) (node (lf 113261375783055) (lf 3959857203) (lf 8191327264458147414166) (lf 3195173)) (node (lf 204823) (lf 8523341883) (lf 53332690001999) (lf 15771762704)) (node (lf 53328528777241) (lf 1646665) (lf 57731273269289) (lf 15772057652))) (node (node (lf 4765048839) (lf 4094009381) (lf 14027432137) (lf 1007675)) (node (lf 3025491222364862709779) (lf 101716973625493) (lf 9150593986187843240136) (lf 3350935)) (node (lf 13745439023113) (lf 7121298999747529801888) (lf 140202833862871) (lf 10940022812)) (node (lf 811043) (lf 8560226109437932765320) (lf 909419) (lf 14362894422))) (node (node (lf 40133852209157) (lf 7449600047) (lf 14430150867) (lf 69826438225983)) (node (lf 29138736029701) (lf 101716973658265) (lf 9224371956933029675162) (lf 3178845)) (node (lf 7969822190145161576584) (lf 117111747322053) (lf 15101304993) (lf 1572899)) (node (lf 12148121765) (lf 1794243) (lf 13503584176538449985582) (lf 136352864600136)))) (node (node (node (node (lf 1335431) (lf 15435915366) (lf 1335431) (lf 1335431)) (lf 57727112241189) (lf 1695823) (lf 679987)) (node (lf 110512261243017) (lf 11879702673) (lf 1761367) (lf 3227907)) (node (lf 117108257235077) (lf 4094074909) (lf 123709890928845) (lf 3187075)) (node (lf 6375612439) (lf 127007486189767) (lf 495453140528414758) (lf 117659019165736))) (node (node (lf 11074117765) (lf 483373) (lf 53331750412361) (lf 9224480056518695862450)) (node (lf 44533509529617) (lf 12550840499) (lf 9076798001593970114710) (lf 3326245)) (node (lf 5838675991) (lf 1040447) (lf 6510338127) (lf 92369177608216)) (node (lf 106113677893785) (lf 57729796874249) (lf 15638257865) (lf 13423345736))) (node (node (lf 11208351879) (lf 12684992677) (lf 15101206729) (lf 17114816699)) (node (lf 12013756563) (lf 9002857885867424759956) (lf 9150593986187708924056) (lf 3342661)) (node (lf 17593863929864) (lf 680003) (lf 1008928926708973774) (lf 13087506460)) (node (lf 1859747) (lf 647245) (lf 1958123) (lf 1925187))) (node (node (lf 40134926016521) (lf 11879702671) (lf 14430134419) (lf 69826371108926)) (node (lf 46731190509573) (lf 1116998273120665752) (lf 53332555816989) (lf 3195235)) (node (lf 120407060603027) (lf 13490495621) (lf 1892579) (lf 13423108168)) (node (lf 3154452519) (lf 5436448837) (lf 17114718415) (lf 126458065109076)))) (node (node (node (node (lf 873787397950718084) (lf 16644923512) (lf 873787397950718084) (lf 873787397950718084)) (lf 468400752277372936) (lf 6375989319) (lf 2007267)) (node (lf 86321394720901) (lf 12953460909) (lf 47834259308566) (lf 3326211)) (node (lf 117110136283269) (lf 103916399665309) (lf 1008927827197329612) (lf 10939924496)) (node (lf 6375858191) (lf 127007083520135) (lf 9076870068535266394278) (lf 15771959336))) (node (node (lf 13221798021) (lf 1925293) (lf 53331750363153) (lf 16443416757)) (node (lf 7674638247921714299016) (lf 33538661834773) (lf 123709622509769) (lf 3162411)) (node (lf 5838659591) (lf 105565935583406) (lf 8523604059) (lf 116558433779736)) (node (lf 106113677861009) (lf 468418346611163144) (lf 128108608430249) (lf 15436611686))) (node (node (lf 13356032135) (lf 1433647) (lf 8265082710607389065360) (lf 7315628093)) (node (lf 29138736029715) (lf 3422871575) (lf 4501428942933745877018) (lf 3162443)) (node (lf 119307817394325) (lf 1728707) (lf 53332690051105) (lf 123155772080156)) (node (lf 29140078338053) (lf 12175328519692063703106) (lf 1639370194860736556) (lf 17046683715))) (node (node (lf 110510650499207) (lf 12819226767) (lf 50583239802948) (lf 2089209)) (node (lf 83418980732527781374738436) (lf 4501284810151336230938) (lf 6510321749) (lf 3342697)) (node (lf 33537319477269) (lf 7822338331541218279556) (lf 1099008067021586628) (lf 15436374118)) (node (lf 56627600613383) (lf 7315497029) (lf 9372022478413690945710) (lf 139652204838996)))) (node (node (node (lf 4630585349) (lf 92919941079177) (lf 16040730831) (lf 2023635)) (node (lf 918828892453732493) (lf 11879653521) (lf 119311441649815) (lf 3178773)) (node (lf 1677910035) (lf 864795044787683500) (lf 1826911) (lf 117657408552976)) (node (lf 2214797329) (lf 127008023044231) (lf 9076870067985174806694) (lf 109963242962996))) (node (node (lf 2617319431) (lf 1417261) (lf 14027448521) (lf 2039929)) (node (lf 1204243) (lf 29140413874196) (lf 123709622493337) (lf 3326251)) (node (lf 118207768879239) (lf 106115557105825) (lf 8523604047) (lf 10201423896)) (node (lf 1008911880453062800) (lf 119310502125705) (lf 15638012073) (lf 17047224446))) (node (node (lf 22541666164743) (lf 4228243495) (lf 5704933395) (lf 67077457805372)) (node (lf 46732801122323) (lf 3355754518) (lf 14967070931) (lf 3342667)) (node (lf 6789122479188201341064) (lf 46734143692805) (lf 53332622934048) (lf 136349911810076)) (node (lf 11611218085) (lf 1925325) (lf 1957999) (lf 123158724870216))) (node (node (lf 84122371432581) (lf 1450033) (lf 121510599237829) (lf 2040033)) (node (lf 117108257235091) (lf 12550824091) (lf 6510321693) (lf 3342701)) (node (lf 121508719763613) (lf 56630687899719) (lf 1099008066618687652) (lf 17046683683)) (node (lf 96218610196615) (lf 14832771277) (lf 15906513073) (lf 15772336214))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x124a40fc37f0925 0xb52293c3850a4e 0x19b2165c2cb0c36 0x208619782d58c86) (w 0x11da411c45b0929 0x8f2412c6590c0e 0x1262199c333066a 0xb9416743358a56)) (q (w 0x153425248278636 0x183416f48298c76 0xdfc24c482b8b22 0x20be2988820905b) (w 0x15ee2bd86170b01 0x8c419681ef05b5 0x1a4435286bb03b2 0xc344868f0d16))) (q (q (w 0x20c609781488b03 0x60c0c382f902e5 0x20d630482dc9067 0x183c24a48378cda) (w 0x123430c84849073 0x123615282dc890b 0x116c23c483b8272 0x20fe31d84a8907b)) (q (w 0x1252420c139092d 0x210e22d81390a7a 0x129e253861f0959 0x1222256c545071a) (w 0xaf2422c11706da 0x4a419a484781c6 0x21261388208866b 0x212e17382e50f09)))) (q (q (q (w 0x1ef43d784c10f61 0x213e0888486909b 0x1fe2428c7110db1 0x1f72429c7df0976) (w 0x214e42984b9098a 0x21563c285bf0f5d 0x166a42bc5bf0aed 0xe4c25548598726)) (q (w 0x2176303866890b7 0x212c39782e30e61 0x21861b3848290bf 0x218e3d784c50f69) (w 0x129a427c637109d 0x4443a94865872a 0xa4411e474b8e96 0x99413082da8523))) (q (q (w 0x9961b3848484c3 0x1e0a1b3c2a5057d 0x219e425879b05d2 0x21a63d481110fed) (w 0xf5c35e86eb0db9 0x17c411e486b8462 0xac416745f18b9e 0x5a437c10510db)) (q (w 0x1a6435f4871872a 0x119c24346bf8462 0x42408587a090e7 0x1f5400b474b8e96) (w 0xd5443847a18efa 0x1fe40dd87b28fab 0x21d614e822c90e3 0x21de0d881af0f69))))) (q (q (q (q (w 0x19b2432c54110c9 0x1af411846498c92 0x11c40b784e68d7b 0x6bc084816888e3) (w 0x170414e822a89cf 0x13fc187865c90f3 0x99628a826490f7 0x58243ec36b0911)) (q (w 0x16c1e6487f8116 0x22c0b34881885a 0x2216321865c9107 0x221e21685d90c05) (w 0x2226138826b068d 0x15f2445c10702d1 0x1944317488d86d6 0x224622383cc911f))) (q (q (w 0x17941eb88510e01 0x224e386868e90a3 0x81a44ac0030d76 0x122a44bc1cb0416) (w 0x224c36d489989d2 0x852449c3d70006 0xa9415d489b804a 0x227e2988560913b)) (q (w 0xb6a450c303059d 0x78c2bc48a3854a 0x9ce13980a8914b 0x34234bc6990d2d) (w 0x175432c46998562 0x81e0e58206914f 0x1b241b148a980ae 0xf5c36b88ab8d16)))) (q (q (q (w 0x406080886c915b 0x11e2436c6430cb1 0xb6a457c4f901e2 0x8f2458c2a5065e) (w 0x4bc24c48b38c9e 0x4a40a648b58a52 0x22e608e814c916f 0xa45dc8a70af1)) (q (w 0x22ea347c6910d1e 0x183c23c46318c62 0x14c42af4691857e 0x22fe035814c917b) (w 0x223a460c11d05c1 0xfdc32c488f88da 0x1a2c37c85d69187 0x11f2462c3d70dae))) (q (q (w 0x80411e48c781a6 0x232e07583669193 0x197244ac8950461 0x190432c48cd8606) (w 0x234621b8562919f 0x19dc3df48d38e52 0x235e34087be91ab 0x8c246cc199068d)) (q (w 0x183416d46bb8d76 0x2376191867491b7 0x237e23c86070cb1 0xf5a470c0710769) (w 0xc5411e46db8db6 0xc7418b823c91c7 0x2396303865c863b 0x93c16748e788ee)))))) (q (q (q (q (q (w 0x23ae15182d291d3 0xb8244fc1a1113d 0x1a2400148ed824e 0xcbc476468b8d16) (w 0x23c6097849691df 0x1a2600188ab0d11 0x22ca455c4f90abd 0x13dc2af48b38ba6)) (q (w 0x23d609382de91e7 0x53247bc51f0abd 0xa9416f48f98256 0x34c274848691f7) (w 0x23fe295880291fb 0x240624b860f05bd 0x180a481c3750af9 0x49c0a649058aea))) (q (q (w 0x2426073814e920f 0x1972485c52b0ac1 0x243e15e890d8c12 0x2352480c12f1201) (w 0x2e246ac681105e 0xdd424242998532 0x244e1b583cc9223 0x122a48ac36b0905)) (q (w 0x1e6248bc2bd01a6 0x1ec23c7c78f0a52 0x3c415e49199086 0x6742af491b861e) (w 0xc0417f862e923b 0xbe617c831e85ff 0x1d32180c08f02d1 0xc64471431f861e)))) (q (q (q (w 0x247e0f482d091c7 0x1632490c4670911 0x20f2491c4970c16 0x141423c49258a0a) (w 0x24a62fa823c924f 0x1292495c5450949 0x12aa496c46d0a82 0x21aa2b2c4af0aca)) (q (w 0x1642497c5e10bc6 0x12c0b349318c16 0x5a401582d09267 0x14f44104935821a) (w 0x24e62b98488926f 0x24ee0b3802902c5 0x125a49ec4e90909 0xac16549319262))) (q (q (w 0x16943f0493f8052 0x17542bf49418b52 0x2516026859a9287 0xb324a3c1110911) (w 0xb424a4c6170c56 0x251a4a5c6170c56 0x2824a6c63708ce 0x1a5c001494f8816)) (q (w 0x254631c85968d2f 0x15bc2d6863d0b35 0x255603783b892a7 0xb2a48fc635123d) (w 0x23a4168495783d2 0x1c002814291d3 0x12c02780b292b3 0x256e2b785948167))))) (q (q (q (q (w 0x19aa4aec02d0911 0x13c139495f8c86 0x9ce2e98652809f 0xe922fbc5cf0bed) (w 0xd541d143a586aa 0xe861aa83a08747 0x12b21bbc35306ed 0x72c10444ad896e)) (q (w 0x7ae0e481ea8413 0x2532329c1cb1091 0x4244134849896a 0x175e2e285d6904f) (w 0x11920fec1c303f9 0xd2c1b24465869e 0xd8e1a5836286cb 0xe221c5c34d0715))) (q (q (w 0x171c2f34389869a 0x17962e385e48bcf 0x7622b6c5c90ad9 0x7040ed41d98382) (w 0x139e17284e683b7 0x240a446c6331119 0x18dc4a349038c66 0x253627f891c928f)) (q (w 0x1602497c5c7125d 0x1a5400141c18382 0x1a3634680028b03 0x8c2001c6930005) (w 0x1ae411846938d6e 0x1a5636b83d68463 0xf5a35bc6d907ad 0x1b7c1eb46b98dba)))) (q (q (q (w 0x1b5e371846487af 0x15b2232c6e508c9 0x1bd42b646d98de2 0x1b7e377856c8dbb) (w 0x15b2371c6f30ad9 0x1c3c349456d8dda 0x1a5638786948d27 0x1a9a2b6c70f0ad9)) (q (w 0x1c4434646a78e22 0x8c638882308d1b 0x1b7a35bc7110d6d 0x1c3435046df8e22) (w 0x1aa638686a88d43 0x1b2a359c70d0d65 0x1c3436946cb8e1a 0x1b5e38686d68da7))) (q (q (w 0x1aaa36cc70d0db1 0x1c1c38246ab8e0e 0xe38380028dcb 0x1602366c6eb0d99) (w 0x1bac35c45818dd6 0x1abe36386ae8d73 0x5a34ec6c70d39 0xf8400b46c78fa6)) (q (w 0xd5e1ab801687c3 0x5a1a9c353002d 0xd2400b46eb8fa2 0xd561aa80168693) (w 0x5a1acc359002d 0xf9c00b43db87b6 0x1bb63c4801687cf 0x5a377c7c1002d))))))) (q (q (q (q (q (q (w 0x1eb400b46f18f86 0x1bd63ec80168de7 0x5a382c7c7002d 0x1ccc00b47078f9a) (w 0x1c3e3e580168e1b 0x5a388c71b002d 0x541f540178e9e 0x1c6e3b683ea802b)) (q (w 0xfaa005c00b07d5 0x1dec38d40118022 0x1b1e3bd86c687d7 0xd22375c7790dd5) (w 0x73c1ac43498ed6 0x1b760e386dc86b3 0x15b2371c1c70dc5 0x71c36f456d838e))) (q (q (w 0x71e0e386d88dbf 0x1bba36cc7630dd9 0x1dc437846ed8ede 0x1bc63b486f28ddf) (w 0x1c12379c7810de9 0x1ddc38346f58ee6 0x1c1e396870c8e0b 0x1c42386c7750e1d)) (q (w 0x1d1c00b470f8e2e 0x18a44a18660802f 0x18cc242848909d2 0x1c5e2dd89128e23) (w 0x543d0471b889e 0x1cce40b800b0022 0xb3a3a3c32f1075 0x189c32788e90642)))) (q (q (q (w 0x1dae15282bc8e9f 0x1db60f182b105a1 0x126423183810d1d 0x18543a74779892a) (w 0x1e2623583528e9f 0x224a3d6c485109e 0x22523e0c45f08ba 0x8f23e1c1f103ee)) (q (w 0x1a3a14ac2950516 0xc8c1a347c78242 0x1f360fa858e8f97 0x53a324c5230c91) (w 0x14942af40e181c2 0xcbc09388368fa3 0x1f661c9859e8fa7 0xb72449c3f708f9))) (q (q (w 0x23a60908895855a 0x13ac489c5230abd 0x13ae27587d092c3 0x258e06c811f0291) (w 0x5224b2c60f05b9 0xc3514967824e 0x13be27789128007 0x19ba351c1f50b21)) (q (w 0x1bc2337c32f0a62 0x244e0058011002a 0xb7a4b4c60905b5 0x44379496b83e6) (w 0x19b24b6c81b0016 0x17c47c43298652 0x1f1e09587c692df 0x22624b8c0710299))))) (q (q (q (q (w 0x49c16e489981a6 0x25d627b856292e7 0x25de2e285cb0cb5 0x19624bcc6c30625) (w 0x191c32e497b8b96 0x19d24bfc30912fb 0x18dc42249818c76 0x96c12e866a908b)) (q (w 0xd3c1a584769307 0x9644b48982930b 0x1a4c360496984b6 0x1a543704285850a) (w 0xb6a21cc4390d83 0xe4c25246e1864e 0xaac37049878c7a 0x119c25984a88dc3))) (q (q (w 0x23ae0e888ea9313 0xb824c5c60d0b21 0xb6a4c6c25b04b2 0x17144bd498f84b6) (w 0x2646121866092f7 0x1642001c00301f1 0x3a40a740f9808a 0x106c2c6499380ca)) (q (w 0x3e602180f8932b 0x19a24cbc0710429 0x16524ccc5cb0b8e 0x17a42d9899b8726) (w 0x267e233848a933b 0x19a24d0c071076d 0x268e2968561082a 0xd4a4d2c0c10005)))) (q (q (q (w 0x1c40a749a7806e 0x26ae21b83b89353 0x19624d6c0210429 0x9144c849af8bae) (w 0x26462f48674848b 0x26c623384b310b5 0xb524d9c53105a9 0x45424549b58a3e)) (q (w 0x7244d349b788ce 0x26e628f84a6934f 0x1eec48949bb823a 0x26e61bc89b89227) (w 0x146a4dec2a10e51 0xd524dfc4890806 0xfcc41249c1802a 0x92c46249c387de))) (q (q (w 0x271e38585e4938b 0x5400580110de9 0x188c33a49c98ffe 0x273623384ae9397) (w 0x8524e7c45d08ed 0x1c242f249d183ea 0x12cc23389868e13 0x274e00680a8930f)) (q (w 0x25bc4b189930d1d 0x275e1ad83b493ab 0x1ae24ecc011134d 0x25b24edc52d0a46) (w 0x157a4b6c81b002a 0x108c33a49dd89d2 0x278621a856293bf 0x8f24f1c4ff0abd)))))) (q (q (q (q (q (w 0xb32146c297051a 0x12ba4f2c1cd0392 0x27a608e89e786f2 0x27ae08a8117002d) (w 0x27061c683951381 0x19624f6c10506a9 0xe4c25349ef8c8a 0x27ae08289ea93e3)) (q (w 0x166c2ca8275040d 0x1dc22983ca84eb 0x27d6082848893e7 0x84a4fbc3030cc1) (w 0x230425349f983ea 0x27ee23783569183 0x61a4fec6430cd1 0x1b44d549ff8136))) (q (q (w 0x26561be89949357 0x175c1b186cd0df9 0x11e412580231403 0x28160fd82de9407) (w 0x1af435d85810f8e 0x2ec01380b8940f 0x282e29785609413 0x2672506c54b0949)) (q (w 0x108c1d1499d8c76 0x14741ee8518941f 0x6ac21b856087bb 0x2ec01380a08a33) (w 0x10841d240278172 0x21408681688a3b 0x284e28f84929423 0x251250ac5d50af5)))) (q (q (q (w 0x14c44a649458096 0x286603f8168942f 0x209a50dc07b06ad 0x14ac2af4a1d8c6a) (w 0x12a421083a2943f 0x288e09c88229443 0x28960b1804902d1 0x15f2513c94b0af9)) (q (w 0x122a514c6130c3a 0x14ac2ae4a2b88d2 0x176c0f38578945b 0x28c62b78578945f) (w 0x12aa519c117123d 0xdac2424a3588ce 0x48c0968696946f 0x1de636d83d70ef2))) (q (q (w 0x245251cc4670905 0x12c44394915897a 0x13b4290855e9477 0x134c26a8478947b) (w 0x70c0e282da947f 0x7162b7862e8387 0x29062418035090d 0x2612521c1a70ac5)) (q (w 0xac44d3498589ee 0x2472522c2cb059e 0x18cc2434a478a56 0x213e25f884e9493) (w 0x292e417867b0fad 0x21061a7834d1081 0x1652526c5051109 0xa943084a4f871e))))) (q (q (q (q (w 0x294e31e899a94a3 0x29561a7834d092d 0xed23b6c6350ed9 0x18f42554a578b52) (w 0x296e12981ea94b3 0x592388c36b0e21 0x18f442d4a5d811e 0x78c17182ca90b7)) (q (w 0x29862d7827494bf 0x5ca531c6a903b1 0x1084255417385f6 0xa944b942fb8952) (w 0x299e044815e94cb 0xa94423c30f108d 0x121c201848894d3 0x26fe4df848694d7))) (q (q (w 0x157a414c3991051 0xcbc5324a6d8342 0x129402a84a894df 0x16c14f822680ab) (w 0x29ce1b5857694e3 0x1eaa43ec63310f9 0xc3c15e4a4b9496 0x29de21f83cc94eb)) (q (w 0x29e627481990abd 0x208253ac2a514e9 0x11142b44a7b8a3e 0x11141b483c494fb) (w 0x1f2434287aa94ff 0xc6c52f4a4b9496 0x28de0888a369503 0x3f4158846f01a1)))) (q (q (q (w 0x21940084a83827a 0x11ac2434865895a 0xe5453f8864950b 0x21f2432c07b027e) (w 0x15bc2be4a7f88d6 0x2a261b583c2950f 0x22c2545c32f05b9 0x11b402a48b183ea)) (q (w 0x2a3e237885a951b 0x2f2548c1f511dd 0x2a22549c44d0136 0x2a261c6843f0b76) (w 0x2a5618d810914bd 0x165a51bc4c3146d 0x12d44394a97840e 0xdac51c48738222))) (q (q (w 0x2a6623684a89473 0x18a42be8a5b0aed 0x3fc53f4a5b8c32 0x2a7603d81669537) (w 0x2a7e088863705a1 0x2a86016803502c9 0xb42551c63505a1 0x2a9631a81e301fa)) (q (w 0x7aa553c08f02cd 0x168c2c64aa984a2 0x26762b7899c9557 0x1bba556c83905bd) (w 0x27ea557c0fd021a 0x18f425384a9073e 0x78c15782cc93f7 0xa1e14382909563)))))))) (q (q (q (q (q (q (q (w 0xa4610082890455 0x1652559c45b092d 0x18f41d04ab58c72 0xf5a55bc5970b32) (w 0x26c255cc3fb09a6 0xcb443549b18c7a 0xdc0f54abb864e 0x37c0798696957b)) (q (w 0x2b0627b88e6957f 0x2c00880150e0d 0x41434c4ac38e82 0x1a5c55c469988d6) (w 0x197415e865b0042 0xa41114ab98576 0x18cc51c4ac58066 0x18ec2368a0c9473))) (q (q (w 0x21ee321887a88db 0x5a2506c30d0cb9 0x1582563c08f0986 0x1252564c4370346) (w 0x131a565c45b0252 0x2b360af81630116 0x2182567c4b9094d 0x25ac0ec48618a1e)) (q (w 0x1aec2c086a90276 0x9243304ad18d7a 0x125a569c30d0576 0x2b5609d82df008e) (w 0x15ea56bc7010bc9 0x14ac4114ad986b6 0x14a40d5856095b7 0x2b7e0d0814895bb)))) (q (q (q (w 0x53a42ec85d0929 0x18b41684ae180d6 0x119c259887c95c7 0x1a7634e807295cb) (w 0x266a573c11114bd 0xcbc0e1499b8ade 0x2ba61fb83b08387 0x12ba202c40506ed)) (q (w 0x19a2575c6750c4a 0x20f2576c6430a52 0xc545584aef89ee 0x53a558c2e30c6a) (w 0x130c43e4af1834a 0xdac319848a95e7 0x287e0d08a1e95eb 0x2bde10183970b35))) (q (q (w 0xc0257cc1e50459 0x10b42b04301898a 0xba4041816895f7 0x2a3e09e8a8e95fb) (w 0x216a57fc03706ed 0x19ec3b3485b8976 0x1b8a0e1c1c30efe 0xd440e346e386a2)) (q (w 0x1b761a886dc838f 0x1b7a2b6c3510ad9 0x444557435186a2 0x1d9e2598a388dbf) (w 0x21ca3bfc4c31535 0x12ec54748738c6e 0x1c6e25e871a9473 0x24524dbc637136d))))) (q (q (q (q (w 0x16d414849158c66 0x2a262598a888523 0x2192547c2e71549 0x4443d648658976) (w 0x264631c89908f5b 0x16662cc861d0b39 0x270a2cec2b1151d 0x544ec49c38a02)) (q (w 0x7dc02f821493b3 0x1a260e1868883ef 0x1db2547c1f505bd 0x48c24b4a9b820a) (w 0x281a552c37f08c6 0xb7c16e81f905e2 0xbcc16d4aaf8386 0x236c2c742f385e2))) (q (q (w 0x96e12e825b11b7 0x52a580c37f0b19 0x48c24a4b03825e 0x4fc09e86f2960b) (w 0x34002811a960f 0x2c2e1bf84969613 0x11da4f6c11713d9 0x1a5c34483d709e2)) (q (w 0xab416f4b0d8386 0x230c23b4b0f8266 0x1a7c07a4b118a02 0x76a589c1c30d16) (w 0x43450c4b158482 0x4f407e81629433 0x12fc0dd8168962f 0x252c2de89029633)))) (q (q (q (w 0x2c6e172811103c2 0xf9c1a9851b0915 0x14c447f4b1d87b6 0x14c1a0822291ff) (w 0xb440e6862d163a 0x18dc0aa859d03c6 0xc6c58d82e50222 0x1e41a1815e963f)) (q (w 0xb440e6862d163a 0x44431b859d03c6 0x2c7c18d8b1b05ca 0x2c8627f8714963f) (w 0x2c7e0888b1f14bd 0x88a591c1ff0445 0x2c8c11e4b2583c6 0x2c741f48079050e))) (q (q (w 0x73431682b1137e 0xc5418d81e305a2 0x44431b8ae70632 0x2b9e58f8b1b05ca) (w 0x2c6e0ce81a30e29 0x18e42cf85cf1251 0x18ec2a384ae9253 0x119626a8464963b)) (q (w 0x1356024804d094d 0x24b631e83931259 0x2c7e094853d10b9 0x2c8e09485350929) (w 0xe22593c8350cd5 0x3a434b8b298daa 0x258c0a681490082 0xd8423d4b2b8386)))))) (q (q (q (q (q (w 0x1b4435b868d01d2 0xb8447480470712 0x14d44788b2b0322 0x70c094845b1046) (w 0x14cc29c886a86c3 0x18a42454b2b8386 0xfc42af4b2d8c2e 0x70c4974b2f8ac2)) (q (w 0x1f0e0e187c2925f 0x1a32345c1c30d15 0x70c3e0468d8386 0x1a5e0e186968f83) (w 0x1602347c1c30d1d 0x70c35e45818386 0x1afe0e186be8d7b 0x1a4a35dc1c30d75))) (q (q (w 0x70c11846938386 0x21ae0e1886a8463 0x2752142c1c30509 0x70c00149d58386) (w 0x26960e189a48007 0x281a3e3c1c30f8d 0x70c3bc4a078386 0x2aee0e18aba8ef3)) (q (w 0x2afa55cc1c31571 0x70c5684abf8386 0x2b46217886a8387 0x1ad62c086b503f9) (w 0x266a598c4d90aa1 0x160435e499b8b5e 0x2cd634787029667 0x2afc1eb4b378bca)))) (q (q (q (w 0x1a6e345869a9673 0x2cee0ec85810d59 0x5400580110e19 0x1a5c1eb4b3d9012) (w 0x24fc1588706967f 0xae44724b41859a 0x163a5a1c4f708fa 0x228a5a2c2df0c1a)) (q (w 0x250a5a3c1f9065a 0x232230dc62b0c36 0x1b9c28348c98396 0xe8c25346958d2a) (w 0x8459d46e793f6 0x28424a1c2bb057a 0xaf43d44a1185ca 0x2cee32e86090c86))) (q (q (w 0x21ac4af82631145 0xc1c28084f11576 0xe7c2cd4b49861a 0x21fa5a5c63d0406) (w 0x304589487f8976 0x2d3e21787c0969b 0x14145a8c0f1121d 0x2d5612a809e96a7)) (q (w 0x122a5abc35d167d 0xb7208bc637022e 0x1e5a5acc2a5025e 0x2bfc2bc4b5b853a) (w 0x17442e683df0aee 0x2d762d48b5a95ff 0x173431985af14e5 0x34c1b34a738ba2))))) (q (q (q (q (w 0x2d862d6859696bf 0x1ac3f284c30e81 0x16c42bc4b6380de 0x2914316894696cb) (w 0x18dc0888a25059e 0x165c02b859496cf 0x12244d3857316d3 0xb3c310862d0562)) (q (w 0x18dc2e885cf0596 0x17442e78b6896d7 0x29ce53987e496db 0x2dbe36d86d30711) (w 0x34c08489250eb9 0x71e0e386da96e3 0x2dce2d281e30f2d 0x2dc60888b710fe5))) (q (q (w 0x5a25bac11d0919 0x228a5bbc1670192 0x16945ad4b7983ea 0x23b60fa88ec96b7) (w 0x15da5bdc5311679 0x17442e6836b0c66 0x24ba5bfc7e516fb 0x2e0633582d50a6e)) (q (w 0x85a5c1c19f0299 0x7444fc4b8583ea 0x173413f86010af2 0x205c5ad87970ba2) (w 0x3ac0a549f98d02 0x15ec1ad847c970f 0x7d410981d10572 0x2cf440d84f7110a)))) (q (q (q (w 0x1fcc342867b0c02 0x27e431a86330f4e 0x9fc340881716b6 0x17341f483e507be) (w 0x2d0c23b49f98f2e 0x4fc3634b4389ee 0x43c5adcb7702ce 0xcbc1704b7782d2)) (q (w 0x2e2e33382e09713 0x15e25c6c10f1631 0x16fc5be4b8f8c26 0x2e4e183876a9723) (w 0x27e25c8cb910fe5 0x1a0c40449f9853a 0xde42cc4b9591aa 0x2e660978aac972f))) (q (q (w 0x7b431e87ff0a52 0x17442e785990b2a 0x2b660e88ad89737 0x2ca25cec1ed11dd) (w 0x16b44084b298d2e 0xdda5d0c9f9173f 0x18d4165857f006a 0x2e8e2e885cd07be)) (q (w 0x7b40e88b8f0b2d 0x1e5c03882170432 0x173c13f8b5d053a 0x2e5440b85d10b9a) (w 0xf7c1f283e91586 0x2d7630089f91022 0x2acc5becb7d0fe5 0x81a5c7c379025e))))))) (q (q (q (q (q (q (w 0x183c4784b9596da 0x2e3c2ca4ba585be 0x173c2e88a530ffe 0x2e9e49b881a971f) (w 0x294c3ff8b8f0c72 0x17443008b5d0fca 0x2b0c4fc88110b9e 0x2d761ef83e507d2)) (q (w 0x15da5c7ca530fc9 0x8dc55ec579157a 0x165a5d4c5d10b9a 0xa745d48613172a) (w 0x27e440882b50472 0x1fca5cac5cf0ba2 0x2e845ca4ba981be 0x2a2e08e8a8a972b))) (q (q (w 0x153a5d0c1330929 0x206c31c86750cfa 0xf942e785d3126e 0x1b1a2a7c48f07d2) (w 0x1ffa5d5c0fd021a 0x204419ec33d0a9e 0x16b457f454f93f2 0x2e543d384730c6a)) (q (w 0x27e4408854f0726 0x12d41a08b6a95ff 0xb9457f87f30dbe 0x153c5ae8b950f4e) (w 0xcf22a7c9f91022 0x27e4408854f073e 0x153e0298206867b 0x85c0db8b630e4d)))) (q (q (q (w 0x14c025815f02ca 0x88410385a10f2e 0x173c2cf859503da 0x204413f85d10472) (w 0x444172833d13f2 0x1b7e5ae8b950f4e 0x13a427f884f1011 0xc0c3ae86430cba)) (q (w 0x18e416788271036 0x44436f861f0c42 0x2e543d382e50c6e 0x1b7e4fc881116ba) (w 0x249257fc3031499 0x1d7457f82cf01a6 0x18f4413881b0ffe 0xb9430986210c72))) (q (q (w 0x116442d8ba295ff 0xb945b889270ffe 0x74411c820700a6 0x1e5c13f85a10426) (w 0x167c0f685950442 0x204436f87f315fe 0xcf42e885cf13f2 0x1e9c084875d01a6)) (q (w 0xd061a08b5d172a 0xd040af833f0595 0x16843cb821303a2 0x88410380530096) (w 0x2bfc2cf859503da 0x173c5ca87a705ca 0x2d7413f85d10472 0x1fcc19e89f91022))))) (q (q (q (q (w 0x14c49942078dbe 0x4f407f81648443 0xcfe1cf8a96867b 0xd062e885cd1149) (w 0x1b7e097896511e1 0x2dfa1a0c6350681 0x18cc2bc485b8b46 0x81e10387ba914b)) (q (w 0x24c2039c69b00e5 0x1f9234dc3870276 0x3ec36349318b76 0x191427886589267) (w 0x27e625f8a2492cb 0x262e0fa898b05b5 0x2a5e30986210599 0x196a57fc0710431))) (q (q (w 0x13b44974b5d8c86 0x2dae34087ba96c7 0x2864363807516b5 0x1d725adc1b7162e) (w 0x14a42ae4b718636 0x2e56085816296ff 0x24f25d1c07502cd 0x2b74393493d86b6)) (q (w 0x10b41c984530ffe 0x74446587f295bb 0x17342bb857b0c66 0x91c35d48cb8ba2) (w 0x51c3e38367057a 0xa943e785c300ce 0xecc1ad88ca975b 0xb7c1968327175a)))) (q (q (q (w 0x2d2c55b81ed1146 0x173c1a087a7054a 0xde421685d107ca 0x1ffc31e833f0fca) (w 0x2e6c1bc8add116a 0x81c30185d10472 0x19ec40d85cd0b9e 0x158c27b8b7c867f)) (q (w 0x10b422987270356 0x17342e782070c06 0x51c5c98bac95bb 0x35c1868aae96fb) (w 0x7441b382bb155f 0x2df416f81ed044e 0xd6c1dc805b00ce 0x2b743f285a31196))) (q (q (w 0xd043d382a5168e 0x180c21687cf0b86 0x206c2e685cf040e 0x205c19f88110cf6) (w 0x2b6410a48cb96d6 0x2b743f280710772 0x232c3cb85a503ea 0x2dac40b833f1022)) (q (w 0x173c1038603085a 0xd043cb433f8b9a 0x1a1419f88088683 0x35c59f433f8f76) (w 0x13b449786689197 0x70256cc6430aaa 0x74c0ea812b0242 0x7d4193821505be)))))) (q (q (q (q (q (w 0x1f3c2e182a516f2 0x1c433d881b0b42 0x2b763d385bd0f2e 0x2e7a5bec2a70575) (w 0x2b763dd833f15ba 0x26ac370c6e10509 0x744120857f06b6 0x7d45c2825b042a)) (q (w 0x17442e685c30c6a 0x16843dd867b1036 0x2b745cf879700e2 0x1a14404833f0b7a) (w 0x17843344add8f76 0x2b744984b9b8a5a 0xd9219fc741067e 0x1be23a0c6970d9e))) (q (q (w 0x1f0c2c849318d26 0x10ee360843a95bb 0x10cc1dc83f50ac5 0x2e7e03883b88d83) (w 0x1d725d6c4510ad1 0x7cc3474baf89f2 0x2ece16f8bb18d76 0x19624cdc63d1335)) (q (w 0x1a5a5dac64509a6 0x196a5dbc123025a 0x21ac5dcc647060e 0x2ef6121886a9777) (w 0x2efe0f186350afd 0x2e9227ac4f50ac5 0x2f060978041007e 0x1ac25dfc35b177d)))) (q (q (q (w 0x2c425e1c1fd0462 0xa8c48f4bc588b6 0x1a143dd4bc78d8e 0x244608989109793) (w 0x2eaa404cbc91011 0xcfc0b1816700f2 0x20c2ce86c69793 0xb822cec33f00f2)) (q (w 0x16a41a04bcb83da 0xd062d08b6b102e 0xe825e6c6050b1d 0x27825b6c59516da) (w 0x4e456d49e189f6 0x16d431c8b6c95b7 0x2db62e883e50b9e 0x1eea5e7c1391559))) (q (q (w 0x1aea5d3cba70cf6 0x7ec34d4a6394c6 0x2f4e087816497a3 0x58434784b51751) (w 0xcfc3e7805b00c6 0xb41bb4ba981a6 0xf7c0b1815f096a 0x2dc41a34bd5867e)) (q (w 0x202410381990352 0x1fca5b8c33f05ca 0x157c274887309ee 0x2dc6404833f16e2) (w 0x1d745ebc19d1155 0x12d418d8bd98fe6 0x1c9c0db8b5b068e 0x1ffc404820716e2))))) (q (q (q (q (w 0x2dc619f82e5174e 0xcfc43f81a30e4d 0x2eca43fc1991012 0x37c192832b031a) (w 0x2ece15287cf0b86 0x15fc1bc805b13ad 0x12d431984ab02c2 0x17345d987f308ce)) (q (w 0x1f940cc833f0ba2 0x2e9c3ff80d310fe 0xa145d48b8493af 0x2044193832d0d76) (w 0x275c31d863d1036 0x6643d387970b86 0x1ffc069887f0fca 0x18cc3f949d7974e))) (q (q (w 0xee41ad84750afe 0x275c21b806f0aba 0x17442e6887f0fca 0x1e5c5d387ff1012) (w 0xc9c56c49d781a6 0x16b4408867b1036 0x1f3c2e685cf0c06 0x2cbc2168809040e)) (q (w 0x20244eb855f0ac2 0x167a4ebc32316e2 0x18ec33a88110946 0x2a2c16f881b03ea) (w 0x173c2e9811d0a9e 0x128e3cb85d10472 0x7440ea81d313ad 0xa943b584a30576)))) (q (q (q (w 0x1eec1918b710f4e 0x153e3cb8ba70ffe 0x2b9c3f98bbf1581 0x20242a985d10b9a) (w 0x275e3dd833f0a9e 0x2b660448ac90e4d 0x21fc0af8ba98fca 0x34c404833f0332)) (q (w 0x297625d8a5c9767 0x10dc39381b714cd 0x2ecc2b08a5d0fca 0x34c19f82e91012) (w 0x7b4041822294cf 0x4fc09e82df0d8e 0x299c19f8207023a 0xa943b582bb03a2))) (q (q (w 0x153c1748ba70ffe 0x275c3d387bb067e 0x275e5b887ba8a9f 0x6bc36381711505) (w 0x5940b1807b010a 0x12ec17283e90476 0x6a44554a67867e 0x44408487f30eba)) (q (w 0x12ec5ad872714ce 0x2d6e19f82e51012 0x2dc6408863d16c1 0x17442e781ed03ea) (w 0x19725d9cba70ffe 0xb6c3048bbf89ee 0x2f6e2a78bb31012 0x4444398a7917a9))))))))) (q (q (q (q (q (q (q (q (w 0x29e6404833f1092 0x2d6c53c8bdb0fe5 0x1eec1728ba70ffe 0x2eac5e34b5b867e) (w 0x47409f813d05ba 0x153c5d387ff16b6 0x1e5c3dd833f05ca 0x81c0ad8b2496b7)) (q (w 0x22ac3ae4b25867e 0x202419f8199035e 0x2cc0d48726978f 0x2c943ae80a11156) (w 0x57c08681091756 0xf7c11b8bc90b3a 0x1fcc5e382e5040e 0xcfc404855315ce))) (q (q (w 0x78419d82ca8167 0x4fc09e8bab0d8e 0xb944eb8b5b0166 0x1eec5d387ff067e) (w 0x2de40f68b708677 0x1ffc2e885cf1146 0x1e5c2a7859d974e 0x88a4ebc33b0f4e)) (q (w 0x7b40e88a5d1752 0x1dac45182bb01a6 0x1ffc4048207054a 0xcec3d3854f174e) (w 0x1eec19f89d705d2 0xcec3d3854f16ea 0x204431e87d88677 0x17442e781ed03ea)))) (q (q (q (w 0x1f6612c886a8a9f 0xcfc088810917b1 0x2ecc10a49d79012 0x1e5c5e3815f00b6) (w 0xcfc17282cb03a2 0x1eec4eb833b0606 0x2c9453c87f2964b 0x2e9c3ff89d714ce)) (q (w 0x275e3dd833f05ca 0x2ce4eb80b30f75 0x4f45d589570d8d 0xcfc17280b3027e) (w 0xcec1818ba70ffe 0x10b41e240b38f76 0x2d0c2ae835b12af 0x3ec363839509ee))) (q (q (w 0x5645d387ff0976 0xc0c1038323068e 0x1e9c4048bc70676 0x56619f87bb0166) (w 0x228a4ebc30f0eb9 0x2e9c3ff854f02b2 0x34c15f89d7020e 0xcec05987a7054a)) (q (w 0xd745a74159867e 0x13dc5a1855d08f2 0x1f3c2e181590fca 0x3ec363803b03aa) (w 0x34c15f89d7020e 0x2cc3d38809054a 0x23ca0acc33f0676 0x5645d387ff10fe))))) (q (q (q (q (w 0x117426b454f9012 0x19ec40d86431576 0x614219842f02d6 0xc3428b875d0aba) (w 0xfa41ef891b09ee 0xc0c2a987cf0b86 0x56415284730676 0x2cc3d38809178e)) (q (w 0x153c3f2859d0f76 0x22320acc0b30f4e 0x43c0f5816b8b76 0x21f419f85d1046e) (w 0x5643f984b508ce 0x1e5c19f8ba70ffe 0x42c4eb42378166 0x1b9a2a7c7a7067e))) (q (q (w 0x1d403f867b0aa2 0x13a42ae84370e4e 0x1d740d78a4902c2 0x8dc3f2854f061e) (w 0x154c1f483e50ef6 0x1e9c3dd833b1012 0x1fcc25a84670166 0x2e9c3ff879702b2)) (q (w 0xc8c2514159867e 0x564152811d05ba 0x2cc3d38ba70ffe 0x8de25d8aa682b3) (w 0x10dc07d8baf0ab9 0x22403c87270d8e 0x2b141b381d10446 0x202419f820701a6)))) (q (q (q (w 0xfa456c815e87d3 0x228c0f682370fca 0x81c5e383470646 0x202419f82e90ffe) (w 0x1e9c19d8303174e 0xfa63dd81590166 0x275c251c1af1729 0x1ffc1f487f3096a)) (q (w 0x2cc3d3833b174e 0x1eec19f815905d2 0xc8c5e3834687d3 0xcec181820705ba) (w 0x4743dd815905d2 0x1e9c19f83e9054a 0x6bc4eb454f8166 0x153c3f984b516ee))) (q (q (w 0x4fc09e86c70106 0x1e9c0ac82e907d2 0xcfc19d87bb0166 0x12ba059cba70ffe) (w 0x41c49941598c5a 0x174c4c0433b867e 0x147c5d387ff0b9e 0x14c440d83370166)) (q (w 0x2024059823b0472 0x14c433d881a8477 0x2ce11d88090166 0xb9c0848a5d0fc9) (w 0x8ee059833f0682 0x2dfa173c0f30d1d 0x10b433d881b09ee 0x81c2e685cf0c06)))))) (q (q (q (q (q (w 0xcde40480b30b42 0x8b41f4c1d106cd 0x81c069833b00f2 0xcfc17480b30b42) (w 0x1eec19b87fe8677 0x16a45c78810866f 0x205c2e885cf0b4a 0x153e05985a116d6)) (q (w 0x57c04484570c05 0x8ec11b87a70676 0xf941ef85cf035e 0x20242a982070b9a) (w 0x1e5c17480b30b42 0x82211bc33f0a9e 0x8b44088b731612 0x23c5298a5d0456))) (q (q (w 0x81c2e882390b9e 0x2cc2d08b6b102e 0xcfc2a7879705d2 0x1e9c4eb8b508473) (w 0x13e411c87e50682 0x1eec19b82370eba 0x8de40484730166 0x8dc08e852b0929)) (q (w 0x2be211cc80908b6 0x1b1c04187bb05d2 0x153c09f813d0f2e 0x81c11b82390ffe) (w 0x8de05985a1067e 0x216c40885a914e5 0x2dac40b82370fe6 0x2e4211cc0b30b42)))) (q (q (q (w 0x8ee11c8797046e 0x7b40af811d1559 0xd9c294822b01a6 0x206c0e881b70112) (w 0x180c5b6857908ae 0x2b9c3d3823b0c66 0x173c3ff87bb05d2 0x17442e683e507be)) (q (w 0x20242a9833f040e 0x216c40882390f2e 0x2dac40b82370fe6 0xcf2103c0b30b42) (w 0x15e44d3821d043e 0x294c55b86330aee 0x1e5c1038b4b096a 0x1fcc42d88110472))) (q (q (w 0xcfc05985a1046e 0x17342e88b6b102e 0x52a059c5cf07ca 0x85a103c05f025a) (w 0xe24020821f808e 0x1a5c1c38496846f 0x10644fe4239976e 0xcde29c84930477)) (q (w 0xf241e3844f0991 0x125c02f821e8677 0x197210fcbb70d2e 0xcfe278833d8c8a) (w 0x125c1a0c0470429 0xf1a02fc12d00be 0x1c94096c4510b76 0x155c45687e3100e))))) (q (q (q (q (w 0x16c038806500d6 0x52c0a48379082e 0xd2c1fa8129092e 0x11e423d8a3f06b6) (w 0x17a1efcacb08b6 0x1abc10f8697162a 0x1ee428083d6843f 0x2b2c24b841709a6)) (q (w 0x3640948a55043e 0x116c15a83df01d2 0x91c121821887cb 0x2c4433086470626) (w 0x17c58a82368627 0x1b1434586ab070e 0x115e10f86d50d86 0x7d45c28b150429))) (q (q (w 0x13262c08b290d5a 0x116c23b83f70625 0x1ac09687188627 0x1ebc22b831300b6) (w 0x1ee43da83d706ba 0x295410f849706f2 0x2c8c23b835b056a 0x16ec19d412d88b6)) (q (w 0xf94295812c8627 0xf7c06c80e901ca 0x116c0948497082e 0x23ac02f412d9596) (w 0x1f34594405f95aa 0x1d6c31a831b00be 0x163a02fc5c70b92 0xb7c195860d0bce)))) (q (q (q (w 0x17c1b081f511da 0x295410f870b092e 0x201a02fc45b056a 0x66436d833b8ad2) (w 0x534347842d07e2 0x1c41c08b9f0996 0x13a423a805f074e 0x51424784730c7e)) (q (w 0x36407480e501a6 0x116c591849714aa 0x85458a821687cb 0x201c33e881888af) (w 0x17c1ae83d70a9f 0x14f459183e508ee 0x105c07280d30a3e 0x36452a821f092e))) (q (q (w 0x14ac22d82b501d2 0x2b2c1ef8129025a 0x7c1d4868880bf 0x7c1d488ac825b) (w 0xea624b814b082e 0x11ec1fa8823147e 0x4a41efc45b08f2 0x17c1f2c7950f0e)) (q (w 0x15bc31c8a608ad3 0xe1c29987930f32 0x1e2c34488ad0076 0x105c1bc87950f0e) (w 0x1a5c59183d68b3b 0x1e543c3859d0702 0x125c20b80d901d2 0x15a4094882308b6))))))) (q (q (q (q (q (q (w 0xe041b0459d80be 0x134c1eb86970472 0x1e543c3859d08ee 0x125c20b80d901d2) (w 0x15a4094882308b6 0x1824588423980be 0x15a622d819105ba 0x534189c05b0625)) (q (w 0xd6c1ae878b0ad2 0x51424784730c7e 0x208c22d849706f2 0x17e11c805f0252) (w 0x8e402f850108ed 0x4bc1d4405f88b6 0x184211cc34b0f4a 0x4b42e585c90552))) (q (q (w 0xea624b814b07be 0x104c0cc833b07ad 0x2684265814f085a 0x2edc34483a700e2) (w 0x51424781230922 0xea41a582070a3e 0x28fc10384730472 0x11ec1fa834b09d2)) (q (w 0x18fc02f845b08f2 0x2f141eb41239596 0x81e29985390c86 0xd841c383130991) (w 0x11dc1ad835d0f3e 0x105c59183d70a02 0x1e9410f88f106f2 0x48c07580d90f3a)))) (q (q (q (w 0x17c22d848f08e6 0x48e565863f028a 0x1944c9818f0295 0x48e565812301d2) (w 0x48e091852b1595 0x48c3c180eb07c9 0x113c1e1405f80be 0x1a5a11cc5b3043f)) (q (w 0x1a22189c3d70266 0x4b41bf81f51136 0xd7c1bd8b3e8677 0xea600d89ac86c3) (w 0xf9600d80210431 0x132e2e585c90c21 0x1aea299c56f1251 0x192c19445698502))) (q (q (w 0x16760ea83668653 0x131422785bb0785 0x2c60588072898b 0x70615281d30381) (w 0x170e32582f10cd9 0x2ad22e6c2430425 0x173e2d685e90ade 0xdee1bd837f038d)) (q (w 0x22b436483850ad9 0x1954308837b06c6 0x13c436d437b87ea 0xa0c2b4456d8a02) (w 0x17461838b7c8ad3 0x1ebc3db88630471 0x85a2e9c7b50e62 0x1672058ca4b0162))))) (q (q (q (q (w 0xbd40be459d81e6 0x15a415582f305b6 0x13240fa8073015a 0x1a241e783f91652) (w 0x1ce525868f08ea 0xb2a056c6090cb1 0xe041b0417d85ca 0x4dc55f42f586ba)) (q (w 0xd7417a83d7092e 0x14ec29a80df08b6 0x125c020834086c3 0xbc5544341826e) (w 0x4de09b8496805f 0xf3e0e9830b0581 0x2ca2063c133018d 0xd8424b82df03ea))) (q (q (w 0xa9422d81390a76 0x8341db44c981be 0x1b3c36e83630b26 0x15bc2f48b60841b) (w 0x1a5c10646898c72 0xc4c09984130836 0x19541bd8611092e 0xd9c51f82bd0a02)) (q (w 0x132c2ce847908f6 0x83622d82a515aa 0x1a3c265853b0ad9 0xa9456a820d01be) (w 0xc4e2ce8a4b08b6 0x83418984c908ed 0x132c2ce8a231496 0x83622d82a515aa)))) (q (q (q (w 0x4da189c2490431 0x1b3435641378702 0xedc22b836306f7 0x104c24b803d0086) (w 0x125a264c001082e 0xe0403184570086 0x132435c88ad0d5a 0x14ec59f84c98002)) (q (w 0x199430846558a6a 0x1aae2d685768ccb 0x1994356c1331129 0xb5c24b4665855a) (w 0xd7c00f82150712 0x19943088697004a 0xe2629c845b0dc6 0x1a5c012801f0429))) (q (q (w 0xbd45944665961e 0x10422b46c38046 0x125a363c1f30d8b 0x1a3409d81f30d8a) (w 0x7b4344468d8d4e 0x1aae2b786aa8d8b 0x8f2199c0b30665 0x2cc18e423d8166)) (q (w 0x1b3605988e2863b 0xa52005c0b30015 0x2cc00842958166 0x5605980148023) (w 0x2702146c0b30519 0x2cc43246d58166 0xa1e05982868dbb 0x2322371c0b313b1)))))) (q (q (q (q (q (w 0x90414240b38166 0xaac354898d0ad2 0x2b541a086c7046e 0x1a3436886c305ea) (w 0x3d211bc02308b6 0x1dda07acb0f0752 0xd060e587810d12 0x1efc2b4c6890f6d)) (q (w 0x19f434488048d1b 0x1b0e342880c8d53 0x7b434686a98d52 0x292c32a8b0f0d1b) (w 0x83456d853d0046 0x2282363c45b1446 0x197c17282a30c6a 0x1cfc3d284cb0f72))) (q (q (w 0x1aa232fc5c50b96 0x292c11b8b0f03da 0x174c29a853b0a7a 0x288c32f86c706ba) (w 0x125c1bc80d308ea 0x2b6c1ad845b0272 0x8de1058123041a 0x15b4350868d01e9)) (q (w 0x83429e853b0a0a 0x11dc56d81231496 0x82c511845b046e 0x1414413875a81eb) (w 0x1ee423ac2a30c6a 0x3d439f87a50996 0x48c22d823708ee 0x1d5a07ac20b041a)))) (q (q (q (w 0x2c211bc1af0376 0xfe40c8819700e6 0xb84585849707de 0x288c22d81390caa) (w 0x48c52583a91626 0x2c3c34d820b041a 0x2c4c282847703ea 0x7d4587869b0752)) (q (w 0x48c525820d08b6 0x197a039c0f50416 0x1e9426587b908ea 0x48c22d80730e7e) (w 0x1ce069820b041a 0x19940f681f50ad1 0x13243df853b07ae 0x11ec3dc84790a02))) (q (q (w 0x288c1068073147e 0xe22058c45b1496 0x1ae433286d303ea 0x14e432182070ada) (w 0x28fc28084c90162 0x116c3dc847908f6 0x1cc525820d1446 0x31c0c986ac8163)) (q (w 0xcec5b740c7855a 0x288c22d84c905ea 0x31c2a78a4b041a 0x2c409c853b092e) (w 0x288c51f847b15de 0x1cc22d84790a02 0x2ad2039ca230a7a 0x25e2058c5af0bd2))))) (q (q (q (q (w 0x19e43a240c78d26 0x48e192886a81eb 0x64e222843d12d9 0x2c00a80110e09) (w 0x1cc02f872e832f 0x81e075847880bf 0x1d12106c79b0e62 0x2b52103c7a9040e)) (q (w 0xcee55f82f5854a 0xc0c168861b0cc1 0x297c0f186350713 0x289a21ec2e307f3) (w 0x11160f185bd0c6a 0x10f223aca810ead 0x17c22d847706b6 0x1cea02fc83d01a6))) (q (q (w 0x116c103852b0cfa 0x19f43d1443d80be 0x81c295843d01d6 0x17e41e845b00be) (w 0x1cc103c67b0f31 0x7340e48aa2887b 0xfe41b087a88993 0x20340dd83010fd2)) (q (w 0x19ec23b835b0a56 0xba4525845b01a6 0x17e41e805f087a 0xc0631a83890595) (w 0x21542d88b0b0f6d 0x27dc16943618f0a 0x15f42bd862b0baa 0x4bc23b835b06c2)))) (q (q (q (w 0x1e140f1873101a6 0x116c106863500e6 0xc02106c83d00be 0x20ea180c84b03c6) (w 0x250c18386bb0656 0xa9417a8ad30d1e 0x8c180879b01be 0x116c069847706b6)) (q (w 0x17c03987850f56 0x1b6202fc83d041a 0xa1a106c00b002a 0x17c433a43019562) (w 0xcea1b0c627055e 0x182415d433b88b6 0xfe62d88a868713 0x23c21c4c3890cb9))) (q (q (w 0x2f0434b443d88b6 0x20c40a6896301d2 0x3a41ef45358272 0x1ab417080470d1e) (w 0x4e421e85350322 0xf7c07a873a87bf 0x292c29d83d70db6 0x14ac02f84d30a02)) (q (w 0x1d5c084847481eb 0x141403987910f6a 0x3d607a852b00be 0xfe631a81e307f1) (w 0xf5a07ac67901e9 0x134c280856d07be 0xf7e21e841700be 0x17c27b86790f45)))))))) (q (q (q (q (q (q (q (w 0xc3409140f581ea 0xcec41d876b0656 0x292c269853b07ae 0x3d402f81238a02) (w 0x2a5409187a881eb 0x1d8403987990f7e 0xf7c3a2805f0a0a 0x255a02fc0f50fae)) (q (w 0x1ce0a7856100b6 0x5a02fc05f1445 0x3d600580150022 0x832091c64509ad) (w 0x13e43b0420d8022 0x10f612f81fc87bf 0x2ac42df82870459 0x1e4111447583c6))) (q (q (w 0xd7c5ab44d783fe 0x36407486968a6b 0x14e61a588ac81b3 0x17a29ec3f10771) (w 0x92415d405f926e 0xfc61f883b08a9f 0x196427b867d100d 0x20643dc85cb0b8a)) (q (w 0x1cea02fc05f1086 0x11e22b4c75701ca 0x17b42cb45cb89ee 0x17c649b881c8ba7) (w 0x172c22d89270ead 0x42418e82ca8c37 0x15e401a8404863b 0x188416880358afa)))) (q (q (q (w 0x182433544058c3a 0x197e29482d48cab 0x1ad2332c2630cd5 0xda42bd403f807e) (w 0x252401a466b8bb2 0x177c2cc468d94be 0x82613582088d37 0x2032350c1ed05bd)) (q (w 0x13c443546a9926e 0xc0c3e546ad8a02 0x1b4633d881c8d8f 0x21aa36cc9310bad) (w 0xde41e3472592fe 0x72c112472780b6 0xe1459f475d8392 0x7ec5994387870e))) (q (q (w 0x1a6e1bc869a8ef7 0x25520e0c1d50381 0x6ac45f4783886e 0x1e2e0948ade8f0f) (w 0x14d23c9c1ab15c1 0x3ac3c5434b8696 0xdbc0f4857c8a6b 0x123c47f8a228f17)) (q (w 0x1e7607883e88f2f 0x1a3617181e30d19 0x25b23d2c45b08ed 0x293a3d3c5e90bd6) (w 0x7b434d47bb8bd6 0xaa41538adc8d37 0x16b451842a98c1a 0x1f3621885608f97))))) (q (q (q (q (w 0x2d523e7c1d30575 0x12dc496440b8816 0x19ae2dd866a8fcb 0x1eea3c5c6350f15) (w 0xd3c3e047bb8b66 0x1fce2308b228f83 0x2e123ffca4b1625 0x292c5a648098b4a)) (q (w 0x205e1a68b289023 0x11d2096c34d0259 0xd345b7447585c6 0xd8631083609037) (w 0xe1a202c6130809 0x18d4346434d869a 0x96e0fc825a870f 0x4b2346c7c11619))) (q (q (w 0xc3c5a9412d8082 0xd860e683609047 0x165241ec0711605 0xe441e3484b883a) (w 0x216e0ea82be90ab 0xf1a431c8430e89 0x2012432c14d00b6 0x1cf243fc7910b4a)) (q (w 0x205244ac72f0b4a 0xdda44dc7990b4a 0x1bda1ddc3bb07fa 0x124a19dc5ab0676) (w 0x17a44a843fd8b0a 0x16160e581cf0f02 0x4400a800b06b1 0x1bde1d585608b57)))) (q (q (q (w 0x1212450c1a11215 0xdd448188ad8066 0x15bc2d7888c917f 0x238e2b78b649193) (w 0x240a475c4e9143d 0x1af248dc56f03ca 0x1b7a185c3050616 0x4bc59385df172e)) (q (w 0x8c2494c12f1796 0x1ad435884630996 0x2f0412382f103fa 0x2c0c3b5825f003a) (w 0xa941b38b5905be 0x21720fec12f1496 0x11c24c469b8d36 0xd4a358c13b05be))) (q (q (w 0xdc41f58011002a 0x24c6242892d86ea 0x70a499c3ef0769 0x70e52582a503a6) (w 0x1a824a8c0d315e9 0x118424a46a1854a 0x1a2c34f80f692ab 0x1a7e00d80f79496)) (q (w 0x228a4abc4631741 0x1624bcc32d03de 0xe761ce859f0852 0x271a4b5c13b12d5) (w 0x3b42c049818d7e 0x1262185c30b01b6 0x26b629589938272 0x173a4e0c1f51559)))))) (q (q (q (q (q (w 0xcac5e149c786f2 0xa940fa88f493af 0x27de1528a8e93b3 0x1f824e0c1391381) (w 0x27da391c723086e 0x7741664a23825e 0x8d419c4a2785c6 0x10fc1e542358466)) (q (w 0x28c60fa89008673 0x24060fa837f1201 0x1c8251fc0c90231 0xfac1ab4a4f80de) (w 0x10cc27e856294a7 0x29560ce876089fb 0x9a52ec51f1239 0x69c41840278146))) (q (q (w 0x1cac0d487128147 0x29864ab80f694bf 0x120a533c08b0789 0x1d92539c36b0986) (w 0x3b40e149e593ca 0xb945b34a7981b6 0x38603280e09503 0x2062543c0651211)) (q (w 0x99c2f24a8f9332 0x11440d4a958cd2 0x1d12022c493092a 0x68439844938342) (w 0xde424888649547 0x18bc1628af48923 0xec400f836490cb 0x188c2cf4aa7876e)))) (q (q (q (w 0x76601081d89553 0x2ad607380d70d2d 0xf1a55fc52b12ad 0x234562c5bf06d6) (w 0x2b662df888c9597 0x2b763db85a30f5d 0x2b7e40a85a30fd1 0x1b3a470c37f11c1)) (q (w 0x43c52d4af9976e 0xf3402683c29613 0x2c4e4348744961b 0x2c5621f84470015) (w 0x2c12591c0230769 0x6d45d6446388c6 0x248c3338498960b 0x532333c12f0dbe))) (q (q (w 0x16dc57b46df8336 0x3da57bc6290c3e 0x66c4d44b258182 0x145e26e85169653) (w 0x2cce2a384b70949 0x2d0e23384b10949 0x17242e385a50b1d 0x256e2f5895a8b1f)) (q (w 0x2aaa5a6c92d0905 0x1a3a555c5c90b8e 0x7bc5d84b4f81ce 0x15b427980f696a3) (w 0x13ce525868f0db6 0x120a0b6c16d05ed 0x175a17bc4851612 0x1f1c16f456d87ee))))) (q (q (q (q (w 0xa9406b80e716a2 0x165c45485948f8f 0x5344f483b69153 0x47c09286969613) (w 0x1ac578411f87ae 0x7340e7862e824b 0x2d560cf871896a7 0x9462bc82511579)) (q (w 0x8e255ec06b1705 0x2c0cb83530daa 0x65e25b8011002a 0x2d5e20e80110745) (w 0x1542599c63b1665 0x137e25384ab09be 0x2d6e1b585bf0af5 0x2d860a6801b0291))) (q (q (w 0x1a2205dc1bd0175 0x120a0dec5cf00ae 0xc343e74b658a1e 0x18d44f684868f9f) (w 0x18dc08a8a3a96cf 0xd541ab84a49477 0x1bbc4db801696d7 0x2db627484f709fe)) (q (w 0x28e06980a313d5 0x88a5b7c05f0f65 0x166a180c2e30602 0xe4c5b8c1cb039e) (w 0x1d725b9c7730c7a 0x24378475d853a 0xfc25bac013001e 0x232437743f187ea)))) (q (q (q (w 0x4c2d78b7300be 0x2dde0e4800f0012 0x61a5b9c5af16e5 0x7244524b7d8a22) (w 0x22343b748a5839e 0x73c0e485a10b46 0x190431d8b52970b 0x144e2898a7c96a7)) (q (w 0x11e2173c0df05cd 0x5aa53ec0df08be 0x5a0b5c1cf0392 0x1a143ba41cf861e) (w 0x2e4633d86f2971f 0x2e562ae81910ac5 0x245ba832f1721 0x1d725cbc00f0026))) (q (q (w 0x1d8e3b182e90b7a 0x2dd43968b9716f2 0x2dd44178b8e972f 0x11e418188e4971f) (w 0x132431a80d313ca 0x239423c44c989ee 0x2a7c264877093cb 0x2e5c3b28b7505ca)) (q (w 0x132639681cd0392 0x1bcc264867d0ee9 0x4c0048b75171e 0x14bc2ae44c9801e) (w 0x19de33b877c8ecb 0x27ba3bac1a112e1 0x144424249ef89da 0x7341728a9e971f))))))) (q (q (q (q (q (q (w 0x23944934b978392 0x144451d4ba18a0a 0x143c28483ea9477 0x2dac25c8b7a974f) (w 0x2dee1ed83e107ce 0x120a5d4c071170d 0x12e40a04bab8c6e 0x23ae4758af4975b)) (q (w 0x13a427f89eb0915 0x12fc5c74baf8c6e 0x125e3038496971f 0x196a515c6371455) (w 0xc4e18882830626 0x1bd25d8c10f0911 0x25b25d9c07f00ea 0x2c2a220c4410896))) (q (q (w 0x250c3f48adf01f2 0x205410587d716b6 0x18cc2ea87ca8897 0x1fa4261871096b7) (w 0x226c3e1859106fe 0x20643cc8b5b102a 0x74432e86050fae 0x112a388c6610492)) (q (w 0x197430386050c12 0x19842ea824903a2 0x36c07187450e22 0xad459d80d301da) (w 0x25fc41187f70712 0x238a225c4ff061e 0x1d14388844b0c66 0x34c07180ed01b6)))) (q (q (q (w 0x198459d81d10baa 0xc3c4bf87f70712 0x3b615a84ff1046 0x112e21984fb0ac5) (w 0x2072388c39912b5 0xdc45648d791ae 0x21f41b58a5a915b 0x256e0f286f291c7)) (q (w 0xe2259dc0e306cd 0x12fc0e888ad09d2 0x324024814096b7 0x25b40c984ad078a) (w 0x1e0443085090daa 0x1e62024c4b308ce 0x2b7c2d4856f1696 0x25b20c9c7e90b42))) (q (q (w 0x15142a0892d16ca 0x1e62430c63308ce 0x1fa42d4819312b6 0x1cc4dd81488327) (w 0xd9c5894073834e 0x2b9406981d112b7 0xe5403949bb8fee 0x45408287610de6)) (q (w 0x1244068b5f0f52 0x18cc0e889bb028a 0x34c3b3836b0966 0x1263fb8ae50066) (w 0x1d840248b290fd1 0x1fdc0f181150f32 0xd9c3d4407381a6 0x34c0e8874500e6))))) (q (q (q (q (w 0x1cc1b3886880e7 0x2e2039c1d101a6 0xb94049834504a2 0x6ec0b1816105d2) (w 0x2d5c1cd84250f7e 0x142425389fb125a 0x29ac243878110c2 0x15d42b880491272)) (q (w 0x12d42448037160e 0x1fdc319807308ce 0xd164a9881484a3 0xed40f681f506f2) (w 0x16c3cc85a9042a 0xe6e0b1816105d2 0x6640db88d30fd1 0x13a41ad81d10736))) (q (q (w 0x122401b8b07090e 0x1fa43198467096a 0x1fdc02480730f7e 0x946128880d11ae) (w 0x12ac26c84211259 0xe6e31e846713f6 0x18bc26d87111259 0x64c31e839b019a)) (q (w 0x18cc233878115be 0x1ea2434c571006e 0x1b6c0f1868f01ae 0x18421985250f32) (w 0x2d842b1855f00e2 0x1f5c40c8149029a 0x12424384e90fd2 0x1cc23381a1023a)))) (q (q (q (w 0x9443a287f70c66 0x78c038879891a7 0x66c3d4814d1377 0x74428887611676) (w 0x158a594c633090e 0x68427488d3085e 0x121c08e8b29101a 0x1cc23380490fd2)) (q (w 0x9443a287f70c66 0x180c4de868691a7 0x108c21384a69653 0x1ca42218b288847) (w 0xec44dc855c8887 0x28426a80b69373 0x8cc147827b0dce 0x1b8c2fb850d09b2))) (q (q (w 0x26e42168b290846 0x18fc2a989ab0e52 0x29ac12887450fd2 0x21a4274857506b6) (w 0xe6c46b80491272 0x1224243803711a6 0x1fdc319807308ce 0x26ec3d440a18f02)) (q (w 0x1d841bc8a69076a 0x20344308511094e 0xd6c43488d30142 0x119c24484871272) (w 0x1fa403987f70c66 0x235c12887450092 0xa3e03889d08143 0x10cc26880bf167d)))))) (q (q (q (q (q (w 0x1bcc0308067085e 0xe7c1da83b10dc6 0x18f425783790732 0xdc1ad87d71032) (w 0x22740a38aae806f 0x78c3d482a506ce 0x206403880670f32 0x2fe40a81d10fae)) (q (w 0x1bec36d85d713dd 0x35c073830d0d1e 0x1e62211c367113a 0x108c3d481e313a2) (w 0xed421784330706 0x1f5c40c80bf0772 0xdc40a835b03a2 0x284258880d06e2))) (q (q (w 0x1243f482510e8a 0x1ea201bc7f708ce 0x18bc15182c30576 0xb0e2138442817f) (w 0x1d840c281b30d0d 0x138c0d0855f09fe 0x1ca440682c30dc6 0x26ac2ba863f0a3e)) (q (w 0x2fa0d9c80d06b6 0xc0c16186e309c2 0x26ac01b849d0366 0x18cc233863f03a2) (w 0x1d1403980490fd2 0x12c440688d704a2 0x15d41b8857106b6 0xde05087f708fe)))) (q (q (q (w 0x2cc3d382b3111d 0x2fe31e89530b2a 0x11c40b7862701a1 0x2fc24d83990dc6) (w 0x1ea41b380e30ec2 0x16a43cc81e303be 0x11fc01b8adf0326 0x119c0e8857106e2)) (q (w 0x1cc02487e90c66 0x28446b82510e8a 0x14343b040378fee 0xe641b3896d01c6) (w 0x17640f180bf0f52 0x15bc355879904a6 0x74456f81930b52 0x265a05fc7e90c66))) (q (q (w 0x78c435879903de 0x157c2b187a90826 0x69c18784fd0622 0x64e0e887d71032) (w 0x90c43581a10d81 0x1c410a8aff04b2 0x90e03088f88367 0x158c21986db0d1e)) (q (w 0x103c3eb88190342 0x1ea415f80d701ce 0x103c0d9879903c6 0x64c3b0850d12da) (w 0x2b433086450c8e 0x1f5c40c85d50cb2 0x2fc27487e903a2 0xdc0398633133e))))) (q (q (q (q (w 0x1d1405084b1101a 0x1fdc46b804904a2 0x184021814c8327 0xd9c06b8b4e8367) (w 0x98c2f387030366 0x12bc1bc85910b1a 0x6842af851f132a 0x7443eb81e30f52)) (q (w 0x2742161c4e908ce 0xb0c3cc807103a2 0x18742b586ab102a 0x267c05f81930aee) (w 0x12c44068633006e 0x1fdc46b80730142 0x9443a280490fd2 0x147c4f3858c8327))) (q (q (w 0x10dc594855f0bbe 0x18742b588150ac6 0x1d842bb86ab034e 0x64c28a840907fe) (w 0x13a43f484670c7e 0x1cc319899f017e 0x284258880d006e 0x235c02482510e8a)) (q (w 0x94424940378fee 0x1fdc05084b1101a 0xa3c2de8798817f 0x74431e88150b42) (w 0x9443a280490fd2 0x3043a04193806e 0x7dc1da814d0046 0x1e641bc80711352)))) (q (q (q (w 0x10cc28f85bd095e 0x7443eb85630abe 0x1d1402487e908ce 0x284258880d04a2) (w 0x15cc4cf84e90b42 0x1cc3fb8633006e 0x2c22039c193017e 0x1cc40a40bf80e2)) (q (w 0x25c201bc0370b5a 0x1fa401b81a1023a 0x284258880d0092 0x1ce12887450fee) (w 0xbc4195830d140d 0x35c53282a5113a 0x1ea40a6814900ce 0x684039879903c6))) (q (q (w 0x1fa40e887d71032 0x203412887450092 0x4743fb80a10962 0x1a842cd4073806e) (w 0x4740f185b10f52 0x28401b849f0942 0x1ce03988150ade 0x47403987750f31)) (q (w 0x284258880d006e 0x1243f482510e8a 0xe6449540378fee 0x18dc4fa40498c7a) (w 0x13a450f880c80e7 0x11ac53f8af5097a 0x1ce23580728143 0x97c35a80470669)))))))))) (q (q (w 0x203406b8b5905be 0x4bc3eb868506ce 0xc341838a07054a 0x227412f80d701ce) (w 0x20645ac82df06ce 0xa94105812f0fae 0x200c0f187a903a2 0xc1c5a84047806e)) (w 0x1f3c06b80e70327 0xa9416f8367113a 0x7443eb88190f52 0xfbc799025e)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,207993875794555023565875363844),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(19,4219253766397522438099373705625745),(23,98967322140813),(26,73753035303672658330419349),(27,1144032513926086740),(31,252559716987521837668862337028),(34,2150187986168168849249794175631432),(35,76773910749940459672076313),(36,8523409190731657134287),(39,13825794191),(42,9076798002144061571207),(47,66527433515093),(57,972894630655205523),(80,628937922673125389850959863833),(81,64381978286943704678326297),(86,7248511027),(88,1148544913740734662),(89,1040433780048076967),(93,68009752068149049088393352),(95,40878264097695863098152565068404097049),(99,32038784983802034472189980),(108,15089819494548301324294),(112,184665178854596613),(118,76771438670024414465531933),(122,981897982155915292),(123,25388475337673277540712452),(124,468430992672219143),(128,9002857885867424587923),(139,8117526774614708363397),(143,262470492037476332790977060868),(145,423388948615282714),(146,184663529318678545),(150,342312608973602825),(155,47834259333127),(172,9076798001593164652694),(181,14295834787),(182,4501284810151336230941),(185,119859586490514),(190,7121289988698641997972),(201,2150098844510337037310529657520132),(203,557138912068617926376649146470),(217,328784215422476295),(222,17114652807),(224,2576128482901506729126833940480006),(225,2150150837085292667578302660231172),(226,9224480056519031406770),(227,32040297801484556246286402),(231,5756041750219114127413),(236,1315075283132653589),(237,1315079681447600132),(245,810742502202318980),(251,76773431130090943596388377),(254,3763527633344072458260),(259,106114147401768),(260,126455716831366),(262,981897982156013608),(271,8560302678878136615108),(272,7969822193993922060423),(280,1769972931565568044),(282,17047216301),(283,869283249036984348),(284,8523409190730717511876),(285,69825297244231),(286,102266259734690),(289,40134322102279),(290,6174416941),(301,57181517258799),(304,3355828239),(306,7969952819276588228756),(313,139654822838458),(314,74357498236005667501834374),(322,3910970979345934680080),(323,869296994543542434),(326,106115355779234),(327,3837386678228132069401),(328,1040432680737775752),(330,869296994543485073),(332,7674624745369370738828),(340,17614380569785721819540063253036343300),(357,846777897163456660),(362,8523595838),(371,14647097636781151133702),(377,4094124070),(378,47834259169287),(379,4949482413968126031509614492975257),(380,864795044384964763),(381,9076770979996205965462),(383,9076897086833086128283),(384,58337349278960148035158152),(389,262463237855265752723526688774),(393,36876074623698046581612552),(398,55617266207344130883035289),(399,105563585749045),(404,8523595835),(409,1148524020670759074),(410,53332152991769),(411,69824827506767),(412,8560262141533687955592),(413,2129905574448712459496716591497237),(414,6174761020),(415,6107603004),(416,10939777126),(418,9371914372227129131110),(420,80273342496835),(421,262470492295739760873408970758),(422,262474421489161483201370275844),(424,26374619235),(425,887298196832829572),(426,896305396087570564),(427,950348591616016516),(428,124804368744580),(432,9408839381174900383916),(433,1459208065542299652),(434,1459212463857246212),(435,3557064724),(443,954875284611965060),(445,2662693),(451,70125519857961785946972329),(452,50581561843748),(453,12027736550504854511622),(461,4685783853230827324530024399421572),(462,609136323133350497794323972231),(464,963883583378350214),(465,1035941177416278150),(466,1035945575865442438),(468,468396903785209861),(477,954878033323925636),(487,238715522013962260),(491,15053020595190753755202),(493,923326993851793540),(494,123160135106716),(495,9371648620262064889941),(496,932334193106534532),(498,468400752277233669),(499,986377388634980484),(500,11073396756),(501,119860593524899),(504,468425493705203782),(508,127006747828393),(510,4095650118955552137298),(514,74659729605326637284892836),(517,130302598054029),(540,262470492148165809933201719312),(541,262472305868950137102397882384),(542,10847144917140509089798),(544,9371959419221404950654),(546,882806694182461588),(549,53331481927712),(555,88255421988844984502124548),(561,51682885181459),(562,14757823148216879308818),(566,1148538315999994054),(570,7416460411876467294344),(578,990910679573102740),(582,4161183766),(584,4706034071859284243751928628248601),(587,67625804152854),(593,65289853441461269392728214),(595,999917878962077846),(598,1013428127551529110),(610,1013420430366113945),(612,10939588632),(613,7181320242),(618,999917878961578119),(619,55617081744409742328144007),(623,628947897159993720095716720790),(627,7969862734086948462728),(629,53332421550112),(631,572010485097168925),(633,2150165698411241641351949769031684),(634,436895898468458528),(638,436891499951816733),(649,68010268680581851062206621),(651,1008927826794610843),(652,436900845800595473),(654,1035950524204638342),(659,463924093772251215),(665,77077544288009656045191330),(666,436896998315434009),(668,32039854985043498058162180),(670,3837341644433029365768),(679,490925348289396781),(690,74357239909522245437104278),(692,8264843990133075779605),(694,200118431686700),(701,129757942939812),(704,1823994134176776196),(706,127558852305022),(711,544994385696464934),(716,1071984270166769830),(718,46732801286149),(725,124809201172684),(737,69825297096763),(741,53332018872340),(742,3837197511650619736100),(743,17114652870),(744,3959857188),(745,9076843046387410395302),(747,200118431744044),(754,1648378493358686254),(755,1648386740299874350),(760,139654620708951),(763,1144045712428351662),(781,8264843954398209654804),(792,9187523508076727451740),(804,69825498669118),(809,126456656355462),(810,69826370846771),(815,69825498636350),(818,572024227046481959),(819,4685941425714160517145),(821,13758963876),(823,8523726945),(827,17114095736),(836,17114652838),(837,1751936540138848260),(838,2150145891370613291465072508452868),(839,1787965337157812228),(840,414377898519330836),(841,1751958533056086060),(842,2150173130585465956269840052797468),(843,1842008532686258180),(844,959366236768223379),(845,574473998380395573308752715798),(846,123615321494837635043082244),(847,25388475337673277540737030),(848,11207614486),(849,468430992672604201),(851,3219749),(852,139653009899607),(853,134156258173124),(854,262471398990104467996261335084),(855,3350821),(856,51682885386247),(857,3252519),(858,252559716987521837668862312452),(859,14499618272979467206722),(860,14942340130748496445506),(861,1783483730447679532),(862,1819512527466643500),(863,1842030525603495980),(864,3837359658831538552840),(865,139650929770592),(866,17114652711),(867,7121271971551084273725),(869,3252549),(870,869298644079460514),(872,136352394887288),(873,3252551),(874,65894390187793823386845316),(875,14647120165776485146642),(876,4021867631414518071340),(877,14610298737421724516418),(878,1013428127148482695),(879,15944596504584),(880,38387305703209776183558160),(882,3285359),(883,4503229787095005882048728666259588),(885,80273342496875),(886,900800198816596040),(887,954843394345042004),(888,105562915258500),(889,1143994578694602878),(890,963850593599782998),(891,3579091728801565245449),(898,1035908187637710950),(899,684627416702812184),(900,1819515279198765102),(902,1008886589873487968),(903,657604719426961424),(904,1108013067185873103),(907,972894631460675720),(909,123709353959560),(913,8486403073003550941265),(914,2150163226158014550623503847358493),(915,8560226109437797523465),(921,1117012568181407864),(928,25390246427791075900964868),(931,8523538485),(933,689132662241525788),(935,77078282130749907755303060),(942,1044941228771451043),(945,106113812078632),(946,53332488618063),(947,120960709206217),(949,4026966036),(950,828761848581095571),(956,17614177713508382658974751463701684228),(957,2150190453584585906418744278794244),(959,117111478493331),(961,3837359656632179826705),(963,436871705521209361),(964,7859263343234412232836),(965,1044959371854258309),(967,9371909852130196578344),(969,436871705521192977),(971,139644487000149),(974,90715413979165),(976,1116972980930379896),(978,50583374045252),(982,544758907138954726934582444164),(989,1108012517094449353),(992,32039670540121858879045636),(993,2150190453584585897409895756611588),(995,8052379075887457743594241323638805),(997,134156258173092),(998,436900846203306001),(999,29140413947945),(1000,53332488708128),(1001,8523595801),(1002,7933005284632488460420),(1004,2150158270771006118241827769647143),(1010,1040455223679312073),(1017,6107619353),(1023,15717068780756244143063044),(1028,544992182982221832),(1032,15717068780757343856017412),(1035,30830486416546749686530052),(1037,262474119257666047147497807878),(1039,463922444504809545),(1040,1040478),(1041,5704687645),(1042,59379802611780),(1043,9002880402216092672153),(1044,9408879927867479834831),(1045,468430990793293846),(1046,463922444504735766),(1047,1040481),(1048,47830903496724),(1049,66498963579883003948712076),(1050,8254898198),(1051,69825297104918),(1052,51682885394454),(1053,5838979125),(1054,391853302507315220),(1055,9408839395470833500310),(1056,712771),(1057,8523538517),(1058,7969952822025367494789),(1059,29140413816857),(1060,968391031027835033),(1061,74357719601440902302277839),(1062,977386680309416008),(1063,8302025742199402438809),(1064,274854729019115366590001463342),(1065,977365238222078024),(1066,70125372315538792245166215),(1067,9003074081740625051817),(1068,74357498236005668642955430),(1069,238718270792957957),(1070,572017632124526614),(1071,101716972601368),(1073,1143997874074984472),(1074,41543364945224170936768836971764555941),(1075,101715093651496),(1077,262470492037476332793191841836),(1078,8523710556),(1079,9002970478057333629075),(1080,963858841211764822),(1081,990910129817165977),(1082,8560158546095726952584),(1083,88521223381088),(1084,7416460413525734768776),(1085,69825498357789),(1086,972894631594893460),(1087,8486511172590022500448),(1088,8560262138234816569353),(1089,65289410679057909309161617),(1090,8523579452),(1091,1071984268421759057),(1092,7121289990348647751840),(1093,65288783381671362859958405),(1094,1044959372659728548),(1095,74357940935341591244529842),(1096,8560262140434176311432),(1097,490942942623146004),(1098,8486258962214796730392),(1099,95668719894569),(1100,9002970490152766119957),(1101,9371981909726180876393),(1102,4026966052),(1103,69825498578969),(1104,53332153073689),(1105,4161183782),(1106,129757943079075),(1107,15905800284),(1108,74357719601440902301991080),(1109,436900846605959197),(1110,990910679572848773),(1111,436895898602479645),(1112,69825901010985),(1113,1148555905367113890),(1114,572010484829044761),(1115,47830903496712),(1116,83015275585544),(1117,9003056067339631935580),(1118,69825498677280),(1119,8560307184677793996933),(1120,8191327264457340993574),(1121,67076383940677),(1122,32947139699609123953328172),(1123,81919790981188),(1124,127007888842916),(1125,17614096554156082120614521895129235460),(1126,12684574812),(1127,16845209692),(1128,436899746289025041),(1130,2039905),(1131,17046683768),(1132,7121298999747529801761),(1133,495453140528119846),(1134,9408965512754617892927),(1135,59379802611732),(1136,31435871731112847029379097),(1137,574469468081893935421320233092),(1138,6174695484),(1139,50583239688252),(1140,4160954387),(1141,64383048432294857036980249),(1142,56629009915929),(1143,8523137049),(1144,47834259308569),(1145,53332622876704),(1146,3355754521),(1147,122602056810528),(1149,3557081110),(1150,9002984002601855197205),(1151,139652338819167),(1152,463918595274252313),(1153,1044959372659425413),(1154,8781695128561727701157),(1155,2147688456),(1156,238708374114467845),(1157,53332153073696),(1158,6174507059),(1159,50581561843732),(1160,990910679572783237),(1161,119860593524928),(1162,1013430876733325513),(1163,604181237950603217833564741682),(1164,116561118486615),(1165,1044962121438535813),(1166,53332622934045),(1167,828761849185075333),(1168,9002984003701568995476),(1169,4058752127208035762198),(1170,47834460299284),(1171,46734747344916),(1172,8560329651539981877273),(1174,119861063303365),(1175,314470321470415540720478142508),(1176,8117549295912521154708),(1177,3837287601237500936200),(1178,604180027954741832651149353093),(1179,1040471),(1181,7969822190145161576581),(1182,972894627433259077),(1183,846777897163235461),(1184,1035937873579024425),(1185,163426221028544491710826299398),(1186,9076843046387410083975),(1187,7969952822025031950489),(1188,1022420481855627428),(1189,1022418282630906004),(1190,6510329885),(1191,1067447680156934276),(1192,990909030104375317),(1193,127008023036070),(1194,51683154124822),(1195,6308945939),(1196,14362534021),(1197,76772287242762652993388564),(1198,73752444949314401467441285),(1199,8523726910),(1200,572010485097603104),(1201,46731391868947),(1202,7248502869),(1203,2147688468),(1204,8523227183),(1205,47832111587335),(1206,1144034165945630846),(1207,22542136057863),(1208,328785314934104086),(1209,4161159193),(1210,53332018855968),(1211,876604),(1212,69822545518633),(1213,876636),(1214,6174507067),(1215,6174498845),(1216,33551602663459632861003820),(1217,69827176046639),(1218,6510256195),(1219,1040453574143418569),(1220,9076798001594171465878),(1221,468430990793490473),(1222,3288719382),(1223,27491079413798),(1224,1148555359436914878),(1225,6308945990),(1228,8523702366),(1229,130857387614409),(1230,140203236450505),(1231,9003002018100078477460),(1232,3837283095438648746009),(1233,572024229395554336),(1234,207993875794555024665588318212),(1235,108312969494662),(1236,328785314934104084),(1237,3837359656632179695633),(1238,6510272582),(1239,1639377340746793004),(1240,1040449725718405270),(1241,8523620414),(1242,14966317118),(1243,8117535783463230546077),(1246,1144020420103487504),(1247,604182447060917304153515196564),(1248,56631157776425),(1249,5704917069),(1250,32947139699609123953328189),(1251,17114652743),(1252,981902380337037398),(1253,9408947493957323702462),(1254,9076798001594171441302),(1255,50583642480708),(1256,468430988847120392),(1257,113261375807631),(1258,14647097636780345917465),(1259,262474118261451777580300820486),(1260,56628405936153),(1261,122408425186410819356295234),(1262,121502545199136),(1263,77078245480477032680317118),(1264,53331481591825),(1265,53332622442525),(1266,50583239622676),(1268,9076798001593969074199),(1269,959366236432547868),(1270,7859209291242790887558),(1272,8523395679932774949014),(1273,8560262138234951311495),(1275,56628405936150),(1276,68009936495048593981472903),(1277,69823657410009289765077124),(1278,8523726942),(1279,66498484090639526938181777),(1280,4021732521227411881988),(1281,269898736994379865885369737277),(1282,56628204453895),(1284,7674638256168252850309),(1285,53331683303456),(1286,67076383744045),(1287,1076486768202145926),(1288,65289410719601851297374341),(1289,122601385640006),(1290,127556503502957),(1291,8523620381),(1292,65288783476248604302254213),(1293,63778253305456582278062212),(1294,869294245831483545),(1295,53332488675353),(1296,4990042280206309504225034221305990),(1297,463918593932075033),(1298,7969822190145161560199),(1299,73751596286481079238762665),(1300,135805256892580),(1301,8117553797861740028052),(1302,53332488675408),(1303,1099005867595309229),(1304,463918595072925721),(1305,959367887847833733),(1306,9076770979996407218326),(1307,990909029500231833),(1308,1040449724912705683),(1309,1013428127954018461),(1310,53332421566496),(1311,6641530511650326749316),(1312,9003002018649834406021),(1313,436899746758762521),(1314,73751743860435318383739014),(1315,53332488675357),(1316,990910679573217428),(1317,67),(1318,69824693108765),(1319,8264789916149677891593),(1320,67076786634805),(1321,65894242622850078675615876),(1322,1144000075715584033),(1323,4464440867097980248072),(1324,8523368657784919343254),(1325,8560239617486827618436),(1326,122602056810525),(1327,5756068777312087449624),(1328,232759024621407228233905127428),(1329,32038674249289998237212676),(1330,4161183769),(1331,65289669010057028514816145),(1333,9002984002601856114836),(1334,53332622934041),(1335,8523259929),(1336,8560050449808729710601),(1337,9003002017000365564057),(1338,3557007380),(1339,8560262141533687939208),(1340,2150150837085292667578302660321301),(1341,1826943),(1342,50583239565331),(1343,972894630990479507),(1344,65289853441463470026653849),(1345,968373436022988947),(1346,9003002018649833898131),(1347,238713322386694149),(1348,118211795869897),(1349,10134478898),(1350,9076798003793396162695),(1351,17046528094),(1352,69825900912665),(1353,7563957791726800871560),(1354,110621398517228527652814911),(1355,1112492474403037348),(1356,9076798003793396162710),(1357,959367887847760019),(1358,65289410679057909309161607),(1359,7859141737249454194841),(1360,7969880750134456926341),(1361,105563317608481),(1362,463918595274121235),(1363,97926828689898649003040838),(1364,9261373541367915528358),(1365,544994385696727110),(1366,51682885287958),(1368,106115422920873),(1369,47834460635158),(1370,15089733919008555704326),(1371,589329584920792348176835461254),(1372,20272877106370138091793196425368715270),(1373,314468809833471633322033012780),(1374,22541666271249),(1375,6510272531),(1376,53332018757692),(1377,981897982155882520),(1378,7859249834636969582728),(1379,64382716314351885700243604),(1380,53332622778385),(1381,7859249834636969582737),(1382,41210611658986026705897795244264685713),(1383,8302034750497363271830),(1384,17614238560735380151456110419145769004),(1385,50581092057133),(1386,47834259144711),(1387,1765472083670319150),(1388,1017930627264356516),(1389,6510272597),(1390,1035937878343884905),(1391,9371981927318366920809),(1392,184665178586120209),(1393,9002961468658854166676),(1394,118211795820692),(1395,8265100717857529208985),(1396,4021858626415561875526),(1397,631423777755100336306609701014),(1398,69826371133527),(1399,53332153114644),(1400,130618134431408136),(1401,959382182840967316),(1402,990909030104375444),(1403,1040447525889581191),(1404,11990775497364351410180),(1405,114905475432480),(1406,65289115463598735545761925),(1407,3837251556495415607321),(1408,4058752127208774099017),(1409,47830433693704),(1410,68010268698602296885616785),(1411,9371914347487110922366),(1412,40878264097695863098152565067800059912),(1413,463918595878494230),(1414,8560262142083443753095),(1415,5838782483),(1416,67075914219597),(1417,9371617095063800545304),(1418,119860794826885),(1419,65289927187903518518485139),(1420,68009936535594184767340680),(1421,85771571437601),(1422,9408852905719624155286),(1423,69826371051545),(1424,702640713217318928),(1425,3837251568588701106181),(1426,25388475337674377253666820),(1427,69826370846742),(1429,2576128491667288936085707345477676),(1430,1022438075987951764),(1431,53332622811168),(1432,1144037465621504206),(1433,9408852905719624179910),(1434,1652857348336697348),(1435,274853519207743932435632537604),(1436,2150158272886700134584118252052486),(1437,29139474292761),(1438,1008926177124515936),(1439,262470492037476332790507159556),(1440,4949373464363045048728027246149656),(1441,9076811516241478590662),(1442,495453140527923222),(1443,69825901010991),(1444,314468809944183624061193527349),(1446,73752592545788292178264270),(1448,262463237744544753136515039236),(1449,9408938474112543907963),(1450,105562780213273),(1453,68009936409476351427838005),(1454,8523710524),(1455,9999654948),(1456,17593863946245),(1457,2576140873485902440565880637571116),(1459,544758907139085351666620579974),(1460,9076870068535266394247),(1461,609133602681357510002217107588),(1462,532373460936253588940776022109),(1463,963875881494577237),(1464,1108013067185733795),(1465,127007083225174),(1466,1573027),(1467,1040442025780912232),(1468,56629010014249),(1469,40878264097681357796395379858462466143),(1470,68009936513062992759390348),(1471,572010485164728400),(1472,314473646016356425058098823212),(1473,13745371881480),(1474,959356338948612199),(1475,382835107062530056),(1476,8523137046),(1477,572018181947047958),(1478,68009936535594184767242373),(1479,8301994207652605010068),(1480,869275001425002622),(1481,3959857172),(1482,53332488618047),(1483,959372835650035865),(1484,51682885287961),(1485,572024229798355023),(1486,11208220697),(1487,3837283095438514528281),(1488,46733270949908),(1489,65288783381669163635449991),(1490,391851653038546966),(1491,1013431426489106595),(1492,3136275284443231625238),(1493,8117540287063797563573),(1494,8302012232496072245382),(1495,64383048409795003325096029),(1496,73752444949314404688797829),(1497,7895895594564756512854),(1498,7248535643),(1500,7248240693),(1501,2190762707686417882119095995187244),(1502,2150158270771006118243477641109550),(1503,67076719550524),(1510,554003234286264358),(1511,6308945958),(1512,57181517570055),(1513,65289853400911829846261893),(1515,53332622876701)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2579598,get4 s2579598 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2579598 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1de1cb8077078d 0x1dc37980a30141 0x20343c3872908a6 0x1fa40f4836b0d0a) (w 0x4bc2d0889b0b52 0x282051c1f70f32 0x179a050c803020a 0x2d144c68065166a)) (q (w 0xe145878213042a 0x9460978a3103ea 0x203203bc45300ed 0x1dc39486850f0e) (w 0x1bcc01d8251102a 0x7a42dd836b0142 0x200c09781d10fae 0x28620b881a80ef))) (q (q (w 0x28c0fb80770f31 0x68440640779006 0x1fa4038814d0d0a 0x200c3cc812f00ee) (w 0x235c01b87f7008e 0xdac35540478f7e 0x18cc44d85a90fd2 0x234203bc7990416)) (q (w 0xb0458940a389fe 0x7de02381d101a6 0x61a128c6ff0bad 0x22720c1c18305f2) (w 0x121c2888761061e 0x11ac54d87a90c66 0xba40e88a250286 0xba40b184bf0376)))) (q (q (q (w 0x256a0a1c1bb097e 0x1fdc0e8814301a6 0x11c3a287bf006e 0x23fc56487288287) (w 0xc1c4eb42c38112 0x20b455686b1061a 0x23fc152889d1076 0x474401820b1032)) (q (w 0x42c56387e903a2 0x3b43b081af05d2 0x20344018ae70f52 0xb0c0af42f98f7e) (w 0x6bc56387e905f2 0x1ea407687610216 0xba40a1880d15ce 0x235c3fb80371006))) (q (q (w 0x50e3df80470e8a 0x157c18381a30509 0x85427482590712 0x93c03b81870432) (w 0x7ac3b0823f04a6 0x206415a80ed005e 0x1d8203bc79903a2 0x33c41382c3929a)) (q (w 0x1ca403a86f30d32 0x58c26187e91592 0x1dc3d4863705ca 0x3da067c05b0f7e) (w 0xa944ab896b00d2 0x1ea4076807706ce 0x57c26182e50fd2 0x74447f80cf02c2))))) (q (q (q (q (w 0x1e643df80470e8a 0x200c46b87f70286 0x6a40514069806e 0x1a6034880c8147) (w 0xa944b58abf01ed 0xb943d480ed06ce 0x1a400c802b02be 0x1efc023874503a2)) (q (w 0x235c40681430f32 0x1d82034c0371006 0x200c589810b01da 0x1d1446b87f7006e) (w 0x25ac34f40cf808e 0xd9c152807712ae 0x1e6402381d111fe 0x200c07680cf0286))) (q (q (w 0x256446b87f7006e 0xabc1464077806e 0xb9418d8827068e 0x20e416e83230586) (w 0x1dc3d4863711fe 0x1efc02387450f02 0x47401b88030fee 0x1a640680cf00d2)) (q (w 0x6bc3b088ff13c5 0xdc40680690332 0xde3df80470e8a 0x25b4220828b004d) (w 0x1dfc28785090126 0xc6c01586f30f5a 0x2c64512824f0d9a 0x1ea458982e51502)))) (q (q (q (w 0x1fdc25f81430f02 0x1d143df80370376 0x2df43b04027808e 0x7ac127889d061e) (w 0xad401781bb03a2 0x1d841878b5a80d3 0x12fc03488ad0a22 0x1d8418781f680d3)) (q (w 0xdc01380690216 0x11c3a287bf0286 0xfbc1b240278fee 0x11e2a08a98806f) (w 0x1a6171829d0449 0x2ec203bc3930471 0x143424340cf86da 0x3de0858b8e81db))) (q (q (w 0x18dc2358105090d 0x121c01687888287 0x144407b8a2502d2 0x270c2b141b18362) (w 0x4f425541f789ee 0xf641f1851a8473 0xa3628f86e6849f 0xb0e36a838d0015)) (q (w 0x121a17cc0c915c9 0x11cc27484ff0e96 0xe1613d80a886db 0xe2a1c6c0050231) (w 0xe0c1da438b80c6 0x10261558b50872f 0xbfc31784e504e5 0x257c0ca89fc84e7)))))) (q (q (q (q (q (w 0x12a4270862e85ff 0x18ba065c0c90196 0x122426d839b019a 0x18cc23380cb090e) (w 0x1c42065c56f0c7a 0x176435540cd8c7a 0x32a211c92d0737 0x14c441b4007800e)) (q (w 0x110609380cb865e 0x110e2368a8d0745 0xe12236c5fd044d 0x18434743858852) (w 0x12d4252442980ce 0x79456c447188ce 0x124e216856288ff 0xe8224dc82f0f45))) (q (q (w 0x1e6a24ec5cf037a 0x2d4416f44a18cf6 0x1aaa268c60f08be 0x285433044db8bb6) (w 0x138e3658aa689c3 0x22aa07cc0f91409 0x8c29c44e58a62 0x15ce298891c8ae3)) (q (w 0x11ea2c6c0851435 0x76e0ed835f0042 0x19b2066c5ad0199 0x10641d84627952a) (w 0x1066296842f0cd2 0x19a6296842f0ab9 0x17de301867b0bed 0x2bd234cc39f14b1)))) (q (q (q (w 0xe44562469f8206 0x43c4ae46d580fa 0x6dc15080bc8dc7 0x1bee31e84a88dcf) (w 0x29b2388c5df0cdd 0x341c647758a62 0xedc01b83b4801b 0xe36319899e806f)) (q (w 0x1b6c3c3c42f1415 0x101c1bb47898d1e 0x42439a47998062 0xd9a3cfc79f0ea2) (w 0x1e8e48480e7003a 0x1e9e39c80e30ea9 0xe861d0842113bd 0x295a3d6c635145d))) (q (q (w 0xdcc2bf481b80e2 0x15da1b9c63503d2 0x103241bc633125a 0x1434006402f805e) (w 0x103623484890906 0x48e22e84f10245 0x20e607f810f07c1 0x836284850f0419)) (q (w 0x136e319836b09b5 0xd541a985b30791 0x21a60718af090c3 0x1ed209bc60f026d) (w 0x18cc0e248ad8cf2 0x15842768ad0838b 0xb7a468cb2f0abe 0x2ba221ec2dd087a))))) (q (q (q (q (w 0x234e1f8886d07e6 0xb5446bc26713f9 0x246e2d8891a91f3 0x289a437c63710dd) (w 0x18cc539491d8632 0x8e623782389257 0x238203bc4b700ed 0x171c4c048e18b4e)) (q (w 0x65e1f581969273 0xbda147c5a7051d 0x147c5bd42f78c66 0x169e31a886487d7) (w 0x2a21a7c34f09a1 0x2a605e80b504de 0x78c55880b300d1 0x19aa059c56f0f5a))) (q (q (w 0x15c2017c5d9005e 0x2d623b847912f6 0x112137c3690735 0x280c4e74045951e) (w 0xf44278833f12ca 0x9ac454439b88b6 0x1efa1e8c6030b2e 0x15c633c84d18d0a)) (q (w 0x24dc26848659086 0x17545ae48a98cf2 0xff61fe89fc92b3 0x1eda4adc6850e61) (w 0x9ac2cb495d8d0a 0x9ae31c86231166 0x71e26581c70c21 0xc345ae82491139)))) (q (q (q (w 0x1f941b481969303 0x1de2c18077019a 0x1e363f785a50f19 0x53c0a6812b01b1) (w 0x10cc27a40d98852 0x1f9645487b289eb 0x24e24c6c98f0425 0x15744978267082a)) (q (w 0x216249cc2d513fa 0x16be31e856f0b5e 0xf4242cc1031509 0x16540f481e30776) (w 0x1aac3e5856f0c7a 0x12521ddc6350b5a 0x28609788f10142 0x19603280e90295))) (q (q (w 0x2212074c4170475 0x27f20bbc17702f2 0x164a0bcc4150826 0x20aa11dc25f04ce) (w 0xb0a1e8c5a503ea 0x142448a44178a26 0x12ec4f8451388d2 0x24561f785388b27)) (q (w 0x8142cc805104f9 0x18b449a40518b5a 0xc2c1b3427d8dc6 0x1c444cd430b913a) (w 0x1c462868af48b33 0x24d62348509109d 0x444371802b15c5 0x186457146e38c6e))))))) (q (q (q (q (q (q (w 0x117422f834a931f 0x2a724cac47d08f2 0x1b6a4cbc13f0976 0x13ec32c499f8a5e) (w 0x13c4280843a9373 0x23e629488f89377 0x1adc2148933076d 0x1c0e2f387010e06)) (q (w 0x2232441c1b71105 0x24ce3148a5b0056 0x25923d2c4f70f49 0x273e37f83d70bae) (w 0x26824efc6330f95 0x26414c49e78b52 0x17602e868e8133 0x189422c8a130ce9))) (q (q (w 0x27be27f8a428533 0x1b6a2eec5dd106d 0x1e1c4b183d701b2 0xd3206cc4eb09ea) (w 0xfcc32c434d96c2 0xd324f8c4fb0aba 0x68419a812908c6 0x114c565434d8a56)) (q (w 0x3660d080d893eb 0x182c16f89e90b21 0x8624f4c60f08b2 0x253a501c01f004a) (w 0x12843d4425584aa 0x1a143cd449b8936 0x1b45c1449b8936 0x105e25b84168943)))) (q (q (q (w 0x1e6e0978b8b1731 0x1d523d4c7c108f5 0xb524a7c7f917ae 0x7bc4c648ff91fe) (w 0x1b36366849a931b 0x230a502cab10935 0x15244e443f587ea 0x13a43ba45438a86)) (q (w 0x15bc2d687ac8a93 0x4de09b896a9187 0x108e31984231225 0x1a6201fc32b007d) (w 0x1d3c24d49c9827e 0x5540a8827c8e9f 0xab420441518c6e 0x50c52086f084fb))) (q (q (w 0x15b423e41438c6e 0xb544f88aba8813 0x9a2503c6431302 0x9842f181f904b6) (w 0x25a41344a0b865a 0xcb413085e303f2 0x25f6183897c92d3 0x1984509c3f71401)) (q (w 0x181c079847715a6 0xa9427b8bbf121e 0x289e55486749437 0x237c23e80251401) (w 0x97c3bd4a0186ce 0x97e152848d05be 0x1dee4b48b9b10d5 0x4744b4c32f0919))))) (q (q (q (q (w 0x18ec2a58a98945f 0xe461c883c29463 0x290631b8a451241 0x211c18784ff1219) (w 0x1041a68816921b 0xcd42b08b2f0822 0x2d840a6852b147a 0xc3c5ae434d8342)) (q (w 0x1cdc43287388823 0x1a460758690902f 0x2c7a432c8a91005 0x22a43aa4a3d8bbe) (w 0x2ee15080ba9487 0x27c449c818b0245 0x14c416a85c30abe 0x13dc436824b0c86))) (q (q (w 0x24e64628bba8543 0x2d7452bc2490581 0x1b1c4424a59861a 0x13fc3a946c785aa) (w 0x13ec5b14a6989ee 0x19342ee891294db 0x145c0c045dd9166 0x22ce1818ac08a2f)) (q (w 0x29ce158810505a5 0x1262290c52112a9 0xb8209dc13b0702 0x9f652582dd04fa) (w 0x64a1c0ca410935 0x37c0798a4b061a 0x3b623480ec8327 0x16124aac00b14a5)))) (q (q (q (w 0xd5438686f5116a 0x19fc3da4a4186f2 0x255246ac8d50d02 0x1f1c41e49558022) (w 0xb7c0f78a4b0d76 0x196a529c2a5025e 0x153c32d4a85861e 0x1f3c529454f861a)) (q (w 0xc6c24d4a53854a 0x2a561ba89208637 0x181c06d8ad51285 0xc3c569865d0ed6) (w 0x291a06dc4ff054a 0x3e43e0494389fe 0x10e402e86da8f83 0x36427589630a5e))) (q (q (w 0x2d840d088f312ea 0x684093814d03ee 0x12d4085893080bb 0x24c65d7849a8873) (w 0x63e5ca818f0919 0xd324b1c10b15e5 0x12221a6c4630252 0x52a231c6150c4a)) (q (w 0x128230ac06701ce 0x176c2fb44a1824e 0x13dc15088848c4b 0xcbc16a82068543) (w 0x81c34287910a62 0x5e4091886a840f 0x27c412583310316 0xb5432e855f0aba)))))) (q (q (q (q (q (w 0xca427b864310da 0x217c24d43298a62 0x1adc38086268663 0x2ed2313c42f0aaa) (w 0xd32128c6bf04a2 0x81c3c2434d8a56 0x130c1b582f6840f 0x4744da84a885ef)) (q (w 0x126a35bc2a505ba 0x45424d47859476 0x14541b88484822b 0x426084849a86e3) (w 0xf8e1f1854b0885 0x1d4a158c2b10935 0x168c3334443833a 0xb9424d466786fe))) (q (q (w 0xe1e2d8838685cb 0x8aa42fca810935 0x126a163c227058e 0x209c24d41dd83ba) (w 0xb36166849a904f 0x126a168c2d10935 0xc5424d42cf859e 0xc6618c849a862b)) (q (w 0x126a088c1110935 0xb2c24d42d385a6 0x46615a81188597 0x46a31ac6350935) (w 0x3f424d411b856a 0x416082849a81fb 0x126a086c10d0935 0xb2424d46378c6e)))) (q (q (q (w 0xb8e171849a8593 0x126a0f0c1e10935 0xabc24d42c5858a 0xc5e18b849a855f) (w 0x126a0f1c1e30935 0x7a424d41e783ce 0xbb615a82ec83d3 0x7aa175c2b505d5)) (q (w 0x139c24d41eb856a 0x24fe49f849a89cf 0x126a4a3c9470935 0x247c24d48499092) (w 0x25264a4849a923f 0x126a4a5c94b0935 0x26dc24d476d8eda 0x2116422849a936b))) (q (q (w 0x126a4dbc9eb0935 0x291424d49eb946e 0x213e427849a946f 0x126a51dca830935) (w 0xad452d4a45953e 0x21ce439849a948f 0x126a52dcae70935 0x286424d4a81962e)) (q (w 0x27b64f6849a9433 0x126a508ca110935 0x45c24d4a839682 0x2a5e54b849a822f) (w 0x126a1b0c3610935 0x11d424d4a1d943a 0xfe61fc849a88eb 0x126a222c4450935))))) (q (q (q (q (w 0x101424d431d863a 0x406080849a880b 0x126a3c5c78b0935 0x169c24d491d923a) (w 0xc06180849a8b4f 0x126a54ccb6d0935 0x2e5c24d4a9b96ce 0x28fe15a8a3e953b)) (q (w 0x60a0bec17d0935 0x2eac24d4183856a 0x1a6034849a953f 0x126a039c0730935) (w 0x28ac24d486f90de 0xbe15a802e9457 0x126a059c0b30935 0x1eb424d437386e6))) (q (q (w 0x103615a840c8f5b 0x126a006c2b50019 0x24d424d4a339466 0xeee1dd849a926b) (w 0x126a499c2b51265 0x1b8c24d498f931e 0x50e0a1849a8dc7 0x126a539ca730935)) (q (w 0xad4471415182a2 0x230e461849a91c7 0x126a15ac2b505ed 0xb1c24d42f7870e) (w 0x11ac57b8356858f 0x126e2dd83ca870f 0xeda143ca05050d 0x1af20bcc17901d2)))) (q (q (q (w 0xede2c083250656 0x2a9e072819b0291 0x36a42dc0e710b5 0xabc31740db9496) (w 0xc0c169464f8c9e 0xabc18b82d29553 0x2abe26e8170862f 0x12c423386331699)) (q (w 0x2aee4a5857c9563 0x27320d8c4bf0361 0x7453149cd8c76 0xa9416f82bf03f2) (w 0xafe0dd8a10803b 0x2e02531c30f121d 0xbe42564abf8c86 0x1d9c2878509002a))) (q (q (w 0x21245488ac285f3 0x190c106865d061e 0x2ccc1e1896d0b82 0x2c07a835506a6) (w 0x2a240cb8011174e 0x143c28882f9089e 0x119c3b384e90a12 0x94449740f5896e)) (q (w 0xb742c582ab11a6 0xb544af85e305c2 0x1a6c24c41978b46 0x1e6c5a2420d955a) (w 0xdcc04f425183ea 0x6bc0db83190816 0xdbc0be80391296 0xb940f48a11010a)))))))) (q (q (q (q (q (q (q (w 0x27e33d87f68073 0x1efa17cc5531159 0x108a17cc2f914de 0x119c25880490a82) (w 0x143c284891286e7 0x102c17c81428817 0x12c4024837300aa 0x2302024c63d08ce)) (q (w 0x28620a1c3790b16 0x188416841b98372 0x224c50042f98c26 0x6a44f0437391be) (w 0xb0c19c89128817 0x62c16e42c38ed2 0x4d416f41898312 0x16ec2bb418b83e6))) (q (q (w 0x200a19cc3690bb2 0x94c0f544238cf6 0xfee1fd85d6895b 0x178e2df81e30af5) (w 0xa2e14581b7068d 0x6bc43880a30ea9 0x12fc3fc469b8f66 0x1a6c16a885f0a62)) (q (w 0x1a6e3ee87b3065e 0x2c6419188ff0ff1 0x1a6c38f8bb30516 0x18b4157823d15e6) (w 0xb2c167886f03ce 0xb9408886330ee6 0xa2e3d9867b1006 0x13a427f884f0ff1)))) (q (q (q (w 0x1d9e44288028d37 0x1d9a3b9c6811001 0x1d54181867b0d36 0x21c44fc469b8636) (w 0x1bd43b384ff0ff2 0x1a6c316846b1466 0xc0c33d82e50222 0x1ecc145831b0eaa)) (q (w 0x158c21b871e8517 0xf3234dc199036e 0xb423b3c5bb162a 0x1dcc3d9479b8546) (w 0x98c13388a28ee7 0x67445e842284cf 0x2b34084875509f2 0x1a143fc87eb0c7e))) (q (q (w 0x1ecc0db87730516 0x4740658422909f 0x1ecc34287f9109e 0x1ec545815e8197) (w 0x7a437a8a25098e 0xc6c15182b102fa 0x18d431f8109104e 0x108c3b9828b0d0a)) (q (w 0x271432e44c78f66 0x158c21a864310da 0x13e40d4852d0a46 0x1f143fe8755129e) (w 0x1a143f584c70ff2 0x108c065871f0516 0xc4446241a98f66 0x2d4303865d0cb2))))) (q (q (q (q (w 0x158c275852f086a 0x1d5427c894f0d36 0x1c7c0d48199035e 0x1ecc34287f90196) (w 0x1f143fe828b0fd6 0x8bc1fd8bb8816b 0x6a617280b48197 0x196a117c67b0f65)) (q (w 0x130c38b428b8c12 0xfee3bf816b0b1a 0x2552263c3ff0a35 0xfec1ffc3ff087e) (w 0x243a34dc77f08d2 0xad238bc30f09fe 0x255215ac69b0b76 0x215c1e48401083a))) (q (q (w 0x130c1b586330b7e 0x5ac2c684690c52 0xad615a83fb0efe 0xfec15a83ff13d5) (w 0xd5215ac77f08d2 0xfee1e683c300f6 0x1d5a1ffcb1b0ac5 0x34c4b183ff14c6)) (q (w 0x24ac21684e910fa 0x16ec1fd8453089e 0x5ac3bf8633019e 0xdac26182b5128e) (w 0x1c540d58562819f 0x221440642b58e56 0x1c84434873a87f7 0x297c2b144018eae)))) (q (q (q (w 0xad4067890d0987 0x10b422784530802 0xdac1e483c300b6 0xad627485bb019e) (w 0x146c2348b5f10f9 0xe94464826f03a2 0xad4319848f049e 0x152439544018aa6)) (q (w 0x22040a74549819e 0x19ec3b0458d8ac6 0x1c5a2a4c74d0a92 0x69c2c645bf81a6) (w 0x2b942df85488b1b 0x1d542c687388a93 0xdac20085490f4e 0x100627485bb019e))) (q (q (w 0x23242a4c1d11675 0x1d5c39d824f074a 0x163620082b5019e 0x1a142dfcb55029d) (w 0x94c06981eb011a 0x28a42bb887d0056 0xdac319861d0c3e 0x1a6e38d805b0b76)) (q (w 0x1eec015801506a9 0x1c560b5856f1192 0x16fe02d808d0b7d 0x2442fe85670171) (w 0xfa42bd82550b7e 0x5ac1aa8a7f01a6 0xdac2dd844f019e 0x1c541d284250d0a)))))) (q (q (q (q (q (w 0x1c6c289850f0d36 0x21f2048c2b50b1a 0xdac04380291266 0x21c048895a810f) (w 0x16ec067858d0e36 0x190c2ea8a848123 0x20fc30e880d0aee 0x119c1b586331312)) (q (w 0x152433540b981ea 0x28fc05c84d90a36 0x1d5c57285bb010e 0x24407a80cf0e76) (w 0x32405c42558802 0x17ec2bd40b995ca 0x2e41f380330193 0x9541e684c709b2))) (q (q (w 0x24457280f50eae 0x16ec1b5816b0802 0xce438d851a8123 0x21f4471862900fa) (w 0x244002800d081a 0x16ec067836b0c66 0x11ac45f8118801b 0x3424184850c52)) (q (w 0x16ec067836b0c66 0x1f453b8010801b 0x11a452383570672 0x120c48888590c52) (w 0x16ec1b5863302d6 0x10fc36a4091801a 0x11ac4aa8a4706ae 0x2e62dd836b02d6)))) (q (q (q (w 0x3d6008843f0721 0xd641e185fb0aed 0x2e443e810306aa 0x143407a863302d6) (w 0x16ec00680910a2a 0x21c3b3411986d6 0x34048850d0232 0xf82006c5bb06d6)) (q (w 0x18a44aa80f50f16 0x454132887d01da 0x1cc2dd863302d6 0x146a043c36b001a) (w 0xd5c1e18a9f089e 0x16ec0b5835507b6 0x21c1b5800d00e6 0x3d42238b0c8123))) (q (q (w 0x1e2c314884481eb 0xdac07a80908233 0x2462dd800d0232 0x1e4207ac4c30e75) (w 0xffc3ab8721024a 0x21c067842d01ea 0x13a443e80d30a26 0x4641f38b0d08a6)) (q (w 0x2a7c039816b0b76 0x244234836b001a 0x178c2ff82c6824b 0x2c340268057024a) (w 0x1cc0b5811907ce 0x34048846910fa 0x1c82092c36b0b76 0x3d40a7819f1636))))) (q (q (q (q (w 0x4941e4805b085a 0x34c2898087019e 0x11a454f84e910fa 0x2441f38b0d08a6) (w 0x34039816b0232 0x1c4a006c36b0b76 0x1c42043c1a10346 0x21c2b14091822a)) (q (w 0x33c04340f5819e 0x242c39c408788a6 0x496450822e8233 0x1e4c38f85290e51) (w 0x34c2b081250f1e 0x464274846915ea 0x10b422980f5010e 0x466067800d0966))) (q (q (w 0x16ac44684ad0aed 0xdac3198119162a 0x46621f84470b76 0x4400a83571261) (w 0x49621f8447162a 0x13fc3958ae10e91 0x28ac06981151642 0x13a40438119024a)) (q (w 0x33c1b5816b01ea 0x2bd2043c453085a 0x74443684e916be 0x17541c388c901eb) (w 0x173c355891b004e 0x5ac23983f91192 0x341de836b0c66 0x3d40f14119810e)))) (q (q (q (w 0x296207ac5d5010e 0x14345368b2d01a6 0x1cf43958b7f15da 0x21ec2e8889f0e72) (w 0x18cc07a85770b56 0x10b425985bb019e 0x4641b5843f088e 0x78c0e8800d1496)) (q (w 0x19ec3984087810e 0x19ec3dc834c81eb 0x33c1d380f5045e 0x21c013800d0966) (w 0x6ac3a2408788e6 0x46643685630e52 0xdac2dd80870191 0x11ac2348954810f))) (q (q (w 0x2bd428687568193 0x33c39d80d301c6 0x91c183801c81c7 0x7f43b583671606) (w 0x1cec40380e3025e 0x1fe41058b3d019e 0x111c21f80c9010e 0x49600684bd0966)) (q (w 0x49412ac4750f69 0x32404383c102d6 0x3425e8447087e 0x1ac0d288b6824b) (w 0x994048875684cb 0x114c3908b3d0ff2 0x21c39d87910966 0x12f4223843f0192))))))) (q (q (q (q (q (q (w 0x53a048c0cf001a 0x1ac04880e3033e 0x2cf4067873b0f22 0x32404384530e42) (w 0x3425e8447087e 0x21e286869e80d7 0x89a035c12500d5 0x1f41e3805707d2)) (q (w 0x21c57a81130e1a 0x1ed414e806b0a1a 0x12f41b585bb01c6 0x285432d4091801a) (w 0x211c59d860903a2 0xdac0488757061e 0x12f4067873b0b76 0x1f412a4091801a))) (q (q (w 0x2bd408b81050e1a 0x3425e836b02d6 0x1204554866081c7 0x3431980e309d2) (w 0x18ac1b585e30baa 0x16ec04881e3111a 0x111417187b48123 0xdac00684bd022a)) (q (w 0x49603e885481c7 0x2bd408b810507c2 0x19ac59e80e3049e 0x16ec1b5816b03c6) (w 0x24400684bd00d6 0x19ec5ae880c81c7 0x12f43ab830f0f6a 0x40c1f04117801a)))) (q (q (q (w 0x4940b581170226 0x45e1b585bb00d6 0x20340cfc67b0f69 0x2bd4274886d049f) (w 0x15ec59e85d5022e 0x2442dd836b0cd6 0x45e00684bd01c6 0x95600684bd033d)) (q (w 0x21b42ea8a3d0c05 0xa740818af509d2 0x203459d87b50eae 0x1cec07184b30ff2) (w 0x744067800d097a 0x16ec035812507c2 0x45c0f2816b06d6 0x2cac42e410384aa))) (q (q (w 0x257c193812f1302 0x17dc40685df04ae 0x1ed414e867b0c06 0x2cf41f6826f0bb2) (w 0x18cc04880e30206 0x201c3e4806b0b76 0x12cc3fc80cf0e76 0x78a048c00d097a)) (q (w 0x223419c847f0172 0x18cc048862908d2 0x288c40240918b76 0xce44aa87bb01c7) (w 0x187c314846b08d2 0x1e4425987f90c66 0x3425e873b0122 0xe3c0714103819e))))) (q (q (q (q (w 0x176c0f5802b078e 0x1e4403585bb06d6 0x1fe4067873b0122 0x45e00684bd0966) (w 0x18cc08b86ab01c5 0x1cec048879106d6 0x12f425987f9019e 0x2cec3ab4117801a)) (q (w 0x1ac1b5802f0a2a 0x3425e873b0122 0xa5c312402f819e 0x2bd408981eb0466) (w 0x16ec59d87570a1a 0x1cec04887b500d6 0xbc59e8103019e 0x45c00684bd03a2))) (q (q (w 0x45e33d880c805f 0xcc57a84e910da 0x1aac26d85d503d6 0xdac31987b5005e) (w 0x40c00684bd0122 0xbc46480e2805f 0x2443c884b30ff2 0x33c00684bd0e76)) (q (w 0x193419c8b3c805f 0xf4440240338c46 0x2702071c379071e 0x20140a688ed0322) (w 0x38c1e385cf00b6 0x1e4403585bb06d6 0x12cc3fc812f0122 0x33c00684bd0e76)))) (q (q (q (w 0x147c46e82e081c7 0x7d45a28b990bbe 0x4bc3c8880510fe 0xd54158862e8207) (w 0x6f42e7878b0192 0xcc081856f04de 0x16ec319816b01c6 0x12cc3fc80cf0e76)) (q (w 0xbc048800d097a 0x176c0f3857a8067 0xf44393821481c7 0x201443f812f03ea) (w 0xcc514863903a2 0x1e4425987f900d6 0x3425e873b0122 0xce1b585bb019e))) (q (q (w 0x4543ab817b1061 0x196c2748af501a6 0x187c2bb85d510da 0x16ec1b586330c3a) (w 0x2034321802f0ff2 0x12f439d84b30066 0x942081c0cf001a 0x4bc3c8880510fe)) (q (w 0x94610285d28323 0x1944082823d0e1a 0x21b427485a715ea 0x1e2c2ea8b3d0192) (w 0x232413786ab0f76 0x203408181910ade 0x24401780e30066 0x18cc0b5873b0ff2)))))) (q (q (q (q (q (w 0x12cc2dd80cf06d6 0x2142017c00d097a 0x266442e80e90b16 0x13ec2768b99116a) (w 0x292c32f886d065a 0x1dea019c12f0a52 0x292c15289811772 0x21b427684fb0c86)) (q (w 0x33c22087388123 0x24dc017800d0966 0x85439385908193 0x1cf444a80e383ea) (w 0x203c1a641038e5e 0xdac1d380e30323 0x81c017806b0b76 0x33c2dd806b0206))) (q (q (w 0x16940c840e386d6 0xe9c08180e3040e 0xbc03585bb06d6 0x26e405040e3819e) (w 0x23c416f85210b12 0x182c302860d025e 0xbcc5de40a18b92 0x196c10984fb09da)) (q (w 0x7d4293898d0cb2 0x284397873d112a 0x15ac56a85770baa 0x1834302860b0b92) (w 0xdac31983a701c6 0x33c525802f0b76 0x38e07a87448143 0x2b447885570921)))) (q (q (q (w 0x4bc5cc82df0c1e 0x6461d3834c8207 0x64440781f50f29 0x15ec07185d50206) (w 0x33c1b580a103a2 0x324017806b0b76 0x19ec08187308143 0x9c2ea868903da)) (q (w 0x11cc05088c90d56 0x1ac2dd836b0c66 0x28606780c9005e 0x200a081c61d1395) (w 0x12cc0508191845e 0x642050c0c9001a 0x956064800d0966 0x16c3988b55116d))) (q (q (w 0x147433d83c713ea 0x3425980cf0206 0x284092856f04aa 0x17bc1b585bb00d6) (w 0x10ac13b80a484cb 0xdac2dd812513ea 0x1ac00683bf0ce2 0x194c23680a10bde)) (q (w 0x284035812504ca 0x16ec1b5857b0ade 0x34c2748b2c814b 0xf1c03e83e6824b) (w 0x126459683790226 0x250c395850d010e 0x16ec067836b02d6 0x14ac31480a100d6))))) (q (q (q (q (w 0x522043c02f04aa 0x21c0d0855f024a 0x2942d5836b0272 0xbc12a852b0cd6) (w 0x13a450f80f4810f 0x78c1b380d3165a 0xbc067808703a2 0x21e12a80a106d6)) (q (w 0x12442ac89f50231 0x181c24b849506f2 0x4bc017806b0cb2 0x15ec2ea80cf0e8a) (w 0x16ec1b58473004e 0x1ae05082550192 0x1dac5dc830d0039 0x1d8406981150296))) (q (q (w 0x1ac27484ff165a 0x1d142bd812f0baa 0x21c0138819102a 0x33c1b584730ade) (w 0x82c064802f0b76 0x2e200ec2550142 0x34c475406b88d2 0x1ac0e8802f06ce)) (q (w 0x11fc2dd888d03c6 0x18cc00e83390142 0x223401380f504aa 0x33c23980c9003a) (w 0x11cc426401d8b76 0xbe1d3800d003a 0x12cc400867b0be1 0x34260801d005e)))) (q (q (q (w 0x760208696801b 0x1a4c4ed88d70c91 0x19a437c86fd118a 0x92c017c6570bae) (w 0x21e28a89fe80d7 0x1aa050c54d1259 0x13dc43689f105e2 0x1ae32182d5177e)) (q (w 0x29643586ad0679 0x257a05cc5d50775 0x32629f832f10a2 0x44e2ef832f12bd) (w 0x46629b853f07ad 0x4964c182591799 0x123212ac03b1329 0x145a021c8a30086))) (q (q (w 0x9661ee87990806 0xb4a132c2e71329 0x34c16942b5918e 0xce61748206858f) (w 0x1fda19ec8d50e65 0x107c425436b94de 0xe3e192883a870f 0x228a1c8c1a112cd)) (q (w 0x5c2196c32d0cca 0x10ec27141719462 0x68c2af43a58db6 0xa60148920877b) (w 0x25221dfc8fd0cb9 0x6c00e43c18606 0x1ffa00ec3b90762 0xee41d8801b0082))))))))) (q (q (q (q (q (q (q (q (w 0xf0e27b88de8083 0x4ae090812b0d15 0x61a1eec2e910e9 0x6ec57e418784b2) (w 0x78c10342598972 0xfe60d487b287d3 0xc6c18a8aaf1475 0x18dc54e8a3706a6)) (q (w 0x444172884910e6 0x135426c851a87ff 0x28940b284a30376 0x12d408882e5027e) (w 0x100643988490806 0x2124200837507fd 0x81a20fc1a9081b 0x221408b422d845a))) (q (q (w 0xc0c18d87570a0a 0x4340f4817c884b 0xc6c52687568857 0x19ec406842b0606) (w 0x15fa215c41f0fda 0x252c33085d50c6a 0x20840fa80c88877 0x14143ad87611712)) (q (w 0x32621d850109e2 0xc6c181802d040e 0x19f449f86cd04ae 0x9f221dc0090056) (w 0x190c19785a90626 0x1c743fa87db0ea6 0x19f421d87f70fe2 0x47402d893f0636)))) (q (q (q (w 0x6e4103816302d2 0x9640dd84b9057e 0x64086842b0d06 0x107c0d482e51496) (w 0x1c1405982068373 0x2ce2d085a30b52 0xb3a12cc31b0595 0x1c3407e82b10c6a)) (q (w 0x109417281b90d0a 0x6e620f86850fda 0x18f41cf80cd09bd 0x29ec25342bf8cc6) (w 0xc4455f4313827e 0x2214469832f0612 0xde41ca87df0b46 0x141415f88050626))) (q (q (w 0x202c11b813f1496 0xafe08b87ed0d02 0x6e2184c5a31315 0xafe20f81a9057e) (w 0xc46103806f13a1 0x80c103806f0429 0xbdc103431383da 0xe562d185a9100a)) (q (w 0xb2c0e881e30621 0x20141a185a305ca 0x1a0440581b70e42 0x185c31582ce8623) (w 0x167c13d80a68857 0x10ac1898059073a 0xb941a182cb03a2 0x1b32053c1b70e42))))) (q (q (q (q (w 0x16a41ca82070522 0xc4431e839f014e 0x12ec429815702ba 0x4fc00782e5057e) (w 0x6e420f86811016 0x14cc40640a78352 0xc543ab8505110a 0x55e181831b0632)) (q (w 0xe7c31e86010b35 0xa54527415d9292 0xb340f682af042e 0x9fc3ef800f02ba) (w 0x7b44a9415d840e 0x81c0ae81d10426 0x18d417b827f073e 0x202c3ef8395068e))) (q (q (w 0x57634082e5132e 0x574366820502ad 0x55e3f6800f073e 0xa5415786350599) (w 0x84c03781d10e42 0x9fc17281f51012 0xa1c103406f8b46 0x2014212834700de)) (q (w 0x265c3ef800f02ae 0x1fb4340880b05ca 0x12bc338823480df 0x2a5c180862d00ae) (w 0x281411e81dd123a 0x4fc00780790c6a 0x140c096415785ca 0x7444ca847b042a)))) (q (q (q (w 0x18d416782cd01a6 0x28743ab415d900e 0x314151860f02ba 0xc241be82e105b6) (w 0xec0ab820703ea 0xc8c17289970fbe 0x167a062c6811016 0x10ac02589450bf2)) (q (w 0xb94084815782be 0x5761cf863d027e 0x18f409f82e502ad 0x11644934157873e) (w 0x79c11e82fd0c5e 0x34c16482c50ade 0x1d5c31e800f02ae 0x16b401a415782ba))) (q (q (w 0x55c0be89490c6a 0x1f7c1ca80c5100a 0x1a0440582e5132e 0x12aa062c7ed00de) (w 0x164314842b02b6 0x4fc31e839f0b3e 0x1e44e8820682af 0xc241f4415d80b6)) (q (w 0x7440ae805906f2 0xb6c15182cc80b3 0x135c10381f50c6a 0x9b40ab880500b2) (w 0x314444827904ee 0xe540378323027e 0x202c17289970fbe 0x107c0dc80a70d02)))))) (q (q (q (q (q (w 0x14141fd40598352 0xc6c18c87570666 0x29c03780590606 0x3c20f81a90fda) (w 0x1ca202cc6850372 0x157c2ae86c7015e 0x1d4512810914d2 0x1be13f82e50802)) (q (w 0x2bc379807f0e51 0x9fc2af855d0d8e 0x31641787f6814f 0xffa053c0a709ee) (w 0x1bc05381578dc6 0x55a037c2e51502 0x20bc37940a785ca 0x221406487f682af))) (q (q (w 0x1b3408e8a6904ae 0xb449d83030636 0x24086802b127e 0x147c26a80a702ae) (w 0xb945258a8100de 0x1ca4051876080df 0x29a444280c98fd2 0x24fc03f83030636)) (q (w 0x95c142415d85ca 0xb3c3b086cd12fe 0x13dc1228635143a 0x1fdc40c87810562) (w 0x2ac41782e50de6 0x12d40ae815b0126 0x562049c20700de 0x157450e851f0c42)))) (q (q (q (w 0x13dc05184370ec2 0x20bc3fb87e90e52 0x5540498075009a 0x1be103806f096a) (w 0x6dc049c82f0191 0x1be33d806f035e 0x1ca2055c4c90eed 0x1c943b04155905e)) (q (w 0x13ac2b181af0862 0x1fdc54084f703ee 0x20bc0d188190de6 0xa0c14082e51496) (w 0x29c33d84bb02aa 0x21425d807b0116 0x16410381a900de 0x22e417881480df))) (q (q (w 0x1ec33d81571472 0x18d41684159810a 0xb940aec0fd0562 0x1a240ab41b983a2) (w 0x29404f41e78e0a 0x191c124841307e6 0x1974330855f0ac6 0x25dc5348b1b110a)) (q (w 0x1fc181831b1092 0xb94525893f005a 0x1fc0dc81e680ff 0x85c0f7880903da) (w 0x1fe103805b0432 0x1354257815b131d 0x157c391851f0c7a 0x13403a813f0ac6))))) (q (q (q (q (w 0x42418d817c809b 0x29a458d804c814b 0xb9403f840100ea 0x744052880902b2) (w 0x1bc02d82070432 0xdda026c0590352 0x15f42ec802d07fe 0x15bc31e89450f96)) (q (w 0x1be2d089410c6a 0x28e41c9835904e9 0xac416840758c7a 0x574382407f81fa) (w 0x1bc042807b00ea 0x81c2d285a105ca 0xc540b8889a80df 0x28741678199117a))) (q (q (w 0x3f41588a3b1502 0x1c1427b8635027a 0x1ec05380750f1a 0x16942d082e50976) (w 0x1d6037802b040e 0xac423782731475 0x18f44a286ed0cf6 0x1d44a086350ade)) (q (w 0x16842d4806f0056 0x81c02c81a9009a 0xe608680388057 0xf12026c1a90976) (w 0xd4c534819d0926 0x1341ff801706aa 0x12ec27381450156 0x4fc09e80590056)))) (q (q (q (w 0x2dcc430404d8352 0x4fc026803900df 0x6a401584bb027a 0x13647b84a68073) (w 0x13203ac4bb0726 0x29a403a80ab0faa 0x2c6c086811101fa 0x139c01c888302ca)) (q (w 0x6a417281450976 0x1e7a01cc02b00b2 0x29743a5404d833a 0x164084811114d2) (w 0x29621788c480eb 0x92c23c845d009a 0x292c46f85c507e6 0x279428f855d0abe))) (q (q (w 0xfcc052404d81a6 0x13403a40a58aba 0x4445348039028a 0xa82026c0590212) (w 0x1a8c3f040759496 0x18ec2578379073e 0x14bc4ca40a78fd2 0xec09f80a7014a)) (q (w 0x182c22c85c51496 0x29e125847908ba 0x1bb4462852f0149 0x6a45258075014e) (w 0x117423e83f70b8a 0x11e4303865d0496 0x1aaa052c05911be 0xd6c05289410c6a))))))) (q (q (q (q (q (q (w 0x34c46f85d508fa 0x44453480fd021a 0x2c4a052c0590212 0x1d2c0a2867b0ae6) (w 0x294084811114d2 0xe41038059009a 0x1034417809e809b 0x29633d8156813f)) (q (w 0x22140f681f50689 0x5f4151830305be 0x29433d81e9123e 0x29627b820705ca) (w 0x292053c67b0fd1 0x47409e813f093e 0x27c172815f02d2 0x10dc19487e8814b))) (q (q (w 0x19ec27b897b02aa 0x2940cc81b70ac6 0x13404f84f71496 0x1640d4802b0072) (w 0xac2de83dc8057 0x1bba01cc02b03c6 0x1db2026c6f30542 0xb94525804d01fa)) (q (w 0xe4041807914b6 0x1642a9867b0056 0x207441780588057 0x19d2015c6810056) (w 0x19ec0154039941e 0x1360db8ba28057 0xaa02cc0210421 0x1aa4015409f926e)))) (q (q (q (w 0x27c56d8026814b 0x19ec015817d014a 0x16143bb409f8d0a 0x198c05240fd8992) (w 0x29634281170d0a 0x19ec49b89430ec1 0x27c18d802b014a 0x1d2c4a187ec813f)) (q (w 0xac342809f0222 0x424069861a814b 0xac454845b013e 0x1e603c82068057) (w 0x1daa015c02b0149 0x42c0d8409f877e 0xc3c27f8660814b 0x55641080c8821b))) (q (q (w 0x8da0acc229040d 0xac069809314ea 0x59402684a3107e 0x552049c13f02ce) (w 0x28c405041558a3e 0x4fc02684a302aa 0x13604986330906 0xac0b280d314e9)) (q (w 0x28609f8167046e 0x147c05089dd0099 0x24c09f81670332 0x24e43c8206809b) (w 0x1ba026c0cf0099 0x1be25d848f1472 0x165c1bc81ed1749 0x2e82050c12f0b2a))))) (q (q (q (q (w 0x8459240e581ca 0x114c53341558086 0x576342876882b7 0x1a14378417186a6) (w 0x81c53883b482fb 0x26ac1bc870f1036 0x269c1ad83590b36 0x5c438683530396)) (q (w 0x16d4174875c8353 0x6c60558b750e5a 0x14ac3f98b610ef1 0x21aa0dcc1a10252) (w 0x16c19683b301d2 0xa745dc830d044e 0x2d7431386f10166 0x81c43684fb09da))) (q (q (w 0xd243758b850b52 0x5c438681cb06b6 0x5ac37689a70c86 0x16841a988a50baa) (w 0x2cc46a877c8167 0x190c31840b386a6 0x5c438686ef09ee 0x2dca0f1c359134e)) (q (w 0x16a43bb876f0f4a 0x3ac31a41e78b4a 0x8162ea857908fa 0x79c10381b110da) (w 0x1bbc27b81e30f42 0x1c341a9835b0166 0xd644d385a102e2 0x13dc10288248167)))) (q (q (q (w 0x1c341ad8b850dde 0xd041ac89a702e2 0xd4c2d080b301fa 0xd4c05987810cee) (w 0x11f418182c68167 0x2aa07ec4f71582 0x11f42ea80eb0f96 0x73427b882501fa)) (q (w 0x2ddc3cc818681fb 0x5c39680ab035e 0xc3c06980eb0de2 0x18d4560847d0606) (w 0xd6c37784f701fa 0x2cc0b8870d134e 0x3f61a988d50f42 0xf5c0e380c30039))) (q (q (w 0x13ec2768627056e 0x10642ea886d16ba 0x2a741a089df0c86 0x1cb42648b750156) (w 0x18f401986f4803b 0x277c2c281a90baa 0x1bb405989a70b5a 0x1c341a980fd02d6)) (q (w 0xce46a87a102e2 0x39c21483970d2d 0xf5c36d82d301ae 0x2d7427d84ed0606) (w 0x34c3218b9b10da 0x61e33d86f08187 0x1c142ea80c30f02 0x5ac376801d0066)))))) (q (q (q (q (q (w 0x1c3405980fd0c66 0xd6c4d381cd02e2 0x30e1a986eb0692 0x13fc00b831b05dd) (w 0x23540a281710e1a 0x19745a987808353 0xb4c18181a9110a 0x18cc0e689a705a2)) (q (w 0x6a607e846706a6 0x13b43228a0d135d 0x39c34b86ff07ae 0xe0c21981a901ae) (w 0x206c5cf86f506fa 0x22942de820711c2 0x7401987050186 0xd6c1a486eb01a6))) (q (q (w 0x3f40b586ed134e 0x23543d081710e1a 0x81a00ec0b306a6 0x22941f985bd173e) (w 0x1bcc43685d5005e 0x243c1868187060e 0x5ac37683490dd6 0xd6c059835301fa)) (q (w 0x26a2017c1710e1a 0xee2061cb9f0ab6 0x89c02d814f0ab6 0x30c10385bd053e) (w 0x1c3c0e589a7005e 0x3f40b586ed1356 0x1c341ad80b306a6 0x1a43b4402f82e2)))) (q (q (q (w 0x6a2034c1cb0b7a 0x26a437a81a7136e 0xbc034820711c2 0x269c1ad80330e0a) (w 0xd4c07e816b0dda 0xe2a017c1710e1a 0xee41d888f90da6 0x13b4313886b0db6)) (q (w 0x17544368bb909f6 0x81c3218a590832 0x6c454e834113be 0x1cb42648b750156) (w 0xd24375801d005e 0x1bb405989a706b6 0x1c341a980fd02d6 0x1704103401d82e2))) (q (q (w 0xce31b8a72805f 0x2ea034c5470a85 0x54c0a840b388aa 0x30e31d83e28177) (w 0x1b62028c5ed00a1 0x18d455d40fd8b8a 0x54e00e8a9882a3 0x21420b5c63706d9)) (q (w 0x171446241718b8e 0x49612e81248353 0xa620d8c4f71375 0x7540e141c78c3e) (w 0x7363b485dc8387 0x81a0f1ca4b076d 0x77410341e78526 0x81614d820683bb))))) (q (q (q (q (w 0x81a114c29d040d 0x16c410342358b7a 0x9762db8206846f 0x81a136c2e3040d) (w 0x86c1034273853e 0x9d614482068437 0x81a044c089040d 0x23c103408d811a)) (q (w 0x20e0418206811f 0x81a040c081040d 0x784103407d80fa 0x7fe0ff820683c3) (w 0x81a100c201040d 0x77c10342038406 0x7960f2820683bf 0x81a10ec21d040d))) (q (q (w 0x88c1034225844a 0x8ae11582068447 0x7aa103c227040d 0x82c17741eb8416) (w 0x2561058094844f 0x1c0a105c20b05d5 0xac37842778b8e 0x1bac06c870704f3)) (q (w 0x2e24379427b8692 0x12ac5b5811d00d2 0x123c1ed835706aa 0x208408e828c8503) (w 0x23ec13d42839712 0x12ac140811d167a 0xd5414186f30c76 0xf841f383db06ae)))) (q (q (q (w 0x9ee38281f50dda 0x5044778b1d0de5 0xd5c1aa8707099e 0x65419588d08283) (w 0x1f3c143c18d064a 0x7d41528b7911f6 0x2cf40c381568513 0xf6c0fa81410972)) (q (w 0x9ec38283e107ce 0x8d42d685b90dde 0x13b43e841418b76 0xd24375828882af) (w 0xa0c31d86f2851b 0xa3438684b10502 0x5042dd86ed07c2 0x8d42d6870503ea))) (q (q (w 0x23d415582848503 0xa3c141c2410942 0x1c1c038821704b6 0x5040fa82811092) (w 0x8d42d686ed0e0a 0x7437585a10b76 0x87e25b821e8283 0x15f2140c5d50159)) (q (w 0x1292148c63507d2 0x18ec0348b1d175a 0xa3c3824069891e 0xd5410a81ed12a6) (w 0xd6431a857d03a2 0x1c1c0388141003a 0x7aa149c6f10056 0xdf43ec425384a6)))))))) (q (q (q (q (q (q (w 0x854348850109e2 0x1bbc4d085d115fe 0x15ec41b842d03a2 0x8fc14b85db0bee) (w 0xf9c1a486eb0466 0x74038858307c2 0x24bc17f423f86b2 0xc3428084f1170e)) (q (w 0x21b45ae86ef1772 0x15ec37986330baa 0x8fc0f5867b0afa 0x504149834900e2) (w 0x2cf20f5c359003a 0x1bbc13d84b90512 0xf6c1a486eb0c66 0x160c1d383e107ce))) (q (q (w 0x7ae0f587070526 0x8fe2be82530aed 0xa4c11f81eb0de1 0x7ae1ac801d0282) (w 0x6541f58ba90e0d 0x1bcc2ef895f13fa 0x7ac38285cf0b2a 0x8fc30986330dde)) (q (w 0xd5400e83590526 0x47456741eb8282 0x147c532848d0e0e 0xcbc4d982d50e1a) (w 0x740a0829106aa 0x1bca129c1eb06b2 0xa26129827b830e 0x1542149c8d50f41)))) (q (q (q (w 0xf841f38b6b030e 0x1bbc194827a830f 0x1bac0c384b504f7 0x1c120c3c5530692) (w 0x18ec31e86f30122 0x1bac2bb85d5030e 0x5041ac801d0522 0x244319827a8123)) (q (w 0x1bca048c3490dd6 0xa4438285cf14de 0xd6414485a90b46 0x1c1c0a08355003a) (w 0x165408986f2830f 0x44e1ac85cf0c7a 0x168c12980690de5 0xd5c1aa81130e0a))) (q (q (w 0x7aa034c14107b6 0x1a438641138b52 0x1bbc02e8b3c80d3 0x61c376800d043e) (w 0xd5400e83490dd6 0x5041f083e707b6 0xf9c19e41878e0e 0x61a129c3db07c2)) (q (w 0xef213dc25304f2 0x2dac27b870f0a3e 0x87c25d8b3d02b6 0xf9c1ed8355003a) (w 0x94c0c3814107c2 0x56e31986ef0c26 0x8fc0ad81130dd9 0x50400e835904f6))))) (q (q (q (q (w 0x244034411384a6 0x1a60898253030e 0x24625d808f0791 0x61c08980690dda) (w 0xd5400e814104a6 0x1ebc06787b080d3 0x8d4319857c8227 0xce411b82248283)) (q (w 0x7240e58b750156 0x2364378415b828a 0x286c32985630606 0x8ac216870d09ee) (w 0xa4404783c7098a 0x742d085a30dda 0x160c0ad835506b2 0x6bc0e7415b8dde))) (q (q (w 0x228c1918347113a 0x61c181889c830f 0x7b40e883e90de2 0x56a0c3c21b043a) (w 0x169437883390452 0x1bbc03486f500be 0xd540588705019e 0x226416040b186b2)) (q (w 0x5cc0c041cf8712 0x13a43308303068e 0x5c08581af0916 0x274342870d021a) (w 0xce4114822b0112 0x17641ab83e70de2 0x7240c381df0baa 0x18cc11a81410aee)))) (q (q (q (w 0x2dd204ec359003a 0x16b405541738ec6 0x7431981eb047e 0x1bd404e814506b2) (w 0x60406786ec8303 0x61e00686ec8303 0x2740c081eb8b52 0x13a430489168303)) (q (w 0x15fc2ea86610cb6 0x73e31981cf03a2 0x8fc2d6828d0e09 0x1bb41ac801d0c66) (w 0xaa210dc09d001a 0xb0415e83cf03aa 0x5c244830f01a6 0x86c38680f7097e))) (q (q (w 0x2ac382835706fe 0x18cc376823f0b5a 0x743758349001a 0x2740f5814506b2) (w 0x9c444b40178302 0x5e00b8278813b 0x1bca07bc2350521 0x86e2e7818190da)) (q (w 0xca437983410161 0xd242d285a90dda 0x2c600b86ef0dd6 0xd042d68a1510d9) (w 0x1a40e484c90156 0x13dc058805f0dea 0x5c3778145003a 0x8760be870c8163)))))) (q (q (q (q (q (w 0x210c37940b18162 0x8a40ad87050b9e 0x1bd402f86f10672 0xd5400b86ef00d2) (w 0x1bc200bc0b102e6 0x5c14940b18d02 0x5c4ec8706802f 0xd044ac857a82b7)) (q (w 0x7403485ad0392 0x104c4f341738e0a 0x177c43689fd1692 0x2adc37683790baa) (w 0xd045b98b710af6 0x3340b981c90396 0x18f43d080690b5a 0xd240ad870511aa))) (q (q (w 0x1c1c1ac801d0dd6 0x1c320adc48f002e 0x237c37884f70d0a 0x7242bd85d501d6) (w 0x56c11a801d00d2 0x16520adc0170e0e 0xd642f4858506aa 0x1f0c38241738de6)) (q (w 0xc1c15c85ad042a 0x18cc0e7823f061a 0xd2403889a901ae 0x119c1ac801d0dd6) (w 0x56c37781eb150e 0x5c38380b10f42 0x2c60ad86ef030e 0x2c40a081c900d1)))) (q (q (q (w 0x56c3778359003a 0x1a600b87070342 0x872058c23702e5 0x287c383406980d2) (w 0x1c3403486f5002e 0x6843c3414182fa 0x50427d834d0372 0x5c38386eb0692)) (q (w 0x5f438680690dea 0x2c631c80b080d3 0x5c38387751721 0x1a40be870d02a6) (w 0xd5410d41418de2 0x16940e485d50e0a 0x18d407b857d0aee 0x16840348359003a))) (q (q (w 0x22a438684f700be 0x54e0a086f50526 0x1bd2058c0b10de5 0x2c60588141126e) (w 0x122c2e784e90301 0x15f40e4835706aa 0x34c35585ad0baa 0x1bb4480883d0e0a)) (q (w 0x1bbc31b800d01ee 0x1a40a086f502a6 0x741ac80170e0e 0x50631b82d2803b) (w 0x56e0f382750479 0x58c0b0820b011d 0x5ce08a825882c3 0xaf20bec0831719))))) (q (q (q (q (w 0xc1c15385d103b2 0x2b0a0c0c6a70462 0x1320c3c5090a1e 0x3fc00e404d80f2) (w 0x72602487b68373 0x26420e5c36f0791 0x20c5e941cf8646 0x79e1ba884883b3)) (q (w 0xf340278407016d 0xf6401782730456 0x8b205bc1bf0892 0x288451a41eb84e6) (w 0x15bc0f289028437 0x343ef41e5846e 0xcbc32a8972843b 0x8ae5988a48843f))) (q (q (w 0x13623383390099 0x8c61b485bb1121 0x86a129c3e905a1 0xb4014421b88ce) (w 0x219c15882528053 0x8240ac402d8c6e 0x8c1b34209845a 0xc1c0e14253804a)) (q (w 0x45a0e1c3670ed6 0x7aa08bc7b5126e 0x168c10e40818102 0x774116421d900a) (w 0x7760ff804b047a 0x241a0ffc37f1359 0x9c60d0825980e2 0x174a13cc00d0fd1)))) (q (q (q (w 0x236a13dc2370402 0x262c0a1828983ea 0xfa42bd4143865e 0xa3649685d9046a) (w 0x720eec1dd0449 0x2e00a80110016 0x460ef85db13bd 0x5603c808300d1)) (q (w 0x1fe2034cb6f0f61 0x63c2b14291822e 0xb2c1ad88b2831f 0x54611a83e902a2) (w 0x77411680830039 0x42418e831704ea 0x219c31a807f046a 0x181407c41dd87d2))) (q (q (w 0x1b6c0d482650cb2 0x3e61528ad30b46 0x13d42b1842f09d6 0x9d627b87b90f56) (w 0x48a149c42f0ec9 0x63c2ae41238a4a 0x48c07c89c3052b 0x9d415281890526)) (q (w 0x1ebc3db87b90f56 0x2e8207cc7b109ee 0x1d3406980350782 0xfa431a81dd02a2) (w 0x1da407c8867046a 0x17439840f98f62 0x1eac3dc87b101f2 0xf98f6a)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,207993875794555023565875363844),(3,69823546729544850930417811),(5,14631420108),(6,1745097),(8,127007888613416),(10,689131016530862120),(11,84122438516868),(14,9798992004),(19,139649050722388),(20,9002984003701568512133),(21,12953264180),(22,7859002107516982558760),(23,15638011944),(25,959370085729984564),(26,73753035303672658330419349),(27,97926828689894800309157892),(28,5172633493308243056726681073467526),(31,252559717614711136174987091972),(32,2109568691251464584298080327868434),(33,4161183751),(34,5151984607508616071993987365961800),(35,9076811514592278274198),(36,8523409190181766955033),(38,65289927318514504312086568),(39,13825794191),(40,1040435979339817095),(42,9076798002144061571207),(44,1771072099552969424901),(46,477434892520013849),(47,66527433515093),(50,382828509992763397),(52,963886881375723624),(53,38387305919408949328158786),(55,69823399088004176815374468),(57,972894630654926900),(58,8523620437),(59,127008694264009),(60,84121834545192),(62,110510113611816),(63,9002839860471919697972),(64,8560118002702353473576),(65,84121834528808),(67,64382863906313925882445969),(68,84122371432488),(69,139653412601953),(70,110510650499112),(71,110511187370024),(72,70125630542932577147363368),(73,7416460413525533196328),(74,7379382251952721133609),(76,7674624745370176069774),(78,105014568730665),(79,73752444949314399721979957),(80,74357719601440902301278233),(81,53331213131793),(82,73752776990693435527897241),(83,109964115820616),(84,62871743399174749788635270),(85,15436374040),(86,7248511027),(88,1040411787265081384),(89,1013416028762390664),(90,963871485595402292),(91,37222765390068204915938193275857469480),(92,8781690628811397111860),(93,7859002109165579575348),(95,40878264097695863098152565068404097049),(97,9408875425917187055816),(98,139652204601428),(99,32038784983802034472189980),(100,9371846795141497995361),(101,200117357862965),(102,15503909071),(103,14295834777),(108,3911146639524423548953),(109,436896996167843869),(112,184665178854596613),(113,10201579544),(114,46733270949913),(116,8523472967),(118,9002997515050206601364),(122,17114005528),(123,124257967702056),(124,69521499724059284475945000),(126,490934144717930540),(128,9002857885865813893172),(129,1148548762098712766),(130,117107988783156),(132,86321931657268),(134,59380137893917),(136,117108257234996),(137,105563384610888),(138,117108525670452),(139,15033172055),(140,15053115179580162408514),(141,7822122130718134927413),(143,262470492037476332790977060868),(145,53332421550106),(146,572014334193311791),(149,1751936540608749572),(150,342312608973602825),(155,47833655091207),(157,51682885574663),(160,7859159749997756579892),(161,67103352950395507575676969),(169,80273342496853),(170,207992666905669433329459585045),(171,6510305312),(172,8560118003803140194344),(173,102266460979240),(174,1843363),(176,5030572432558192255437158323748917),(181,65289853518005416600772660),(182,4501284810151336230941),(184,33551455035463848864268334),(185,7859182271294428389428),(187,69821203193877),(188,572014332582895624),(190,68009936535594184767217704),(192,14499618252636354347048),(193,544751652071309446774061629493),(195,8302030245798761136152),(196,3355713563),(197,3355779079),(199,436901396831928373),(200,14362329174),(201,32039670441028920833007637),(203,2576165633193603783733744641605654),(207,17114595424),(212,4021795574921199894572),(216,32039965697035886888763408),(217,328784215422476295),(220,959350843269759108),(222,17114652807),(224,2576128482901506729126833940480006),(225,32039744191972570361397266),(226,9224480049370997866674),(227,9408911450314413629510),(228,8302003224200056979481),(229,8560262138234951237765),(230,631425288691031939008098205870),(231,1148555359436914751),(236,65289853400911829846237224),(237,88254721147695765486141477),(238,729669461564882984),(239,11611185192),(240,90718635196456),(241,3910993494593413103620),(242,127007888285736),(243,968391028141760564),(244,11074052148),(245,8560118002702353498152),(251,53332018831392),(254,3763527633344072458260),(255,56631359103049),(256,127005338427432),(257,127004801294376),(258,106114751537192),(259,8560081975006121230376),(260,70126183868674899044253736),(261,1116998273119723561),(262,8560329651540451844118),(269,609136020532996767301737037958),(270,8486511197329034125408),(271,8523726873),(272,7969822193993922060423),(273,6789194543930004275240),(274,8560118009300832780328),(275,1116998273120534569),(276,12953460776),(277,628941248031092350388593606804),(278,8560118009300698333224),(279,17114513494),(280,118761014763656),(282,1908776),(283,15638257704),(284,9076770979995400216723),(285,468430990793498671),(286,102266259734690),(287,73753035303663857673084969),(289,40134322102279),(290,6174416941),(295,15033417824),(296,9076843046387410395271),(297,4630945797),(298,40805157536115261268631572),(300,40134926139417),(301,57181517258799),(302,128108608430120),(303,2150190453584585937943940529537028),(304,3355828239),(306,8052379083746471807875246555832326),(307,7449518127),(309,631425288912419899384035377314),(310,106115287646248),(311,134155922415817),(312,53331213230105),(313,11879456808),(315,171520758076187952856869457416859932631058),(316,139652271947848),(317,1108012517094187048),(318,3910988990995329368068),(320,15905554483),(321,32039227665124107783282713),(322,3910970979345934680080),(323,32040113216937033692708887),(324,495453140528119849),(325,7248248883),(326,8043739796121449824296),(327,463910896545333273),(328,15034138720),(329,53332488609865),(330,53332488618037),(336,69825498619970),(343,12550823988),(344,12013690932),(346,604171565252566992884712636468),(353,574470072655547270769302569096),(357,846777896022474804),(358,9002857885867223318580),(360,9002839868169239298100),(362,8523595838),(371,14647097636781151133702),(374,1116998273120534581),(377,4094124070),(378,47834259169287),(380,1112490274037334068),(381,9076770979996205965462),(388,4464575976736203194409),(389,32038969428721474224758790),(397,106115556941876),(399,105563585749045),(404,572015433302581314),(406,69827176079407),(408,101708315557912),(410,53332152991769),(411,69824827506767),(412,106115288473640),(413,2129905574448712459496716591497237),(415,6107603004),(421,262470492295739760873408970758),(422,477434892654280729),(423,262468981064588178354757353476),(424,26374619235),(432,9408839381174766108724),(433,1459208065542299652),(434,1459212463857246212),(435,3557064724),(437,1144030859222229017),(440,972894631258988692),(441,3394583755116859719700),(445,2662693),(448,534855084593248318369779728436),(450,16040190086),(451,9076843046387410673871),(452,50581561843748),(454,990910129817288852),(455,5838954549),(456,6509764628),(461,50033618231368),(464,631424986976031819071848169606),(465,1035941177416278150),(466,144297005485757288962770558487691243569168),(468,468396903785209861),(477,8781713155605829156916),(481,59380138156052),(488,544992184458616854),(491,15053020595190753755202),(495,9371648620262064889941),(496,932334193106534532),(498,468400752277233669),(500,11073388584),(504,468425493705203782),(506,8187912261),(508,117658012532788),(510,4685945929314257789010),(514,74659729605326637284753460),(516,13429720628603176452116),(517,53331481567249),(520,69826236555293),(523,4564091872093458728512109260570781),(529,117660697215062),(540,66498963827611773672071321),(542,10847144909993683369990),(544,8523620377),(545,954848889419759649),(549,53331481927712),(555,88255421988844984502124548),(561,1130522268021588116),(562,14757823148216879308818),(568,9076798001594171441305),(582,4161183766),(587,67625804152854),(589,972891882211819656),(590,1148544912935469256),(592,4899151889),(593,65289853441461269392728214),(595,999917878962077846),(613,7181320242),(616,17047494782),(623,628947897159993720095716720790),(624,1044942876696084540),(626,572010484694515741),(629,53332421550112),(631,572010485097168925),(633,2150165698411241641351949769031684),(634,436895898267099168),(638,436891499951816733),(652,436900845800595473),(656,53332421566486),(659,463924093772251215),(666,436896998315434009),(668,32039854985043498058162180),(670,3837341644433029365768),(679,67073766473773),(690,74357239909522245437104278),(692,8264843990133075779605),(694,200118431686700),(696,1843326),(697,69825498677277),(701,129757942939812),(704,1823994134176776196),(711,544994385696464934),(713,8523395679382079217814),(716,1040449724912492641),(718,46732801286149),(727,127008023060646),(737,69825297096763),(741,53332018872340),(742,3837197511650619736100),(743,17114652870),(744,3959857188),(754,1648378493358686254),(755,1648386740299874350),(778,328791911534084101),(794,2007092),(795,16443416628),(807,77078097897519442973646900),(815,69825498636350),(819,4686017986907825840153),(820,572010485164662857),(823,8523726945),(836,17114652838),(838,2150145891370613291465072508452868),(839,1787965337157812228),(841,1751958533056086060),(842,2150173130585465956269840052797468),(843,1842008532686258180),(844,8523368657784918950023),(846,123615321494837635043082244),(848,11207614486),(853,134156258173124),(854,262471398990104467996261335084),(855,3350821),(856,51682885386247),(857,3252519),(858,252559716987521837668862312452),(859,74356907868128913899634741),(860,14942340130748496445506),(861,1783483730447679532),(862,1819512527466643500),(863,1842030525603495980),(864,3837359658831538552840),(865,139650929770592),(866,17114652711),(867,58337459990946486665592924),(869,3252549),(872,136352394887288),(875,14647120165776485146642),(877,14610298737421724516418),(878,1013428127148482695),(879,15944596504584),(880,38387305703209776183558160),(882,3285359),(883,7674714813513627435144),(889,1143994578694602878),(891,3579091728801565245449),(893,8523395679932775022742),(900,1819515279198765102),(928,25390246427791075900964868),(931,8523538485),(935,77078282130749906077515828),(949,4026966036),(954,69825498677273),(961,3837359656632179826705),(962,1013428127953821748),(963,53331616145440),(964,17614238560733868883469583798646128644),(971,139644487000149),(973,9002839860471583375411),(974,90715413979165),(977,29139205824517),(978,53332153114692),(980,262468980880201815603684622340),(982,127558516842548),(992,17614380569794185001388763292597895172),(995,8052379075887457743594241323638805),(998,436900846203306001),(999,29140413947945),(1001,8523595801),(1002,7933005284632488460420),(1010,15101247680),(1023,15717068780756244143063044),(1028,544992182982221832),(1032,15717068780757343856017412),(1035,1013427578130858008),(1037,4464440867097980248089),(1039,463922444504809545),(1040,1040478),(1041,5704687645),(1042,59379802611780),(1044,9408879927867479834831),(1045,468430990793293846),(1046,463922444504735766),(1047,1040481),(1048,47830903496724),(1049,66498963579883003948712076),(1050,8254898198),(1052,7859245309593845407878),(1053,5838979125),(1054,391853302507315220),(1055,9408839395470833500310),(1056,712771),(1057,8523538517),(1060,968391031027605556),(1065,977365238222078024),(1069,238718270792998917),(1073,1143997874074984472),(1074,139653077975166),(1075,101715093651496),(1077,262470492037476332793191841836),(1078,8523710556),(1080,963858841211764822),(1081,990910129816936500),(1083,88521223381088),(1085,69825498357789),(1090,8523579452),(1091,1071984268421759057),(1093,65288783381671362859958405),(1095,74357940935341591244529842),(1099,95668719894569),(1102,4026966052),(1105,4161183782),(1107,15905800284),(1108,1843287),(1109,436900846605959197),(1111,436895898602479645),(1112,69825901010985),(1116,83015275585544),(1117,9003056067339631935580),(1121,15503564852),(1125,17614096554156082120614521895129235460),(1126,12684574812),(1127,16845209692),(1129,572014332448677958),(1130,249),(1135,59379802611732),(1138,6174695484),(1139,50583239688252),(1140,4160954387),(1143,8523137049),(1145,53332622876704),(1146,3355754521),(1149,3557081110),(1152,463918595274252313),(1153,1044959372659425413),(1154,8781695128561727701157),(1156,238708374114467845),(1162,32039854998555396451901444),(1164,116561118486615),(1169,4058752127208035762198),(1170,47834460299284),(1171,46734747344916),(1172,8560329651539981877273),(1174,119861063303365),(1176,64383048409769162318782516),(1178,1013430326977044532),(1179,1040471),(1180,262470492037476332792856297516),(1181,7969822190145161576581),(1182,972894627433259077),(1183,846777894210412596),(1184,1035937873579024425),(1186,9076843046387410083975),(1188,1022420481855488052),(1189,1022418281489924148),(1190,6510329885),(1192,990909030104375317),(1195,6308945939),(1197,15100739608),(1198,15436882022),(1199,8523726910),(1200,572010485097603104),(1202,7248502869),(1204,8523259926),(1205,47832111587335),(1207,22542136057863),(1208,328785314934104086),(1209,4161159193),(1210,53332018855968),(1212,69822545518633),(1213,876636),(1214,6174498869),(1216,8523259949),(1218,6510256195),(1219,1040453574143418569),(1221,468430990793490473),(1222,468401852191678500),(1224,1148555359436914878),(1225,6308945990),(1229,130857387614409),(1230,140203236450505),(1231,119687567288493311418531906),(1233,572024229395554336),(1234,207993875794555024665588318212),(1235,108312969494662),(1236,328785314934104084),(1237,3837359656632179695633),(1238,6510272582),(1240,1040449725718405270),(1242,8117535783463230349364),(1246,1144020420103487504),(1247,604182447060917304153515196564),(1249,5704917069),(1251,17114652743),(1252,8523368657784918974599),(1254,9408839394920943370390),(1255,123314344693284656625762348),(1257,113261375807631),(1258,14647097636780345917465),(1259,262474118261451777580300820486),(1265,53332622442525),(1266,50583239622676),(1268,74357129228999522687541286),(1270,7859209280796557885492),(1271,53331682893849),(1272,67076719624269),(1273,8560262138234951311495),(1275,56628405936150),(1277,69823657410009289765077124),(1281,468412297619251205),(1283,314468810091798115645391388725),(1284,7674638256168252850309),(1285,572014334193319983),(1289,490931946432856068),(1291,8523620381),(1293,436895897931448373),(1295,53332488675353),(1299,631423777755140872551546732710),(1300,135805256892580),(1302,53332488675408),(1303,10134478901),(1304,1148538315999994006),(1306,9076770979996407218326),(1308,1040449724912705683),(1312,4706091024053079385222146354610201),(1313,123709420699676),(1314,7859141735599247138868),(1316,990910679573217428),(1317,67),(1320,67076786634805),(1321,32039744282051160784052249),(1322,1144000075715584033),(1323,490925348289355796),(1328,232759024621407228233905127428),(1330,4161183769),(1333,9002984002601856114836),(1335,8523259929),(1338,3557007380),(1340,2150150837085292667578302660321301),(1341,1826943),(1342,50583239565331),(1345,4949373464362417805378079053742104),(1349,10134478898),(1350,9076798003793396162695),(1351,17046528094),(1352,69825900912665),(1353,7563957791726800871560),(1354,9002984003701568602245),(1357,544758907139085351665345282100),(1360,7969880750134456926341),(1361,105563317608481),(1362,463918595274121235),(1363,46731190542358),(1365,544994385696727110),(1368,8302025744948517314766),(1369,47834460635158),(1370,15089733919008555704326),(1371,589329584920792348176835461254),(1372,20272877106370138091793196425368715270),(1374,22541666271249),(1375,38387195144353520189653036),(1376,53332018757692),(1380,53332622778385),(1385,50581092057133),(1387,1765472083670319150),(1389,6510272597),(1390,1035937878343884905),(1391,9371981927318366920809),(1397,631423777755100336306609701014),(1398,69826371133527),(1399,53332153114644),(1404,11990775497364351410180),(1405,114905475432480),(1408,4058752127208774099017),(1409,47830433693704),(1410,68010268698602296885616785),(1411,9371914347487110922366),(1412,40878264097695863098152565067800059912),(1413,463918595878494230),(1416,67075914219597),(1425,3837251568588701106181),(1427,69826370846742),(1435,274853519207743932435632537604),(1436,2150158272886700134584118252052486),(1439,262470492037476332790507159556),(1441,9076811516241478590662),(1443,69825901010991),(1448,262463237744544753136515039236),(1450,105562780213273),(1454,8523710524),(1456,17593863946245),(1460,9076870068535266394247),(1468,56629010014249),(1481,3959857172),(1482,53332488618047),(1486,11208220697),(1487,3837283095438514528281),(1503,67076719550524),(1511,6308945958),(1512,57181517570055),(1515,53332622876701)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2579598 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3e205ac8670169 0x7ec41540f98cf2 0x3e20a8c383026a 0x6bc44540f98cf6) (w 0xa94569837284eb 0x4d42098b38852f 0x7dc2b1855f09d6 0x97c08e81610332)) (q (w 0xa5c06980df01e6 0x13dc50d8ad3060e 0xe9c31f87b90f6e 0x3e41528a4b0976) (w 0x13dc14b40df8f6a 0x3e439880eb074e 0x1ec433c80df0f6a 0x14e44e18a2c81bf))) (q (q (w 0x1e9457785270046 0x116c3dc83a70736 0x1f943d987b509ee 0x37c0b0c0f90f6e) (w 0x7840a940df8f62 0x219c09f813d0412 0x12ec433816703c3 0x2dc1614299811e)) (q (w 0x7840b28a310212 0xcc404784bb0532 0x105a05bc02f0e62 0x2c140da83cb0a16) (w 0x12dc0ae8451011a 0xd6c31582b48213 0x57631a857b0af2 0x2dc07c41b58baa)))) (q (q (q (w 0x3c0a940b781be 0x17206fc0130012 0x172a07cc7b90f56 0x1ed20a9c4f711ca) (w 0x2de33c80b701f2 0x3e6473835b09c1 0x2de3d880b702c1 0x15e0ac80570411)) (q (w 0x2da0b0c3030369 0x37c3b840b78cf6 0x166c1cf838481bf 0x1ba027c04f0b2e) (w 0x974047809106de 0x1be2d782030726 0x2b4c47d828705b5 0x1a240f682a509ee))) (q (q (w 0x1ebc3dc87ab016e 0x24605b899d0f6a 0x4cc5698697139d 0x11dc559835f06ba) (w 0xde420782a505ea 0x1eac3d785cf093a 0x6d63d9845b0f72 0x6d41d3833b052d)) (q (w 0x1ed403487b309ee 0x2dc2c180910f56 0x6542af40698cf2 0x19ec0344091831a) (w 0x17541ad882480d3 0xfa431a85790afa 0xabc168418d8ade 0x18d413d8035047a))))) (q (q (q (q (w 0x37c2b788c307d2 0x8dc0c640df846e 0x1ed405b806909ee 0x2862b780a080d3) (w 0x1a633c867b00d1 0xcac09d89570d69 0x4ee41d852b179e 0x2d840a680d7007d)) (q (w 0xe44532812711ea 0x1ec201fc2a50342 0x1a6034818d8cf6 0x6561838647177d) (w 0x29f4347897d0d75 0x193c11e41b59496 0x80e40885ca83c3 0x9f4192832b0d75))) (q (q (w 0x256504809484bb 0x223a143c9490069 0x96c1414299855e 0xa0e0fa828f1012) (w 0xa6e152898d0615 0x78c0ea83a906cd 0x2de44fb81f50262 0x115a0eac2a50316)) (q (w 0xea409581470d4a 0x52c19287c68257 0x52e0938a6504ba 0x13ac27a87870d71) (w 0x190405c8658853b 0x55c4cf40b99322 0x6844ea88f303ee 0x15b4330429f930a)))) (q (q (q (w 0x78a151c4f71582 0x1f3c53e859d007a 0xae414b41e3854a 0x85c10885a91436) (w 0x1f3c5a888fb03c6 0x1674152819514fa 0x78e27b897b1496 0x1a4c35781db1319)) (q (w 0x191c37c86ff1426 0x198447283e50c12 0x279432e8ac10546 0xd8a0edc4f712f6) (w 0x1b240ce8477053a 0x1af4063834f1386 0xcac0488b950d26 0xbc427b897b1496))) (q (q (w 0x13dc20483c2853b 0x76e14e81da8547 0xa7650183e508f9 0xa9e15680c105bd) (w 0x13dc14e81e303b5 0x1b3c218869c83b7 0x2e541d683630a72 0xa7e27b897b053e)) (q (w 0x924109821903e6 0x2b0419f866107ee 0xa7a124c4f7053a 0x7cc27b8b951386) (w 0x84c10c8965104a 0xa7412482470496 0x284a0edc1db09ee 0x54c56086610046)))))) (q (q (q (q (q (w 0x7dc1b1402389ee 0xd3c365819d08ee 0xcac048825d018e 0x78c17884f712f6) (w 0x54e0ed85a90046 0x31c37c80ef0545 0x7c10840ef8d26 0x6c02c401f804a)) (q (w 0x3bc0f7801f08fa 0x25ec01182f102a6 0x76c2d481e309ee 0x7e33d87b68037) (w 0x24416f81ed0d12 0x13dc32e86090047 0x8a02cc0690b4a 0x2b403485a509ee))) (q (q (w 0x6c27b80590496 0xa4200dc06903b6 0x16a440287df133a 0x67a011c0690b4a) (w 0x80a00dc6790036 0x20240fa803d13d2 0x2baa01ec4f7053a 0xb842ef8379023a)) (q (w 0x18ec0fa82891316 0x65453e8b5080b3 0x13dc4bd8a4b1146 0x7c2f480b881df) (w 0x93c27b829d01de 0x6c034866300b2 0x1674077824e80b3 0xac093873c8173)))) (q (q (q (w 0x102446f41538f6e 0x6742c087ff0dfa 0x292c0938131026a 0x76e28f84f70abe) (w 0x13dc4bd829d04fa 0x2e40cf80690036 0x6c034866300b2 0x1a240de809c80b3)) (q (w 0x2c440968476813b 0x27a449380dd0c12 0x7d44c5803d05b6 0x172a01ec4f71012) (w 0x7d401e814713d2 0x2740a9403d9012 0x1a400d863b007a 0x25ec14e827d03b6))) (q (q (w 0x6c33184f70172 0x198c127806900b2 0x1f3a01ec05f045e 0x92c32c4059854a) (w 0x264400f40b98cba 0x7d4344815281bb 0x182441a82db03da 0x6c27b80590172)) (q (w 0x198c1278069007a 0x2c4407e403d8cf2 0x64c1b340ad815a 0x203c451820f113a) (w 0x17439e412d8b4a 0x1edc09681538056 0x8c2d2801b101e 0x64e0348a4b007a))))) (q (q (q (q (w 0x64c00d86c51145 0x78e33d87ae83b7 0x80e03485a9133a 0x7b4355828105b5) (w 0x13dc1ad86890c6a 0x76c101822f0f4a 0xf400d80230326 0x24447d401b8cf2)) (q (w 0x65453e80ef16a2 0x9144bd8a4b0b3a 0x10c44e7403d89ee 0x2e5414286bf086a) (w 0x9144bd8a4b064a 0xaac056409189ee 0xb6a056c6090c1e 0x7d412d80ad0122))) (q (q (w 0x1eda048c4f7048a 0xf40488a4b02a6 0x1a400d84f712f6 0x169400f4091833e) (w 0x2b6c11740ad80d2 0x246056809081df 0x152c2ae88870015 0x233c06e40ad8a3e)) (q (w 0x2741dd80ad0baa 0x160c13f85ad019a 0x8bc27b80910bd2 0x17c034801b007a) (w 0x80c077401b833e 0x6c011801b0122 0x112c08f401b8cf2 0x6840ab89710f0e)))) (q (q (q (w 0x6e00d818c8047 0x68403889090045 0x11c402a80388047 0xe625a84670c76) (w 0xde41d588b91399 0x1a649689b4807b 0x740bf802902d1 0xb4201851b0702)) (q (w 0x44443380c300aa 0x18ec25a884910e6 0x2a014c63708ce 0xdd42314091851a) (w 0x123441c83230072 0x47409e83a3003a 0x11c401484a900aa 0x119c31d8731096a))) (q (q (w 0x81a014c01b0156 0x2c8a01cc3e9046a 0x53c58489a5007a 0x119c31d8473029a) (w 0x3c00e40ab8036 0x2cfa004c0130012 0x35c0ab87870896 0x5441c881a10c2a)) (q (w 0x934112400f824e 0xacc11e81df0af2 0x19cc17680b1038a 0x165c25a839f0bea) (w 0x4740f6883f095e 0x18ec31f848d1146 0x6c31981e508ce 0x4e00483230ade))))))) (q (q (q (q (q (q (w 0x23ec19181ed144d 0xe64257811d091a 0x6c233863b0be6 0x1ee400787b6815b) (w 0x1ed452580290f5e 0x3a058c01b001a 0x2c2007c03f1556 0x40c55b40b18cf6)) (q (w 0xb7447d832303da 0x12d44e484a9023a 0x6c4c384670c76 0x1cc2056c0ad054a) (w 0x160c52580ad007e 0x93c33d82370bd2 0xe201fc0b10cc6 0x1b6c34782a703da))) (q (q (w 0x112c3c3827300b6 0x1c645b0814d02ae 0x128409381a10722 0x1ee43db87af02a2) (w 0x1ed401f8a4b0052 0xa633d801b001a 0x20c04081bf02d1 0x2c00b89a701da)) (q (w 0x219c4148a6b005a 0x12d44e488490222 0x19ec11b863708ce 0x10f201cc01b01ea) (w 0xc36d82ad0d66 0x1ebc12187870896 0x49c5b081570722 0x90c3c440038342)))) (q (q (q (w 0xc3d784fd01aa 0xe440ab8b610f72 0x11cc01c81a1024e 0x261c33d85831496) (w 0x93c00d803f0052 0x3456e80038cc6 0x2642014c67b0036 0x3340098201039a)) (q (w 0xc2d086890ade 0xe00d80290cf6 0x15bc461820103c1 0x18dc009c0090d12) (w 0x119c31d80290006 0x52a001c6790036 0xa6152805910b6 0xe608786331529))) (q (q (w 0x15401fc13d002e 0x119c31d84b50952 0x8a040c0f50036 0x1ebc52580030f72) (w 0x6c00680810cf6 0x3843a04023833e 0xf409080ab1036 0x2fc4b886c112de)) (q (w 0x6c23384730c76 0xf60d0800300e2 0x2c16e864d039d 0x1edc34b8399055a) (w 0x18dc535815707ae 0xf440b5897b0222 0x15400e8019023a 0x119c25a84a9027a))))) (q (q (q (q (w 0x18c1d88433085e 0x8c424835b076a 0x18ec00d847106f2 0x2a200cc0030b52) (w 0x1edc38c81990732 0x2ec018842d0032 0x741d883d10f06 0xde41ad811d027a)) (q (w 0x11c442484a900aa 0x6c233863b096a 0x1cc400185a90046 0x16a401e867b1496) (w 0x1ebc52580230006 0x1ed400d800d0cf6 0x49c36f40038cf6 0xe33c80028033))) (q (q (w 0xe3200bc10f002d 0x6b45494023925a 0xc44a6874c8063 0x2b2438c82730112) (w 0x1534005851f0f6a 0x1cc400185470a96 0x5240d988ca8063 0x23d43d181570f0e)) (q (w 0x1ee43da8aa3024e 0x151c1528031028a 0x15342a5800b07da 0xc633d8a4b0006) (w 0x15841d783ab001d 0x3e09381a1029a 0x29aa01ec9e30e99 0x18dc23384b50222)))) (q (q (q (w 0x15342a5809080c7 0xc600d80310006 0x1cac08a831b010d 0x13a401140818e26) (w 0x21e4d4855f01a6 0x157c27484390079 0xc2a6854b0a3e 0xf633d87310036)) (q (w 0x20cc11989d30131 0x26c28a810b0306 0x67438c874d089a 0x147c0cc800b1592) (w 0x152c01e867b0e62 0xf600d80030a9a 0x13a427f80690e55 0xf4031851f0abe))) (q (q (w 0xc2a6854b0016 0x20439840698036 0x1a40cc81a3033a 0x2c00d803d00c6) (w 0xf6001854d0a96 0x6c01e81a1010d 0xc2a5854d0a3e 0xc2a3819f0062)) (q (w 0xc600687348007 0x6c00680030f5d 0xf7c3fb40038cf6 0x3ec08386f2807b) (w 0xc29887e880d3 0x10bc1d687a88103 0x13943a840878ac2 0x1efa048c7db0fd2)))))) (q (q (q (q (q (w 0xec034815f0672 0x206429286db04ca 0x9cc05e8097160e 0x15543948089035a) (w 0x25d42168437085e 0x6c201dc4f50006 0x15842af8437085e 0x1fdc3a2803b0133)) (q (w 0xee52580031032 0xea04cca8f0131 0x206406c403b905e 0x21a04dca4b0006) (w 0x18404d8531151e 0x3ac27a814f00ce 0xc01d836b0006 0x1f6c04088f28077))) (q (q (w 0x208c3b0403b8076 0x26401d85310006 0x1fda030c0031496 0x1843a9800310f6) (w 0xc01d80910076 0x34c12a80688077 0x15642ab818e80c3 0x18640c806080cf)) (q (w 0x1b9c0af8097160d 0x10bc39480610112 0x13dc2ae842d086e 0x1d1403387bf0672) (w 0xec03a81990006 0x20411486c680c3 0x1cd43d7833909ee 0x66400180610fd2)))) (q (q (q (w 0x31401d81a10076 0xc52a40618006 0x110c01d806100ea 0x48a01dc03b00c2) (w 0x10cc1eb84eb0312 0x62c14982950d2e 0x206453e859d054a 0x292c27b82a10006)) (q (w 0x105438440618076 0xcbc14a858116f2 0x25e4152818b0cde 0x1843f484f714fa) (w 0xec2ce8a4b0006 0x19e11b857880c3 0x1a63d884f70f69 0x1fda03ac4f70e6d))) (q (q (w 0x2ad40a4408189ee 0x2ac2043c12707ae 0x1ef2048c5410a8a 0x5f40dc40978d0a) (w 0x2a04cc4b9009a 0x1aea04dc5150a1a 0x6a2054c307061a 0x11f432c845d06ba)) (q (w 0x2411e40ab88f2 0x2c600483e0815b 0x27b205dc00913f5 0x2454d40bd8012) (w 0x1e0048006817f 0x292061c00904d5 0x243ea40a58012 0x35600481dc818b))))) (q (q (q (q (w 0x52004c00902b5 0x19ec3de40d781fe 0x58c07d801481b3 0x20bc36840dd82ce) (w 0x1a3a070c80b0f7a 0x382077c1350262 0x85a070c7bd0d0a 0x2a07ac1f1024a)) (q (w 0x2462a280910a1e 0x2c6058813f05f5 0x19a070c8d501c1 0x1754033c56f0c66) (w 0xd6c514410383a2 0x5e07f8016821f 0x42c05286191491 0x1cf2052c4bf0a22))) (q (q (w 0x98c2c840ff819e 0x4860188736823f 0x48e28c851f1611 0x49607080610fed) (w 0x4d60fe80e70275 0x20644bd84110a0d 0x5262e283d307aa 0xaf201bcaf9006d)) (q (w 0x51c01b414b8516 0x25f437f80ca806f 0x20f409b8a53156a 0x6ac21b81228197) (w 0x205400187fa8247 0x53e2a0800a828f 0x28631c85e90141 0x54e2e38aed100d)))) (q (q (q (w 0x20f455a86e90291 0x17c52581370196 0x1eca065c0e10b52 0x48a09bc7bf0006) (w 0x6cc043406d80da 0x684292852f0896 0xc40c88f5001e 0x3841528a4b0322)) (q (w 0x64400181370d86 0x1c4014400f81c2 0xc40c800f0fae 0x3e0708a6f0322) (w 0xa63fc80031019 0x1efc36187d70269 0x68437b814c810f 0x48e09483350a56))) (q (q (w 0x48c094c679033d 0x21e0078a6f010e 0x48c09481230195 0x2062043c00f010e) (w 0x382065c7fd0006 0x91c12f41298cce 0x4bc1b3876b0c2a 0x2e4c1bf8aab154a)) (q (w 0x295c0a5413581c2 0x47c13b4149861a 0x248c30584610836 0xdfc2d1882d1616) (w 0x39c01b80e1154a 0x17c1bf8129026a 0x3c42080e10b46 0x55416e400f810e)))))))) (q (q (q (q (q (q (q (w 0xde15283270ba2 0x1ce4001882f0e89 0x1cea043c0e1001e 0x1cc404380e78d0a) (w 0x106c40f4087801e 0x181430384f31602 0x2b4c2a781d707e2 0x2f440a4889d0266)) (q (w 0x3842d1837f054a 0x125c2a7411f861a 0x47e1bf82a5023e 0x134c29f85011271) (w 0x16740c58821036a 0x24dc043412992f2 0x3c398867b0e8a 0x21e10e87ec801f))) (q (q (w 0x1fa2099c1530699 0x1d5209ac7dd0006 0x1fda0a5c7610006 0x119430841558036) (w 0x20bc006813482af 0x3ac14b415b81c2 0x56c00d87f70102 0x20600780e1105e)) (q (w 0x2542075c5530265 0x132c41884e908b2 0xd340d08a1f0fc6 0x14d40758155054a) (w 0x206007808101c2 0x1fe4075c6850f65 0x4dc34280288267 0x2040708a6f02ab)))) (q (q (q (w 0x3434287ae8103 0x169403b87b682b7 0x5ae454808082d3 0x6c3fb85351019) (w 0xd343ef417f81c2 0x5fc007800d0fc6 0x206537808102d6 0x4241188545029d)) (q (w 0x23625b802f011a 0xc2084c08112b5 0x1cda0a7c00f0102 0x42439d814f0652) (w 0xc3a2873f1496 0x42604080e10e72 0x1cd439d800d102d 0x204084848f001e))) (q (q (w 0x14a409c820c829f 0x3c39a802f029e 0x6a0b5c0810212 0x5ac0bfc7450062) (w 0x5ae007808101c2 0x48402f845b07f9 0x5ac39e800f0a52 0x384084814f0102)) (q (w 0x384007808102fe 0xcdc58880448243 0x116c29486430b4a 0x1cdc3a2839b00be) (w 0x3c08480310036 0x53c07081210102 0x60429f8ad6801f 0xcbc022c82112be))))) (q (q (q (q (w 0x190c3dc8981065a 0x9d400e405f8d0a 0x37409e813f002a 0x12e419786b6802b) (w 0xce400a4081801e 0x5f45838162802b 0xce40dd84b90132 0x190c19680448133)) (q (w 0x1342022c32f1302 0x384075800300be 0x5600a800e80bf 0x38440380450051) (w 0x17e49b804580be 0x3c0b180d702cd 0x42c53a874c81af 0x15c206ec00f01a6))) (q (q (w 0x17e022811700be 0x42625a84670df5 0xe22085c0cf001d 0x13fc187810d0206) (w 0x52081c58300be 0x3c0d78423096a 0x434081814a821b 0x1a82081c0e1026e)) (q (w 0x8140af8223023a 0x22600783390112 0x3c0a286b114c1 0xa9415e82bb0042) (w 0x8602f80db0a56 0x1ebc02f8a4b0275 0x23ea06dc5830206 0x48609c883b13ae)))) (q (q (q (w 0xc343dc80db0002 0x11cc0818021060e 0x1ac409040018b06 0xc3402f82a50a56) (w 0x11cc0818021060e 0x19ec40c40218b06 0x33c000802101b7 0x20bc02f4001801e)) (q (w 0x600080218b06 0x5c200ac1af0029 0x1bc01d410384c6 0x1fdc56d88028243) (w 0x17c070801b0277 0x48401080010b06 0x42c1805f001e 0x863db800181c2))) (q (q (w 0x14ac09c882d0f5d 0x8ec13440218042 0x7e4130825b04ce 0x1c2c2f34121854a) (w 0x4e429d86bf1246 0x3c0a2811f071e 0x264c1bf81210f72 0x38456e87af06fe)) (q (w 0x86010805f0002 0x7fc000867b1029 0xa4202fc021014e 0x8402f80a78d0a) (w 0x8421187b30043 0x24dc010c00f019e 0x47e06787dc80bf 0x35a090c82f0041)))))) (q (q (q (q (q (w 0x1fe443884bf1516 0x1ecc19c80210242 0x86152800f00be 0x1fdc43287970521) (w 0x3840008021016e 0xca4148405f926e 0x1ff43f58a4b01d6 0x8405b805f1006)) (q (w 0x4da010c0e10002 0x17e0708021091e 0x17a05bc0cf0fd1 0x144418f40d7905e) (w 0x3743098487013e 0x3c25a80810c86 0x8406b87b508ce 0x8d42bc405f80be))) (q (q (w 0x184c30e85d503a2 0xb9c040886d06ce 0xc1c05484590d5a 0x4c42c38ab914a2) (w 0x228c021895f0a7e 0x292c197882105ba 0x844c082a50f72 0x1ec43da8643168e)) (q (w 0x123c06b804500be 0x8424781370042 0x7b4049405f81c2 0x23c19c832f1146) (w 0x13744df4081801e 0x184c310848701a2 0x764251821b003a 0x419782dd023a)))) (q (q (q (w 0xce42338553054a 0xec25a804d002e 0x20400780e10042 0x54007408180be) (w 0xfbc3e040158042 0x14bc23e860b04a6 0x2f5c07888af0ac6 0x205415287f7007a)) (q (w 0x52c00080031032 0x33c0708021091e 0x17c25d801514aa 0x840018081001e) (w 0x6dc044403d81c2 0x43401380170192 0xec23984b5009a 0x84001848f007a))) (q (q (w 0x204070800f00be 0x54411814a804f 0x33c25d803b8fee 0x3c040802715be) (w 0x84001848f0002 0x11f2013c0e100be 0x1b5c28083f501e6 0xc1c0548abf01de)) (q (w 0x161c09886111572 0x10c29f85370b8e 0x20844af88a305ba 0x282c2478a4b065e) (w 0x844c08643054a 0xf6010848f008a 0x1a14116879d010d 0x3c19c8001011e))))) (q (q (q (q (w 0x1d5c07082290b42 0x168c42980150d0a 0x8424780e1008a 0x1a143ef4001801e) (w 0x11401e85a3002b 0x4010848f01c2 0x26401d4001807a 0x9c00080290972)) (q (w 0x84001848f001e 0x126a000c05f01c2 0x129c28f8561085a 0x59407d8107018a) (w 0x82c00781670332 0x8600080e10c7e 0x14b43dc82531229 0x22ac4b0856308fa))) (q (q (w 0x843a687b109f2 0x59c0cc83a70216 0x18fc105816501a6 0x9e007800101c2) (w 0x205440c814903a9 0x5940698003004e 0x4070863f0416 0x2bec1e24027801e)) (q (w 0x594010811b1542 0x18fc10581670332 0x28e44d8800101c2 0x3c2c9851f0726) (w 0x27dc3db4021804e 0x25a409b40278002 0x3842478021023a 0x445887b68043)))) (q (q (q (w 0x740078a390077 0x3c010808500f6 0x1ed4070848f026e 0x157c49e83b48043) (w 0x147c1bc805b0332 0x42451a816502c6 0x119c4e480170c7a 0x82c3d78a2f001e)) (q (w 0xec07080010c7e 0x1843d8403b8042 0x84070803b007b 0x86070848f026e) (w 0x8425a84bb0079 0x86070800f0f6a 0xd9c28f85c30381 0x24ec06980bb0ed6))) (q (q (w 0x47409887b702c6 0xcbc0c582dd16f2 0x292c31f820b054a 0x1ee400780210972) (w 0x38400080030f7e 0x3c010855310ee 0x192c182816c8043 0xb7414d81310382)) (q (w 0x292c152832f0316 0xc3df87b90002 0x86010874d01c2 0x119c34c80ff1281) (w 0x407085a5028a 0x7201dc00f027e 0x1efa01ec0851472 0x16943db80030b32))))))) (q (q (q (q (q (q (w 0x16a43d781690f6a 0x8607080010042 0x38401488b11009 0x22c400040438002) (w 0x74c2e6889c808b 0x11440c81d503ea 0x22c07080010006 0x384001848f0086)) (q (w 0x137c213899a808b 0x12ec002813f0176 0x72a002c3930c7a 0x28e400e83930b66) (w 0x13625d8005007a 0x11400780e10006 0x82022c0210d0a 0x4b43f7405f8d0a))) (q (q (w 0x51440a80ff065e 0x1142d28003001e 0x72a030c0e10002 0xe4c002801d007a) (w 0x12ec00180611472 0x38402285a1001e 0x10a002c0210d0a 0x84247882f0d0a)) (q (w 0x20640ea8814807b 0x40018059007a 0x8ac084403d81c2 0x272400b863d05f6) (w 0xfa00bc4b508ce 0x5a021c00f096a 0x3c01e80e10006 0xf423389c90086)))) (q (q (q (w 0x5e2a9800f096a 0x242021c039160d 0x29ec0844045808e 0x272401f800f007a) (w 0x3c25a803d08ce 0x18f40228108807f 0xa4021800f096a 0x384001848f007e)) (q (w 0x5c00784b5007a 0x144178124802f 0xf600b80e10006 0x20343f688070251) (w 0x402c82a51496 0xc00b803d00be 0x1c496401781c2 0xe4319801d047e))) (q (q (w 0x168400784b50076 0x5c4a080cd0ade 0xe6002800101c2 0x292c34283290fbd) (w 0x123c09a80210fc6 0x16a400280390fb6 0x160708001002e 0x271c01340178f66)) (q (w 0x5c3df8139135a 0x2943a64021905e 0x4070863f0416 0x9e00780050522) (w 0x9c53a8a790535 0x292c41d838f0656 0x8400b82a512d6 0x64200bc0010f72))))) (q (q (q (q (w 0x2e4a010c005105e 0x9e0078145006e 0x148424c80e9140d 0x70c34783a905b2) (w 0x54c01389570d76 0x25e443d865f0a52 0x25ac2a980591496 0x1f32013c001054a)) (q (w 0x27c4142886b0346 0x2d4430381c307ca 0x23ec290849512ae 0x4e41c7852b0656) (w 0x402c8a4b1076 0x8401380db0042 0x5c00280a708e6 0x14417813a802f))) (q (q (w 0xa4407080218036 0x3ac013c005002e 0x6c4328747000a 0x38400b8005004e) (w 0x1408f800e802f 0x407080170b52 0x2dc33d8112804f 0x5c2d48473105e)) (q (w 0xde007800101c2 0x16a433c8937016d 0x9c00080e1002e 0x3c00280370522) (w 0x3e07080210003 0xa44432893701d5 0x400d8005001e 0xbe4058400181c2)))) (q (q (q (w 0x4441f48867005a 0x40f38467096a 0xe6411c801c800b 0xa62007c63d1392) (w 0x8605680178002 0x33413d80f7125a 0x18d431e856f1186 0x11ac52040278002)) (q (w 0x18d411a81e50026 0x40de85cf0c72 0x7426c8a8c8027 0x79c17c807f0016) (w 0x219c00284b510e6 0x2d439c40058222 0x18d4002402d8002 0x4031800107d2))) (q (q (w 0xde0168731000b 0x5cc3958a1701cd 0xb4002803704da 0xc82002c00107d2) (w 0x411a80d50f5a 0x1649b8004806f 0xe633185530d0d 0x74003800f1259)) (q (w 0x212425a84671392 0x1eda003c00103ce 0x1c49a80910286 0x1ecc3da85a9096a) (w 0x11cc01c87bd0226 0x1cc449b8001000a 0xac417873a800f 0x61c05f400f8002)))))) (q (q (q (q (q (w 0x18f40668b4300aa 0x208428f81430e7a 0xc42d4800f0962 0x4015873908ce) (w 0x1c0158743126e 0xda002c001000a 0x29144a582cb055e 0xac08883e910ce)) (q (w 0xac09b40078002 0xac3d7400f8002 0x502018c001019e 0x196418189310aea) (w 0x30c30185d50cb6 0xe840e383610c82 0x17a41bc8421083a 0x173c0de809d0c72))) (q (q (w 0x1edc46185ad093a 0xac08887bf03fe 0x4007848f019e 0x1e00280070062) (w 0xac018c6790f7d 0x3c00381170002 0xac3de4007800a 0x240a01bc001001f)) (q (w 0xda01cc00103d2 0x140714007800e 0x20bc3ef4005800e 0x26aa003c00d026a) (w 0x1201dc06d021e 0x414168403d8882 0x2e74112403f8562 0x8d43da826d0452)))) (q (q (q (w 0x400283e9007a 0x62021c137007b 0x8b40a5804580b6 0x9cc021826d02e6) (w 0x119c001803b0e52 0x8d40148005000e 0x64400083e9007a 0x4c4014003807a)) (q (w 0xc2d18147004e 0xe0028007007a 0xc00687e30699 0x34c3cd4007800a) (w 0x16c0f68b0305be 0x8d4114822d044a 0x9b409783e90c6a 0x48c00340138002))) (q (q (w 0x1ed2003c0050006 0xc00280070026 0x162c46983a48007 0x23bc250853f0a6e) (w 0x1e5258821043e 0x1ee402481c915ba 0x154c23981370266 0x14001815b074e)) (q (w 0x1eba013c0030d0a 0x2b2014c00d0026 0x1d3201dc00900a2 0x34c08a883102f6) (w 0x7401d82af0282 0x21b45ae83030066 0x4449485d50646 0x199c3db806703ca))))) (q (q (q (q (w 0xc4000823507d2 0x1401380290026 0x36440e40038006 0xc04b8003007a) (w 0x46000803e8007 0x1f72009c7850eb1 0x43a887df0f0a 0x16b4050880c804f)) (q (w 0x2e41f981a88053 0x4d422080268063 0x13bc018886c804f 0x190c4d184ff13de) (w 0x1ebc5258027002a 0x9a00ac00d026a 0x5600680150336 0x1c04372835102ad))) (q (q (w 0x5e44af82d50bca 0x7bc0a380278c86 0x4ac16c82d703ea 0x292c4d4814d0182) (w 0xc600080710b52 0x3d42c782410dc1 0x16a40fa828f1012 0x201c003403380e2)) (q (w 0x542d48473100a 0x115c1bd8364800f 0x2bc5cf802507ea 0x7d414788090066) (w 0x432180710b52 0x9400987fa804b 0x540188441000e 0x51a003c00108e6)))) (q (q (q (w 0x16a400380cb0506 0x2012003c01500e2 0x552009c7b70d0a 0x69c0d280130066) (w 0x542398031000e 0x4e12c8014800f 0x5bc05682510039 0x26c0118185002e)) (q (w 0x230c31a81150636 0x3342b785ad0072 0x1ed200ac0010c7a 0x1a143ab40178092) (w 0x11040998017002a 0x52a00bc19b0332 0x64409b80150336 0x1c0098199002e))) (q (q (w 0xb6416b8026800f 0x534060812b03de 0x1c42d48a4b1352 0x1c00240138002) (w 0xfd429e40078006 0xfd45cf40158d2a 0x21b405c81a907e6 0x1a00bc5a90c86)) (q (w 0x78c13c4023926e 0x8c0918025801a 0x2052013c005000e 0x15c4014401f803e) (w 0x9c0128901003e 0x8c00280070006 0x1e14138880a800f 0x1f9c00180010ebe))))))))) (q (q (q (q (q (q (w 0x7e003800d000a 0x1400f80710031 0xc003800d0fce 0x241200cc0071002) (w 0xe8400880730186 0x27411383871482 0x19ec31c81bd0b9e 0x17ac01c8937103a)) (q (w 0x204c2b788c30b5a 0x2c3f380031202 0x13341b8863501da 0x51400c848f0aa6) (w 0x454003800d000a 0x25c40540118002 0x62008c0070022 0x1d3c1d0401f926e))) (q (q (w 0x173c04e8227017a 0x207433d8639037a 0x204c2478145003e 0xc00280191202) (w 0x44003800d0fce 0x5400b40038002 0xa002c64300e2 0x584436400391aa)) (q (w 0x882006c0f9000f 0x56410489f3037e 0xfa4037808f00ae 0x12ec00080d5046a) (w 0x7404182088023 0x36000800c802b 0x4200bc45f0081 0x1caa008c0010056)))) (q (q (q (w 0x1f4541831b0ae6 0x1d43988229045a 0x154c00186350022 0x411a833107d2) (w 0x1a40038bbe8023 0x190c2a980030f62 0x7ac38c40078002 0x1d3400a80a300f2)) (q (w 0xac06a807f0f5e 0xfa420280df0c6a 0x660008003046a 0x894181804b1505) (w 0x1cc41148885045a 0xfa431a801900ea 0x40018331046a 0xac3a240118022))) (q (q (w 0xb200cc001026e 0xc00d80190022 0xa1420580fc8023 0x84c179825b018e) (w 0x21b4003824b03a2 0x1a45df85a503ea 0x1343d887b90f6e 0x16ec00d85530056)) (q (w 0x1e00086430006 0x1c39b873f0651 0x1e001801b0032 0x10cc5888177002d) (w 0x2ac0d481f706ba 0x19a443680b90a46 0x1a400bc5a900d6 0x154c3d887af0f72))))) (q (q (q (q (w 0x7e00080030c86 0x1cfc03a80170e69 0x190c00f802b0e6e 0x292c00380010006) (w 0x44001801b0032 0x41fc8738800f 0x3c3a14007800e 0x1e0008007001f)) (q (w 0x6c01589190f7d 0x218a008c0010006 0x4400187370036 0x1e000800f000e) (w 0xc00d84410fed 0x17b4010800a801f 0x1a008c99b04de 0x206402e40178882))) (q (q (w 0x3c00b80030036 0x72007c0071496 0x418d8101127e 0xc27b87f4802f) (w 0x4453815c8033 0x252445d401d8606 0x5c03e8034803f 0x9b41658949045a)) (q (w 0xc31a831b0452 0x5e000823507d2 0x7e0008635003d 0x1ef436880190ee9) (w 0xb2a003c007001e 0x2354003400f850e 0x66466801e800f 0x40018635001d)))) (q (q (q (w 0x1cdc01587b0801f 0xb3200fc0010006 0x416840218002 0x9600086348047) (w 0x31a013c001055d 0x420240298002 0xce00083ba8063 0xfa201cc0011185)) (q (w 0x4015403b8002 0xf600088668057 0x1fa01fc00104d9 0x406a40418002) (w 0xbc36e80148003 0xec012803d0082 0x1d5c28280f8805f 0x18a42b240438076))) (q (q (w 0xbc1108031006a 0x14c02b80030972 0x10400a807902b2 0xbe01d803d004a) (w 0xbc01689251485 0x8c18180d30086 0x8b400480270042 0x4020801500f2)) (q (w 0x160c0038025007a 0x1cea000c2350076 0x1c00f800112b6 0x2645487388003) (w 0x5601580070f69 0x862d28a7b0285 0x12e4247802b026e 0x543f2867f006e)))))) (q (q (q (q (q (w 0x1d1200ac0010056 0x1d0c001801b0042 0x11ea011c73b0cfe 0x4641a586970752) (w 0x183c1568b110a6e 0xb5416d80e90706 0x169432181f50612 0x8c25b8735065e)) (q (w 0x19fc3a1801b0e8a 0x1cfc00f8a4b0006 0x400380150e76 0x1c00a873b0012) (w 0x1cec01587b48003 0x4740234009800e 0x17640f6800b05c2 0x257c2ef80330b2e))) (q (q (w 0x16b4066863d065e 0x12e409b87b70ade 0x22a401580010006 0xac00487e50012) (w 0xac33f87bc8003 0x244ad80010012 0x1d5c28280188003 0xec11a803f002e)) (q (w 0x2a44004c0030fda 0x6c40686430f6a 0x2e00380010006 0xe42b780250021) (w 0xa2008c63d019a 0x85412b82f3048e 0x17540f6889716ba 0xc0198b690b2e)))) (q (q (q (w 0x5631e85ad0ade 0x5d400a85df043d 0x443ef85a900e2 0x190c40387b50012) (w 0x1c001801b101a 0x141405c80aa802b 0x5e400a87570ad2 0x443ef80710b52)) (q (w 0x51452587b50012 0x201432187ed0002 0xc00d880d0016 0x210c3fc4009800e) (w 0x1fb400d880d0012 0x1ed2004c0070006 0x2440580070d02 0x2d545b04009800e))) (q (q (w 0x1d34588808d0d1a 0x49c4b98aa70c1e 0x23a432187b9074e 0x123c09b80030f62) (w 0x2c0fd88ee8017 0x123c09b895f0bc2 0x1a1409b87b7065e 0x2e2478a4b00ee)) (q (w 0x5c11680450ea5 0xc3d8803f0452 0xec2008c2350076 0xd2c2c580b90362) (w 0x14dc4778151032e 0x1ebc56e81270942 0x23a4321866d0b06 0x1a144af85e10b8e))))) (q (q (q (q (w 0xcfa00ac32f0022 0x5200cc4f1003a 0x4004800b1496 0x106c08188ee802b) (w 0xcbc321866d12be 0x640068501002a 0x8d401d8a4b0c86 0x392006c0010022)) (q (w 0x5c007814b0606 0x440068137007e 0xec24780010016 0x19fc04b8009046a) (w 0x12dc010400b8012 0x4da006c07712ba 0x123c004800d0d0a 0x14fc59b400d8016))) (q (q (w 0x2c9c47481f303de 0xcbc47787d300ca 0x2a44005400f824e 0x14dc00240118002) (w 0x1c40bc87d30336 0x1fc43ed80130b52 0x2c24780071496 0x440018001001a)) (q (w 0x2c5258011001e 0x32c14140058002 0x1e09a85a900e2 0x66422a89450129) (w 0x53439489bd0166 0x5140938abd009e 0x18f4247813500e2 0x20542b785ad019a)))) (q (w 0x340028137000e 0x123c00480030036 0x19fc04b80010016 0x1a143f240018012) (w 0x10012 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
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
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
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
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h15 h27 h28 h32 h44 h58 h59 h62 h64 h91 h114 h120 h128 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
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
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2579598 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4130,(R u1 Z3 1),(R u1 Z3 1)⟩,Z969,(R u101 Z1934 101),(R u128 (R u120 Z2903 120) 128)⟩,⟨Z179,Z1188,Z2156,(R u128 (R u120 Z3308 120) 128)⟩,⟨Z491,(R u85 Z1493 85),(R u62 Z2346 62),Z3820⟩,⟨Z718,Z1774,(R u114 Z2593 114),Z4016⟩⟩,⟨⟨(R u1 Z43 1),Z1022,(R u101 Z1995 101),(R u121 Z2938 121)⟩,⟨(R Z298 u69 69),(R u120 Z1228 120),Z2206,Z3415⟩,⟨(R u27 Z515 27),(R Z1550 u126 126),Z2383,Z3909⟩,⟨(R u15 Z784 15),Z1813,Z2647,Z4039⟩⟩,⟨⟨(R u1 Z92 1),(R u21 Z1077 21),Z2046,Z3105⟩,⟨(R u1 Z408 1),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2263,Z3545⟩,⟨(R (R Z559 u79 79) u91 91),(R u128 Z1647 128),Z2409,Z3935⟩,⟨(R u21 (R u1 Z836 1) 21),Z1862,(R u120 Z2692 120),Z4080⟩⟩,⟨⟨Z150,(R u21 Z1141 21),(R u57 Z2076 57),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩,⟨Z470,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R u101 Z2316 101),Z3689⟩,⟨Z613,Z1730,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3960⟩,⟨Z923,(R u101 Z1894 101),Z2823,Z4107⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4136,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z988 u91 91),(R u101 Z1939 101),(R u57 Z2925 57)⟩,⟨Z184,(R u120 Z1215 120),Z2167,Z3317⟩,⟨Z497,(R u62 Z1510 62),Z2356,Z3824⟩,⟨(R u15 Z725 15),Z1788,Z2610,Z4021⟩⟩,⟨⟨(R u65 Z63 65),Z1039,(R u101 Z2000 101),(R u121 Z2942 121)⟩,⟨(R (R Z352 u69 69) u79 79),(R u57 Z1245 57),Z2219,Z3491⟩,⟨(R u15 Z519 15),(R u15 Z1569 15),Z2388,Z3917⟩,⟨Z792,Z1822,Z2667,Z4049⟩⟩,⟨⟨(R u65 Z116 65),(R u21 Z1083 21),Z2050,(R u57 Z3117 57)⟩,⟨(R u65 Z434 65),Z1334,Z2272,Z3632⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1659,Z2416,Z3943⟩,⟨(R u85 (R u65 Z862 65) 85),Z1868,(R u37 (R u21 Z2719 21) 37),Z4085⟩⟩,⟨⟨Z157,(R Z1154 u151 151),(R u121 Z2096 121),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z474,Z1437,Z2329,Z3749⟩,⟨Z617,(R u114 Z1750 114),Z2483,(R Z3988 u32 32)⟩,⟨(R u114 Z929 114),(R u101 Z1901 101),(R u120 Z2837 120),Z4113⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4149,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z1010 u28 28) u148 148),(R u37 Z1959 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z188,Z1219,Z2188,Z3322⟩,⟨Z501,(R u62 Z1520 62),Z2368,Z3868⟩,⟨(R u15 Z734 15),Z1798,(R (R Z2618 u59 59) u179 179),Z4025⟩⟩,⟨⟨(R u65 Z68 65),(R u21 (R Z1059 u5 5) 21),Z2020,(R u121 (R u114 Z2974 114) 121)⟩,⟨(R Z377 u136 136),(R u121 Z1271 121),Z2250,Z3500⟩,⟨(R u27 (R u15 Z524 15) 27),(R u15 Z1573 15),(R u15 Z2392 15),(R Z3925 u32 32)⟩,⟨Z816,(R (R Z1839 u44 44) u164 164),(R u114 Z2677 114),(R Z4068 u32 32)⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1108 85),Z2055,(R u121 Z3150 121)⟩,⟨Z455,Z1338,Z2276,Z3644⟩,⟨Z596,(R u37 (R u1 Z1678 1) 37),(R Z2432 u79 79),Z3949⟩,⟨Z883,(R u37 Z1875 37),(R u101 (R u85 Z2745 85) 101),Z4093⟩⟩,⟨⟨Z161,(R u85 Z1166 85),(R u121 Z2109 121),(R u128 Z3247 128)⟩,⟨Z478,(R u21 Z1449 21),(R u62 Z2335 62),Z3769⟩,⟨(R (R Z668 u69 69) u79 79),(R u114 Z1755 114),(R u114 Z2577 114),Z3996⟩,⟨Z943,(R u37 Z1907 37),(R u120 Z2841 120),Z4118⟩⟩⟩,⟨⟨⟨⟨Z35,Z4160,Z35,Z35⟩,(R (R Z1015 u28 28) u148 148),(R u37 Z1970 37),(R u121 Z2933 121)⟩,⟨Z287,(R u120 Z1224 120),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3328⟩,⟨Z506,Z1537,(R Z2378 u126 126),(R Z3903 u32 32)⟩,⟨Z777,Z1808,Z2643,Z4033⟩⟩,⟨⟨Z87,(R u85 Z1068 85),(R Z2034 u56 56),(R u121 Z3036 121)⟩,⟨Z403,Z1305,Z2256,Z3519⟩,⟨(R u27 (R u15 Z531 15) 27),(R (R Z1605 u79 79) u91 91),Z2399,Z3930⟩,⟨Z821,(R (R Z1844 u44 44) u164 164),(R u120 (R u114 Z2684 114) 120),(R Z4073 u32 32)⟩⟩,⟨⟨Z139,(R u21 Z1130 21),Z2064,(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨Z463,(R u27 Z1358 27),(R u101 Z2304 101),Z3663⟩,⟨Z605,(R u101 (R u65 Z1704 65) 101),Z2444,Z3954⟩,⟨(R Z906 u50 50),(R u101 Z1889 101),(R u120 (R u114 Z2791 114) 120),Z4102⟩⟩,⟨⟨Z175,(R u85 Z1170 85),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u128 (R u120 Z3298 120) 128)⟩,⟨Z484,(R u85 Z1481 85),Z2342,Z3810⟩,⟨Z684,Z1765,(R u114 Z2589 114),Z4007⟩,⟨(R u27 Z954 27),(R u37 Z1912 37),(R u128 (R u120 Z2890 120) 128),Z4124⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4132,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z972,(R u101 Z1936 101),(R u120 Z2908 120)⟩,⟨Z181,Z1194,Z2164,(R u128 Z3309 128)⟩,⟨Z492,Z1500,Z2347,Z3821⟩,⟨Z719,Z1775,Z2594,Z4017⟩⟩,⟨⟨(R u1 Z44 1),Z1036,(R u101 Z1996 101),(R u121 Z2939 121)⟩,⟨Z336,Z1235,Z2214,Z3417⟩,⟨Z516,Z1553,Z2385,Z3911⟩,⟨(R u15 Z786 15),Z1814,Z2655,Z4041⟩⟩,⟨⟨(R u1 Z102 1),(R u21 Z1078 21),(R u120 Z2047 120),(R u62 (R u57 Z3106 57) 62)⟩,⟨(R u1 Z415 1),Z1319,Z2264,Z3598⟩,⟨(R (R Z564 u79 79) u91 91),(R u128 Z1648 128),Z2411,Z3937⟩,⟨(R u21 (R u1 Z842 1) 21),Z1865,Z2700,Z4082⟩⟩,⟨⟨Z151,(R u21 Z1142 21),(R u57 Z2080 57),Z3211⟩,⟨Z471,Z1431,(R u101 Z2317 101),Z3701⟩,⟨Z614,(R Z1735 u50 50),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3982⟩,⟨(R u114 Z924 114),(R u101 Z1895 101),Z2824,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4138,(R u65 Z23 65),(R u65 Z23 65)⟩,Z989,(R u101 Z1941 101),(R u57 Z2926 57)⟩,⟨Z185,Z1216,Z2168,Z3318⟩,⟨Z498,Z1517,Z2359,Z3825⟩,⟨(R u15 Z727 15),Z1791,Z2613,Z4022⟩⟩,⟨⟨(R u65 Z64 65),Z1040,Z2009,(R u121 Z2943 121)⟩,⟨Z353,(R u57 (R u27 Z1248 27) 57),Z2220,Z3493⟩,⟨(R u27 Z520 27),(R u27 (R u15 Z1570 15) 27),(R u15 Z2389 15),Z3918⟩,⟨Z795,Z1825,(R (R Z2670 u50 50) u56 56),(R Z4065 u32 32)⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1085 21),Z2052,(R u57 Z3118 57)⟩,⟨(R u65 Z440 65),Z1335,Z2273,Z3635⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u37 (R u1 Z1666 1) 37),Z2420,Z3944⟩,⟨(R u85 (R u65 Z868 65) 85),Z1869,(R u37 (R u21 Z2720 21) 37),Z4086⟩⟩,⟨⟨Z158,(R u85 Z1156 85),(R u121 Z2100 121),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z475,(R Z1442 u91 91),Z2330,Z3756⟩,⟨Z618,(R u114 Z1752 114),Z2488,Z3991⟩,⟨Z930,(R u101 (R Z1904 u69 69) 101),(R u120 Z2838 120),Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4151,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1011 u28 28) u148 148),(R u37 Z1960 37),(R u121 Z2930 121)⟩,⟨Z190,(R u120 Z1221 120),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3323⟩,⟨Z503,(R Z1521 u32 32),Z2370,Z3895⟩,⟨(R u15 Z740 15),Z1799,(R (R Z2619 u59 59) u179 179),Z4027⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1060 85),Z2022,(R u121 (R u114 Z2980 114) 121)⟩,⟨Z400,(R u121 Z1280 121),Z2251,Z3501⟩,⟨(R u27 Z528 27),Z1583,Z2394,Z3927⟩,⟨Z817,(R (R Z1840 u44 44) u164 164),(R u120 Z2679 120),(R Z4069 u32 32)⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1109 85),(R u120 Z2056 120),(R Z3155 u126 126)⟩,⟨Z459,Z1339,(R u37 Z2278 37),Z3645⟩,⟨Z599,(R u101 (R u65 Z1692 65) 101),Z2435,Z3950⟩,⟨Z894,(R u37 Z1876 37),(R u101 (R u85 Z2746 85) 101),Z4094⟩⟩,⟨⟨Z163,(R u85 Z1167 85),Z2117,Z3252⟩,⟨Z479,(R u21 Z1452 21),(R u62 Z2339 62),Z3773⟩,⟨(R (R Z670 u69 69) u79 79),(R u114 Z1757 114),(R u114 Z2583 114),Z3998⟩,⟨(R u27 Z944 27),(R u37 Z1908 37),Z2849,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4161,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1016,(R u37 Z1972 37),(R u121 Z2934 121)⟩,⟨Z288,Z1225,Z2201,Z3351⟩,⟨Z510,Z1538,(R Z2379 u126 126),Z3905⟩,⟨(R u15 Z778 15),Z1809,Z2644,(R Z4035 u32 32)⟩⟩,⟨⟨Z88,(R u85 Z1073 85),(R Z2035 u56 56),(R u121 Z3037 121)⟩,⟨Z404,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2258,Z3521⟩,⟨(R u27 Z532 27),(R u128 Z1636 128),(R u15 Z2400 15),Z3931⟩,⟨Z822,Z1845,(R u120 (R u114 Z2685 114) 120),(R Z4074 u32 32)⟩⟩,⟨⟨Z141,(R u21 Z1131 21),(R u57 Z2067 57),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩,⟨Z465,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R u101 Z2310 101),Z3665⟩,⟨Z606,Z1712,Z2450,Z3955⟩,⟨(R Z908 u50 50),(R u101 Z1890 101),(R u120 (R u114 Z2792 114) 120),Z4103⟩⟩,⟨⟨Z176,(R u85 Z1171 85),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u128 (R u120 Z3299 120) 128)⟩,⟨Z486,(R u85 Z1487 85),(R u62 Z2343 62),Z3813⟩,⟨Z687,Z1770,(R u114 Z2590 114),Z4008⟩,⟨(R u27 Z956 27),(R u37 Z1913 37),(R u128 (R u120 Z2899 120) 128),Z4126⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4134,(R u65 Z19 65),(R u65 Z19 65)⟩,Z981,(R u101 Z1937 101),(R u57 Z2923 57)⟩,⟨Z182,(R (R Z1206 u32 32) u56 56),Z2165,(R u128 (R u120 Z3310 120) 128)⟩,⟨Z495,Z1506,(R u62 Z2348 62),Z3822⟩,⟨Z720,Z1782,Z2600,(R Z4019 u32 32)⟩⟩,⟨⟨(R u1 Z45 1),Z1037,(R u101 Z1997 101),(R u121 Z2940 121)⟩,⟨(R (R Z347 u69 69) u79 79),(R u57 (R u27 Z1239 27) 57),Z2217,Z3488⟩,⟨(R u15 Z517 15),(R u27 (R u15 Z1565 15) 27),(R u15 Z2386 15),Z3912⟩,⟨Z788,Z1817,Z2656,Z4044⟩⟩,⟨⟨(R u1 Z103 1),(R u21 Z1080 21),Z2048,(R u62 (R u57 Z3111 57) 62)⟩,⟨(R u1 Z420 1),Z1322,Z2267,Z3602⟩,⟨Z565,(R u128 Z1650 128),Z2413,Z3939⟩,⟨(R u21 (R u1 Z847 1) 21),Z1866,(R u37 (R u21 Z2710 21) 37),Z4083⟩⟩,⟨⟨Z155,(R u21 Z1143 21),Z2086,Z3227⟩,⟨Z472,Z1432,(R u101 Z2322 101),Z3703⟩,⟨Z615,(R Z1737 u50 50),Z2468,Z3984⟩,⟨(R u114 Z925 114),(R u101 Z1896 101),(R Z2829 u56 56),Z4109⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4140,(R u65 Z25 65),(R u65 Z25 65)⟩,Z992,Z1957,(R u57 Z2927 57)⟩,⟨Z186,(R u120 Z1217 120),Z2169,Z3319⟩,⟨Z499,(R u62 Z1518 62),Z2362,Z3854⟩,⟨(R u15 Z730 15),Z1796,(R (R Z2615 u59 59) u179 179),Z4023⟩⟩,⟨⟨(R u65 Z65 65),Z1041,Z2011,(R u121 Z2944 121)⟩,⟨Z370,(R u57 (R u27 Z1251 27) 57),Z2221,Z3495⟩,⟨Z521,(R u27 Z1571 27),Z2390,Z3921⟩,⟨Z814,Z1831,(R u120 (R u114 Z2674 114) 120),(R Z4066 u32 32)⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1106 85),(R u120 Z2053 120),(R u121 Z3143 121)⟩,⟨(R u65 Z446 65),Z1336,Z2274,Z3639⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u37 (R u1 Z1672 1) 37),Z2425,(R Z3946 u32 32)⟩,⟨(R u85 (R u65 Z873 65) 85),Z1870,(R u101 (R u85 Z2736 85) 101),Z4090⟩⟩,⟨⟨Z159,(R u85 Z1157 85),(R u121 Z2102 121),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z476,(R Z1443 u91 91),(R u62 Z2332 62),Z3765⟩,⟨(R u15 Z621 15),Z1753,(R Z2511 u50 50),Z3992⟩,⟨Z936,Z1905,(R u120 Z2839 120),Z4115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4153,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1013 u28 28) u148 148),(R u37 Z1961 37),(R u121 Z2931 121)⟩,⟨Z191,Z1222,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3325⟩,⟨Z504,Z1527,Z2373,Z3896⟩,⟨(R u15 Z743 15),Z1800,Z2641,Z4028⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1062 85),Z2026,(R u121 (R u114 Z2981 114) 121)⟩,⟨Z401,Z1288,Z2253,Z3505⟩,⟨(R u27 (R u15 Z529 15) 27),Z1588,(R u15 Z2395 15),Z3928⟩,⟨Z818,(R (R Z1842 u44 44) u164 164),(R u120 Z2680 120),(R Z4070 u32 32)⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1112 85),(R u120 Z2057 120),(R u62 Z3168 62)⟩,⟨Z460,Z1340,(R u37 Z2287 37),Z3651⟩,⟨Z600,(R u101 (R u65 Z1698 65) 101),Z2437,Z3951⟩,⟨Z897,(R u37 Z1885 37),Z2753,Z4098⟩⟩,⟨⟨Z172,(R u85 Z1168 85),Z2135,Z3263⟩,⟨Z480,(R u21 Z1461 21),Z2340,Z3774⟩,⟨Z671,(R u114 Z1758 114),(R u114 Z2586 114),Z4000⟩,⟨(R u27 Z945 27),(R u37 Z1910 37),Z2850,Z4121⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4166,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1017,(R u101 Z1985 101),(R u121 Z2936 121)⟩,⟨(R Z296 u69 69),(R u120 Z1226 120),Z2202,Z3359⟩,⟨Z512,Z1543,(R Z2381 u126 126),Z3907⟩,⟨(R u15 Z781 15),Z1810,Z2645,Z4036⟩⟩,⟨⟨(R u1 Z90 1),(R u85 (R Z1075 u69 69) 85),Z2042,(R u121 Z3039 121)⟩,⟨Z405,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2260,Z3524⟩,⟨Z542,(R u128 Z1641 128),(R u15 Z2401 15),Z3933⟩,⟨Z823,Z1849,(R u120 (R u114 Z2686 114) 120),(R Z4076 u32 32)⟩⟩,⟨⟨Z146,(R u21 Z1133 21),(R u57 Z2070 57),(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190)⟩,⟨Z466,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R u101 Z2311 101),Z3668⟩,⟨Z609,Z1723,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3956⟩,⟨Z920,(R u101 Z1891 101),(R u114 Z2798 114),Z4104⟩⟩,⟨⟨Z177,Z1180,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u128 Z3300 128)⟩,⟨Z488,(R u85 Z1488 85),Z2344,Z3816⟩,⟨(R Z695 u142 142),Z1771,(R u114 Z2591 114),Z4012⟩,⟨Z959,(R u101 Z1932 101),(R u128 (R u120 Z2900 120) 128),Z4127⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4135,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z983 u91 91),(R u101 Z1938 101),(R u57 Z2924 57)⟩,⟨Z183,Z1213,Z2166,(R u128 (R Z3313 u126 126) 128)⟩,⟨Z496,(R u62 Z1507 62),Z2351,Z3823⟩,⟨Z723,Z1785,Z2607,Z4020⟩⟩,⟨⟨(R u65 Z62 65),Z1038,(R u101 Z1998 101),(R u121 Z2941 121)⟩,⟨(R (R Z350 u69 69) u79 79),(R u57 Z1242 57),Z2218,Z3489⟩,⟨(R u27 (R u15 Z518 15) 27),(R u27 Z1566 27),Z2387,Z3913⟩,⟨Z790,Z1818,Z2657,Z4045⟩⟩,⟨⟨(R u1 Z104 1),(R u21 Z1081 21),(R u120 Z2049 120),(R u62 (R u57 Z3112 57) 62)⟩,⟨(R Z429 u137 137),Z1328,Z2270,Z3613⟩,⟨Z567,Z1653,Z2414,Z3942⟩,⟨(R u21 (R u1 Z849 1) 21),Z1867,(R u37 (R u21 Z2716 21) 37),Z4084⟩⟩,⟨⟨Z156,(R u21 Z1144 21),(R u121 Z2093 121),Z3231⟩,⟨Z473,Z1434,Z2325,Z3742⟩,⟨Z616,Z1749,(R u128 Z2477 128),(R Z3987 u32 32)⟩,⟨(R u114 Z927 114),(R u101 Z1898 101),(R Z2830 u56 56),Z4111⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4148,(R u65 Z26 65),(R u65 Z26 65)⟩,Z993,Z1958,(R u57 Z2928 57)⟩,⟨Z187,(R u120 Z1218 120),Z2170,Z3321⟩,⟨Z500,(R u62 Z1519 62),Z2366,Z3866⟩,⟨(R u15 Z731 15),Z1797,(R (R Z2616 u59 59) u179 179),Z4024⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1046 21),Z2016,(R u121 Z2945 121)⟩,⟨Z373,(R u121 Z1268 121),Z2222,Z3496⟩,⟨(R u27 Z522 27),(R u27 (R u15 Z1572 15) 27),(R u15 Z2391 15),Z3922⟩,⟨Z815,Z1837,(R u114 Z2676 114),(R Z4067 u32 32)⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1107 85),(R u120 Z2054 120),(R u121 Z3144 121)⟩,⟨(R u65 Z449 65),Z1337,Z2275,Z3641⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u37 (R u1 Z1677 1) 37),(R Z2430 u79 79),Z3948⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1873 37),(R u101 (R u85 Z2742 85) 101),Z4092⟩⟩,⟨⟨Z160,(R u85 Z1158 85),(R u121 Z2106 121),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z477,(R Z1445 u91 91),Z2333,Z3767⟩,⟨Z651,(R u114 Z1754 114),(R u121 (R u114 Z2516 114) 121),Z3994⟩,⟨(R u27 Z941 27),(R u37 Z1906 37),(R u120 Z2840 120),Z4117⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4157,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R Z1014 u28 28) u148 148),(R u37 Z1969 37),(R u121 Z2932 121)⟩,⟨Z284,(R u120 Z1223 120),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3327⟩,⟨Z505,Z1532,(R Z2376 u126 126),Z3899⟩,⟨(R u15 Z744 15),Z1801,Z2642,Z4029⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1064 85),Z2029,(R u121 Z2982 121)⟩,⟨Z402,Z1294,Z2254,Z3517⟩,⟨(R u15 Z530 15),(R (R Z1600 u79 79) u91 91),(R u15 Z2398 15),Z3929⟩,⟨Z820,(R (R Z1843 u44 44) u164 164),Z2683,(R Z4072 u32 32)⟩⟩,⟨⟨(R u65 Z130 65),Z1129,Z2059,(R u62 Z3178 62)⟩,⟨Z462,(R u27 Z1355 27),(R Z2299 u173 173),Z3661⟩,⟨Z604,(R u101 (R u65 Z1703 65) 101),Z2439,Z3952⟩,⟨Z900,(R u37 (R Z1888 u5 5) 37),(R (R Z2776 u50 50) u56 56),Z4101⟩⟩,⟨⟨Z174,(R u85 Z1169 85),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u128 (R u120 Z3295 120) 128)⟩,⟨Z481,(R Z1470 u157 157),(R u62 Z2341 62),Z3800⟩,⟨Z683,Z1760,(R u114 Z2588 114),Z4004⟩,⟨Z946,(R u37 Z1911 37),Z2858,Z4123⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1018,(R u101 Z1987 101),(R u121 Z2937 121)⟩,⟨(R Z297 u69 69),(R u120 Z1227 120),Z2205,Z3412⟩,⟨(R u15 Z513 15),(R Z1548 u126 126),Z2382,Z3908⟩,⟨(R u15 Z782 15),Z1811,Z2646,Z4038⟩⟩,⟨⟨(R u1 Z91 1),Z1076,(R u120 Z2043 120),Z3052⟩,⟨Z406,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2262,Z3525⟩,⟨Z547,Z1646,(R u15 Z2402 15),Z3934⟩,⟨(R Z827 u79 79),Z1853,(R u114 Z2689 114),(R Z4078 u32 32)⟩⟩,⟨⟨Z149,(R u21 Z1140 21),(R u57 Z2074 57),(R (R u62 (R Z3183 u58 58) 62) u190 190)⟩,⟨Z469,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R u101 Z2313 101),Z3670⟩,⟨Z612,Z1727,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3958⟩,⟨(R u114 Z922 114),(R u101 Z1892 101),Z2806,Z4105⟩⟩,⟨⟨Z178,Z1182,Z2154,(R u128 (R u120 Z3307 120) 128)⟩,⟨Z489,(R u85 Z1490 85),(R u62 Z2345 62),Z3817⟩,⟨Z713,Z1773,(R u114 Z2592 114),Z4015⟩,⟨Z968,(R u101 Z1933 101),(R u120 Z2901 120),Z4128⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
